import SatakeSpace

/-!
# The transformation rule for unramified principal series

Each block is one-dimensional. Its determinant gives the diagonal entry
of the upper triangular matrix, and the tensor product of the scalar
actions multiplies those eigenvalues. We retain the full normalizing
factor from the gln definition of induction.
-/
noncomputable section
namespace GlnChallenge.Draft
open NumberField Matrix
open RamanujanSelberg (Pl Unif KO blockScalarDiagonal)
open LocalCorrespondence (lf Irr Ind)
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace PrincipalGeneration

variable {n : ℕ} {v : Pl ℚ}

private theorem tensorScalars {X : Fin n → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    (L : ∀ i, Module.End ℂ (X i)) (c : Fin n → ℂ)
    (h : ∀ i x, L i x = c i • x) (u : ⨂[ℂ] i, X i) :
    PiTensorProduct.map L u = (∏ i, c i) • u := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, PiTensorProduct.map_tprod]
    simp_rw [h]
    rw [MultilinearMap.map_smul_univ, smul_comm]
  | add a b ha hb => rw [map_add, ha, hb, smul_add]

private theorem diagonalMul {p r : (lf v).G n}
    (hp : p.val.BlockTriangular id) (hr : r.val.BlockTriangular id) (i : Fin n) :
    (p*r).val i i = p.val i i * r.val i i := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ h
    rcases lt_or_gt_of_ne h with h|h
    · rw [hp (show id j < id i from h),zero_mul]
    · rw [hr (show id i < id j from h),mul_zero]
  · simp


private def index (n : ℕ) : (Σ _ : Fin n, Fin 1) ≃ Fin n where
  toFun x := x.1
  invFun i := ⟨i,0⟩
  left_inv := by rintro ⟨i,j⟩; obtain rfl : j = 0 := Subsingleton.elim _ _; rfl
  right_inv _ := rfl

private def degree (i : Fin n) : ℂ :=
  (∑ j : Fin n with i < j, (1 : ℂ) - ∑ j : Fin n with j < i, (1 : ℂ)) / 2

private def weight (t : Fin n → ℂ) (g : (lf v).G n) : ℂ :=
  (∏ i, (‖g.val i i‖ : ℂ) ^ degree i) *
    ∏ i, Complex.exp (Real.log ‖g.val i i‖ * t i)

private theorem invEntry {g : (lf v).G n} (hg : g ∈ upper v n) (i : Fin n) :
    g.val i i * (g⁻¹).val i i = 1 := by
  rw [← diagonalMul (p := g) (r := g⁻¹) hg ((upper v n).inv_mem hg), mul_inv_cancel]
  simp

private theorem law (v : Pl ℚ) (t : Fin n → ℂ) :
    Law (upper v n) (KO v n) (weight (v := v) t) := by
  constructor
  · intro x y hx hy
    have hxy : ∀ i, (x*y).val i i = x.val i i * y.val i i :=
      diagonalMul (p := x) (r := y) hx hy
    have hn (g : (lf v).G n) (hg : g ∈ upper v n) (i : Fin n) : ‖g.val i i‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (left_ne_zero_of_mul_eq_one (invEntry hg i))
    unfold weight
    rw [mul_mul_mul_comm (∏ i, (‖x.val i i‖ : ℂ) ^ degree i)]
    congr 1 <;> rw [← Finset.prod_mul_distrib]
    · apply Finset.prod_congr rfl
      intro i _
      rw [hxy, norm_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _) _]
    · apply Finset.prod_congr rfl
      intro i _
      rw [hxy, norm_mul, Real.log_mul (hn x hx i) (hn y hy i), Complex.ofReal_add, add_mul,
        Complex.exp_add]
  · intro x hx hk
    obtain ⟨h,h'⟩ := (integral x).mp hk
    have he (i : Fin n) : ‖x.val i i‖ = 1 := by
      have e := congrArg norm (invEntry hx i)
      rw [norm_mul, norm_one] at e
      exact le_antisymm (h _ _) (e ▸ mul_le_of_le_one_right (norm_nonneg _) (h' i i))
    simp [weight,he]

private theorem factor (t : Fin n → ℂ) (p : (lf v).G n) (l : Fin n → (lf v).G 1)
    (hl : ∀ i, p.val i i = (l i).val 0 0)
    (w : ⨂[ℂ] i, (powerLine v (t i)).V) :
    (∏ i, (‖(l i).val.det‖ : ℂ) ^ ((0 : Fin n → ℂ) i +
      (∑ j : Fin n with i < j, ((1 : ℕ) : ℂ) - ∑ j : Fin n with j < i, ((1 : ℕ) : ℂ)) / 2)) •
      PiTensorProduct.map (fun i => (powerLine v (t i)).π (l i)) w =
      weight (v := v) t p • w := by
  let c (i : Fin n) := Complex.exp (Real.log ‖p.val i i‖ * t i)
  have hs (i : Fin n) (u : (powerLine v (t i)).V) :
      (powerLine v (t i)).π (l i) u = c i • u := by
    change Complex.exp (Real.log ‖(l i).val.det‖ * t i) • u = _
    rw [Matrix.det_fin_one, ← hl]
  rw [tensorScalars _ c hs, smul_smul]
  simp only [weight, c, degree, Matrix.det_fin_one, hl, Pi.zero_apply, zero_add, Nat.cast_one]

theorem spaceOfPower (v : Pl ℚ) (t : Fin n → ℂ) :
    ∃ (e : (Σ _ : Fin n, Fin 1) ≃ Fin n) (χ : (lf v).G n → ℂ),
      Monotone (fun a => (e.symm a).1) ∧ Law (upper v n) (KO v n) χ ∧
      Ind e (fun i => powerLine v (t i)) 0 = (space (V := ⨂[ℂ] i, (powerLine v (t i)).V) (upper v n) χ : Set _) := by
  refine ⟨index n, weight (v := v) t, fun _ _ h => h, law v t, ?_⟩
  ext f
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs, fun p hp x => ?_⟩
    let d (i : Fin n) : (lf v).Kˣ := Units.mk0 (p.val i i)
      (left_ne_zero_of_mul_eq_one (invEntry hp i))
    let l (i : Fin n) := blockScalarDiagonal (n := 1) 1 (d i)
    have hl (i : Fin n) : p.val i i = (l i).val 0 0 := by
      simp [l,d,blockScalarDiagonal]
    have ha (i : Fin n) (a b : Fin 1) :
        p.val (index n ⟨i,a⟩) (index n ⟨i,b⟩) = (l i).val a b := by
      obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact hl i
    exact (h p l x hp ha).trans (factor t p l hl (f x))
  · rintro ⟨hs,h⟩
    refine ⟨hs, fun p l g hp hl => ?_⟩
    exact (h p hp g).trans (factor t p l (fun i => hl i 0 0) (f g)).symm

end PrincipalGeneration
end GlnChallenge.Draft
end

#print axioms GlnChallenge.Draft.PrincipalGeneration.spaceOfPower
