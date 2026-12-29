module
public import HCWeyl

/-!
# The central character for a right weight functional

In a principal series, evaluation is an eigenfunctional for the Borel
acting on the left of a differential operator. The draft defines weights
by a left ideal with the relations on the right. We compare the two sides
by transposition and positive-grade separation.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC
open Matrix Matrix.GeneralLinearGroup MulOpposite
open ConstantWeight (grade grade_lower grade_mul pos pos_mono pos_mul)
open Character
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ} (lam : Fin m → ℂ)
local notation "𝔤" => Matrix (Fin m) (Fin m) ℂ
local notation "𝒰" => universalEnveloping (Fin m)
local notation "𝒥" => vermaAnnihilator lam
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)

def opposite : 𝒰 →ₐ[ℂ] (𝒰)ᵐᵒᵖ :=
  UniversalEnvelopingAlgebra.lift ℂ
    { toFun := fun X => op (ι Xᵀ)
      map_add' := fun X Y => by rw [transpose_add, map_add, op_add]
      map_smul' := fun c X => by rw [transpose_smul, map_smul]; rfl
      map_lie' := by
        intro X Y
        change op (ι ⁅X,Y⁆ᵀ) = ⁅op (ι Xᵀ), op (ι Yᵀ)⁆
        rw [Ring.lie_def, transpose_sub, transpose_mul, transpose_mul,
          ← Ring.lie_def, LieHom.map_lie, Ring.lie_def, Ring.lie_def, op_sub, op_mul, op_mul] }

def trOp : 𝒰 →ₗ[ℂ] 𝒰 :=
  (opLinearEquiv ℂ).symm.toLinearMap.comp opposite.toLinearMap

lemma trOp_one : trOp (1 : 𝒰) = 1 := by
  change unop (opposite 1) = _
  rw [map_one]; rfl

lemma trOp_mul (x y : 𝒰) : trOp (x*y) = trOp y * trOp x := by
  change unop (opposite (x*y)) = _
  rw [map_mul, unop_mul]
  rfl

lemma trOp_gen (X : 𝔤) : trOp (ι X) = ι Xᵀ := by
  change unop (opposite (ι X)) = _
  rw [opposite, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

lemma trOp_involutive (x : 𝒰) : trOp (trOp x) = x := by
  obtain ⟨u, rfl⟩ := (show Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ 𝔤)
    from RingCon.mkₐ_surjective _) x
  induction u using TensorAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, trOp_one, map_smul, trOp_one]
  | «ι» X => change trOp (trOp (ι X)) = _; rw [trOp_gen, trOp_gen, transpose_transpose]; rfl
  | mul _ _ ha hb => rw [map_mul, trOp_mul, trOp_mul, ha, hb]
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]

def trCentral (z : ↥(centerUniversalEnveloping (Fin m))) : ↥(centerUniversalEnveloping (Fin m)) :=
  ⟨trOp z.val, Subalgebra.mem_center_iff.mpr fun x => by
    have h := congrArg trOp (Subalgebra.mem_center_iff.mp z.property (trOp x))
    rwa [trOp_mul, trOp_mul, trOp_involutive, eq_comm] at h⟩

private def rest : Submodule ℂ 𝒰 where
  carrier := {x | ∃ n, x ∈ 𝒥 ⊔ pos m n}
  zero_mem' := ⟨0, Submodule.zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨n, hx⟩ ⟨l, hy⟩
    exact ⟨max n l, Submodule.add_mem _ ((sup_le_sup_left (pos_mono (le_max_left _ _)) _) hx)
      ((sup_le_sup_left (pos_mono (le_max_right _ _)) _) hy)⟩
  smul_mem' := by rintro c _ ⟨n,h⟩; exact ⟨n, Submodule.smul_mem _ c h⟩

private lemma rest_lower {i j : Fin m} (h : j < i) (c : ℂ) (x : 𝒰) :
    ι (single i j c) * x ∈ rest lam := by
  obtain ⟨d,y,n,hy,hx⟩ := split_grades lam x
  let X := ι (single i j c)
  let k := i.val - j.val
  have hk : 0 < k := Nat.sub_pos_of_lt h
  have hX : grade X = (k : ℂ) • X := grade_lower i j h c
  have hm : X ∈ pos m (k + n) := Submodule.subset_span ⟨k,hk,Nat.le_add_right _ _,hX⟩
  have hi := leftIdeal lam X hx
  rw [mul_sub] at hi
  refine ⟨k+n, Submodule.mem_sup.mpr ⟨_, hi, _, ?_, sub_add_cancel _ _⟩⟩
  rw [mul_add, mul_smul_comm, mul_one]
  exact Submodule.add_mem _ (Submodule.smul_mem _ d hm) (pos_mul hk hX hy)

private lemma rest_diag (d : Fin m → ℂ) (x : 𝒰) :
    (ι (diagonal d) - diagWeight lam d • (1 : 𝒰)) * x ∈ rest lam := by
  let D := ι (diagonal d) - diagWeight lam d • (1 : 𝒰)
  have hd : D ∈ 𝒥 := by
    simpa only [Algebra.algebraMap_eq_smul_one] using diagonal_sub_mem_vermaAnnihilator lam d
  have hg : grade D = 0 := by
    have e : grade (ι (diagonal d)) = 0 := by
      change ⁅ι (diagonal fun i => (i.val : ℂ)), ι (diagonal d)⁆ = _
      rw [← LieHom.map_lie, Ring.lie_def, diagonal_mul_diagonal, diagonal_mul_diagonal]
      simp [mul_comm]
    simp only [D, map_sub, map_smul, smul_zero, sub_zero, e, show grade (1 : 𝒰) = 0 by simp [grade]]
  obtain ⟨c,y,n,hy,hx⟩ := split_grades lam x
  have he : D * y ∈ pos m n := by
    clear hx
    induction hy using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨k,hk,hn,h⟩ := hu
      exact Submodule.subset_span ⟨k,hk,hn, by rw [grade_mul,hg,zero_mul,zero_add,h,mul_smul_comm]⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  have hi := leftIdeal lam D hx
  rw [mul_sub, mul_add, mul_smul_comm, mul_one, ← sub_sub] at hi
  refine ⟨n, Submodule.mem_sup.mpr ⟨_, (𝒥).add_mem hi ((𝒥).smul_mem c hd), _, he, ?_⟩⟩
  change _ = D * x
  abel

private theorem rest_op {x : 𝒰} (hx : x ∈ 𝒥) : trOp x ∈ rest lam := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u,w,hw,rfl⟩ := h
    rw [trOp_mul]
    rcases hw with ⟨X, hX, rfl⟩ | ⟨d, rfl⟩
    · rw [trOp_gen, matrix_eq_sum_single Xᵀ, map_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rcases lt_or_ge j i with h|h
      · exact rest_lower lam h _ _
      · rw [transpose_apply, hX j i h, single_zero, map_zero, zero_mul]
        exact (rest lam).zero_mem
    · rw [map_sub, trOp_gen, diagonal_transpose, Algebra.algebraMap_eq_smul_one, map_smul, trOp_one]
      exact rest_diag lam d _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem tr_character (z : ↥(centerUniversalEnveloping (Fin m))) :
    character lam (trCentral z) = character lam z := by
  have ha := rest_op lam (character_weight lam z)
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, trOp_one] at ha
  obtain ⟨n, hn⟩ := ha
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hn
  have hg := congrArg grade he
  have hz : grade (trOp z.val) = 0 :=
    sub_eq_zero.mpr (Subalgebra.mem_center_iff.mp (trCentral z).property _)
  rw [map_add, map_sub, hz, map_smul, show grade (1 : 𝒰) = 0 by simp [grade], smul_zero,
    sub_zero] at hg
  have h := (𝒥).add_mem hx (reduce_positive lam hy (by
    rw [eq_neg_of_add_eq_zero_right hg]
    exact (𝒥).neg_mem (grade_mem lam hx)))
  rw [he] at h
  exact value_eq lam (by
    have e := highest_ideal lam h
    rw [map_sub, map_smul, highest_one] at e
    exact sub_eq_zero.mp e)

/-- A functional with lower triangular relations on the left has
the same central character as a highest vector on the right. -/
theorem right_central (L : 𝒰 →ₗ[ℂ] ℂ)
    (hl : ∀ i j : Fin m, j < i → ∀ x, L (E i j * x) = 0)
    (hd : ∀ i : Fin m, ∀ x, L (E i i * x) = lam i * L x)
    (z : ↥(centerUniversalEnveloping (Fin m))) :
    L z.val = character lam z * L 1 := by
  have hs (i j : Fin m) (c : ℂ) : ι (single i j c) = c • E i j := by
    rw [E, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have kill (x : 𝒰) (hx : x ∈ 𝒥) : L (trOp x) = 0 := by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u,w,hw,rfl⟩ := h
      rw [trOp_mul]
      rcases hw with ⟨X, hX, rfl⟩ | ⟨d, rfl⟩
      · rw [trOp_gen, matrix_eq_sum_single Xᵀ]
        simp only [map_sum, Finset.sum_mul, hs, smul_mul_assoc, map_smul, transpose_apply]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rcases lt_or_ge j i with h|h
        · rw [hl i j h, smul_zero]
        · rw [hX j i h, zero_smul]
      · rw [map_sub, trOp_gen, diagonal_transpose, Algebra.algebraMap_eq_smul_one,
          map_smul, trOp_one, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul,
          ← sum_single_eq_diagonal, diagWeight, Finset.sum_smul]
        simp only [map_sum, Finset.sum_mul, hs, smul_mul_assoc, map_smul, hd, smul_eq_mul,
          mul_assoc, sub_self]
    | zero => simp
    | add _ _ _ _ ha hb => simp only [map_add, ha, hb, add_zero]
    | smul _ _ _ ha => simp only [map_smul, ha, smul_zero]
  have h := kill _ (character_weight lam (trCentral z))
  change L (trOp (trOp z.val - _)) = 0 at h
  rw [map_sub, trOp_involutive, Algebra.algebraMap_eq_smul_one, map_smul, trOp_one,
    map_sub, map_smul, smul_eq_mul, tr_character] at h
  exact sub_eq_zero.mp h

end GlnChallenge.Draft.HC
end
end
#print axioms GlnChallenge.Draft.HC.tr_character
#print axioms GlnChallenge.Draft.HC.right_central
