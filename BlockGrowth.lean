module
public import LeviBridge

/-!
# Moderate growth on both blocks of a constant term

For any compact family satisfying a common set of Capelli equations,
the Laplacian preserves every finite slice. The Bernstein estimate gives
growth for the first derivatives of each member of moderate growth.
To continue to arbitrary order, enlarge the compact module by tensoring
with the space of matrix directions. Centrality preserves the Capelli
eigenvalues on this space.

The bound on the matrix norm of a block diagonal gives moderate growth
on either block with the other one fixed.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup Sampling AutomorphicForm Bernstein
open scoped Classical Matrix.Norms.Frobenius TensorProduct NNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
variable {n r s : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι]
local notation "G" => GL (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "𝔤" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => smoothGL (Fin n)
local notation "U" => universalEnveloping (Fin n)
namespace Growth

section Family
variable {Y B : Type} [AddCommGroup Y] [Module ℂ Y]
variable (A : Y →ₗ[ℂ] (B → smoothGL (Fin n)))

/-- Enlarge the compact module by adjoining all first derivatives. -/
def first : 𝔤 ⊗[ℂ] Y →ₗ[ℂ] (B → V) :=
  TensorProduct.lift
    { toFun := fun X =>
        { toFun := fun y e => lieDerivC X (A y e)
          map_add' := fun y z => by funext e; simp
          map_smul' := fun c y => by funext e; simp }
      map_add' := fun X Z => by ext y e; simp [lieDerivC_add]
      map_smul' := fun c X => by ext y e; simp [lieDerivC_smul] }

lemma first_apply (X : 𝔤) (y : Y) (e : B) :
    first A (X ⊗ₜ[ℂ] y) e = lieDerivC X (A y e) := by
  rw [first,TensorProduct.lift.tmul]
  rfl

lemma first_real (X : M) (y : Y) (e : B) :
    first A ((X.map Complex.ofReal) ⊗ₜ[ℂ] y) e = lieDeriv X (A y e) := by
  rw [first_apply,complex_direction]

lemma first_compact (hk : CompactStable A) : CompactStable (first A) := by
  intro k h u
  induction u using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨v,hv⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨v+w,fun e g => by simp [hv e g,hw e g]⟩
  | tmul X y =>
    obtain ⟨z,hz⟩ := hk k h y
    let conj (D : M) := (k.val * D * k⁻¹.val).map Complex.ofReal
    have he (D : M) (e : B) (g : G) :
        (first A ((conj D) ⊗ₜ[ℂ] z) e).val g = (lieDeriv D (A y e)).val (g*k) := by
      unfold conj
      rw [first_real,coe_lieDeriv,coe_lieDeriv]
      simp only [lieDerivFun,hz,mul_assoc g,exp_conjugate]
    refine ⟨(conj (X.map Complex.re)) ⊗ₜ[ℂ] z +
      Complex.I • ((conj (X.map Complex.im)) ⊗ₜ[ℂ] z), fun e g => ?_⟩
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,Submodule.coe_add,
      Submodule.coe_smul_of_tower,he]
    rw [first_apply]
    rfl

lemma first_eigen (hz : Eigen A) : Eigen (first A) := by
  intro t
  obtain ⟨c,hc⟩ := hz t
  refine ⟨c,fun u e => ?_⟩
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy,smul_add]
  | tmul X y =>
    let : LieRing 𝔤 := LieRing.ofAssociativeRing
    let z := UniversalEnvelopingAlgebra.ι ℂ X
    have he : envelopingAction z = lieDerivC X := by
      unfold z
      rw [envelopingAction,UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
    rw [first_apply,← he,← Module.End.mul_apply,← map_mul,
      ← Subalgebra.mem_center_iff.mp (HC.Capelli.central n t) z,
      map_mul,Module.End.mul_apply,hc,map_smul]

variable [FiniteDimensional ℂ Y]

/-- The frame Laplacian preserves the range on every fixed slice. -/
lemma unit_growth (hk : CompactStable A) (hz : Eigen A) (v : Y) (e : B)
    (hg : IsSlowlyIncreasing (A v e).val) (i j : Fin n) :
    IsSlowlyIncreasing (lieDeriv (single i j 1) (A v e)).val := by
  let P := (LinearMap.proj e).comp A
  have hΔ : ∀ f ∈ P.range, laplace n f ∈ P.range := by
    rintro _ ⟨w,rfl⟩
    obtain ⟨z,he⟩ := laplace_range A hk hz w
    exact ⟨z,congrFun he e⟩
  obtain ⟨C,R,hC,hR,hb⟩ := interior_estimate P.range hΔ (A v e) ⟨v,rfl⟩
  obtain ⟨c,m,hg⟩ := hg
  let d := (n : ℝ) * R
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) hR
  refine ⟨C * (|c| * d^m), m, fun y => ?_⟩
  rw [mul_assoc C, mul_assoc |c|, ← mul_pow]
  refine hb y _ (mul_nonneg (abs_nonneg _) (pow_nonneg (mul_nonneg hd (gnorm_nonneg _)) _))
    ?_ (i,j)
  intro h hh
  have hbound : gnorm (y * h) ≤ d * gnorm y := by
    apply (Rational.gnorm_product y h).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
      (gnorm_nonneg y)
  exact (hg _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (gnorm_nonneg _) hbound _)
    (pow_nonneg (gnorm_nonneg _) _) (abs_nonneg _))

lemma direction_growth (hk : CompactStable A) (hz : Eigen A) (v : Y) (e : B)
    (hg : IsSlowlyIncreasing (A v e).val) (X : 𝔤) :
    IsSlowlyIncreasing (lieDerivC X (A v e)).val := by
  let S : Submodule ℂ 𝔤 :=
    { carrier := {X | IsSlowlyIncreasing (lieDerivC X (A v e)).val}
      zero_mem' := by
        change IsSlowlyIncreasing (lieDerivC 0 (A v e)).val
        have h : lieDerivC (0 : 𝔤) = 0 := map_zero lieDerivHom
        rw [h,LinearMap.zero_apply]
        exact isSlowlyIncreasing_const _
      add_mem' := fun {x y} hx hy => by
        change IsSlowlyIncreasing (lieDerivC (x+y) (A v e)).val
        rw [lieDerivC_add,LinearMap.add_apply]
        exact IsSlowlyIncreasing.add hx hy
      smul_mem' := fun a {x} hx => by
        change IsSlowlyIncreasing (lieDerivC (a • x) (A v e)).val
        rw [lieDerivC_smul,LinearMap.smul_apply]
        exact IsSlowlyIncreasing.const_mul hx a }
  change X ∈ S
  rw [X.matrix_eq_sum_single]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  have he : single i j (X i j) =
      X i j • (single i j (1:ℝ)).map Complex.ofReal := by
    ext
    simp [single, of_apply, apply_ite Complex.ofReal]
  rw [he]
  apply S.smul_mem
  change IsSlowlyIncreasing (lieDerivC _ (A v e)).val
  rw [complex_direction]
  exact unit_growth A hk hz v e hg i j

end Family

def Preserves (z : U) : Prop :=
  ∀ {Y B : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (A : Y →ₗ[ℂ] (B → smoothGL (Fin n))), CompactStable A → Eigen A →
    ∀ y e, IsSlowlyIncreasing (A y e).val →
      IsSlowlyIncreasing (envelopingAction z (A y e)).val

/-- Induct with an arbitrary operator on the left. The generator step
enlarges the original compact module by tensoring with the space of
directions. In particular no bound on the order of the derivatives is
required. -/
theorem preserves (z : U) : Preserves z := by
  suffices ∀ u : U, Preserves u → Preserves (u*z) by
    rw [← one_mul z]
    apply this
    intro Y B _ _ _ A _ _ y e hg
    rwa [map_one,Module.End.one_apply]
  let : LieRing 𝔤 := LieRing.ofAssociativeRing
  obtain ⟨w,rfl⟩ := (show Function.Surjective
    (UniversalEnvelopingAlgebra.mkAlgHom ℂ 𝔤) from RingCon.mkₐ_surjective _) z
  induction w using TensorAlgebra.induction with
  | algebraMap c =>
    intro u h Y B _ _ _ A hk hz y e hg
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,
      map_smul,LinearMap.smul_apply]
    exact (h A hk hz y e hg).const_mul c
  | «ι» X =>
    intro u h Y B _ _ _ A hk hz y e hg
    rw [map_mul, Module.End.mul_apply]
    have he := direction_growth A hk hz y e hg X
    have he' : IsSlowlyIncreasing (first A (X ⊗ₜ[ℂ] y) e).val := by rwa [first_apply]
    have hres := h (first A) (first_compact A hk) (first_eigen A hz) (X ⊗ₜ[ℂ] y) e he'
    rw [first_apply] at hres
    simp only [envelopingAction,UniversalEnvelopingAlgebra.lift_ι_apply']
    exact hres
  | add x y hx hy =>
    intro u h Y B _ _ _ A hk hz v e hg
    rw [map_add,mul_add,map_add,LinearMap.add_apply]
    exact (hx u h A hk hz v e hg).add (hy u h A hk hz v e hg)
  | mul x y hx hy =>
    intro u h
    rw [map_mul,← mul_assoc]
    exact hy _ (hx u h)

end Growth

/-- Every ambient derivative of a constant term has moderate growth. -/
theorem Along.growth_action {H : E →ₗ[ℂ] (ι → smoothGL (Fin n))} (h : Along r H)
    (z : universalEnveloping (Fin n)) (e : E) (i : ι) :
    IsSlowlyIncreasing (envelopingAction z (H e i)).val := by
  have hk : CompactStable (components H) := by
    intro k hk y
    obtain ⟨A,hA⟩ := h.compact k hk
    refine ⟨fun j => ∑ i, y i * A i j,fun e x => ?_⟩
    simp only [components,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Finset.sum_apply,
      Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,hA,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  have hz : Eigen (components H) := by
    intro t
    obtain ⟨c,hc⟩ := h.eigen t
    refine ⟨c,fun y e => ?_⟩
    simp only [components,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,
      hc,Finset.smul_sum,smul_comm (y _) c]
  rw [← component H e i]
  apply Growth.preserves z _ hk hz
  rw [component]
  exact h.growth _ _

private lemma block_entries (a : GL (Fin r) ℝ) (b : GL (Fin s) ℝ) :
    entrySup (blocks a b).val ≤ max (gnorm a) (gnorm b) := by
  have h : 0 ≤ max (gnorm a) (gnorm b) := le_max_of_le_left (gnorm_nonneg _)
  apply Rational.entry_bound h
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rw [Real.norm_eq_abs,blocks_val,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases i <;> cases j
  · exact le_max_of_le_left ((le_entrySup a.val _ _).trans (le_max_left _ _))
  · simpa using h
  · simpa using h
  · exact le_max_of_le_right ((le_entrySup b.val _ _).trans (le_max_left _ _))

lemma gnorm_blocks (a : GL (Fin r) ℝ) (b : GL (Fin s) ℝ) :
    gnorm (blocks a b) ≤ max (gnorm a) (gnorm b) := by
  apply max_le (block_entries a b)
  rw [← blocks_inv]
  simpa only [gnorm_inv] using block_entries a⁻¹ b⁻¹

private lemma growth_embed [NeZero n] {f : GL (Fin r) ℝ → ℂ}
    (hf : IsSlowlyIncreasing f) (p : G → GL (Fin r) ℝ)
    (D : ℝ) (hD : 0 ≤ D) (hp : ∀ x, gnorm (p x) ≤ max (gnorm x) D) :
    IsSlowlyIncreasing (fun x => f (p x)) := by
  obtain ⟨C,m,hC⟩ := hf
  let B := max 1 (D*n)
  refine ⟨|C| * B^m, m, fun x => ?_⟩
  have h : gnorm (p x) ≤ B * gnorm x := by
    refine (hp x).trans (max_le ?_ ?_)
    · exact le_mul_of_one_le_left (gnorm_nonneg _) (le_max_left _ _)
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have he := inv_card_le_gnorm x
    rw [Fintype.card_fin, inv_le_iff_one_le_mul₀ hn] at he
    refine (le_mul_of_one_le_right hD he).trans ?_
    rw [← mul_assoc, mul_right_comm D]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 (D*n)) (gnorm_nonneg x)
  rw [mul_assoc,← mul_pow]
  exact (hC _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (gnorm_nonneg _) h _)
    (pow_nonneg (gnorm_nonneg _) _) (abs_nonneg _))

lemma growth_blocks_left [NeZero r] {f : GL (Fin (r+s)) ℝ → ℂ}
    (hf : IsSlowlyIncreasing f) (b : GL (Fin s) ℝ) :
    IsSlowlyIncreasing (fun a => f (blocks a b)) :=
  growth_embed hf (fun a => blocks a b) _ (gnorm_nonneg b) (fun a => gnorm_blocks a b)

lemma growth_blocks_right [NeZero s] {f : GL (Fin (r+s)) ℝ → ℂ}
    (hf : IsSlowlyIncreasing f) (a : GL (Fin r) ℝ) :
    IsSlowlyIncreasing (fun b => f (blocks a b)) :=
  growth_embed hf (blocks a) _ (gnorm_nonneg a)
    (fun b => (gnorm_blocks a b).trans_eq (max_comm _ _))

end GlnChallenge.Draft.JointCenter.System
end
end

#print axioms GlnChallenge.Draft.JointCenter.System.Along.growth_action
#print axioms GlnChallenge.Draft.JointCenter.System.growth_blocks_left
#print axioms GlnChallenge.Draft.JointCenter.System.growth_blocks_right
