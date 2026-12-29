/- The real central character for the Borel–Jacquet definitions in the draft.
The matrix identity is central in the Lie algebra and measures scalar dilation.
For a weight of trace zero, this derivative vanishes. -/
module

public import FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.Algebraic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace SemanticAudit
open Matrix Matrix.GeneralLinearGroup
open scoped Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {m : ℕ}

/-- A smooth function killed by the scalar Lie generator is constant along
each positive real ray. Differentiate the smooth extension on the ray. -/
theorem ray_invariant {φ : smoothGL (Fin m)}
    (hφ : lieDerivC 1 φ = 0)
    (y z : GL (Fin m) ℝ) (t : ℝ) (ht : 0 < t) (hz : z.val = t • y.val) :
    φ.val z = φ.val y := by
  have hr : (1 : Matrix (Fin m) (Fin m) ℂ).map Complex.re = 1 := by
    ext i j
    simp [Matrix.one_apply, apply_ite Complex.re]
  have hi : (1 : Matrix (Fin m) (Fin m) ℂ).map Complex.im = 0 := by
    ext i j
    simp [Matrix.one_apply, apply_ite Complex.im]
  simp only [lieDerivC, hr, hi, lieDeriv_zero, smul_zero, add_zero] at hφ
  have hzero (u : GL (Fin m) ℝ) : fderiv ℝ (extendGL φ.val) u.val u.val = 0 := by
    have hu : lieDerivFun 1 φ.val u = 0 :=
      congrArg (fun ψ : smoothGL (Fin m) => ψ.val u) hφ
    rwa [lieDerivFun_eq_fderiv φ.property, mul_one] at hu
  let F := fun r : ℝ => extendGL φ.val (r • y.val)
  have hF (s : ℝ) (hs : 0 < s) : HasDerivAt F 0 s := by
    have hu : IsUnit (s • y.val) := IsUnit.smul (Units.mk0 s hs.ne') (isUnit_coe y)
    obtain ⟨u, hu⟩ := hu
    have hdir : fderiv ℝ (extendGL φ.val) u.val y.val = 0 := by
      have H : fderiv ℝ (extendGL φ.val) u.val (s • y.val) = 0 := by rw [← hu]; exact hzero u
      rw [map_smul] at H
      exact (smul_eq_zero.mp H).resolve_left hs.ne'
    have hlin := (hasDerivAt_id' s).smul_const y.val
    rw [one_smul] at hlin
    rw [← hdir]
    exact HasFDerivAt.comp_hasDerivAt_of_eq
      (hl := ((contDiffAt_extendGL φ.property u).differentiableAt (by simp)).hasFDerivAt)
      (hf := hlin) (hy := hu)
  have hd : DifferentiableOn ℝ F (Set.Ioi 0) := fun s hs =>
    (hF s hs).differentiableAt.differentiableWithinAt
  have h := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected hd
    (fun s hs => (hF s hs).deriv) (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr zero_lt_one)
  simpa only [F, ← hz, one_smul, extendGL_coe φ.property] using h

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The image of the identity matrix is central because its bracket with
each generator of the enveloping algebra vanishes. -/
def scalarLieGenerator (m : ℕ) : ↥(centerUniversalEnveloping (Fin m)) := by
  let I := UniversalEnvelopingAlgebra.ι ℂ (1 : Matrix (Fin m) (Fin m) ℂ)
  refine ⟨I, Subalgebra.mem_center_iff.mpr ?_⟩
  intro a
  have hsurj : Function.Surjective
      (UniversalEnvelopingAlgebra.mkAlgHom ℂ (Matrix (Fin m) (Fin m) ℂ)) :=
    RingCon.mkₐ_surjective _
  obtain ⟨t, rfl⟩ := hsurj a
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact Algebra.commutes c I
  | ι X =>
    change UniversalEnvelopingAlgebra.ι ℂ X * I = I * UniversalEnvelopingAlgebra.ι ℂ X
    have h := (UniversalEnvelopingAlgebra.ι ℂ).map_lie X (1 : Matrix (Fin m) (Fin m) ℂ)
    apply sub_eq_zero.mp
    simpa only [Ring.lie_def, mul_one, one_mul, sub_self, map_zero] using h.symm
  | mul a b ha hb =>
    rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb =>
    rw [map_add, add_mul, ha, hb, mul_add]

lemma scalarLieGenerator_action (φ : smoothGL (Fin m)) :
    scalarLieGenerator m • φ = lieDerivC 1 φ := by
  change (UniversalEnvelopingAlgebra.lift ℂ lieDerivHom
    (UniversalEnvelopingAlgebra.ι ℂ (1 : Matrix (Fin m) (Fin m) ℂ))) φ = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

open scoped IsDedekindDomain.FiniteAdeleRing

/-- Evaluate the infinitesimal character on the scalar direction by
testing it on the highest weight vector in a nonzero Verma module. -/
theorem scalarLieGenerator_zero
    {χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ} {ν : Fin m → ℂ}
    (hν : HasHarishChandraParameter χ ν)
    (hν0 : ∑ i, (ν i - rho m i) = 0)
    (hproper : (1 : universalEnveloping (Fin m)) ∉ vermaAnnihilator (ν - rho m)) :
    χ (scalarLieGenerator m) = 0 := by
  let J := vermaAnnihilator (ν - rho m)
  have hdiag := diagonal_sub_mem_vermaAnnihilator (ν - rho m) (fun _ => 1)
  have hI : (scalarLieGenerator m : universalEnveloping (Fin m)) ∈ J := by
    change UniversalEnvelopingAlgebra.ι ℂ (1 : Matrix (Fin m) (Fin m) ℂ) ∈ J
    simpa [diagWeight, hν0, J] using hdiag
  have hχ := J.sub_mem hI (hν (scalarLieGenerator m))
  rw [sub_sub_cancel, Algebra.algebraMap_eq_smul_one] at hχ
  by_contra hne
  exact hproper ((J.smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr hne)).mp hχ)

/-- Invariance of the automorphic form under positive real scalar multiplication. -/
theorem archInvariant {f : automorphicForms (Fin m)}
    {χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ} {ν : Fin m → ℂ}
    (hχ : HasInfinitesimalCharacter f χ) (hν : HasHarishChandraParameter χ ν)
    (hν0 : ∑ i, (ν i - rho m i) = 0)
    (hproper : (1 : universalEnveloping (Fin m)) ∉ vermaAnnihilator (ν - rho m)) :
    ∀ x : GL (Fin m) 𝔸ᶠ[ℤ, ℚ], ∀ y z : GL (Fin m) ℝ, ∀ t : ℝ,
      0 < t → z.val = t • y.val → f.val (x, z) = f.val (x, y) := by
  intro x y z t ht hz
  have h := congrFun (hχ (scalarLieGenerator m)) x
  rw [Pi.smul_apply, scalarLieGenerator_action, scalarLieGenerator_zero hν hν0 hproper,
    zero_smul, Pi.zero_apply] at h
  exact ray_invariant (φ := archSlices f x) h y z t ht hz

/-- Reversing the three coordinates negates ρ. Hence the multiset of
symmetric-square weights is closed under negation, and has trace zero. -/
theorem symSquareTrace {ν : Fin 6 → ℂ}
    (h : Finset.univ.val.map ν = symPowWeightFamily 2 (rho 3)) :
    ∑ i, (ν i - rho 6 i) = 0 := by
  have hr : (rho 3 ∘ Fin.revPerm) = -rho 3 := by
    funext i
    fin_cases i <;> norm_num [rho, Fin.revPerm, Fin.rev]
  have hsym := symPowWeightFamily_comp_perm (k := 2) (rho 3) Fin.revPerm
  rw [hr] at hsym
  have hsum := congrArg Multiset.sum hsym
  simp only [symPowWeightFamily, Finset.sum_map_val, Pi.neg_def, Multiset.sum_map_neg,
    Finset.sum_neg_distrib] at hsum
  have he := congrArg Multiset.sum h
  simp only [symPowWeightFamily, Finset.sum_map_val] at he
  rw [← he] at hsum
  have hz : ∑ i, ν i = 0 := by
    have hz' : (2 : ℂ) * (∑ i, ν i) = 0 := by
      rw [two_mul, ← neg_eq_iff_add_eq_zero]
      exact hsum
    exact (mul_eq_zero.mp hz').resolve_left (by norm_num)
  rw [Finset.sum_sub_distrib, hz]
  norm_num [Fin.sum_univ_succ, rho]

end SemanticAudit
end
end

#print axioms SemanticAudit.archInvariant
#print axioms SemanticAudit.symSquareTrace
