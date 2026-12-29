import CyclicCenter
import RationalUnits
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Multiplicity for GL₁ over the rational adeles

After rational rescaling, every point is a compact translate of a point
on the real exponential flow. The rank-one Capelli equation gives
uniqueness from the restriction to the compact group. For a prescribed
compact type these restrictions lie in a finite-dimensional coefficient
space, even if the original automorphic subspace has no length bound.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup IsDedekindDomain
open AutomorphicRepresentation (Rep IsAut rt jArch finiteAdelicInclusion)
open RamanujanSelberg (G Ad lie capelli elementaryLieDerivative)
open AutomorphicForm JointCenter Transport
open KTypes (Space K evaluate)
open scoped Classical IsDedekindDomain.FiniteAdeleRing Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false

namespace Line

local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "L" => GL (Fin 1)
local notation "X" => single (0 : Fin 1) (0 : Fin 1) (1 : ℝ)
local notation "D" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))

private lemma product {R : Type} [CommRing R] (a b : L R) :
    (a * b).val 0 0 = a.val 0 0 * b.val 0 0 := by
  simp [Matrix.mul_apply]

private lemma inv_entry {R : Type} [CommRing R] (a : L R) :
    a.val 0 0 * a⁻¹.val 0 0 = 1 := by
  rw [← product, mul_inv_cancel]
  simp

private lemma finite_part (x : G ℚ 1) :
    ∃ (γ : L ℚ) (a : L AF), a ∈ KTypes.integerGL 1 ∧
      (groupEquiv 1 (D γ * x)).1 = matrixEquiv finEquiv 1 a := by
  let p := GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) AF) (n := Fin 1)
  obtain ⟨r,hr,h⟩ := rational_rescale _ _ (inv_entry (p x))
  let γ : L ℚ := Units.map (Matrix.scalar (Fin 1)).toMonoidHom (Units.mk0 r hr.ne')
  have hγ : (p (D γ)).val 0 0 = algebraMap ℚ AF r := by
    change algebraMap ℚ AF (Matrix.scalar (Fin 1) r 0 0) = _
    simp
  have hi : (p (D γ))⁻¹.val 0 0 = algebraMap ℚ AF r⁻¹ := by
    change algebraMap ℚ AF (Matrix.scalar (Fin 1) r⁻¹ 0 0) = _
    simp
  refine ⟨γ, p (D γ * x), (KTypes.atFinite _).mpr ?_, rfl⟩
  intro i j v
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [map_mul, _root_.mul_inv_rev, product, product, hγ, hi]
  exact h v

private lemma exp_entry (t : ℝ) : (expGL (t • X)).val 0 0 = Real.exp t := by
  rw [coe_expGL, smul_single, smul_eq_mul, mul_one, ← diagonal_single, Matrix.exp_diagonal,
    diagonal_apply_eq, Pi.coe_exp, Pi.single_eq_same, Real.exp_eq_exp_ℝ]

private lemma real_part (g : L ℝ) :
    ∃ k ∈ orthogonalSubgroup (Fin 1), ∃ t : ℝ, g = k * expGL (t • X) := by
  have hn : g.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one (inv_entry g)
  let t := Real.log |g.val 0 0|
  let u := expGL (t • X)
  have hu : u.val 0 0 = |g.val 0 0| := (exp_entry t).trans (Real.exp_log (abs_pos.mpr hn))
  have he := inv_entry u
  rw [hu] at he
  refine ⟨g * u⁻¹, mem_orthogonalSubgroup_iff_mul_transpose.mpr ?_, t,
    (inv_mul_cancel_right g u).symm⟩
  apply Matrix.ext
  intro i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [Matrix.mul_apply, Fintype.sum_unique, show (default : Fin 1) = 0 from rfl,
    transpose_apply, product, Matrix.one_apply_eq, ← sq, mul_pow, ← sq_abs, ← mul_pow, he, one_pow]

theorem decompose (x : G ℚ 1) :
    ∃ (γ : L ℚ) (k : K 1) (t : ℝ), D γ * x = k.val * arch 1 (expGL (t • X)) := by
  obtain ⟨γ,a,ha,hf⟩ := finite_part x
  obtain ⟨k,hk,t,he⟩ := real_part (groupEquiv 1 (D γ * x)).2
  refine ⟨γ, ⟨jArch (liftReal k) * finiteAdelicInclusion a, Subgroup.subset_closure
    ⟨liftReal k, lift_unitary hk, a, rfl, (KTypes.atFinite a).mp ha⟩⟩, t, ?_⟩
  apply (groupEquiv 1).injective
  change groupEquiv 1 (D γ * x) = groupEquiv 1
    (jArch (liftReal k) * finiteAdelicInclusion a * arch 1 (expGL (t • X)))
  rw [map_mul _ (_ * _), map_mul _ (jArch _), mixed_map, finite_group_map, mixed_lift, arch_map]
  apply Prod.ext <;> simp only [Prod.fst_mul, Prod.snd_mul, mul_one, one_mul]
  · exact hf
  · exact he

private lemma differential (f : Space 1) : capelli (arch 1) 0 f = lie (arch 1) X f := by
  funext g
  have hz : lie (arch 1) (single (0 : Fin 1) 0 (RCLike.I : ℝ)) f g = 0 := by
    rw [show (RCLike.I : ℝ) = 0 from rfl, Matrix.single_zero]
    change deriv (fun s : ℝ => f (g * arch 1 (expGL (s • 0)))) 0 = 0
    simp
  unfold capelli
  rw [Fintype.sum_eq_single 1 (fun σ h => (h (Subsingleton.elim _ _)).elim)]
  rw [show (RCLike.I : ℝ) = 0 from rfl, Matrix.single_zero] at hz
  simp [show List.finRange 1 = [0] by decide, elementaryLieDerivative, hz]

private lemma exp_add (t s : ℝ) :
    expGL ((t + s) • X) = expGL (t • X) * expGL (s • X) := by
  apply Units.ext
  rw [Units.val_mul, coe_expGL, coe_expGL, coe_expGL, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left t).smul_right s)

private lemma flow_deriv {f : Space 1} (ha : IsAut f) {c : ℂ}
    (hd : capelli (arch 1) 0 f = c • f) (g : G ℚ 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (g * arch 1 (expGL (s • X))))
      (c * f (g * arch 1 (expGL (t • X)))) t := by
  have base (x : G ℚ 1) : HasDerivAt (fun s : ℝ => f (x * arch 1 (expGL (s • X))))
      (lie (arch 1) X f x) 0 := by
    obtain ⟨Y,rfl⟩ := slices_of_aut ha
    change HasDerivAt (fun s => flatten 1 Y (groupEquiv 1 (x * arch 1 (expGL (s • X)))))
      (lie (arch 1) X (realize (groupEquiv 1) Y) x) 0
    rw [real_lie]
    change HasDerivAt _ ((lieDeriv X (Y (groupEquiv 1 x).1)).val (groupEquiv 1 x).2) 0
    rw [coe_lieDeriv, lieDerivFun_eq_fderiv (Y _).property]
    simp only [map_mul, arch_map, flatten, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_mul, Prod.snd_mul, mul_one]
    exact hasDerivAt_lieDerivFun (Y _).property X _
  have h := base (g * arch 1 (expGL (t • X)))
  rw [← differential, hd, Pi.smul_apply, smul_eq_mul] at h
  have he := HasDerivAt.comp_sub_const t t ((sub_self t).symm ▸ h)
  simpa only [mul_assoc, ← map_mul, ← exp_add, add_sub_cancel] using he

theorem vanishing {f : Space 1} (ha : IsAut f) {c : ℂ}
    (hd : capelli (arch 1) 0 f = c • f) (hz : ∀ k : K 1, f k.val = 0) : f = 0 := by
  funext x
  obtain ⟨γ,k,t,h⟩ := decompose x
  rw [← ha.inv γ x, h]
  let A : Module.End ℂ ℂ := c • LinearMap.id
  have he : (fun s : ℝ => f (k.val * arch 1 (expGL (s • X)))) = fun _ => 0 := by
    apply ODE_solution_unique_univ (t₀ := (0 : ℝ)) (s := fun _ => Set.univ) (v := fun _ => A)
      (fun _ => (LinearMap.toContinuousLinearMap A).lipschitzWith.lipschitzOnWith)
    · exact fun s => ⟨flow_deriv ha hd _ s, Set.mem_univ _⟩
    · intro s
      rw [map_zero]
      exact ⟨hasDerivAt_const _ _, Set.mem_univ _⟩
    · simp [expGL_zero, hz]
  exact congrFun he t

end Line

/-- The restriction of every member of the eigenspace is a matrix
coefficient with the same vector in the same compact representation. -/
theorem exact_one : ExactMultiplicity 1 := by
  intro φ hφ c U hU hu
  have : FiniteDimensional ℂ (KTypes.orbit φ) := KTypes.orbit_finite hφ
  let y (k : K 1) : KTypes.orbit φ := ⟨rt k.val φ, Submodule.subset_span ⟨k,rfl⟩⟩
  let P : (KTypes.orbit φ →ₗ[ℂ] ℂ) →ₗ[ℂ] (K 1 → ℂ) :=
    { toFun := fun l k => l (y k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : U →ₗ[ℂ] (K 1 → ℂ) :=
    { toFun := fun f k => f.val k.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ht (f : U) : T f ∈ LinearMap.range P := by
    obtain ⟨S,he⟩ := hU f.property
    refine ⟨(LinearMap.proj (R := ℂ) (1 : G ℚ 1)).comp S.val,?_⟩
    funext k
    change S.val (KTypes.act φ k ⟨φ, KTypes.orbit_mem φ⟩) 1 = f.val k.val
    rw [(S.property _).2]
    change (evaluate φ ⊤ S) (1 * k.val) = _
    rw [he,one_mul]
  apply FiniteDimensional.of_injective (T.codRestrict _ ht)
  intro a b he
  apply sub_eq_zero.mp
  apply Subtype.ext
  obtain ⟨ha,hd⟩ := hu _ (a-b).property
  apply Line.vanishing ha (hd 0)
  intro k
  exact sub_eq_zero.mpr (congrFun (show T a = T b from congrArg Subtype.val he) k)

theorem multiplicity_one (π : Rep ℚ 1) (φ : Space 1) (he : π.V = generated φ) :
    FiniteDimensional ℂ (KTypes.maps (KTypes.act φ) π.W) :=
  multiplicityAt exact_one π φ he

def HigherMultiplicity : Prop := ∀ n, 2 ≤ n → ExactMultiplicity n

theorem cyclic_of_higher (h : HigherMultiplicity) : CyclicMultiplicity := by
  apply cyclic_of_exact
  intro n hn
  by_cases hh : n = 1
  · subst n
    exact exact_one
  exact h n (by omega)

end GlnChallenge.Draft.Rational
end

#print axioms GlnChallenge.Draft.Rational.Line.decompose
#print axioms GlnChallenge.Draft.Rational.Line.vanishing
#print axioms GlnChallenge.Draft.Rational.exact_one
#print axioms GlnChallenge.Draft.Rational.multiplicity_one
#print axioms GlnChallenge.Draft.Rational.cyclic_of_higher
