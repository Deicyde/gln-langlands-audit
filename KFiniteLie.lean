/- The right K-finiteness condition survives all archimedean derivatives.
A right translate of a derivative is the derivative of a translate, in a
conjugated direction. The directions and the translates both range over
finite-dimensional spaces. -/
module
public import JointExtraction
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter
open Matrix Matrix.GeneralLinearGroup AutomorphicForm
open scoped IsDedekindDomain.FiniteAdeleRing Matrix.Norms.Frobenius TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

abbrev Points (m : ℕ) := GL (Fin m) 𝔸ᶠ[ℤ, ℚ] × GL (Fin m) ℝ
variable {m : ℕ}
local notation "G" => GL (Fin m) ℝ
local notation "𝔤" => Matrix (Fin m) (Fin m) ℂ
local notation "𝔯" => Matrix (Fin m) (Fin m) ℝ

def flatten (m : ℕ) : Slices m →ₗ[ℂ] (Points m → ℂ) where
  toFun F x := (F x.1).val x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flatten_inj : Function.Injective (flatten m) := by
  intro X Y h
  ext a b
  exact congrFun h (a, b)

lemma smooth_translate (φ : smoothGL (Fin m)) (g : G) :
    IsSmoothOnGL fun y => φ.val (y * g) := by
  obtain ⟨Φ, hΦ, he⟩ := φ.property
  refine ⟨fun a => Φ (a * g.val), ?_, fun y => he (y * g)⟩
  exact hΦ.comp (contDiffOn_id.mul contDiffOn_const) fun a ha =>
    IsUnit.mul ha (isUnit_coe g)

def translate (F : Slices m) (u : Points m) : Slices m :=
  fun x => ⟨fun y => (F (x * u.1)).val (y * u.2), smooth_translate _ u.2⟩

lemma exp_conjugate (X : 𝔯) (g : G) (t : ℝ) :
    expGL (t • (g.val * X * g⁻¹.val)) * g = g * expGL (t • X) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_expGL, coe_expGL, ← smul_mul_assoc,
    ← mul_smul_comm, Matrix.exp_units_conj g, mul_assoc, Units.inv_mul, mul_one]

lemma derivative_translate (F : Slices m) (X : 𝔯) (u : Points m) (x : Points m) :
    (lieDeriv (u.2.val * X * u.2⁻¹.val) (translate F u x.1)).val x.2 =
      (lieDeriv X (F (x.1 * u.1))).val (x.2 * u.2) := by
  rw [coe_lieDeriv, coe_lieDeriv, lieDerivFun, lieDerivFun]
  simp only [translate, mul_assoc x.2, exp_conjugate]

lemma complex_direction (X : 𝔯) : lieDerivC (X.map Complex.ofReal) = lieDeriv X := by
  have hre : (X.map Complex.ofReal).map Complex.re = X := by ext; simp
  have him : (X.map Complex.ofReal).map Complex.im = 0 := by ext; simp
  rw [lieDerivC, hre, him, lieDeriv_zero, smul_zero, add_zero]

def diffs (m : ℕ) : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Slices m →ₗ[ℂ] (Points m → ℂ) where
  toFun X :=
    { toFun := fun F => flatten m (fun x => lieDerivC X (F x))
      map_add' := fun _ _ => by ext; simp [flatten]
      map_smul' := fun _ _ => by ext; simp [flatten] }
  map_add' X Y := by ext; simp [flatten, lieDerivC_add]
  map_smul' c X := by ext; simp [flatten, lieDerivC_smul]

/-- Every subgroup works, so in particular this applies to FC's orthogonal
subgroup at infinity. -/
lemma kFinite_deriv {K : Subgroup (Points m)} (F : Slices m)
    (hf : IsKFinite K ℂ (flatten m F)) (X : 𝔯) :
    IsKFinite K ℂ (flatten m (fun x => lieDeriv X (F x))) := by
  let V := rightTranslateSpan K ℂ (flatten m F)
  let B : 𝔤 →ₗ[ℂ] V →ₗ[ℂ] (Points m → ℂ) :=
    (LinearMap.llcomp ℂ V (Slices m) (Points m → ℂ)).flip
      ((flatten m).leftInverse.comp V.subtype) |>.comp (diffs m)
  let L := TensorProduct.lift B
  have : FiniteDimensional ℂ V := hf
  apply Submodule.finiteDimensional_of_le (S₂ := L.range)
  apply Submodule.span_le.mpr
  apply Set.range_subset_iff.mpr
  intro u
  let Z := (u.val.2.val * X * u.val.2⁻¹.val).map Complex.ofReal
  let v : V := ⟨flatten m (translate F u.val), Submodule.subset_span ⟨u, rfl⟩⟩
  refine ⟨Z ⊗ₜ[ℂ] v, ?_⟩
  change diffs m Z ((flatten m).leftInverse (flatten m (translate F u.val))) = _
  rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr flatten_inj)]
  funext x
  change (lieDerivC Z (translate F u.val x.1)).val x.2 = _
  rw [complex_direction]
  exact derivative_translate F X _ _

lemma kFinite_derivC {K : Subgroup (Points m)} (F : Slices m)
    (hf : IsKFinite K ℂ (flatten m F)) (X : 𝔤) :
    IsKFinite K ℂ (flatten m (fun x => lieDerivC X (F x))) :=
  (kFinite_deriv F hf (X.map Complex.re)).add
    ((kFinite_deriv F hf (X.map Complex.im)).const_smul Complex.I)

lemma kFinite_enveloping {K : Subgroup (Points m)} (u : universalEnveloping (Fin m)) :
    ∀ F : Slices m, IsKFinite K ℂ (flatten m F) →
      IsKFinite K ℂ (flatten m (fun x => envelopingAction u (F x))) := by
  let : LieRing 𝔤 := LieRing.ofAssociativeRing
  obtain ⟨t, rfl⟩ := (show Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ 𝔤)
    from RingCon.mkₐ_surjective _) u
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    intro F hF
    simp only [AlgHom.commutes, Module.algebraMap_end_apply]
    exact hF.const_smul c
  | ι X =>
    intro F hF
    simp only [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply']
    exact kFinite_derivC F hF X
  | mul a b ha hb =>
    intro F hF
    simp only [map_mul, Module.End.mul_apply]
    exact ha _ (hb F hF)
  | add a b ha hb =>
    intro F hF
    simp only [map_add, LinearMap.add_apply]
    exact (ha F hF).add (hb F hF)

end GlnChallenge.Draft.JointCenter
end
end
#print axioms GlnChallenge.Draft.JointCenter.kFinite_enveloping
