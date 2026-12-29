module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# A one-dimensional quotient need not give an eigenline upstairs

Multiplication by X on ℂ[X] gives a counterexample to dropping finite
dimensionality in the linear algebra step of `QuotientEigenline`.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.InfiniteLift
open Polynomial
set_option autoImplicit false

def T : Module.End ℂ ℂ[X] := LinearMap.mul ℂ ℂ[X] X

def W (a : ℂ) : Submodule ℂ ℂ[X] :=
  LinearMap.ker (aeval a : ℂ[X] →ₐ[ℂ] ℂ).toLinearMap

theorem mem_W (a : ℂ) (p : ℂ[X]) : p ∈ W a ↔ X - C a ∣ p := by
  change aeval a p = 0 ↔ _
  rw [coe_aeval_eq_eval, dvd_iff_isRoot]
  rfl

/-- Evaluation identifies the quotient by (X - a) with ℂ. -/
def quotientEquiv (a : ℂ) : (ℂ[X] ⧸ W a) ≃ₗ[ℂ] ℂ :=
  LinearMap.quotKerEquivOfSurjective (aeval a : ℂ[X] →ₐ[ℂ] ℂ).toLinearMap
    (fun z => ⟨C z, aeval_C _ _⟩)

/-- Every scalar occurs on a proper, one-dimensional quotient. No scalar
has a nonzero eigenvector in the original space. At a = 0 the kernel is (X). -/
theorem counterexample (a : ℂ) :
    ¬ FiniteDimensional ℂ ℂ[X] ∧
    W a ≠ ⊤ ∧ Nonempty ((ℂ[X] ⧸ W a) ≃ₗ[ℂ] ℂ) ∧
    (∀ p ∈ W a, T p ∈ W a) ∧
    (∀ p, T p - a • p ∈ W a) ∧
    ¬ ∃ p : ℂ[X], p ≠ 0 ∧ T p = a • p := by
  have diff (p : ℂ[X]) : T p - a • p = (X - C a) * p := by
    change X * p - a • p = _
    rw [sub_mul, smul_eq_C_mul]
  refine ⟨Polynomial.not_finite (R := ℂ), ?_, ⟨quotientEquiv a⟩, ?_, ?_, ?_⟩
  · intro h
    have h1 : (1 : ℂ[X]) ∈ W a := h.symm ▸ Submodule.mem_top
    exact one_ne_zero ((aeval_one a).symm.trans h1)
  · intro p hp
    exact (mem_W a _).mpr (dvd_mul_of_dvd_right ((mem_W a p).mp hp) X)
  · intro p
    rw [mem_W, diff]
    exact dvd_mul_right _ _
  · rintro ⟨p, hp, he⟩
    exact mul_ne_zero (X_sub_C_ne_zero a) hp ((diff p).symm.trans (sub_eq_zero.mpr he))

end GlnChallenge.Draft.InfiniteLift
end
end
#print axioms GlnChallenge.Draft.InfiniteLift.mem_W
#print axioms GlnChallenge.Draft.InfiniteLift.counterexample
