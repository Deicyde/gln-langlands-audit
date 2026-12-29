module
public import DetPolynomial
public import FactorEquation

/-!
# Finite central actions from the two shifted Capelli factors

Both coefficient algebras are finite over the scalars because each monic
factor divides a translate of the scalar polynomial. This argument also
applies to an algebra acting on generalized eigenspaces.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System

open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {r s n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

private theorem finite_first_factor
    (L : detAlg r →ₐ[ℂ] A) (R : detAlg s →ₐ[ℂ] A) (χ : detAlg n →ₐ[ℂ] ℂ) (a b : ℂ)
    (h : ∀ t : ℂ, L (detGenerator r (t + a)) * R (detGenerator s (t + b)) =
      algebraMap ℂ A (χ (detGenerator n t))) :
    FiniteDimensional ℂ L.range := by
  let q := (detPolynomial n).map χ.toRingHom
  have hm : q.Monic := (detPolynomial_monic n).map χ.toRingHom
  apply detPolynomial_finite L (hm.comp_X_add_C (-a)).ne_zero
  apply shifted_dvd _ ((detPolynomial s).map R.toRingHom) q (b - a) (-a)
  intro x
  have hv (y : ℂ) : q.eval y = χ (detGenerator n y) := detPolynomial_map_eval χ y
  rw [detPolynomial_map_eval,detPolynomial_map_eval,hv]
  have e := h (x + -a)
  rw [show x + -a + a = x by abel,show x + -a + b = x + (b - a) by abel] at e
  exact e

theorem detProduct (L : detAlg r →ₐ[ℂ] A) (R : detAlg s →ₐ[ℂ] A)
    (χ : detAlg n →ₐ[ℂ] ℂ)
    (h : ∀ t : ℂ, R (detGenerator s (t + (r:ℂ)/2)) * L (detGenerator r (t - (s:ℂ)/2)) =
      algebraMap ℂ A (χ (detGenerator n t))) :
    FiniteDimensional ℂ L.range ∧ FiniteDimensional ℂ R.range := by
  simp only [sub_eq_add_neg] at h
  exact ⟨finite_first_factor L R χ (-(s:ℂ)/2) ((r:ℂ)/2) (fun t => by
    rw [neg_div,mul_comm]; exact h t),
    finite_first_factor R L χ ((r:ℂ)/2) (-((s:ℂ)/2)) h⟩

end GlnChallenge.Draft.JointCenter.System
end
end

#print axioms GlnChallenge.Draft.JointCenter.System.detProduct
