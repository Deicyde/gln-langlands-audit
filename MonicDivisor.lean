module
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-! # Coefficients of monic divisors of scalar polynomials -/

public section
namespace GlnChallenge.Draft.JointCenter.System

open Polynomial

/-- Normalizing the scalar polynomial suffices, even over a nonreduced algebra. -/
theorem integral_of_monic_divisor {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {p : A[X]} {q : K[X]} (hp : p.Monic) (hq : q ≠ 0)
    (hd : p ∣ q.map (algebraMap K A)) (i : ℕ) : IsIntegral K (p.coeff i) := by
  apply Polynomial.isIntegral_coeff_of_dvd _ p (monic_mul_leadingCoeff_inv hq) hp _ i
  rw [Polynomial.map_mul]
  exact dvd_mul_of_dvd_left hd _

end GlnChallenge.Draft.JointCenter.System
end

#print axioms GlnChallenge.Draft.JointCenter.System.integral_of_monic_divisor
