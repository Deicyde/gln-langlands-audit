module
public import DetProduct
public import BlockCharacter

/-! # The two block orbits are finite even when the quotient has nilpotents -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem finite_pair {r s n : ℕ} {A M N : Type} [CommRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M] [Module (detAlg r) M] [IsScalarTower ℂ (detAlg r) M]
    [AddCommGroup N] [Module ℂ N] [Module (detAlg s) N] [IsScalarTower ℂ (detAlg s) N]
    (J : Ideal A) (L : detAlg r →ₐ[ℂ] A) (R : detAlg s →ₐ[ℂ] A)
    (χ : detAlg n →ₐ[ℂ] ℂ)
    (h : ∀ t, R (detGenerator s (t + (r:ℂ)/2)) * L (detGenerator r (t - (s:ℂ)/2)) -
      algebraMap ℂ A (χ (detGenerator n t)) ∈ J)
    (x : M) (y : N) (hx : ∀ z, L z ∈ J → z • x = 0) (hy : ∀ z, R z ∈ J → z • y = 0) :
    FiniteDimensional ℂ (orbit (detAlg r) x) ∧ FiniteDimensional ℂ (orbit (detAlg s) y) := by
  let P := Ideal.Quotient.mkₐ ℂ J
  obtain ⟨hl,hr⟩ := detProduct (P.comp L) (P.comp R) χ (by
    intro t
    simp only [AlgHom.comp_apply,← map_mul,← P.commutes]
    exact Ideal.Quotient.eq.mpr (h t))
  exact ⟨orbit_factor _ hl x (fun z hz => hx _ (Ideal.Quotient.eq_zero_iff_mem.mp hz)),
    orbit_factor _ hr y (fun z hz => hy _ (Ideal.Quotient.eq_zero_iff_mem.mp hz))⟩

end GlnChallenge.Draft.JointCenter.System
end
end -- section
#print axioms GlnChallenge.Draft.JointCenter.System.finite_pair
