import CuspAverage
import CuspNorm
import CuspIntegral
import CuspBound

/-! # The invariant pairing on ordinary cyclic cuspidal spaces -/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Matrix Constituents
open AutomorphicRepresentation (Rep HasVanishingConstantTerms)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 310000
set_option backward.isDefEq.respectTransparency false

theorem ordinaryPairing {n : ℕ} [NeZero n]
    (foundation : type_of% Results.cusp_forms_equiv_irreducible_representations)
    (π : Rep ℚ n) (cyc : ∃ f ∉ π.W, π.V = generated f) (ho : Ordinary π)
    (hv : ∀ f ∈ π.V, HasVanishingConstantTerms f) : Nonempty (Pairing π) := by
  obtain ⟨φ,_,hgen⟩ := cyc
  have hm : φ ∈ π.V := by
    rw [hgen]
    exact Submodule.mem_sInf.mpr fun _ h => h.2
  obtain ⟨ι,inst,u,hu0,hu,hp⟩ := Average.representatives (π.aut _ hm)
  obtain ⟨c,hc,hb⟩ := cuspBound π ho hv
  have ht : Average.Twist c (CuspNorm.twist n c) :=
    ⟨CuspNorm.twist_rational c,CuspNorm.twist_arch c,CuspNorm.twist_finite c⟩
  refine pairing_of_average foundation π u hu0 (CuspNorm.twist n c)
    (CuspNorm.twist_continuous n c) (CuspNorm.twist_pos c) (CuspNorm.twist_compact c) ?_ ?_
  · intro x hx y hy
    exact Average.invariant (φ := φ) (hgen ▸ hx) (hgen ▸ hy) (π.aut _ hx) (π.aut _ hy)
      (hc x hx) (hc y hy) ht (CuspNorm.center n) hu hp
  · intro x hx y hy
    obtain ⟨B,_,hB⟩ := hb x hx
    obtain ⟨C,_,hC⟩ := hb y hy
    exact Average.bounded (B := B) (C := C) (π.aut _ hx) (π.aut _ hy) hB hC ht hu

theorem cuspidalPairings
    (foundation : type_of% Results.cusp_forms_equiv_irreducible_representations) :
    CuspidalPairings := by
  intro n hn π _ hc ho _ hv
  have : NeZero n := ⟨by omega⟩
  exact ordinaryPairing foundation π hc ho hv

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.cuspidalPairings
