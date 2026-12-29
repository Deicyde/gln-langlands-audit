import Eigenspaces
import UnipotentCell
import RealMultiplicity
import AllRanks

/-!
# The corrected symmetric-power statement after compact multiplicity

The only additional input here concerns the isobaric support of
noncuspidal subquotients in the two cases isolated by the constant term.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

local instance : NumberField (↥base) where
  to_charZero := inferInstance
  to_finiteDimensional :=
    (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm.toLinearEquiv.finiteDimensional

theorem exact_all (n : ℕ) [NeZero n] : ExactMultiplicity n :=
  exact_of_boundary (JointCenter.System.reduction n) (JointCenter.System.boundary_all n)

theorem higherMultiplicity : HigherMultiplicity :=
  higher_of_boundary fun n _ => JointCenter.System.boundary_all n

theorem cyclicMultiplicity : CyclicMultiplicity := cyclic_of_higher higherMultiplicity

theorem kernelFinite (words : type_of% Results.words) : KernelFinite :=
  kernelFinite_of_multiplicity words cyclicMultiplicity

theorem correctedOfSupport
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (galois : type_of% Results.galois_to_automorphic)
    (support : IndecomposableSupport) : Corrected :=
  correctedOfEigenspaces words transfer galois higherMultiplicity support

theorem correctedOfParabolic
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (galois : type_of% Results.galois_to_automorphic)
    (support : ParabolicSupport) : Corrected :=
  correctedOfSupport words transfer galois (indecomposable_of_parabolic baseEquiv words support)

open Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm Transport
open AutomorphicRepresentation (Rep)
open scoped Classical

/-- Every isobaric output of positive rank gives one FC form at both
the finite places and infinity, with no hypothesis on its length. -/
theorem allOutputs (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations) :
    (glnSpectrum (indexing baseEquiv) realPlace).Realizes :=
  realization baseEquiv realPlace words coordinates (windows words (kernelFinite words))
    (localAgreement baseEquiv realPlace words transfer (intermediateSatake words))

/-- The complete corrected conclusion for every nonzero FC vector
in an actual gln cuspidal space. The transfer can be reducible. -/
theorem correctedCuspidal (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    {n : ℕ} (j : ℕ) (π : Rep ℚ n) (hc : π.Cuspidal)
    (f : automorphicForms (Fin n)) (hv : evalForm (groupEquiv n) f ∈ π.V) (hne : f ≠ 0) :
    IsAutomorphicEigenform f ∧ Conclusion (@analyticRoots) j n ((n+j-1).choose j) f := by
  obtain ⟨he,Y,hrank,good,hreal,_⟩ :=
    cuspTransfer baseEquiv realPlace words transfer j π hc f hv hne
  have hn : 0 < (n+j-1).choose j := Nat.choose_pos (by have := hc.1; omega)
  obtain ⟨g,hg,hgf,hgi⟩ := allOutputs words transfer _ hn Y hrank
  have H := eventually_cofinite.mp (good.and hgf)
  refine ⟨he,g,hg,⟨H.toFinset,?_⟩,?_⟩
  · intro p hp b c hb hcc
    have hgood := of_not_not fun hx => hp (H.mem_toFinset.mpr hx)
    obtain ⟨α,e,t⟩ := hgood.1 b hb
    exact ⟨α,e,(hgood.2 c hcc).trans t⟩
  · intro χ ν hχ hν
    obtain ⟨ν',hν',e⟩ := hreal χ ν hχ hν
    obtain ⟨χ',hχ',hν''⟩ := hgi ν' hν'
    exact ⟨χ',ν',hχ',hν'',e⟩

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.exact_all
#print axioms GlnChallenge.Draft.Rational.higherMultiplicity
#print axioms GlnChallenge.Draft.Rational.cyclicMultiplicity
#print axioms GlnChallenge.Draft.Rational.kernelFinite
#print axioms GlnChallenge.Draft.Rational.correctedOfSupport
#print axioms GlnChallenge.Draft.Rational.correctedOfParabolic
#print axioms GlnChallenge.Draft.Rational.allOutputs
#print axioms GlnChallenge.Draft.Rational.correctedCuspidal
