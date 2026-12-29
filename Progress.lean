import KernelHecke
import DerivativeFlows
import GeometricSupport
import SatakeCosets

/-!
# Combining the four comparisons

The arguments other than gln result types are explicit. The general
implication is still conditional. The second version uses a local
elliptic estimate, Galois realization and a double-coset calculation.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField JointCenter
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

local instance : NumberField (↥base) where
  to_charZero := inferInstance
  to_finiteDimensional :=
    (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm.toLinearEquiv.finiteDimensional

/-- A version with the two original gln inputs, one derivative direction
and a purely local criterion for the intermediate Hecke identities. -/
theorem correctedOfCyclicMultiplicity
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (multiplicity : CyclicMultiplicity) (growth : RootGrowth)
    (support : NearSupport) (principal : SphericalPrincipal) : Corrected :=
  correctedOfBounds words transfer (firstGrowth_iff_root.mpr growth) support
    (kernelFinite_of_multiplicity words multiplicity) (intermediateOfPrincipal words principal)

/-- The Galois clause handles the geometric part of support. The remaining
hypotheses here are sufficient, with no assertion of necessity. -/
theorem correctedOfCyclicLength
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (galois : type_of% Results.galois_to_automorphic)
    (length : CyclicLength) (estimate : LaplaceEstimate) (support : ResidualSupport)
    (principal : PrincipalSupport) (count : TriangularCount) : Corrected :=
  correctedOfBounds words transfer (firstGrowth_of_laplace estimate)
    (near_of_residual baseEquiv words galois support)
    (kernelFinite_of_length words length) (intermediateOfCount words principal count)

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.correctedOfCyclicMultiplicity
#print axioms GlnChallenge.Draft.Rational.correctedOfCyclicLength
