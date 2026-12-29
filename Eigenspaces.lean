import RankOneConclusion
import Bernstein
import HeckeCells
import SatakeLine
import SatakeGeneration

/-!
# The corrected FC comparison over ℚ

Two global hypotheses remain on this route. The compact multiplicity
hypothesis only concerns ordinary joint eigenfunctions in ranks at least
two. The support hypothesis only concerns families left over after
reducing to smaller ranks and accounting for geometric data and twists.
-/

noncomputable section
namespace GlnChallenge.Draft

theorem powerGeneration : PowerGeneration :=
  powerGenerationOfLine @PrincipalGeneration.spaceOfPower

theorem intermediateSatake (words : type_of% Results.words) : IntermediateSatake :=
  intermediateOfQuotients words (quotientOfGeneration powerGeneration)

namespace Rational

theorem correctedOfMultiplicityAndSupport
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (multiplicity : HigherMultiplicity) (support : NearSupport) : Corrected :=
  correctedOfBounds words transfer JointCenter.firstGrowth support
    (kernelFinite_of_multiplicity words (cyclic_of_higher multiplicity))
    (intermediateSatake words)

theorem correctedOfEigenspaces
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (galois : type_of% Results.galois_to_automorphic)
    (multiplicity : HigherMultiplicity) (support : IndecomposableSupport) : Corrected :=
  correctedOfMultiplicityAndSupport words transfer multiplicity
    (supportOfIndecomposable words transfer galois support)

end Rational
end GlnChallenge.Draft
end

#print axioms GlnChallenge.Draft.Lattice.lift
#print axioms GlnChallenge.Draft.powerGeneration
#print axioms GlnChallenge.Draft.intermediateSatake
#print axioms GlnChallenge.Draft.Rational.correctedOfMultiplicityAndSupport
#print axioms GlnChallenge.Draft.Rational.correctedOfEigenspaces
