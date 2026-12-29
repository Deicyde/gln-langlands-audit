import OnePower
import LineMultiplicity

/-!
# Every symmetric power of a rank-one FC eigenform

The only inputs are the types of two statements in gln. In particular,
neither admissibility of a kernel nor an assumption on noncuspidal
support is required here.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Matrix.GeneralLinearGroup
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

local instance : NumberField (↥base) where
  to_charZero := inferInstance
  to_finiteDimensional :=
    (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm.toLinearEquiv.finiteDimensional

theorem rankOneMultiplicity : RankOne.Multiplicity :=
  fun π φ he _ _ => multiplicity_one π φ he

theorem correctedRankOne
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (j : ℕ) (f : automorphicForms (Fin 1)) (hf : IsAutomorphicEigenform f) :
    Conclusion (@analyticRoots) j 1 ((1 + j - 1).choose j) f :=
  RankOne.corrected baseEquiv realPlace words transfer rankOneMultiplicity j f hf

theorem supportOfIndecomposable
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (galois : type_of% Results.galois_to_automorphic)
    (h : IndecomposableSupport) : NearSupport :=
  near_of_indecomposable baseEquiv realPlace words transfer galois rankOneMultiplicity h

end GlnChallenge.Draft.Rational
end

#print axioms GlnChallenge.Draft.Rational.rankOneMultiplicity
#print axioms GlnChallenge.Draft.Rational.correctedRankOne
#print axioms GlnChallenge.Draft.Rational.supportOfIndecomposable
