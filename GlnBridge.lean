import CorrectedReduction
import StrongTransfer

/-!
# Instantiation of the FC reduction with the gln isobaric objects

The recognition and realization theorems are explicit additional hypotheses.
Their statements do not involve a transfer operation.
-/
noncomputable section
namespace GlnChallenge.Draft
open NumberField Filter
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob satI)
open MainClauses.ArithmeticGeometry.FunctorialOperations
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {K : Fld} [NumberField K] (v : Nat.Primes ↪ AutomorphicTensorProduct.Pl K)
  (w : InfinitePlace K)

/-- For comparison with the draft take a model of ℚ, its finite primes
indexed by rational primes, and its real place. -/
def glnSpectrum : Spectrum (Isob K) where
  rank := AutomorphicTensorProduct.rank
  finite A p := satI A (v p)
  infinity A := fun {_} ν => ArchMatch A w ν

/-- This step requires no comparison with FC forms. -/
theorem transferOnSpectrum (H : StrongTransfer) : (glnSpectrum v w).Transfers := by
  intro m j A hA
  obtain ⟨Y, hY, hf, ha⟩ := H K m j A hA
  refine ⟨Y, hY, ?_, ?_⟩
  · exact v.injective.tendsto_cofinite.eventually hf
  · exact ha w

/-- The corrected FC statement with the two comparison obligations exposed. -/
theorem correctedFromClauses (H : AlgebraicLifts) (E : Examples) (B : Eigenvalues)
    (input : (glnSpectrum v w).Recognizes) (output : (glnSpectrum v w).Realizes) :
    Corrected :=
  Spectrum.corrected _ input output (transferOnSpectrum v w (strong H E B))

/-- Same reduction with the type of the top-level gln result. -/
theorem correctedFromOriginal
    (h : type_of% Results.functoriality_all_representations)
    (input : (glnSpectrum v w).Recognizes) (output : (glnSpectrum v w).Realizes) :
    Corrected :=
  Spectrum.corrected _ input output (transferOnSpectrum v w (strongFromOriginal h))

#print axioms AutomorphicTensorProduct.satI
#print axioms glnSpectrum
#print axioms transferOnSpectrum
#print axioms correctedFromClauses
#print axioms correctedFromOriginal

end GlnChallenge.Draft
end
