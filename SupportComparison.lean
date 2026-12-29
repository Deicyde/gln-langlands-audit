import RealComparison
import CuspidalOrdinary
import TermEigen

/-!
# Two sufficient inputs for the remaining global support comparison

A detecting constant term supplies one nonzero function with exact joint
finite and real eigenvalues. Descent to lower-rank global families is a
separate hypothesis. In the vanishing case it suffices to construct the
pairing on ordinary cyclic spaces.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Matrix Filter
open AutomorphicRepresentation (Rep Fam Formal)
open MainClauses.ArithmeticGeometry
open RamanujanSelberg (Ad uni capelli)
open KTypes (Space)
open Constituents
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

local instance : NumberField (↥base) where
  to_charZero := inferInstance
  to_finiteDimensional :=
    (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm.toLinearEquiv.finiteDimensional

variable {n i : ℕ}

/-- The equations are equalities of functions on the adelic group. -/
structure SpectralTerm (π : Rep ℚ n) (i : ℕ) (s : Multiset ℂ) (g : Space n) : Prop where
  image : g ∈ termImage π (canonical n i) π.V le_rfl
  nonzero : g ≠ 0
  radical : ∀ x : Domain n i, ∀ y, g (uni x * y) = g y
  levi : ∀ γ : GL (Fin n) ℚ, (∀ a b : Fin n, ¬(a.val < i ↔ b.val < i) → γ.val a b = 0) →
    ∀ y, g (GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ)) γ * y) = g y
  polynomial : ∀ t, capelli (arch n) t g = (s.map (t + ·)).prod • g
  spherical : ∀ᶠ v in cofinite, ∃ α, π.HasSatakeParameters v α ∧ SphericalAt g v α

theorem spectralTerm (words : type_of% Results.words)
    (hn : 0 < n) (π : Rep ℚ n) (ha : π.Admissible) (ho : Ordinary π)
    (hd : ∀ f ∈ π.V, f ∉ π.W → term (canonical n i) f ≠ 0)
    {rec : LocalCorrespondence.Rec} {ψ : Fam ℚ n} (hπ : π.Rec rec ψ)
    {s : Multiset ℂ} (hs : Exponents ψ s) :
    ∃ g : Space n, SpectralTerm π i s g := by
  obtain ⟨g,hm,hg,hgood⟩ :=
    term_eigen π (canonical n i) words (kernelFinite words) hn ha hd
  refine ⟨g,hm,hg,?_,?_,fun t => term_capelli_exact π hπ hs ho _ t g hm,hgood⟩
  · obtain ⟨f,hf,rfl⟩ := hm
    exact term_left _ _ (π.aut _ hf)
  · obtain ⟨f,hf,rfl⟩ := hm
    exact term_levi _ _ (π.aut _ hf)

/-- It suffices to identify smaller global families at the detected term.
The smaller families need only come from representations, with no
cuspidality or isobaricity assumption on those representations. -/
def LeviDescent : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (π : Rep ℚ n), π.Admissible → ¬π.Cuspidal →
    (∃ f ∉ π.W, π.V = generated f) → π.V ⊓ cuspidalSpan n ≤ π.W → Ordinary π →
    ∀ i, 0 < i → i < n → (∀ f ∈ π.V, f ∉ π.W → term (canonical n i) f ≠ 0) →
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
    ∀ ψ : Fam ℚ n, π.Rec rec ψ → ¬ Formal rec ψ .univ →
    (∃ c : FlathDecomposition.Components ℚ n, c.HasLocalComponents π ∧ c.Rec rec ψ) →
    ∀ s, Exponents ψ s → ¬GeometricDatum ψ s → ¬GeometricTwist rec ψ s →
      ∀ g, SpectralTerm π i s g → ProperReduction rec ψ s

theorem detected_of_descent (words : type_of% Results.words)
    (descent : LeviDescent) : DetectedSupport := by
  rintro n hn π ha nc hc hv ho ⟨i,hi,hin,hd⟩ a ε rec hr ψ hπ nf components s hs hg ht hp
  obtain ⟨g,hg'⟩ := spectralTerm words (by omega) π ha ho hd hπ hs
  exact (hp (descent n hn π ha nc hc hv ho i hi hin hd a ε rec hr ψ hπ nf components
    s hs hg ht g hg')).elim

theorem supportOfDescent (words : type_of% Results.words)
    (pairings : CuspidalPairings) (descent : LeviDescent) : IndecomposableSupport :=
  indecomposable_of_pairings baseEquiv words higherMultiplicity pairings
    (detected_of_descent words descent)

theorem correctedOfDescent
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (galois : type_of% Results.galois_to_automorphic)
    (pairings : CuspidalPairings) (descent : LeviDescent) : Corrected :=
  correctedOfSupport words transfer galois (supportOfDescent words pairings descent)

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.spectralTerm
#print axioms GlnChallenge.Draft.Rational.supportOfDescent
#print axioms GlnChallenge.Draft.Rational.correctedOfDescent
