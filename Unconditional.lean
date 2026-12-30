import Results.All
import Conditional

/-!
# Corrected symmetric powers from the gln proof library

Build with `lake -d .internal/Full build Unconditional`. That project
compiles the same comparison against the pinned gln solution modules.
The original gln challenge is absent from this import graph.
-/

namespace GlnChallenge.Draft

theorem corrected : Corrected :=
  Rational.correctedFromChallenge
    Results.words
    Results.functoriality_all_representations
    Results.cusp_forms_equiv_irreducible_representations

end GlnChallenge.Draft

#print axioms GlnChallenge.Draft.corrected

-- Fail the build on any transitive placeholder or extra axiom.
run_cmd do
  for a in ← Lean.collectAxioms ``GlnChallenge.Draft.corrected do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom in the unconditional theorem: {a}"
