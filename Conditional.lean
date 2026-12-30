import Challenge
import Gln
import Proof.FullComparison

/-!
# Corrected symmetric powers from the gln statements

In the default project, `Gln` is the original constantterm/gln challenge
with its placeholders. We take the three theorem *types* as hypotheses.
The proof below never applies the three placeholder theorems.
-/

namespace GlnChallenge.Draft.Rational

theorem correctedFromChallenge
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (foundation : type_of% Results.cusp_forms_equiv_irreducible_representations) :
    GlnChallenge.Draft.Corrected :=
  Equations.corrected words transfer (recognizeAll words transfer foundation)

end GlnChallenge.Draft.Rational

#print axioms GlnChallenge.Draft.Rational.correctedFromChallenge
