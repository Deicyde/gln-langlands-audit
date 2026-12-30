# Symmetric powers for arbitrary input eigenforms

[**`correctedFromChallenge`**](FullComparison.lean#L75-L79) proves the
[corrected proposition](DraftStatement.lean#L34-L59) under exactly three
hypotheses. [`correctedExplicit`](FullComparison.lean#L84-L104) checks
the same proof against the full quantifiers and both normalization factors.

For every positive input rank $m$, every degree $k\ge 0$ and every FC
automorphic eigenform on $\mathrm{GL}_m$, there is **one** FC automorphic
eigenform on $\mathrm{GL}_N$, where $N=\binom{m+k-1}{k}$. At all but
finitely many primes its Satake multiset is the symmetric power of the
input multiset. At infinity it meets the draft's implication for every
infinitesimal character and Harish-Chandra parameter of the input. This
implication retains the draft's quantifiers, including for an input
without a specified infinitesimal character.

The correction divides each arithmetic root in rank $d$ by
$(\sqrt p)^{d-1}$. It applies to the input with $d=m$ and to the output
with $d=N$. The [counterexample](COUNTEREXAMPLE.md) still applies to the
original draft.

## Assumptions

The following are the **types** of three declarations in the pinned
[gln specification](Challenge.lean). Lean's `type_of%` reads those types.

| Declaration in `Results` | Role |
| --- | --- |
| [`words`](Challenge.lean#L37621) | The local and global dictionaries, including the classification of irreducible subquotients and the isobaric description of formal families |
| [`functoriality_all_representations`](Challenge.lean#L37658) | Symmetric-power transfer on isobaric objects and the comparison at finite and infinite places |
| [`cusp_forms_equiv_irreducible_representations`](Challenge.lean#L37650) | The invariant probability measure on the adelic quotient used in [the pairing](CuspIntegral.lean) |

No assumption of cuspidality, regular algebraicity, multiplicity, or
global support is imposed on the FC input. The result is conditional on
these three hypotheses. It does not verify gln's proofs of them.

## How the proof works

1. [Extract a joint vector](Criteria.lean) from the FC input, retaining
   its Hecke systems and any infinitesimal character. On this vector
   the real Capelli operators and the finite spherical Hecke operators
   act by scalars. [Recognition](ExactSpectrum.lean) asks for an
   isobaric multiset with those eigenvalues at infinity and almost
   everywhere finite.
2. [Control the full center](ExactCenter.lean) on a gln Capelli
   eigenfunction. Apply central operators to the tuple of real
   restrictions of a basis of its compact translates. The arithmetic
   periods and the compact transformation law persist. Real
   multiplicity bounds the space of tuples. Rational reduction
   transfers the annihilator back to the original function.
3. [Induct on rank](ExactInduction.lean). If all constant terms vanish,
   [bound the cuspidal vectors](CuspBound.lean) after removing their
   real central growth. A [determinant character](CuspNorm.lean) and
   [finite central average](CuspAverage.lean) make the integrand descend
   to the quotient. [Integration](CuspIntegral.lean) supplies a
   nondegenerate pairing. [Splitting](CuspidalPairing.lean) then gives a
   cuspidal representative of the surviving quotient.
4. Otherwise [restrict a nonzero constant term](TermRestriction.lean) to
   two blocks of positive ranks $r,s$ with $r+s=m$. Its columns span a
   [finite-dimensional space](SliceRank.lean). At the real place the
   [Capelli polynomial factors](SliceEquation.lean) with arguments
   $t-s/2$ and $t+r/2$. At a finite good place the
   [Hecke sum](BlockHecke.lean) for index $i$ has a term for each
   $j+\ell=i$ with multiplicity $q^{j(s-\ell)}$. In the
   [normalized series](HeckeSeries.lean) the corresponding factors
   scale the roots by $q^{s/2}$ and $q^{-r/2}$.
5. [Separate both systems together](JointSeries.lean). When a product
   eigenvalue is nonzero, the first operator maps the column space
   onto itself. The [linear algebra lemma](Separate.lean) finds a
   nonzero endomorphism on which left and right multiplication have
   the same eigenvalues. A column and a row of the transformed
   function give compatible eigenvectors. [Polynomial
   identities](ExactPolynomial.lean) extend the real comparison
   through exceptional zeros. The finite series recovers all Hecke
   coefficients and root multiplicities.
6. The two vectors are [automorphic on their own groups](SliceAut.lean).
   Twist them by determinant powers $-s/2$ and $r/2$. These
   [real](NormTwistArch.lean) and [finite](NormTwist.lean) shifts
   agree with the preceding factorizations. Apply the two induction
   hypotheses and [add the isobaric multisets](ExactSum.lean).
7. [Recover the archimedean multiset](ExactSpectrum.lean) by equality
   of the Capelli polynomials. Transfer the resulting isobaric object
   and use [output realization](RealComparison.lean#L54-L60) to get
   a single FC form satisfying both tests.

This route works directly with exact eigenfunctions. It avoids the
stronger [earlier support problem](SupportComparison.lean), which asks
about more general subquotients and local families.

## Verification

The compiler used Lean 4.34.1, pinned Mathlib and the project imports.
[The axiom report](full-checks.txt) records the printed declarations in
the 27 new modules. Of the 50 declarations printed, 32 use only
standard Lean axioms. The remaining 18 also report `sorryAx`.

* **What did Lean elaborate?** The expanded theorem uses the same proof
  directly, by definitional equality. Both the target and the original
  [draft definitions](DraftStatement.lean) are unchanged.
* **Which assumptions are explicit?** The [compiled reference
  scan](full-scan.txt) checks all local modules in the import graph.
  It rejects new local axioms, direct references to `sorryAx`, and
  applications of the upstream `Results.*` constants. All 4,599
  declarations in 180 audit modules passed.
* **Why does `#print axioms` include `sorryAx`?** The vendored challenge
  contains stubbed declarations inside the three hypothesis types.
  [The dependency trace](full-boundary.txt) follows definitions and
  proofs starting first from the theorem type, then from the whole
  declaration. It stops at external libraries. The list counts direct
  users of `sorryAx` in each transitive dependency graph. For each
  final theorem, **257** such upstream declarations are already
  reachable from the statement. The proof adds **zero**.
* **Which stubs are referenced directly?** [A second scan](full-frontier.txt)
  stops at the first upstream declaration along each path from the final
  theorem. Of 488 upstream declarations on this boundary, two directly
  contain a placeholder. Both are number field instances. The
  [standalone proofs](scripts/FieldInstances.lean) of their exact types
  use only standard axioms. They project the data in
  [`LF`](Challenge.lean#L8004-L8012) and
  [`Pt`](Challenge.lean#L1284-L1294). They leave the vendored declarations
  in place, so the printed axiom list for the implication is unchanged.
* **Does the compiled proof replay?** [The initial kernel replay](full-replay.txt)
  rechecked 695 declarations in the 27 new modules. The
  [full replay record](full-graph-replay.txt) covers all 180 local audit
  modules. Lean rechecked all 4,591 distinct eligible declarations. Its
  replay procedure skips eight compiler-generated partial recursion
  helpers. Three generated lemmas occur in two groups each, giving
  4,594 successful checks. The detailed scan compared the types and
  values of every repeated declaration.

The single combined replay ran into memory pressure. The successful run
split the 180 modules into groups of 65, 52 and 63. Each group replays
against its imports. The middle group uses Lean's module system, so the
`--exported` option loads its dependencies with the visibility used during
compilation. The checker still reads the full declarations of the targets,
including private proof terms. The vendored challenge and external
libraries remain imported throughout. The [record](full-graph-replay.txt)
includes all three reproduction commands.

Reproduce the checks after fetching the [pinned dependencies](README.md#checking-the-result).

```sh
lake build FullComparison
lake env lean FullComparison.lean
lake env lean --run scripts/CheckAudit.lean FullComparison
lake env lean --run scripts/TraceBoundary.lean FullComparison \
  GlnChallenge.Draft.Rational.correctedFromChallenge \
  GlnChallenge.Draft.Rational.correctedExplicit \
  GlnChallenge.Draft.Rational.recognizeAll \
  GlnChallenge.Draft.Rational.Equations.split \
  GlnChallenge.Draft.Rational.cuspidalPairings \
  GlnChallenge.Draft.Rational.toFC_of_exact \
  GlnChallenge.Draft.Separate.separate
lake env lean --run scripts/CheckFrontier.lean FullComparison \
  GlnChallenge.Draft.Rational.correctedFromChallenge
lake env lean scripts/FieldInstances.lean
lake env lean --run scripts/ReplaySelected.lean \
  BlockHecke CuspAverage CuspBound CuspIntegral CuspNorm CuspNormLocal \
  CuspidalCompletion ExactCenter ExactInduction ExactOperators ExactPolynomial \
  ExactSpectrum ExactSum FullComparison HeckeSeries JointSeries NormTwist \
  NormTwistArch NormTwistReal Separate SliceAut SliceAutBlocks SliceBlocks \
  SliceEquation SliceRank TermRegular TermRestriction
```
