# Compact multiplicity and the remaining support problem

> The [full proof](FULL.md) now recognizes arbitrary FC input eigenforms by induction. It uses compact multiplicity and bypasses the stronger support problem discussed below.

The [previous reduction](Eigenspaces.lean#L35-L41) had two extra hypotheses.
**Lean proves `HigherMultiplicity` in this revision.** The second hypothesis,
`IndecomposableSupport`, is still open. The [corrected draft](DraftStatement.lean#L34-L59)
quantifies over every FC eigenform, including inputs outside the cuspidal spectrum.

## Theorems to check

All the names in the table are in `GlnChallenge.Draft.Rational`.
The gln inputs are the types of declarations in the vendored
[Challenge.lean](Challenge.lean).
The table omits ordinary quantified data such as the rank and input vector.

| Theorem | Extra inputs | Conclusion |
| --- | --- | --- |
| [exact_all](RealComparison.lean#L25-L26) | None | Compact multiplicity for ordinary joint Capelli eigenvectors in every positive rank |
| [higherMultiplicity, cyclicMultiplicity](RealComparison.lean#L28-L31) | None | The earlier higher-rank hypothesis and its consequence for arbitrary cyclic kernels |
| [kernelFinite](RealComparison.lean#L33-L34) | `words` | A finite-dimensional intersection with the lower space in each required stable window |
| [allOutputs](RealComparison.lean#L54-L60) | `words`, `functoriality_all_representations` | Every positive-rank isobaric object over the chosen copy of ℚ has an FC realization at almost all finite places and infinity |
| [correctedCuspidal](RealComparison.lean#L62-L82) | Same two gln statements | For every nonzero FC vector whose transport belongs to the upper space of a gln cuspidal representation, the input is an eigenform and every corrected symmetric power exists |
| [correctedOfSupport](RealComparison.lean#L36-L41) | Both statements above, `galois_to_automorphic`, and `IndecomposableSupport` | The full corrected draft |

One output vector satisfies both parameter tests. There is no condition on
the number of constituents of the transfer, integrality of the infinity
type, or the degree of the symmetric power. The ordinary rank-one result
for [arbitrary FC eigenforms](RankOneConclusion.lean#L27-L32) remains available.

## Why compact multiplicity is finite

The target [ExactMultiplicity](CyclicCenter.lean#L33-L37) fixes an automorphic
function φ and considers a linear space U of automorphic functions with
one system of Capelli eigenvalues. Every member of U is the value at φ of
a compact intertwiner from its compact orbit span. The target is finite
dimension of U. There is no Hecke eigenvalue hypothesis.

### Restriction to the real group

[AdelicReduction](AdelicReduction.lean) clears the finite denominators by
rational row operations. Once a matrix is integral, a row dependence
modulo a bad prime p permits division of one row by p and reduces the
integer clearing the inverse determinant. [RationalDecomposition](RationalDecomposition.lean)
then writes each adele, up to left rational multiplication, as the product
of a real matrix and a finite integral matrix.

An intertwiner on the compact orbit of φ is determined by its value at φ.
[RealSystem](RealSystem.lean) restricts its values on a basis to the real
group. Including the entire basis makes this restriction injective by the
decomposition above. [ArithmeticRestriction](ArithmeticRestriction.lean)
gives finitely many simultaneous left translates by integral unimodular
matrices. The family has a common right orthogonal transformation law
and common Capelli eigenvalues. Each component has moderate growth.
These are the four conditions of [Data](RealSpectrum.lean).

### Control at infinity

1. [QuadraticCapelli](QuadraticCapelli.lean) recovers the scalar direction
   and quadratic Casimir from the shifted column determinant. The order
   of off-diagonal factors matters in the enveloping algebra.
   [CompactSystem](CompactSystem.lean) differentiates the orthogonal action
   to obtain a common matrix system of Laplace equations. The scalar
   differential equation supplies the [determinant weight](ScalarSystem.lean).
2. [Integral reduction](SiegelReduction.lean) uses a shortest last row,
   elimination, induction on the remaining block and rounding. After
   removing the positive scalar direction, bounded diagonal gaps give a
   compact region. At a large gap, conjugation [contracts](SiegelSampling.lean)
   the corresponding upper unipotent block. The finite arithmetic orbit
   limits the number of translates needed in the [cover](ArithmeticCover.lean).
3. On the joint kernel of the boundary averages, the value at a point
   far out is bounded by oscillation over a shrinking neighborhood.
   [CuspSampling](CuspSampling.lean) uses the gradient estimate twice.
   First it absorbs each function's individual growth bound. Then it
   repeats the estimate at growth order zero to obtain one controlling
   compact set for all functions. [CompactSampling](CompactSampling.lean)
   gives finitely many evaluations that determine a function there.
4. This proves finite dimension on the kernel. [BoundarySystem](BoundarySystem.lean)
   proves the kernel has finite codimension once the finitely many
   boundary averages have finite rank.

### Finiteness of the averages

[CanonicalMean](CanonicalMean.lean) constructs the averages using the common
arithmetic periods. [SmoothMean](SmoothMean.lean) differentiates the integral
and [LeviMean](LeviMean.lean) proves finiteness of the integral Levi orbit.
[RealParabolic](RealParabolic.lean) and [FiniteSlices](FiniteSlices.lean)
show that the averages are determined by restriction to two diagonal
blocks. Finite-dimensional spaces of slices in each variable suffice for
a finite-dimensional space of functions of both variables.

For a split n = r + s, the [Capelli identity](CapelliLevi.lean) on the
blocks gives a product of the bottom determinant at t + r/2 and the top
determinant at t − s/2. Only the product acts by the prescribed scalar.
To handle possible generalized eigenvectors, [BlockOrbit](BlockOrbit.lean)
takes the quotient by the joint annihilator. There the two monic factors
multiply to a scalar polynomial. [Integrality of their coefficients](MonicDivisor.lean)
and [finite generation](FactorOrbit.lean) give finite-dimensional central
orbits on each factor, including when the algebra has nilpotents.

[BlockGrowth](BlockGrowth.lean) controls derivatives on the slices.
[RegularSlices](RegularSlices.lean) and [RealInduction](RealInduction.lean)
pass from ordinary eigenspaces to these finite central orbits.
[LeviBridge](LeviBridge.lean) uses strong induction, since both positive
block ranks are strictly smaller. Rank one has no proper split.
[AllRanks](AllRanks.lean) closes the induction, and [RealMultiplicity](RealMultiplicity.lean)
applies it to the restricted adelic family.

The [earlier cyclic argument](CyclicCenter.lean) now works in all ranks.
The [kernel bound](KernelHecke.lean#L232-L260) concerns the intersection
of a window with the lower space W. The proof permits infinite-dimensional W.

## What remains

This earlier route to **input** recognition asks for the following stronger comparison. For an
irreducible automorphic subquotient V/W over ℚ, the gln
[Flath statement](Challenge.lean#L30877) supplies local components.
The [isobaric dictionary](Challenge.lean#L23583-L23600) identifies
families already known to be formal isobaric sums. To use the transfer
on an arbitrary input, the proof still needs a global family with the
same parameters away from finitely many places and the same multiset
of real exponents. See [Realized](FamilySupport.lean#L380-L390).

[The previous induction](FamilySupport.lean#L552-L613) handles rank one,
cuspidal and formal families, geometric data, certain character twists
and proper decompositions. [CuspidalSpan](CuspidalSpan.lean) also handles
a quotient meeting the sum of the actual cuspidal spaces nontrivially
modulo W. The following results narrow the remaining problem.

* [Ordinary.model](CuspidalOrdinary.lean) realizes the same simple quotient
  on a cyclic space of ordinary Capelli eigenvectors. The proof minimizes
  the dimension of the central orbit of a surviving representative.
  A nonzero joint eigenvector in that orbit gives a central operator
  whose kernel on the cyclic space lies inside W. This step does not
  require semisimplicity.
* [RationalCell](RationalCell.lean) constructs a relatively compact
  fundamental domain for the additive adelic lattice.
  [UnipotentCell](UnipotentCell.lean) proves that testing this one cell
  detects vanishing for every Haar measure and fundamental domain in gln.
  The constant term commutes with real differentiation and right translation.
  After shrinking the upper space, either all proper constant terms
  vanish or one fixed proper parabolic detects every representative
  outside the lower space.
* In the vanishing case, [split_of_pairing](CuspidalPairing.lean) uses
  the new multiplicity bound and two finite-dimensional projections to
  split off an actual cuspidal representation, given a suitable pairing.
  This argument allows infinite-dimensional W.
* In the detection case, [LeviTerm](LeviTerm.lean) proves invariance under
  the rational block-diagonal group and the precise Capelli polynomial.
  [TermEigen](TermEigen.lean) first takes the constant-term image of a
  finite-dimensional Hecke window. A common eigenline in this image
  gives a nonzero function with **exact** spherical equations at almost
  all places, simultaneously for all the coefficients. Lifting an
  eigenline before taking the image could produce a zero constant term.

The [combined theorem](SupportComparison.lean#L78-L88) reduces the remaining
support assertion to two sufficient inputs.

1. [CuspidalPairings](CuspidalOrdinary.lean#L360-L364) asks for a
   sesquilinear form on ordinary cyclic spaces with vanishing constant
   terms and nonzero lower space. It must be definite on W and satisfy
   the [compact, finite-translation and Lie derivative identities](CuspidalPairing.lean#L67-L79).
   [CuspidalCompletion.lean](CuspidalCompletion.lean) now constructs it
   using an invariant measure supplied by the gln cusp-forms statement.
2. [LeviDescent](SupportComparison.lean#L61-L69) asks to pass from a nonzero
   [SpectralTerm](SupportComparison.lean#L34-L42) in the remaining cases to
   [ProperReduction](FamilySupport.lean#L552-L556). This means smaller
   **global** representations with the right total rank, sum of local
   Weil–Deligne families at almost all places and sum of real exponents.
   The term is invariant under the adelic unipotent radical and the
   rational Levi. This yields a function on a parabolic quotient.
   Identifying the lower-rank representations and comparing their
   normalized parameters is still needed.

These are sufficient conditions for the subquotient approach. The
[proof for arbitrary FC eigenforms](FullComparison.lean) uses a different
induction on exact eigenfunctions.

## Verification

All 51 new modules were compiled with Lean 4.34.1 against the pinned
Mathlib and compiled project imports. Of 102 printed axiom reports, 79
list only the three standard axioms and 23 also list `sorryAx`. The
reference check covered 3,905 declarations across 153 audit modules.

For all nine declarations traced, the proof adds **zero** dependencies
on declarations that directly use `sorryAx` beyond the statement's
dependencies. The statements of `higherMultiplicity`, `cyclicMultiplicity`
and `Constituents.Ordinary.model` reach zero. The statements of
`kernelFinite` and `spectralTerm` reach 155. The other four, including
`correctedCuspidal` and `correctedOfDescent`, reach 169.

The [axiom report](real-checks.txt) distinguishes proofs using only
`propext`, `Classical.choice` and `Quot.sound` from theorems with
`sorryAx` in their transitive dependencies. The latter include explicit
hypotheses whose types depend on placeholder proofs in the upstream
specification. The [dependency trace](real-boundary.txt) checks the
statement and proof separately, following dependencies through the
audit modules and Challenge. It stops at external libraries such as
Mathlib.

The [reference check](scripts/CheckAudit.lean) inspects the local
compiled declarations for axioms and direct uses of `sorryAx` or the
`Results` constants. The [kernel replay](scripts/ReplaySelected.lean)
rechecks the new modules in two groups against their respective
imports. The first replay checked 1,353 declarations in 48 modules.
The second imported the first group and checked 54 declarations in
the remaining three modules. These tests do not verify the upstream
proofs.

With the [pinned dependencies](README.md#checking-the-result), run

```sh
lake build SupportComparison
lake env lean --run scripts/CheckAudit.lean SupportComparison
lake env lean --run scripts/TraceBoundary.lean SupportComparison \
  GlnChallenge.Draft.Rational.higherMultiplicity GlnChallenge.Draft.Rational.cyclicMultiplicity \
  GlnChallenge.Draft.Rational.kernelFinite GlnChallenge.Draft.Rational.allOutputs \
  GlnChallenge.Draft.Rational.correctedCuspidal \
  GlnChallenge.Draft.Rational.Constituents.Ordinary.model \
  GlnChallenge.Draft.Rational.spectralTerm GlnChallenge.Draft.Rational.correctedOfSupport \
  GlnChallenge.Draft.Rational.correctedOfDescent
lake env lean --run scripts/ReplaySelected.lean AdelicReduction AllRanks ArithmeticCover \
  ArithmeticRestriction BlockAlgebra BlockCharacter BlockExponential BlockGrowth BlockIdeal \
  BlockOrbit BlockOrthogonal BoundarySystem CanonicalMean CapelliLevi CapelliSplit \
  CompactSampling CompactSystem CuspSampling CuspidalPairing CuspidalSpan DetPolynomial \
  DetProduct FactorEquation FactorOrbit FiniteSlices LeviBlocks LeviBridge LeviMean LeviTerm \
  MonicDivisor QuadraticCapelli RationalCell RationalDecomposition RealComparison RealInduction \
  RealMultiplicity RealParabolic RealSpectrum RealSystem ReducedSets RegularSlices ScalarSystem \
  SiegelData SiegelReduction SiegelSampling SiegelShortest SmoothMean UnipotentCell
lake env lean --run scripts/ReplaySelected.lean CuspidalOrdinary TermEigen SupportComparison
```
