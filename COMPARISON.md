# How far does the comparison go?

**The corrected symmetric-power conjecture is still conditional.** See the [follow-up proofs and remaining assumptions](OBLIGATIONS.md) for the current status. This page describes the initial reduction. The theorem [`Rational.correctedOverRat`](RationalCoordinates.lean#L187-L193) assumes `Results.words`, `Results.functoriality_all_representations` and four additional hypotheses. Each additional hypothesis concerns a single rank. The proof uses the actual FC eigenform predicate throughout and concludes [`Corrected`](DraftStatement.lean#L53-L59) with all its quantifiers.

The result addresses the [symmetric-power draft in the contributor's fork](https://github.com/bwangpj/formal-conjectures/blob/4eec9b3599e94f916f5cff2c8b8bdbcb3af16cad/FormalConjectures/Langlands/SymmetricPowerFunctoriality.lean#L113-L126). The [refutation of the original normalization](COUNTEREXAMPLE.md) is unchanged.

## What the challenge hypotheses give

| Lean result | Inputs | Conclusion |
| --- | --- | --- |
| [`strongFromOriginal`](StrongTransfer.lean) | Type of `Results.functoriality_all_representations` | A single isobaric output with the required symmetric powers at almost all finite places and the sums of exponents at infinity. |
| [`readUnitary` and `writeUnitary`](CuspDictionary.lean) | Type of `Results.ramanujan_selberg`, plus `Results.words` for the reverse direction | Both comparisons between **two gln presentations** of unitary sums. The functions form a list of cuspidal constituents. |
| [`productModel`, `finiteWitness`, `archWitness`](IsobaricWitnesses.lean) | Type of `Results.words` | For any isobaric sum, a matched local family and an adelic representation with a nonzero pure tensor class. The finite roots have full cardinality and are nonzero almost everywhere. At infinity there is a diagonal witness. |
| [`repSatake`](ProductHecke.lean#L452-L492) | Type of `Results.words` | In every irreducible adelic subquotient over ℚ one vector satisfies all the spherical equations modulo the lower subspace at almost every place. The proof constructs the multisets. |
| [`cuspSatake`](ProductHecke.lean#L495-L518) | Type of `Results.words` | For every positive-rank cuspidal representation over a copy of ℚ, a nonzero gln `IsAut` function satisfies the finite equations with the **prescribed** parameters almost everywhere. This needs no unitarity assumption. |

The last two rows differ in an important way. For a general subquotient, the constructed multiset still has to be identified with `satI A`. For a cusp, the [dictionary](Challenge.lean#L23578-L23590) identifies it and the lower subspace is zero. The FC output also needs the infinitesimal character and the growth and invariance conditions on a single form.

## What Lean verifies about the parameters

At a prime of residue cardinality $p$, the [coordinate theorem](HeckeCoordinates.lean) gives a two-way test. For $a_0=1$ the normalized roots are $S$ exactly when $|S|=n$ and

$$a_i=(\sqrt p)^{i(n-i)}e_i(S).$$

Here $e_i$ is the elementary symmetric polynomial with multiplicities. [OrbitSum.lean](OrbitSum.lean) identifies the draft's finite Hecke sum with the orbit sum using chosen quotient representatives. [FiniteTransport.lean](FiniteTransport.lean) and [WindowOrbit.lean](WindowOrbit.lean) specialize this equality to the FC actions.

At infinity [`archMatch_iff`](ArchComparison.lean) proves that the multiset of first exponents in the complex character test equals the isobaric infinity type, in both directions. [ArchUniqueness.lean](ArchUniqueness.lean) proves uniqueness of the paired exponents by independence of characters.

On the FC side [`existsUnique`](HCCharacter.lean) constructs the unique central character attached to every **given tuple**. [HCWeights.lean](HCWeights.lean) recovers its unordered weights from the traces of powers of the matrix of Lie generators. [HCWeyl.lean](HCWeyl.lean) proves invariance under every permutation, using singular vectors and polynomial interpolation. All ranks and repeated weights are allowed. These statements leave open whether every abstract central character arises from a tuple.

Consequently [`parameterComparison`](RationalOutput.lean#L113-L120) proves the two parameter tests equivalent when the character is chosen from a matching ordering of the exponents. Identifying the actual central action of an automorphic representation is an additional step.

## Which rational places are used?

[`RationalPrime.lean`](RationalPrime.lean) identifies the rational prime with the corresponding height-one prime of the ring of integers of ℚ. Its norm is $p$, and $p$ itself is a uniformizer. [FiniteAdeles.lean](FiniteAdeles.lean) identifies the two restricted products by projecting to each $p$-adic field and reconstructing from families integral almost everywhere. [SplitGL.lean](SplitGL.lean) separates the finite and real factors. [RationalCoordinates.lean](RationalCoordinates.lean) checks the embeddings of the local groups and the right cosets for all choices of uniformizer.

## The initial four hypotheses

The original [reduction](GlnBridge.lean) used `Spectrum.Recognizes` and `Spectrum.Realizes`. The new proofs give sufficient conditions for these two comparisons. The [input proof](RationalInput.lean#L88-L109) needs the first two conditions and the [output proof](RationalOutput.lean#L122-L137) needs the last two. Both use `Results.words`. The [follow-up](OBLIGATIONS.md) proves substantial parts of each condition and gives narrower sufficient hypotheses.

| Hypothesis | What remains to prove |
| --- | --- |
| [`Regular`](RationalInput.lean#L66-L70) | Put the transported central derivatives of FC forms in a stable space of gln automorphic functions. This requires comparing the two regularity and growth conditions, including closure under Lie derivatives. |
| [`WeakSupport`](RationalInput.lean#L74-L87) | Match a general irreducible automorphic subquotient over ℚ to an isobaric sum at almost every prime and on the real power traces. No identification at bad primes is required. |
| [`FiniteWindows`](RationalOutput.lean#L34-L38) | For **every** representative outside the lower space, find a finite-dimensional stable space of FC forms containing that exact function after transport. All forms in it must be unramified outside a common finite set. The good Hecke operators must commute, and the pullback of the lower space must be stable under them and the center. |
| [`LocalAgreement`](RationalOutput.lean#L42-L54) | For a matched isobaric family, identify every Satake multiset at almost all primes. Identify the action of every central operator modulo the lower space on transported FC vectors in the upper space. |

### Input

[JointExtraction.lean](JointExtraction.lean) extracts a simultaneous central eigenvector on the smooth archimedean slices, preserving the finite equations and any infinitesimal character already present. The slice statement needs no growth estimate. [CenterGrowth.lean](CenterGrowth.lean) proves that stability of the FC forms under the center is equivalent to a growth estimate on those derivatives. [TraceTransport.lean](TraceTransport.lean) transports the central power traces.

[AdelicQuotient.lean](AdelicQuotient.lean) uses a cyclic subspace and Zorn's lemma to keep the chosen vector nonzero in one irreducible subquotient. All its finite equations descend at once. The [Flath clauses](Challenge.lean#L30877-L30884) give admissibility, components and a parameter family. The [isobaric dictionary](Challenge.lean#L23591-L23597) applies when the [isobaricity condition](Challenge.lean#L8829-L8835) holds. Applying it would require a decomposition into cuspidal constituents. The Flath step supplies a family and leaves that decomposition open. This explains the role of weak support in [`recognition`](RationalInput.lean#L88-L109).

### Output

[QuotientEigenline.lean](QuotientEigenline.lean) proves that for a commuting family, even an infinite one, a joint eigencharacter on one nonzero class occurs on an eigenline upstairs in finite dimension. The eigenline can be in the kernel. [PacketLift.lean](PacketLift.lean) proves the result for the actual FC operators, including the commutation of the center with every good Hecke operator. With `Results.words`, `FiniteWindows` and `LocalAgreement`, [`realization`](RationalOutput.lean#L122-L137) uses this to produce one eigenform for all the required places and all orderings.

Why keep the finiteness assumption? The [gln admissibility condition](Challenge.lean#L9220-L9226) bounds dimensions modulo the lower space. [InfiniteLift.lean](InfiniteLift.lean) gives a precise obstruction to using only the dimension of the quotient. Multiplication by $X$ on $\mathbb C[X]$ has no eigenvectors, while the one-dimensional quotient by $(X-a)$ has eigenvalue $a$ for each $a$. This example refutes an abstract lifting argument. It says nothing against the truth of the corrected conjecture.

## Verification

Run the following commands in the pinned project.

```sh
lake exe cache get
lake build Criteria HCWeyl CenterGrowth InfiniteLift WindowOrbit
lake build CuspDictionary RationalCoordinates
```

The last line imports the large vendored challenge. [The axiom report](comparison-checks.txt) separates the standard-axiom results from the theorems that inherit `sorryAx` through the specification. The new proofs use `type_of%` to state the relevant upstream claims as explicit arguments. They do not invoke the placeholder proofs. The challenge's definitions themselves can still depend on placeholders, including the [instance used to define local representations](Challenge.lean#L693-L697). A clean axiom list also leaves all hypotheses displayed in the type of a theorem in force.
