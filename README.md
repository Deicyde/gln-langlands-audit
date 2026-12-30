# A Lean audit of the GLₙ challenge

**[Counterexample to the symmetric-power draft](COUNTEREXAMPLE.md).** The full proposition in [the contributor’s fork](https://github.com/bwangpj/formal-conjectures/blob/4eec9b3599e94f916f5cff2c8b8bdbcb3af16cad/FormalConjectures/Langlands/SymmetricPowerFunctoriality.lean#L113-L126) fails for the constant GL₃ eigenform and its symmetric square. [Lean proves the negation](Counterexample.lean) independently of gln. The finite clause forces a central eigenvalue of $p^{-3}$ while the condition at infinity forces a root of unity. [Report to Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/pull/5629#issuecomment-8194783839).

**[Compact multiplicity in all ranks](REAL.md).** Lean proves [`HigherMultiplicity` and `CyclicMultiplicity`](RealComparison.lean#L25-L31) with only standard axioms. Given the gln statements `words` and `functoriality_all_representations`, [every positive-rank isobaric output](RealComparison.lean#L54-L60) is realized by one FC eigenform. This gives [the corrected symmetric-power conclusion](RealComparison.lean#L62-L83) for every nonzero FC vector in a gln cuspidal representation, including transfers with several constituents.

**[All FC eigenforms](FULL.md).** [`correctedFromChallenge`](FullComparison.lean#L75-L79) proves the corrected symmetric-power statement for every positive input rank and every degree. It takes the types of `Results.words`, `Results.functoriality_all_representations`, and `Results.cusp_forms_equiv_irreducible_representations`. [The expanded theorem](FullComparison.lean#L84-L104) checks both root scales and the complete condition at infinity.

**What follows if the statements in [constantterm/gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean) hold?** Corollary E alone implies Mathlib's Riemann hypothesis, the primitive Dirichlet GRH formulation in Formal Conjectures, and its Dedekind ERH formulation. Corollary D implies an almost-everywhere transfer of finite Satake parameters for bounded cuspidal Hecke eigenfunctions.

The deductions from gln are **conditional implications**. The upstream results are hypotheses. This project does not verify their proofs or establish the full Langlands functoriality conjecture.

## Where to start

* [NewChallenge.lean](NewChallenge.lean) imports only Mathlib. The nine fields of `GlnChallenge.Targets` specify the problem independently of the upstream file.
* [Solutions.lean](Solutions.lean#L335-L389) proves `SemanticAudit.solve` from five explicit hypotheses. `SemanticAudit.fromOriginal` extracts those hypotheses from the exact types of three upstream declarations.
* [Comparison.lean](Comparison.lean) and [Normalization.lean](Normalization.lean) compare the symmetric-power result with a contributor's proposed Formal Conjectures statement. They identify a normalization issue and a case where the factors agree.

| Conclusion | Upstream input | Proof |
| --- | --- | --- |
| Mathlib `RiemannHypothesis` | E alone | [ordinaryRH](Solutions.lean#L137-L146) |
| Dirichlet GRH for every positive modulus in the open strip | E alone | [dirichletGRH](Solutions.lean#L116-L130) |
| All nontrivial zeros for primitive characters, including modulus one | E alone | [fullGRH](Solutions.lean#L132-L135) |
| Dedekind ERH for number fields in any universe | E alone | [extendedRH](Solutions.lean#L148-L162) |
| An input eigenfunction in every positive rank over every number field in `Type` | Existence in [Forms](Challenge.lean#L23349-L23354) | [solve](Solutions.lean#L336-L355) |
| Weak transfer for a product of GL groups | D alone | [weak](Solutions.lean#L236-L255) |
| Symmetric powers, exterior powers, and the adjoint representation | D, [Examples](Challenge.lean#L24586-L24602), [Eigenvalues](Challenge.lean#L25049-L25052) | [symmetric, exterior, adjoint](Solutions.lean#L301-L333) |

D and E are [fields of Claims](Challenge.lean#L17959-L17960). For each number field, their [definitions](Challenge.lean#L17839-L17845) quantify over ranks, eigenforms and continuous group homomorphisms. The three theorem types used by the wrapper are [cusp_forms_equiv_irreducible_representations](Challenge.lean#L37650-L37656), [functoriality_all_representations](Challenge.lean#L37658-L37659) and [cusp_forms_are_covers](Challenge.lean#L37627-L37628).

## Why the zeros transfer

Take **zero input forms** and a one-dimensional trivial output in E. This produces the partial Dedekind Euler product for any finite set of omitted primes. No automorphic existence assumption enters this step.

1. For modulus $q$, take the cyclotomic field $\mathbb{Q}(\zeta_q)$ and omit primes over $q$. [Cyclotomic.lean](Cyclotomic.lean) proves the splitting counts and the finite character identity. Regrouping the Euler factors gives the product of all Dirichlet $L$-functions modulo $q$ on $\operatorname{Re}(s)>1$.
2. [zerosTransfer](Solutions.lean#L38-L65) uses uniqueness of meromorphic continuation on the punctured plane. It compares punctured neighborhoods, so changing an isolated value cannot defeat the argument. A zero of any factor in the open strip forces positive order of the product there.
3. [DirichletBoundary.lean](DirichletBoundary.lean) proves the equivalence between the all-character strip result and the [Formal Conjectures primitive-character statement](https://github.com/google-deepmind/formal-conjectures/blob/81b9ece3370fcb843744d41c74fa69ae8a125ac4/FormalConjectures/Millennium/RiemannHypothesis.lean#L70-L97). The proof treats the trivial zeros, parity, the boundary lines and induced characters. Modulus one then gives ordinary RH.
4. For [Dedekind ERH](https://github.com/google-deepmind/formal-conjectures/blob/81b9ece3370fcb843744d41c74fa69ae8a125ac4/FormalConjectures/Millennium/RiemannHypothesis.lean#L107-L131), omit no primes. [ZetaEuler.lean](ZetaEuler.lean) compares the Euler product with Mathlib's series on its half-plane of convergence. [Universe.lean](Universe.lean) transports the series to a small isomorphic field. As in Formal Conjectures, the target quantifies over every holomorphic continuation away from 1. It does not assert that a continuation exists.

The RH target is Mathlib's definition directly. The GRH and ERH propositions are transcribed under local namespaces to keep the toolchain pinned to the upstream version. The RH reductions use no Formal Conjectures imports or theorem bodies.

## What the transfer result says

The input [Cusp](NewChallenge.lean#L131-L145) is a positive rank, a nonzero bounded continuous left-invariant function on the adelic group, its vanishing constant terms and a tuple of roots satisfying the spherical Hecke equations away from finitely many places. The adelic and Hecke predicates closely follow [the upstream definitions](Challenge.lean#L7799-L7851), using Mathlib's adeles, matrix groups and measures. This choice makes the translation explicit. It leaves the comparison with other definitions of automorphic forms open.

The conclusion gives **one global multiset** of cusp constituents of the prescribed total rank. At almost every finite place its combined parameters agree, with multiplicity, with the characteristic roots of the image of the diagonal Satake matrices. The good-place quantifier in D ranges over possible representatives. [satakeExists](Solutions.lean#L165-L208) shows those representatives exist. The top Hecke operator is a central translation, so a zero product of parameters would force the entire eigenfunction to vanish.

The power formulas use the upstream representation examples and eigenvalue identities. The proof [derives continuity from regular coordinates](Solutions.lean#L259-L278). For the adjoint action, adjoining one scalar eigenvalue restores all pairwise ratios. There is no assertion of local compatibility at ramified or archimedean places in these targets.

## The symmetric-power draft and the correction

See the [counterexample, correction and replay instructions](COUNTEREXAMPLE.md). The full draft was checked on its original Lean 4.33.1 toolchain and on the gln Lean 4.34.1 toolchain. The refutation applies to that draft's combination of normalizations. It leaves the finite-only statement and conventional Langlands functoriality open.

| Result | Status |
| --- | --- |
| [Full original draft](verification/Literal.lean) | Refuted in Lean, only standard axioms |
| [Correction of the root scale](NormalizationFix.lean) | Analytic parameters recovered in all ranks |
| [Corrected draft for degrees zero and one](SmallPowers.lean) | Proved directly |
| [One isobaric output at finite places and infinity](StrongTransfer.lean) | Derived from gln statements |
| [The central character on a matched subquotient](RealAgreement.lean) | Proved directly from the local match and the real parameter data |
| [Cuspidal realization and transfer](OBLIGATIONS.md#cuspidal-case) | Realization from `words`. Transfer also uses `functoriality_all_representations`. The [FC output](RealComparison.lean) may have any number of constituents. |
| [Integral infinity type](OBLIGATIONS.md#integral-infinity-type) | The [new cuspidal result](RealComparison.lean) also covers nonintegral infinity types. |
| [Every symmetric power in rank one](RankOneConclusion.lean) | Derived from `words` and `functoriality_all_representations` |
| [First derivative growth](Bernstein.lean#L751-L769) | Proved in every rank with standard Lean axioms |
| [Compact multiplicity](CyclicCenter.lean) | [Proved in every positive rank](RealComparison.lean) with standard Lean axioms. |
| [Intermediate Satake coefficients](Eigenspaces.lean#L19-L23) | Derived from `words` using the [Hecke coset counts](HeckeCells.lean) and [principal series generation](SatakeGeneration.lean) |
| [General corrected FC eigenform statement](FullComparison.lean) | [Derived from three gln statement types](FULL.md) without further comparison hypotheses |

[Draft verification record](draft-checks.txt) · [Proof on the original definitions](Counterexample.lean) · [Independent replay](scripts/verify_native.py)

## Checking the result

With [elan](https://github.com/leanprover/elan) installed, run

```sh
git clone https://github.com/Deicyde/gln-langlands-audit.git
cd gln-langlands-audit
lake exe cache get
lake build NewChallenge
lake build
```

To work on the targets alone, stop after `lake build NewChallenge`. For only the refutation use `lake build Counterexample`. The full build includes the large upstream specification and can take substantially longer. Warnings about placeholders in the vendored file are expected. The toolchain is Lean 4.34.1 and Mathlib is pinned to [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

For the corrected FC implication alone, run `lake build FullComparison`. The [proof guide](FULL.md#verification) includes the compiled reference check, upstream dependency trace, and kernel replay commands.

The [axiom report](checks.txt) records the `#print axioms` output. After building, use `lake env lean Solutions.lean` to rerun the main checks.

* The targets and the conditional proof `SemanticAudit.solve` use only `propext`, `Classical.choice` and `Quot.sound`. Their explicit hypotheses remain assumptions.
* The exact-type wrapper uses `type_of%` to read the types of the three declarations. Its proof projects the five inputs from its arguments. The **types themselves** reference upstream declarations with placeholder proofs. Consequently Lean reports `sorryAx` for `originalTypes` and `fromOriginal`. The wrapper is useful for tracing the assumptions. Use `solve` for the reduction with a clean axiom report.

## Sources and license

[Challenge.lean](Challenge.lean) is an unmodified copy from [constantterm/gln at 9924a35](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean). Its SHA-256 is `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`. The ten modules in [FormalConjecturesForMathlib](FormalConjecturesForMathlib) come from [bwangpj/formal-conjectures at 4eec9b35](https://github.com/bwangpj/formal-conjectures/tree/4eec9b3599e94f916f5cff2c8b8bdbcb3af16cad/FormalConjecturesForMathlib/NumberTheory), with a compatibility edit to proofs in HeckePair.lean. The other modules include credits for adapted definitions and proofs. The Euler product argument adapts parts of the upstream proof library. See [ZetaEuler.lean](ZetaEuler.lean#L1-L8) and the [boundary proof credits](DirichletBoundary.lean#L1-L24).

[Apache License 2.0](LICENSE).
