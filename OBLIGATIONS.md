# The corrected symmetric-power statement

This page records an earlier reduction. The [full implication](FULL.md) now follows from three gln statements. The target is [`Corrected`](DraftStatement.lean#L53-L59). It uses the FC eigenform predicate, divides the arithmetic roots in rank $n$ by $p^{(n-1)/2}$, and requires the same output eigenform to meet both the finite and archimedean tests. The [counterexample to the original normalization](COUNTEREXAMPLE.md) was [reported to Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/pull/5629#issuecomment-8194783839). The conjecture being tested is on a contributor branch.

[Obligations.lean](Obligations.lean) contains the new comparison theorems, in namespace `GlnChallenge.Draft.Rational`. In the table below, `words`, `transfer` and `galois` abbreviate the types of [three gln result declarations](Challenge.lean#L37619-L37663). Their proofs are assumed.

| Result | gln input | Extra hypotheses |
| --- | --- | --- |
| [Central action modulo $W$](RealAgreement.lean#L132-L140) for every matched family, all ranks and all representatives | Definitions of the local match | None |
| [`cuspRealizes`](Obligations.lean#L395-L410) gives one FC eigenform for each single-constituent isobaric object | `words` | None |
| [`cuspTransfer`](Obligations.lean#L416-L463) gives both parameter identities for one isobaric lift, and the FC conclusion if the lift is cuspidal | `words`, `transfer` | The input is a nonzero FC form whose transport belongs to a gln cuspidal space |
| [`correctedAlgebraicCusp`](Obligations.lean#L546-L557) for such inputs of integral infinity type, without assuming a cuspidal output | `words`, `transfer`, `galois` | [`KernelFinite`](Obligations.lean#L166-L187) |
| [`correctedAlgebraic`](Obligations.lean#L562-L593) for every FC eigenform of integral infinity type | `words`, `transfer`, `galois` | `FirstGrowth`, [`NearSupport`](Obligations.lean#L46-L55), `KernelFinite` |
| [`correctedOfBounds`](Obligations.lean#L617-L624) for every FC eigenform and degree | `words`, `transfer` | The four hypotheses below |

## Remaining hypotheses

The [first follow-up](PROGRESS.md) treated finite-length kernels. The [current theorems](EIGENSPACES.md) discharge the derivative and intermediate Satake comparisons, prove the rank-one conclusion and reduce the remaining assumptions on higher-rank kernels and noncuspidal support. The list below records the inputs of `correctedOfBounds`.

The [earlier proof](COMPARISON.md) reduced the problem to four comparisons. The new proof derives those comparisons from the following more specific statements. Each is an explicit argument in Lean. No independence claim is made.

1. **Growth.** [`FirstGrowth`](DerivativeGrowth.lean#L59-L61) asks that one real Lie derivative of an FC form still has moderate growth on each slice. The old `Regular` required a stable ambient space of gln automorphic functions for every central derivative. [`regular`](Regularity.lean#L419) constructs that space using the first-derivative bound. [`LocalEstimate`](SliceEstimate.lean#L47-L58) gives an alternative sufficient estimate on real GL alone. A growth bound on a function gives no immediate bound on its derivatives.
2. **Cuspidal support.** `NearSupport` concerns admissible noncuspidal subquotients whose parameter family is not already a formal isobaric sum. Given the Flath components and ordered weights, find a formal sum with equal finite parameters outside a finite set and equal real exponents as a multiset. The finite representatives may be chosen to agree. There is no requirement at the exceptional primes. Flath supplies the family. [The isobaric dictionary](Challenge.lean#L23587-L23597) applies once the formal sum has been found. `supportFamily` and `weakSupport` implement these steps, the latter also using the finite comparison.
3. **Finiteness in the kernel.** In gln a representation can be a quotient $V/W$. `KernelFinite` asks for a space $U$ containing the representative, stable under the center on smooth slices and the good spherical Hecke operators on fixed vectors, with $U\cap W$ finite-dimensional. Only infinite-dimensional $W$ need this hypothesis. The [admissibility clause](Challenge.lean#L9223-L9226) controls the image modulo $W$. [An elementary Lean example](InfiniteLift.lean) shows why a finite-dimensional quotient alone cannot justify lifting an eigenvector.
4. **Intermediate Satake coefficients.** [`IntermediateSatake`](SatakeFrobenius.lean#L243-L248) is local. For an irreducible representation with a spherical line and an unramified Weil–Deligne parameter, compare $e_i$ of the spherical multiset with $e_i$ of the degree $-1$ Frobenius roots for $0<i<n$. The identity $e_0=1$ is automatic. The determinant follows from the central character. This sufficient hypothesis is uniform over the specified local data, while the application needs only almost all primes of the relevant global families.

## Cuspidal case

The lower space in a [gln cuspidal representation](Challenge.lean#L8648) is zero. A nonzero class already gives a nonzero function. The proof of `cuspVector` works on **each** nonzero FC vector in this upper space. It identifies the eigensystems at all but finitely many primes and gives a two-way test for every ordering of the real parameter. `cuspRealizes` uses the dictionary to choose a cuspidal representation and then produces the form itself. `cuspTransfer` does not assume that symmetric powers preserve cuspidality. It states precisely where that extra condition on the output gives the full corrected conclusion.

## Integral infinity type

The input predicate here is the draft library's [`IsLAlgebraic`](FormalConjecturesForMathlib/NumberTheory/AutomorphicForm/Algebraic.lean#L353-L355), so an infinitesimal character with integral Harish-Chandra parameters is supplied. Sums of these weights with repetition are integral. [`finiteAgreementAlgebraicNearby`](SatakeFrobenius.lean#L385) uses the geometric representation and the [local compatibility on spherical vectors](Challenge.lean#L33784-L33787) to identify the entire finite multiset at all but finitely many primes, even if the chosen family agrees only away from finitely many primes. This is why the integral cases can omit `IntermediateSatake`. The argument makes no integrality assumption in `correctedOfBounds`.

## What Lean checks along the way

* **Real coordinates and growth.** [FiniteTopology.lean](FiniteTopology.lean), [MixedReal.lean](MixedReal.lean) and [Regularity.lean](Regularity.lean) identify the diagonal, open levels, orthogonal action, smoothness and growth. The [Capelli elements](Capelli.lean) are central and [their eigenvalue](CapelliWeight.lean) is $\prod_i(v+\nu_i)$. In particular, `form_isAut` transports every FC form to gln without any derivative estimate. [The reverse construction](ReturnForm.lean) works for a gln automorphic function with smooth slices finite under the full center.
* **The real action.** [PrincipalStability.lean](PrincipalStability.lean) proves that differentiation preserves the test module, including its rotation conditions. [PrincipalCharacter.lean](PrincipalCharacter.lean) computes the character. [CentralIntertwiner.lean](CentralIntertwiner.lean) carries the action through the receiving map. [RealAgreement.lean](RealAgreement.lean) uses irreducibility to pass from one nonzero class to all representatives. [OrderedWeights.lean](OrderedWeights.lean) identifies the exponents and [HCWeyl.lean](HCWeyl.lean) allows any ordering. The proof of `traceMoments` uses the [operator identity](TraceTransport.lean#L88-L94) before descending to the quotient.
* **Finite places.** [LocalProjection.lean](LocalProjection.lean) and [SatakeAgreement.lean](SatakeAgreement.lean) transport spherical equations to a local factor. [SatakeFrobenius.lean](SatakeFrobenius.lean) proves the determinant identity in every rank and full agreement in rank one, on a single cuspidal constituent, and under the algebraic compatibility hypotheses above.
* **Lifting.** [AllSatake.lean](AllSatake.lean) gives spherical equations modulo $W$ for every vector, with the exceptional set allowed to depend on the vector. [AdelicCommutation.lean](AdelicCommutation.lean) proves commutation, including two operators at the same prime. In `hecke_of_bound` the space $\mathbb C\phi+(U\cap W)$ is finite-dimensional and stable at good primes. In `zfinite_of_bound` the same space contains the central orbit of the vector. [HeckeWindow.lean](HeckeWindow.lean) and [RationalWindow.lean](RationalWindow.lean) put the actions together, so [the simultaneous lift](PacketLift.lean) gives a single eigenform.

## Replaying the checks

With the pinned toolchain and dependencies, run

```sh
lake exe cache get
lake build Obligations
lake env lean Obligations.lean
lake env lean --run scripts/CheckAudit.lean Obligations
lake env leanchecker -v Obligations
```

All 34 new or modified proof modules compiled with the pinned Lean toolchain. Lean’s `leanchecker -v Obligations` also replayed the final module successfully against its compiled imports. A separate attempt to replay the entire local dependency graph together was stopped after 20 minutes during definitional equality checking. The successful kernel replay claim here is limited to the final module.

[The reference check](scripts/CheckAudit.lean) followed the compiled imports from `Obligations` through 75 local audit modules, covering 1,604 declarations. It found no local axioms, direct references to `sorryAx`, or direct uses of `Results.*`. The check stops at external and vendored imports and examines references in the compiled terms. Its scope differs from kernel replay and from transitive axiom reporting.

[The axiom report](obligation-checks.txt) records the printed dependency lists for 100 declarations. Sixty use only `propext`, `Classical.choice` and `Quot.sound`. Forty also depend on `sorryAx`. Lean's `#print axioms` leaves theorem arguments in force. The vendored gln definitions and instances carry placeholder dependencies into the comparison, including through the types of the result statements. The comparison proofs take those statements as arguments using `type_of%`. They contain no new proof holes. The [independent counterexample](COUNTEREXAMPLE.md) has only Lean's three standard axioms.
