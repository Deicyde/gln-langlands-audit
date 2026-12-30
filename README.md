# Langlands symmetric-power functoriality for GLₘ over ℚ

[**Read the challenge**](Challenge.lean#L2373-L2422) · [**Conditional proof**](Conditional.lean) · [**Full proof**](Unconditional.lean) · [**Counterexample**](Counterexample.lean)

**What the proof establishes.** Let $m\ge 1$ and $k\ge 0$. Every
[automorphic Hecke eigenform](Challenge.lean#L2115-L2125) $f$ on
$\mathrm{GL}_m/\mathbb{Q}$ admits **one** eigenform $g$ on
$\mathrm{GL}_N/\mathbb{Q}$, where $N=\binom{m+k-1}{k}$, with both properties below.

* **At almost every prime** the normalized Satake parameters of $g$ are
  the degree-$k$ monomials in those of $f$.
* **At the real place** each [Harish-Chandra parameter](Challenge.lean#L2276-L2283)
  of $f$ gives a parameter of $g$ by taking all sums of $k$ entries.

In both rules use unordered tuples with repetition and retain multiplicity.
For example, the symmetric square of $\mathrm{GL}_2$ sends $(a,b)$ to
$(a^2,ab,b^2)$ at a good prime and $(u,v)$ to $(2u,u+v,2v)$ at infinity.

This is the symmetric-power case of [Langlands’ functoriality question](https://publications.ias.edu/sites/default/files/problems-in-the-theory-of-automorphic-forms.pdf#page=16)
in the eigenform formulation. No cuspidality or algebraicity is assumed.
The theorem leaves finitely many primes unspecified. The real clause is
conditional on an input infinitesimal character with a parameter. It does
not assert full local compatibility or treat arbitrary maps of L-groups.

## Where to look

| File | What it contains |
| --- | --- |
| [Challenge.lean](Challenge.lean#L2373-L2422) | The single target `GlnChallenge.Draft.Corrected`. The file imports only Mathlib and includes the required Formal Conjectures definitions. |
| [Conditional.lean](Conditional.lean) | A proof from three explicit hypotheses read from the [original gln challenge](.internal/Stubs/Gln.lean). The upstream file retains its `sorry` placeholders. |
| [Unconditional.lean](Unconditional.lean) | The same proof applied to the actual theorems in [`Results.All`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/All.lean). The full build fails if the conclusion depends on any nonstandard axiom. |
| [Counterexample.lean](Counterexample.lean) | A proof of `¬ Original` for the [contributor’s full FC draft](https://github.com/bwangpj/formal-conjectures/blob/4eec9b3599e94f916f5cff2c8b8bdbcb3af16cad/FormalConjectures/Langlands/SymmetricPowerFunctoriality.lean#L113-L126), independent of gln. |

## Verification

**[The independent proof comparison passed](.internal/Checks/comparison.log).**
The [statement comparison](.internal/Checks/statement.log) gives identical
exports of `Corrected` before and after shortening the challenge.

In verified mode, con-leche checked the final application against
[Andrew Sutherland’s export of the gln proofs](https://math.mit.edu/~drew/gln/).
All 260 placeholders were justified by the solution. They consist of the
three named results and the 257 dependencies already in their types.

The [default Lean build and kernel replay](.internal/Checks/default.log)
passed. The challenge and counterexample use only standard Lean axioms.
The conditional build retains the specification’s `sorryAx` dependencies.
The full proof was checked using the published proof export. A build of
the entire upstream library from source remains untested.

## What changed in the statement?

In rank $d$, divide every arithmetic Satake root by $(\sqrt p)^{d-1}$
before comparing the two multisets. Apply the correction separately at
the input rank and the output rank. The condition at infinity is unchanged.

For the constant $\mathrm{GL}_3$ eigenform and its symmetric square,
the original finite condition forces a central eigenvalue of $p^{-3}$.
Automorphy and the real condition force it to be a root of unity.
This contradiction concerns the cited draft, which has not been merged
into Formal Conjectures.

## Formal Conjectures

[Report to Google DeepMind](https://github.com/google-deepmind/formal-conjectures/issues/13187) · [Pull request on the contributor’s draft](https://github.com/bwangpj/formal-conjectures/pull/5)

The [proposed normalization patch](https://github.com/Deicyde/formal-conjectures/blob/979ff22a14eab7a3252f8a1a022b07366029f8ea/FormalConjectures/Langlands/SymmetricPowerFunctoriality.lean#L84-L110)
uses the contributor’s definitions directly. Lean checked both the original and
corrected statement types by [definitional equality](.internal/Checks/fc-statement.sh)
on the contributor’s toolchain. The proof lives in this repository.

## Build

With Lean 4.34.1 through elan, run these commands from the repository root.

```sh
lake exe cache get
lake build Challenge
lake build Counterexample
lake build Conditional
```

The separate full build downloads the pinned gln library and compiles the
comparison again with the proved declarations. It involves 129,496
upstream Lean modules.

```sh
lake -d .internal/Full exe cache get
lake -d .internal/Full build Unconditional
```

[Proof outline, verification status and reproduction instructions](.internal/README.md)
