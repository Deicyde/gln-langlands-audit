# Symmetric powers for GLₙ over ℚ

[**Read the challenge**](Challenge.lean#L3120-L3144) · [**Conditional proof**](Conditional.lean) · [**Full proof**](Unconditional.lean) · [**Counterexample**](Counterexample.lean)

For every automorphic eigenform on $\mathrm{GL}_m$ with $m>0$ and every $k\ge 0$,
find **one** eigenform on $\mathrm{GL}_{\binom{m+k-1}{k}}$ satisfying the
symmetric-power conditions at almost every prime and at infinity.

| File | What it contains |
| --- | --- |
| [Challenge.lean](Challenge.lean#L3120-L3144) | The single target `GlnChallenge.Draft.Corrected`. The file imports only Mathlib and includes the required Formal Conjectures definitions. |
| [Conditional.lean](Conditional.lean) | A proof from three explicit hypotheses read from the [original gln challenge](.internal/Stubs/Gln.lean). The upstream file retains its `sorry` placeholders. |
| [Unconditional.lean](Unconditional.lean) | The same proof applied to the actual theorems in [`Results.All`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/All.lean). The full build fails if the conclusion depends on any nonstandard axiom. |
| [Counterexample.lean](Counterexample.lean) | A proof of `¬ Original` for the [contributor’s full FC draft](https://github.com/bwangpj/formal-conjectures/blob/4eec9b3599e94f916f5cff2c8b8bdbcb3af16cad/FormalConjectures/Langlands/SymmetricPowerFunctoriality.lean#L113-L126), independent of gln. |

## Verification

The default build passes on Lean 4.34.1. The corrected target and
counterexample use only standard Lean axioms. The conditional proof
inherits `sorryAx` from the supplied gln specification. Its proof adds
no placeholder dependencies beyond those already in its statement.

The full project resolves the real upstream modules and builds the
shared challenge. The entire upstream source build has not been run here.

## What changed in the statement?

In rank $d$, divide every arithmetic Satake root by $(\sqrt p)^{d-1}$
before comparing the two multisets. Apply the correction separately at
the input rank and the output rank. The condition at infinity is unchanged.

For the constant $\mathrm{GL}_3$ eigenform and its symmetric square,
the original finite condition forces a central eigenvalue of $p^{-3}$.
The condition at infinity forces that eigenvalue to be a root of unity.
This contradiction concerns the cited draft, which has not been merged
into Formal Conjectures.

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
