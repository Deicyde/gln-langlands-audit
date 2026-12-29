# A counterexample to the symmetric-power draft

Lean proves the negation of the full [symmetric-power proposition in the bwangpj fork](https://github.com/bwangpj/formal-conjectures/blob/4eec9b3599e94f916f5cff2c8b8bdbcb3af16cad/FormalConjectures/Langlands/SymmetricPowerFunctoriality.lean#L113-L126). The result concerns this exact combination of finite and infinite normalizations. It leaves the finite-only variant and the usual Langlands conjecture open.

[Report to Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/pull/5629#issuecomment-8194783839) on the Hecke and Satake pull request. The affected conjecture is in the contributor’s draft. The arithmetic polynomial itself can be retained.

**Witness.** Take the function $f=1$ on $\mathrm{GL}_3$ and the symmetric square. The draft allows noncuspidal inputs. Its conclusion demands one $\mathrm{GL}_6$ eigenform $g$ satisfying both parameter identities.

* [DraftStatement.lean](DraftStatement.lean) defines `Original` and checks the expanded quantifiers by `Iff.rfl`.
* [Counterexample.lean](Counterexample.lean) proves `noSymmetricSquare` for this witness and then `not_original : ¬ Original`. The proof imports no gln challenge statements.
* [The axiom report](draft-checks.txt) records the three standard dependencies, `propext`, `Classical.choice` and `Quot.sound`.

## Two incompatible predictions

Choose a prime $p$ outside the three finite exceptional sets for the input, output and matching conditions. Write $a_i,b_i$ for the Hecke eigenvalues in ranks three and six.

**At the finite place**, the [draft polynomial](FormalConjecturesForMathlib/NumberTheory/Hecke/Satake.lean#L112-L114) gives a product of roots $p^{\binom m2}a_m$ in rank $m$ when $a_0=1$. The top operator is a single scalar translation, so $a_3=1$ for the constant function. If the input roots are $x,y,z$, the six output roots are $x^2,xy,xz,y^2,yz,z^2$. Their product is $(xyz)^4$. Thus

$$
p^{15}b_6=(p^3 a_3)^4=p^{12}.
$$

The finite rule forces $b_6=p^{-3}$. See [CentralHecke.lean](CentralHecke.lean) and [symSq_three_last](Normalization.lean#L163-L178).

**At infinity**, [ConstantWeight.lean](ConstantWeight.lean) establishes the Harish-Chandra parameter $\rho_3=(1,0,-1)$ for this input. Its six pairwise sums with repetition are $2,1,0,0,-1,-2$. The sum vanishes, as does the sum of $\rho_6$. Hence the identity matrix in the Lie algebra acts with eigenvalue zero. [ArchCenter.lean](ArchCenter.lean) integrates that derivative along positive scalar dilations.

**Globally**, divide the finite central element with component $pI$ at $p$ and $I$ elsewhere by the finite part of the rational scalar $pI$. The quotient belongs to a compact subgroup. Some positive power belongs to the open subgroup fixing $g$. Rational invariance and invariance under positive real scalars make the rational scalar act trivially on the finite side. Consequently $b_6^n=1$ for some positive integer $n$. This is [centralPower](AdeleCenter.lean#L148-L184).

Raising the finite identity to the power $n$ gives $p^{15n}=p^{12n}$, impossible for a prime. The proof uses this natural-number contradiction directly.

## Why the parameter at infinity is meaningful

The draft describes highest weights using an ideal in the universal enveloping algebra. Two facts about this construction are needed.

1. [ConstantWeight.lean](ConstantWeight.lean) reduces central elements modulo the weight-zero ideal by triangular spanning. Commutation with a diagonal grading element eliminates all strictly positive grades. The remaining scalar is the action on constants.
2. [VermaModel.lean](VermaModel.lean) constructs a representation by polynomial differential operators for *every* complex weight. For each initial segment take a block matrix $B$ with upper blocks $I,X$ and zero lower blocks. Act on the variables by the vector field $BA-BAB$. The trace of $BA$ gives a scalar term, and differences between successive traces realize arbitrary diagonal weights. [VermaNonzero.lean](VermaNonzero.lean) shows that the generating relations annihilate the constant polynomial 1. The left ideal therefore cannot contain 1.

These arguments supply the needed facts directly. The refutation has no hypothesis asserting a Harish-Chandra isomorphism or the existence of a Verma module.

## A corrected statement and the remaining gap

[Corrected](DraftStatement.lean#L53-L60) keeps every quantifier and the entire condition at infinity. In rank $m$ it divides each polynomial root by $(\sqrt p)^{m-1}$ before applying the symmetric power. Both input and output use their own ranks. [NormalizationFix.lean](NormalizationFix.lean) proves that this change recovers the analytic parameters from the gln Hecke scalars. Now the product of the roots is exactly the central eigenvalue. In the example, the new condition gives $b_6=a_3^4=1$. This removes the contradiction.

| Result | Hypotheses |
| --- | --- |
| [The full corrected statement for degrees 0 and 1](SmallPowers.lean) | None beyond the input conditions |
| [Simultaneous transfer of finite and archimedean parameters for isobaric objects](StrongTransfer.lean#L24-L100) | Three clauses of the gln functoriality statement |
| [The corrected statement for actual FC eigenforms](GlnBridge.lean#L38-L50) | The gln functoriality statement **plus** two comparison hypotheses |

The second result uses [AlgebraicLifts](Challenge.lean#L24688-L24692), [Examples](Challenge.lean#L24602) and [Eigenvalues](Challenge.lean#L25049-L25052). The same output $Y$ works for the finite parameters and the exponents of the restricted archimedean representation. Multiplication of characters adds their exponents. This step covers general isobaric sums.

The [comparison audit](COMPARISON.md) gives a more detailed reduction of the two additional hypotheses in the third result. Neither mentions symmetric powers. See [CorrectedReduction.lean](CorrectedReduction.lean#L79-L138).

* `Recognizes` asks for an isobaric object matching an arbitrary FC eigenform's normalized Hecke data and any Harish-Chandra parameters it has.
* `Realizes` asks for one FC eigenform realizing each positive-rank isobaric object, including its parameters at infinity.

These are substantial open obligations in this formalization. The [gln Borel–Jacquet comparison](Challenge.lean#L33113-L33117) addresses unitary cuspidal objects and sums of parameter families. The [gln representation type](Challenge.lean#L8633-L8643) permits subquotients. An eigenvector in a quotient does not by itself give a simultaneous eigenfunction in the original space. The proof therefore does **not** derive the full corrected FC assertion from gln alone.

The [generic reduction](CorrectedReduction.lean#L113-L144) uses only standard Lean axioms. The gln-specific instantiation imports the original challenge. Its statement types already depend on `sorryAx`. For example, [satI](Challenge.lean#L6036-L6040) uses [Cusp.loc](Challenge.lean#L691-L696), whose default nonemptiness instance is a placeholder. This dependency is recorded separately. No gln proof is needed for the counterexample.

## Reproduce the checks

On the main project toolchain, after installing [elan](https://github.com/leanprover/elan), run

```sh
lake exe cache get
lake build Counterexample SmallPowers CorrectedReduction NormalizationFix
lake build GlnBridge
```

Only the last command requires the large gln specification. The included ten FC modules come from [the fork at 4eec9b35](https://github.com/bwangpj/formal-conjectures/tree/4eec9b3599e94f916f5cff2c8b8bdbcb3af16cad/FormalConjecturesForMathlib/NumberTheory). Only the proof scripts in `HeckePair.lean` needed changes for Lean 4.34.1.

For an independent check with **Lean 4.33.1** and the original Mathlib revision, run

```sh
python3 scripts/verify_native.py
```

This requires Python 3, curl, Git, elan and network access. The script prepares a separate directory under `.lake/native-draft`, downloads the original ten dependency files and build pins, and extracts [the literal proposition](verification/Literal.lean) from the contributor's source. It imports no placeholder proof from that file. It compiles the dependencies, checks the refutation against the extracted proposition and checks the printed axiom list. Use `--prepare-only` to inspect the generated files before compiling.

The verification record is in [draft-checks.txt](draft-checks.txt). The upstream FC sources and the proposition adapted for the literal check are copyright 2026 The Formal Conjectures Authors, distributed under [Apache 2.0](LICENSE).
