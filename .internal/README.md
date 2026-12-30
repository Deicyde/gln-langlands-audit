# Proof and verification

The [challenge](../Challenge.lean#L2373-L2422) contains the only definition
of `GlnChallenge.Draft.Corrected`. It includes the required definitions
from ten FC modules, ported to Lean 4.34.1. The
[counterexample](../Counterexample.lean) changes the root rule back to
the arithmetic one and checks the expanded original by `Iff.rfl`.

## Two independent import paths

| Default project | Full project |
| --- | --- |
| [Root Lake file](../lakefile.toml) | [Full Lake file](Full/lakefile.toml) |
| [Gln](Stubs/Gln.lean) is the upstream specification with its placeholders. | [Gln](Full/Gln.lean) loads Mathlib and the real `Results.All`. |
| Builds into `.lake/build` | Builds into `.internal/Full/.lake/build` |

Both projects compile [Conditional.lean](../Conditional.lean) and the
same [comparison modules](Proof). The full project has no dependency
on the default build directory. The three arguments to
`correctedFromChallenge` have precisely the types of these upstream results.

| Result | Use |
| --- | --- |
| [`Results.words`](Stubs/Gln.lean#L37621) | Local and global dictionaries, classification of irreducible subquotients and the isobaric description of formal families |
| [`Results.functoriality_all_representations`](Stubs/Gln.lean#L37658) | Symmetric-power transfer and compatibility at finite and infinite places |
| [`Results.cusp_forms_equiv_irreducible_representations`](Stubs/Gln.lean#L37650) | Invariant probability measure on the adelic quotient for the cuspidal pairing |

The [upstream specification](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean)
is stored byte for byte as `Stubs/Gln.lean`. Its SHA-256 is
`7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`.
The full project pins the same repository revision. It imports the
[solution module selected by the author](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/comparator.json#L1-L4).

## How the proof works

1. [Extract a joint vector](Proof/Criteria.lean) from the FC input, retaining
   its Hecke systems and any infinitesimal character. On this vector
   the real Capelli operators and the finite spherical Hecke operators
   act by scalars. [Recognition](Proof/ExactSpectrum.lean) asks for an
   isobaric multiset with those eigenvalues at infinity and almost
   everywhere finite.
2. [Control the full center](Proof/ExactCenter.lean) on a gln Capelli
   eigenfunction. Apply central operators to the tuple of real
   restrictions of a basis of its compact translates. The arithmetic
   periods and the compact transformation law persist. Real
   multiplicity bounds the space of tuples. Rational reduction
   transfers the annihilator back to the original function.
3. [Induct on rank](Proof/ExactInduction.lean). If all constant terms vanish,
   [bound the cuspidal vectors](Proof/CuspBound.lean) after removing their
   real central growth. A [determinant character](Proof/CuspNorm.lean) and
   [finite central average](Proof/CuspAverage.lean) make the integrand descend
   to the quotient. [Integration](Proof/CuspIntegral.lean) supplies a
   nondegenerate pairing. [Splitting](Proof/CuspidalPairing.lean) then gives a
   cuspidal representative of the surviving quotient.
4. Otherwise [restrict a nonzero constant term](Proof/TermRestriction.lean) to
   two blocks of positive ranks $r,s$ with $r+s=m$. Its columns span a
   [finite-dimensional space](Proof/SliceRank.lean). At the real place the
   [Capelli polynomial factors](Proof/SliceEquation.lean) with arguments
   $t-s/2$ and $t+r/2$. At a finite good place the
   [Hecke sum](Proof/BlockHecke.lean) for index $i$ has a term for each
   $j+\ell=i$ with multiplicity $q^{j(s-\ell)}$. In the
   [normalized series](Proof/HeckeSeries.lean) the corresponding factors
   scale the roots by $q^{s/2}$ and $q^{-r/2}$.
5. [Separate both systems together](Proof/JointSeries.lean). When a product
   eigenvalue is nonzero, the first operator maps the column space
   onto itself. The [linear algebra lemma](Proof/Separate.lean) finds a
   nonzero endomorphism on which left and right multiplication have
   the same eigenvalues. A column and a row of the transformed
   function give compatible eigenvectors. [Polynomial
   identities](Proof/ExactPolynomial.lean) extend the real comparison
   through exceptional zeros. The finite series recovers all Hecke
   coefficients and root multiplicities.
6. The two vectors are [automorphic on their own groups](Proof/SliceAut.lean).
   Twist them by determinant powers $-s/2$ and $r/2$. These
   [real](Proof/NormTwistArch.lean) and [finite](Proof/NormTwist.lean) shifts
   agree with the preceding factorizations. Apply the two induction
   hypotheses and [add the isobaric multisets](Proof/ExactSum.lean).
7. [Recover the archimedean multiset](Proof/ExactSpectrum.lean) by equality
   of the Capelli polynomials. Transfer the resulting isobaric object
   and use [output realization](Proof/RealComparison.lean) to get
   a single FC form satisfying both tests.

This route works directly with exact eigenfunctions. It avoids the
stronger [earlier support problem](Proof/SupportComparison.lean), which asks
about more general subquotients and local families.

## Verification record

[The verified comparison](Checks/comparison.log) checked
`GlnChallenge.Draft.corrected` against the exported gln solution. The
checker accepted 107,377 declarations in the local application export
and 2,314,919 in the solution. Its 260 justified holes match the set of
257 declarations in the [dependency trace](Checks/default.log) plus
exactly the three named `Results` theorems. No local proof was justified
as a hole. A separate run on `not_original` accepted 66,889 declarations
without a solution export.

The recorded run used [source snapshot db85ec7](https://github.com/Deicyde/gln-langlands-audit/tree/db85ec73b74d42d8075e7efc4aa7cfdc81bfa726).
The verification machine and the checked-in sources had identical SHA-256
hashes for all four entry points, the 181 proof modules and the original
gln specification.

[Default build and kernel replay](Checks/default.log) cover 184 local
modules. Of 5,041 distinct declarations, Lean replayed all 5,033 eligible
ones. The remaining eight are compiler-generated partial recursion helpers.
Seven generated lemmas occur in both replay groups. The detailed scan
compares their types and values before deduplicating them.

The conditional theorem reports `sorryAx` because 257 upstream declarations
containing a placeholder are reachable through the three hypothesis types.
The proof adds zero such dependencies. As a negative control we removed
only `import Results.All` from a temporary copy of the full entry file and
built it in the default project. The axiom guard rejected `sorryAx`.

The [full project](Full/lakefile.toml) pins the sources for the shared
comparison and `Results.All`. The independent check uses exported proof
terms. The full upstream source build remains untested.

## Reproducing the checks

Start at the repository root with `lake build`. The [local audit](Checks/audit.sh)
scans the compiled dependency graph for local axioms, direct references to
`sorryAx` and use of the upstream proof constants. It compares the
placeholder dependencies in the type of the conditional theorem with those
in its proof. Then it runs Lean kernel replay in two groups, using the
appropriate import visibility for each group.

```sh
.internal/Checks/audit.sh
```

### Statement agreement with Formal Conjectures

The [statement check](Checks/fc-statement.sh) extracts the final definitions
from `Challenge.lean` and, in original mode, the root rule from
`Counterexample.lean`. It uses the FC checkout’s own supporting definitions
on Lean 4.33.1. The equality proof compares the **type** of the FC declaration
using `rfl`. It never uses its proof. The [log](Checks/statement.log) also
records a byte comparison of the Lean 4.34.1 proposition export before
and after the simplification. As a negative control, the check failed
when given the original root rule and the patched FC declaration.

Run the following with a fresh checkout. Each invocation builds only the
FC symmetric-power module and its dependencies.

```sh
git clone --no-checkout https://github.com/Deicyde/formal-conjectures .lake/fc
git -C .lake/fc checkout --detach f4dd59eef29ec975b86425834a13939daf9e9853
(cd .lake/fc && lake exe cache get)
.internal/Checks/fc-statement.sh .lake/fc original
git -C .lake/fc checkout --detach 979ff22a14eab7a3252f8a1a022b07366029f8ea
.internal/Checks/fc-statement.sh .lake/fc corrected
```

### Direct full-source build

```sh
lake -d .internal/Full exe cache get
lake -d .internal/Full build Unconditional
```

[Unconditional.lean](../Unconditional.lean) applies the three actual
theorems to the comparison. `Lean.collectAxioms` checks the resulting proof
transitively. The only allowed axioms are `propext`, `Classical.choice`
and `Quot.sound`. Use the nested project for this file. The default
project has no `Results.All` dependency.

### Independent comparison using the upstream proof export

[Andrew Sutherland’s verification page](https://math.mit.edu/~drew/gln/)
publishes the proof terms exported from `Results.All`. Its
[revision differs from our pin only in the README](https://github.com/constantterm/gln/compare/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474...9924a353b78b2920c20fdf585ae0e302d6206451).
The following route uses that export instead of compiling the 129,496 upstream
modules again. It checks the proof terms independently of source elaboration.

1. [Export](Checks/export.sh) the application from [Unconditional.lean](../Unconditional.lean)
   against the default specification. The script copies the theorem body
   verbatim into an isolated temporary module importing `Conditional`.
   This intermediate export still depends on the upstream placeholders.
2. [Compare](Checks/compare.sh) it with the real upstream export. In
   [verified comparison mode](https://github.com/leanprover/con-leche/blob/b39985264357084714510fb740b6bb1bd41d1e67/ConLeche/Driver/CompareJson.lean),
   con-leche checks the solution, matches the specification holes to
   proved declarations and checks the remaining local proofs. The script
   requires all three upstream results to be justified. It also rejects
   any reported hole under `GlnChallenge`.

These commands use Linux, `zstd`, Lean 4.34.1, [lean4export v4.34.0](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680)
and the con-leche binary shipped with Lean 4.37.0-rc2. The upstream
download is about 12.2 GB compressed and 99.7 GB decompressed.

```sh
git clone --depth 1 --branch v4.34.0 https://github.com/leanprover/lean4export .lake/exporter
(cd .lake/exporter && lake +leanprover/lean4:v4.34.1 build)
LEAN4EXPORT="$PWD/.lake/exporter/.lake/build/bin/lean4export" \
  .internal/Checks/export.sh .lake/Applied.ndjson

curl -fL https://math.mit.edu/~drew/gln/exports/Results-solution.ndjson.zst \
  -o .lake/Results-solution.ndjson.zst
zstd -d .lake/Results-solution.ndjson.zst
elan toolchain install leanprover/lean4:v4.37.0-rc2
JOBS=32 CON_LECHE="$(lean +leanprover/lean4:v4.37.0-rc2 --print-prefix)/bin/con-leche" \
  .internal/Checks/compare.sh .lake/Applied.ndjson .lake/Results-solution.ndjson
```

The [previous audit snapshot](https://github.com/Deicyde/gln-langlands-audit/tree/a8109286b0202b60852338c9b5822f6334a0a35e)
preserves the earlier RH and GRH work and the historical verification logs.
