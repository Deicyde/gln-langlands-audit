/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Symmetric-power functoriality for automorphic eigenforms over ℚ

The challenge is to prove `GlnChallenge.Draft.Corrected` at the end of this file.
For every positive input rank and every symmetric power, a single output
eigenform must satisfy both the finite and archimedean conditions.
The finite condition uses analytic Satake roots on both sides.

## Source

Adapted from `bwangpj/formal-conjectures` at `4eec9b3599e94f916f5cff2c8b8bdbcb3af16cad`,
`FormalConjectures/Langlands/SymmetricPowerFunctoriality.lean`, lines 113–126.
The ten supporting modules from `FormalConjecturesForMathlib/NumberTheory` are
included below so this statement can be checked with Mathlib alone.
The port of `Hecke/HeckePair.lean` to Lean 4.34.1 updates proofs for relative
index, conjugation and cancellation of subgroup actions. The port also uses
current names for the dependent and ordinary conditional rewrite lemmas.
-/

-- AutomorphicForm/BorelJacquet/LieDeriv.lean
@[expose] public section

/-!
# Lie derivatives of smooth functions on `GL n ℝ`

The `C^∞` functions on `GL n ℝ` and the action on them of `𝔤𝔩 n ℝ` and of its
complexification `𝔤𝔩 n ℂ` by left invariant differential operators. This is the analytic
machinery behind condition (c) in the Borel-Jacquet definition of an automorphic form; see
`FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.BorelJacquet` for that definition,
and Borel and Jacquet's Corvallis article, the reference below, for its source.

## Main declarations

All in the namespace `Matrix.GeneralLinearGroup` unless qualified otherwise:

* `AutomorphicForm.LieDerivAux.fderiv_rightDeriv_apply` and `…_sub_comm`: the product rule and
  bracket identity for the operator `F ↦ fun M => fderiv ℝ F M (M * X)` over an abstract
  normed algebra.
* `IsSmoothOnGL` and `smoothGL`: the `C^∞` functions on `GL n ℝ`, as a predicate and as a
  `ℂ`-submodule.
* `expGL` and `lieDerivFun`: the matrix exponential as an element of `GL n ℝ`, and the left
  invariant derivative `(X • φ) y = d/dt φ (y * exp (t • X)) |_{t = 0}`.
* `lieDeriv` and `lieDerivC`: the actions on `smoothGL n` of `𝔤𝔩 n ℝ` and of its
  complexification `𝔤𝔩 n ℂ`, with their bracket identities `lieDeriv_bracket` and
  `lieDerivC_bracket`.

## Implementation notes

Smoothness on `GL n ℝ` is phrased as the existence of a `C^∞` extension to the open set of
invertible matrices (`IsSmoothOnGL`), rather than through a manifold structure: the normed
ring instances on `Matrix n n ℝ` that would give `GL n ℝ` a chart are scoped, and conflict
with the product topology that `GL n ℝ` already carries.

`X ∈ 𝔤𝔩 n ℝ` acts by differentiating along the one-parameter subgroup,
`(X • φ) y = d/dt φ (y * exp (t • X)) |_{t = 0}`; this equals `fderiv ℝ F y (y * X)` for any
`C^∞` extension `F` of `φ` (`lieDerivFun_eq_fderiv`), through which every algebraic property
is proved. The bracket identity is the product rule plus symmetry of the second derivative.

The product rule is proved over an abstract finite-dimensional normed `ℝ`-algebra and
instantiated at `Matrix n n ℝ`. That is forced: Mathlib's norms on `Matrix n n ℝ` are scoped
instances while its topology is global, so instance search cannot assemble
`SeminormedAddCommGroup (Matrix n n ℝ →L[ℝ] ℂ)` for the written-out type even though the
instance term typechecks, and the second-derivative lemmas behind the product rule need that
instance as an argument. Instantiating an abstract lemma supplies its instance arguments
instead of searching for them.

*References:*
- A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, in Automorphic
  Forms, Representations and L-functions (Corvallis), Proc. Sympos. Pure Math. 33, Part 1,
  Amer. Math. Soc. (1979), 189–207; §4.
-/

open scoped ContDiff

/-!
### The product rule, over an abstract normed algebra

In a group of units, left translation is the restriction of a linear map, so the left
invariant vector field with value `X` at `1` has value `M * X` at `M`, and the first-order
operator is `F ↦ fun M => fderiv ℝ F M (M * X)` — no manifold structure needed. This section
proves its product rule and bracket identity over an abstract algebra `A`; see the
implementation notes for why `A` cannot simply be `Matrix n n ℝ`.
-/

namespace AutomorphicForm.LieDerivAux

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A]

/-- Right multiplication by `X`, as a continuous linear map. -/
noncomputable def mulRightL (X : A) : A →L[ℝ] A :=
  LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ X)

@[simp]
lemma mulRightL_apply (X M : A) : mulRightL X M = M * X := by simp [mulRightL]

/-- The product rule for the left invariant derivative `F ↦ fun M => D F M (M * X)`: its
derivative at `y` in the direction `v` picks up the first-order term `D F y (v * X)`, from
differentiating `M ↦ M * X`, and the second-order term `D² F y v (y * X)`. -/
lemma fderiv_rightDeriv_apply {F : A → ℂ} {y : A} (hF : ContDiffAt ℝ ∞ F y) (X v : A) :
    fderiv ℝ (fun M => fderiv ℝ F M (M * X)) y v
      = fderiv ℝ F y (v * X) + fderiv ℝ (fderiv ℝ F) y v (y * X) := by
  have h₁ : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) y) y :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt (fun M : A => M * X) (mulRightL X) y := (mulRightL X).hasFDerivAt
  have h₃ := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := A) (F := ℂ)).hasFDerivAt
    (fderiv ℝ F y, y * X)).comp y (h₁.prodMk h₂)
  have h₄ : HasFDerivAt (fun M : A => fderiv ℝ F M (M * X)) _ y := h₃
  rw [h₄.fderiv]
  simp [IsBoundedBilinearMap.deriv_apply]

/-- The commutator of two left invariant derivatives is the left invariant derivative along
the commutator: the second-order terms cancel by symmetry of the second derivative. -/
lemma fderiv_rightDeriv_sub_comm {F : A → ℂ} {y : A} (hF : ContDiffAt ℝ ∞ F y) (X Y : A) :
    fderiv ℝ (fun M => fderiv ℝ F M (M * Y)) y (y * X)
      - fderiv ℝ (fun M => fderiv ℝ F M (M * X)) y (y * Y)
      = fderiv ℝ F y (y * (X * Y - Y * X)) := by
  have hle : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top
  have hsymm := (hF.isSymmSndFDerivAt hle).eq (y * X) (y * Y)
  rw [fderiv_rightDeriv_apply hF Y (y * X), fderiv_rightDeriv_apply hF X (y * Y),
    show y * (X * Y - Y * X) = y * X * Y - y * Y * X by noncomm_ring, map_sub]
  linear_combination hsymm

end AutomorphicForm.LieDerivAux

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Smooth functions on `GL n ℝ` -/

section Smooth

open scoped Matrix.Norms.Frobenius

/-- `φ : GL n ℝ → ℂ` is `C^∞`: it extends to a `C^∞` function on the open set of invertible
matrices. Stating it this way avoids putting a manifold structure on `GL n ℝ`. -/
def IsSmoothOnGL (φ : GL n ℝ → ℂ) : Prop :=
  ∃ F : Matrix n n ℝ → ℂ, ContDiffOn ℝ ∞ F {M : Matrix n n ℝ | IsUnit M} ∧
    ∀ y : GL n ℝ, F (y : Matrix n n ℝ) = φ y

lemma isSmoothOnGL_const (c : ℂ) : IsSmoothOnGL (fun _ : GL n ℝ => c) :=
  ⟨fun _ => c, contDiffOn_const, fun _ => rfl⟩

lemma IsSmoothOnGL.add {φ ψ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) (hψ : IsSmoothOnGL ψ) :
    IsSmoothOnGL (φ + ψ) := by
  obtain ⟨F, hF, hFφ⟩ := hφ
  obtain ⟨G, hG, hGψ⟩ := hψ
  exact ⟨F + G, ContDiffOn.add hF hG, fun y => by simp [hFφ, hGψ]⟩

lemma IsSmoothOnGL.const_smul {φ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) (c : ℂ) :
    IsSmoothOnGL (c • φ) := by
  obtain ⟨F, hF, hFφ⟩ := hφ
  exact ⟨c • F, ContDiffOn.const_smul c hF, fun y => by simp [hFφ]⟩

/-- The invertible matrices are an open set: they are the nonvanishing locus of `det`. -/
lemma isOpen_setOf_isUnit : IsOpen {M : Matrix n n ℝ | IsUnit M} := by
  have h : {M : Matrix n n ℝ | IsUnit M}
      = (fun M : Matrix n n ℝ => M.det) ⁻¹' {x : ℝ | x ≠ 0} := by
    ext M
    simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [h]
  exact isOpen_ne.preimage (by fun_prop)

lemma isUnit_coe (y : GL n ℝ) : IsUnit (y : Matrix n n ℝ) := ⟨y, rfl⟩

/-- A choice of `C^∞` extension of `φ` to the invertible matrices, when one exists. Only its
germ at each invertible matrix matters, by `fderiv_extendGL_eq`. -/
noncomputable def extendGL (φ : GL n ℝ → ℂ) : Matrix n n ℝ → ℂ :=
  haveI := Classical.propDecidable (IsSmoothOnGL φ)
  if h : IsSmoothOnGL φ then h.choose else 0

lemma contDiffOn_extendGL {φ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) :
    ContDiffOn ℝ ∞ (extendGL φ) {M : Matrix n n ℝ | IsUnit M} := by
  rw [extendGL, dite_eq_left hφ]
  exact hφ.choose_spec.1

@[simp]
lemma extendGL_coe {φ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) (y : GL n ℝ) :
    extendGL φ (y : Matrix n n ℝ) = φ y := by
  rw [extendGL, dite_eq_left hφ]
  exact hφ.choose_spec.2 y

lemma contDiffAt_extendGL {φ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) (y : GL n ℝ) :
    ContDiffAt ℝ ∞ (extendGL φ) (y : Matrix n n ℝ) :=
  (contDiffOn_extendGL hφ).contDiffAt (isOpen_setOf_isUnit.mem_nhds (isUnit_coe y))

/-- The derivative of the chosen extension at an invertible matrix does not depend on the
choice: any two extensions of `φ` agree on the open set of invertible matrices. -/
lemma fderiv_extendGL_eq {φ : GL n ℝ → ℂ} {F : Matrix n n ℝ → ℂ} (hφ : IsSmoothOnGL φ)
    (hF : ∀ y : GL n ℝ, F (y : Matrix n n ℝ) = φ y) (y : GL n ℝ) :
    fderiv ℝ (extendGL φ) (y : Matrix n n ℝ) = fderiv ℝ F (y : Matrix n n ℝ) := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [isOpen_setOf_isUnit.mem_nhds (isUnit_coe y)] with M hM
  obtain ⟨u, rfl⟩ := hM
  rw [extendGL_coe hφ, hF]

/-!
#### Left invariant derivatives

`(X • φ) y = d/dt φ (y * exp (t • X)) |_{t = 0}`, proved equal to the directional derivative
`fderiv ℝ F y (y * X)` of any smooth extension `F` (`lieDerivFun_eq_fderiv`), which is the
form all its properties are established in.
-/

/-- The exponential of a matrix, as an element of `GL n ℝ`: `exp X` is invertible with
inverse `exp (-X)`. -/
noncomputable def expGL (X : Matrix n n ℝ) : GL n ℝ := (NormedSpace.isUnit_exp X).unit

@[simp]
lemma coe_expGL (X : Matrix n n ℝ) : (expGL X : Matrix n n ℝ) = NormedSpace.exp X :=
  (NormedSpace.isUnit_exp X).unit_spec

@[simp]
lemma expGL_zero : expGL (0 : Matrix n n ℝ) = 1 := Units.ext (by simp)

/-- The left invariant derivative of `φ` along `X`: differentiate `φ` along the one-parameter
subgroup `t ↦ exp (t • X)` acting on the right,

`(X • φ) y = d/dt φ (y * exp (t • X)) |_{t = 0}`.

This is the derivative that condition (c) of the definition of an automorphic form is about:
the left invariant vector field with value `X` at `1` has value `y * X` at `y`, and
`lieDerivFun_eq_fderiv` identifies the two descriptions for `C^∞` functions. -/
noncomputable def lieDerivFun (X : Matrix n n ℝ) (φ : GL n ℝ → ℂ) (y : GL n ℝ) : ℂ :=
  deriv (fun t : ℝ => φ (y * expGL (t • X))) 0

/-- Differentiating along the one-parameter subgroup computes the derivative of any smooth
extension in the direction `y * X`. -/
lemma hasDerivAt_lieDerivFun {φ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) (X : Matrix n n ℝ)
    (y : GL n ℝ) :
    HasDerivAt (fun t : ℝ => φ (y * expGL (t • X)))
      (fderiv ℝ (extendGL φ) (y : Matrix n n ℝ) ((y : Matrix n n ℝ) * X)) 0 := by
  -- The instance arguments on `Matrix n n ℝ` are deliberately never written out here: see the
  -- implementation notes. Every one of them arrives by unification from a Mathlib lemma.
  have hexp := (hasDerivAt_exp_smul_const X (0 : ℝ)).const_mul (y : Matrix n n ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hexp
  have hfun : (fun t : ℝ => φ (y * expGL (t • X)))
      = fun t : ℝ => extendGL φ ((y : Matrix n n ℝ) * NormedSpace.exp (t • X)) := by
    funext t
    rw [← extendGL_coe hφ (y * expGL (t • X))]
    simp
  rw [hfun]
  exact HasFDerivAt.comp_hasDerivAt_of_eq
    (hl := ((contDiffAt_extendGL hφ y).differentiableAt (by simp)).hasFDerivAt)
    (hf := hexp) (hy := by simp)

/-- The one-parameter-subgroup description of the left invariant derivative agrees with the
directional-derivative one. Every algebraic property below is proved through this bridge. -/
lemma lieDerivFun_eq_fderiv {φ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) (X : Matrix n n ℝ)
    (y : GL n ℝ) :
    lieDerivFun X φ y
      = fderiv ℝ (extendGL φ) (y : Matrix n n ℝ) ((y : Matrix n n ℝ) * X) :=
  (hasDerivAt_lieDerivFun hφ X y).deriv

lemma IsSmoothOnGL.lieDerivFun {φ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) (X : Matrix n n ℝ) :
    IsSmoothOnGL (lieDerivFun X φ) := by
  refine ⟨fun M => fderiv ℝ (extendGL φ) M (M * X), fun M hM => ?_,
    fun y => (lieDerivFun_eq_fderiv hφ X y).symm⟩
  have h : ContDiffAt ℝ ∞ (extendGL φ) M :=
    (contDiffOn_extendGL hφ).contDiffAt (isOpen_setOf_isUnit.mem_nhds hM)
  exact (((h.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_id.mul contDiffAt_const))).contDiffWithinAt

/-- The `ℂ`-submodule of `C^∞` functions on `GL n ℝ`, which is what the Lie algebra and hence
the universal enveloping algebra acts on. -/
def smoothGL (n : Type*) [Fintype n] [DecidableEq n] : Submodule ℂ (GL n ℝ → ℂ) where
  carrier := {φ | IsSmoothOnGL φ}
  zero_mem' := isSmoothOnGL_const 0
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' c _ hφ := hφ.const_smul c

@[simp]
lemma mem_smoothGL {φ : GL n ℝ → ℂ} : φ ∈ smoothGL n ↔ IsSmoothOnGL φ := Iff.rfl

lemma lieDerivFun_add {φ ψ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) (hψ : IsSmoothOnGL ψ)
    (X : Matrix n n ℝ) : lieDerivFun X (φ + ψ) = lieDerivFun X φ + lieDerivFun X ψ := by
  funext y
  have hadd : fderiv ℝ (extendGL φ + extendGL ψ) (y : Matrix n n ℝ)
      = fderiv ℝ (extendGL φ) (y : Matrix n n ℝ) + fderiv ℝ (extendGL ψ) (y : Matrix n n ℝ) :=
    ((((contDiffAt_extendGL hφ y).differentiableAt (by simp)).hasFDerivAt).add
      (((contDiffAt_extendGL hψ y).differentiableAt (by simp)).hasFDerivAt)).fderiv
  rw [lieDerivFun_eq_fderiv (hφ.add hψ), fderiv_extendGL_eq (hφ.add hψ)
    (F := extendGL φ + extendGL ψ)
    (fun z => by simp [extendGL_coe hφ, extendGL_coe hψ]) y, hadd]
  simp [lieDerivFun_eq_fderiv hφ, lieDerivFun_eq_fderiv hψ]

lemma lieDerivFun_const_smul {φ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) (c : ℂ)
    (X : Matrix n n ℝ) : lieDerivFun X (c • φ) = c • lieDerivFun X φ := by
  funext y
  have hsmul : fderiv ℝ (c • extendGL φ) (y : Matrix n n ℝ)
      = c • fderiv ℝ (extendGL φ) (y : Matrix n n ℝ) :=
    ((((contDiffAt_extendGL hφ y).differentiableAt (by simp)).hasFDerivAt).const_smul c).fderiv
  rw [lieDerivFun_eq_fderiv (hφ.const_smul c), fderiv_extendGL_eq (hφ.const_smul c)
    (F := c • extendGL φ) (fun z => by simp [extendGL_coe hφ]) y, hsmul]
  simp [lieDerivFun_eq_fderiv hφ]

@[simp]
lemma lieDerivFun_zero_left (φ : GL n ℝ → ℂ) : lieDerivFun 0 φ = 0 := by
  funext y; simp [lieDerivFun]

lemma lieDerivFun_add_left {φ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) (X X' : Matrix n n ℝ) :
    lieDerivFun (X + X') φ = lieDerivFun X φ + lieDerivFun X' φ := by
  funext y
  simp [lieDerivFun_eq_fderiv hφ, mul_add]

lemma lieDerivFun_smul_left {φ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) (r : ℝ) (X : Matrix n n ℝ) :
    lieDerivFun (r • X) φ = r • lieDerivFun X φ := by
  funext y
  simp [lieDerivFun_eq_fderiv hφ]

lemma lieDerivFun_const (X : Matrix n n ℝ) (c : ℂ) :
    lieDerivFun X (fun _ : GL n ℝ => c) = 0 := by
  funext y
  simp [lieDerivFun]

/-- The left invariant derivative along `X` as a `ℂ`-linear endomorphism of the `C^∞`
functions on `GL n ℝ`. -/
noncomputable def lieDeriv (X : Matrix n n ℝ) : smoothGL n →ₗ[ℂ] smoothGL n where
  toFun φ := ⟨lieDerivFun X (φ : GL n ℝ → ℂ), φ.2.lieDerivFun X⟩
  map_add' φ ψ := Subtype.ext (by simpa using lieDerivFun_add φ.2 ψ.2 X)
  map_smul' c φ := Subtype.ext (by simpa using lieDerivFun_const_smul φ.2 c X)

@[simp]
lemma coe_lieDeriv (X : Matrix n n ℝ) (φ : smoothGL n) :
    (lieDeriv X φ : GL n ℝ → ℂ) = lieDerivFun X (φ : GL n ℝ → ℂ) := rfl

/-- The commutator of two left invariant derivatives is the left invariant derivative along the
commutator of the directions. This is the bracket identity that makes `lieDeriv` a Lie algebra
homomorphism; the second-order terms cancel by symmetry of the second derivative. -/
lemma lieDerivFun_bracket {φ : GL n ℝ → ℂ} (hφ : IsSmoothOnGL φ) (X Y : Matrix n n ℝ) :
    lieDerivFun (X * Y - Y * X) φ
      = lieDerivFun X (lieDerivFun Y φ) - lieDerivFun Y (lieDerivFun X φ) := by
  funext y
  have hY : fderiv ℝ (extendGL (lieDerivFun Y φ)) (y : Matrix n n ℝ)
      = fderiv ℝ (fun M => fderiv ℝ (extendGL φ) M (M * Y)) (y : Matrix n n ℝ) :=
    fderiv_extendGL_eq (hφ.lieDerivFun Y) (fun z => (lieDerivFun_eq_fderiv hφ Y z).symm) y
  have hX : fderiv ℝ (extendGL (lieDerivFun X φ)) (y : Matrix n n ℝ)
      = fderiv ℝ (fun M => fderiv ℝ (extendGL φ) M (M * X)) (y : Matrix n n ℝ) :=
    fderiv_extendGL_eq (hφ.lieDerivFun X) (fun z => (lieDerivFun_eq_fderiv hφ X z).symm) y
  rw [Pi.sub_apply, lieDerivFun_eq_fderiv hφ (X * Y - Y * X) y,
    lieDerivFun_eq_fderiv (hφ.lieDerivFun Y) X y, lieDerivFun_eq_fderiv (hφ.lieDerivFun X) Y y,
    hX, hY]
  exact (AutomorphicForm.LieDerivAux.fderiv_rightDeriv_sub_comm
    (contDiffAt_extendGL hφ y) X Y).symm

lemma lieDeriv_bracket (X Y : Matrix n n ℝ) :
    lieDeriv (X * Y - Y * X) = lieDeriv X * lieDeriv Y - lieDeriv Y * lieDeriv X := by
  refine LinearMap.ext fun φ => Subtype.ext ?_
  simpa using lieDerivFun_bracket φ.2 X Y

@[simp]
lemma lieDeriv_zero : lieDeriv (0 : Matrix n n ℝ) = 0 :=
  LinearMap.ext fun φ => Subtype.ext (by simp)

lemma lieDeriv_add (X X' : Matrix n n ℝ) : lieDeriv (X + X') = lieDeriv X + lieDeriv X' :=
  LinearMap.ext fun φ => Subtype.ext (by simpa using lieDerivFun_add_left φ.2 X X')

lemma lieDeriv_real_smul (r : ℝ) (X : Matrix n n ℝ) :
    lieDeriv (r • X) = (r : ℂ) • lieDeriv X :=
  LinearMap.ext fun φ => Subtype.ext (by simpa using lieDerivFun_smul_left φ.2 r X)

lemma lieDeriv_neg (X : Matrix n n ℝ) : lieDeriv (-X) = -lieDeriv X := by
  rw [show -X = (-1 : ℝ) • X by simp, lieDeriv_real_smul]
  push_cast
  module

lemma lieDeriv_sub (X X' : Matrix n n ℝ) : lieDeriv (X - X') = lieDeriv X - lieDeriv X' := by
  rw [sub_eq_add_neg, lieDeriv_add, lieDeriv_neg]
  abel

/-!
#### Complexification

`𝔤𝔩 n ℂ = 𝔤𝔩 n ℝ ⊗ ℂ` acts by `X + i Y ↦ lieDeriv X + i • lieDeriv Y`. Since the entrywise
real and imaginary parts turn complex matrix multiplication into the expected pair of real
products, the bracket identity over `ℝ` gives the bracket identity over `ℂ`.
-/

section
omit [Fintype n] [DecidableEq n]

lemma map_re_add (Z W : Matrix n n ℂ) :
    (Z + W).map Complex.re = Z.map Complex.re + W.map Complex.re :=
  Matrix.map_add _ Complex.add_re Z W

lemma map_im_add (Z W : Matrix n n ℂ) :
    (Z + W).map Complex.im = Z.map Complex.im + W.map Complex.im :=
  Matrix.map_add _ Complex.add_im Z W

lemma map_re_sub (Z W : Matrix n n ℂ) :
    (Z - W).map Complex.re = Z.map Complex.re - W.map Complex.re :=
  Matrix.map_sub _ Complex.sub_re Z W

lemma map_im_sub (Z W : Matrix n n ℂ) :
    (Z - W).map Complex.im = Z.map Complex.im - W.map Complex.im :=
  Matrix.map_sub _ Complex.sub_im Z W

lemma map_re_smul (c : ℂ) (Z : Matrix n n ℂ) :
    (c • Z).map Complex.re = c.re • Z.map Complex.re - c.im • Z.map Complex.im := by
  ext i j; simp [Complex.mul_re]

lemma map_im_smul (c : ℂ) (Z : Matrix n n ℂ) :
    (c • Z).map Complex.im = c.re • Z.map Complex.im + c.im • Z.map Complex.re := by
  ext i j; simp [Complex.mul_im]

end

section
omit [DecidableEq n]

lemma map_re_mul (Z W : Matrix n n ℂ) :
    (Z * W).map Complex.re
      = Z.map Complex.re * W.map Complex.re - Z.map Complex.im * W.map Complex.im := by
  ext i j
  simp [Matrix.mul_apply, Complex.mul_re, Finset.sum_sub_distrib]

lemma map_im_mul (Z W : Matrix n n ℂ) :
    (Z * W).map Complex.im
      = Z.map Complex.re * W.map Complex.im + Z.map Complex.im * W.map Complex.re := by
  ext i j
  simp [Matrix.mul_apply, Complex.mul_im, Finset.sum_add_distrib]

/-- The real part of a complex commutator, arranged as a difference of two real commutators. -/
lemma map_re_bracket (Z W : Matrix n n ℂ) :
    (Z * W - W * Z).map Complex.re
      = (Z.map Complex.re * W.map Complex.re - W.map Complex.re * Z.map Complex.re)
        - (Z.map Complex.im * W.map Complex.im - W.map Complex.im * Z.map Complex.im) := by
  rw [map_re_sub, map_re_mul, map_re_mul]
  abel

/-- The imaginary part of a complex commutator, arranged as a sum of two real commutators. -/
lemma map_im_bracket (Z W : Matrix n n ℂ) :
    (Z * W - W * Z).map Complex.im
      = (Z.map Complex.re * W.map Complex.im - W.map Complex.im * Z.map Complex.re)
        + (Z.map Complex.im * W.map Complex.re - W.map Complex.re * Z.map Complex.im) := by
  rw [map_im_sub, map_im_mul, map_im_mul]
  abel

end

/-- The action of the complexified Lie algebra `𝔤𝔩 n ℂ` of `GL n ℝ` on the `C^∞` functions:
`X + i Y` acts as `lieDeriv X + i • lieDeriv Y`. -/
noncomputable def lieDerivC (Z : Matrix n n ℂ) : Module.End ℂ (smoothGL n) :=
  lieDeriv (Z.map Complex.re) + Complex.I • lieDeriv (Z.map Complex.im)

lemma lieDerivC_add (Z W : Matrix n n ℂ) : lieDerivC (Z + W) = lieDerivC Z + lieDerivC W := by
  simp only [lieDerivC, map_re_add, map_im_add, lieDeriv_add, smul_add]
  abel

lemma lieDerivC_smul (c : ℂ) (Z : Matrix n n ℂ) : lieDerivC (c • Z) = c • lieDerivC Z := by
  have key : ∀ (a b : ℝ) (W : Matrix n n ℂ),
      lieDerivC (((a : ℂ) + (b : ℂ) * Complex.I) • W)
        = ((a : ℂ) + (b : ℂ) * Complex.I) • lieDerivC W := by
    intro a b W
    simp only [lieDerivC, map_re_smul, map_im_smul, lieDeriv_sub, lieDeriv_add,
      lieDeriv_real_smul, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    match_scalars
    all_goals ring_nf
    all_goals (try simp only [Complex.I_sq])
    all_goals ring
  simpa [Complex.re_add_im] using key c.re c.im Z

lemma lieDerivC_bracket (Z W : Matrix n n ℂ) :
    lieDerivC (Z * W - W * Z) = lieDerivC Z * lieDerivC W - lieDerivC W * lieDerivC Z := by
  -- The two commutators have to be assembled before `lieDeriv_sub` is allowed near them,
  -- or it splits `lieDeriv (A * C - C * A)` and the bracket identity no longer applies.
  simp only [lieDerivC]
  rw [map_re_bracket, map_im_bracket, lieDeriv_sub, lieDeriv_add]
  simp only [lieDeriv_bracket, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_add]
  match_scalars
  all_goals ring_nf
  all_goals (try simp only [Complex.I_sq])
  all_goals ring

end Smooth

end Matrix.GeneralLinearGroup

end

-- AutomorphicForm/BorelJacquet/CenterAction.lean
@[expose] public section

/-!
# The enveloping algebra of `𝔤𝔩 n ℂ`, its centre, and their action

The universal enveloping algebra `U(𝔤𝔩 n ℂ)` of the complexified Lie algebra of `GL n ℝ` and
the action of its centre on the complex-valued `C^∞` functions on `GL n ℝ` by left invariant
differential operators. This is the action that condition (c) in the Borel-Jacquet definition
of an automorphic form refers to; see
`FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.BorelJacquet` for that definition,
and Borel and Jacquet's Corvallis article, the reference below, for its source.

## Main declarations

All in the namespace `Matrix.GeneralLinearGroup`:

* `universalEnveloping` and `centerUniversalEnveloping`: `U(𝔤𝔩 n ℂ)` and its centre.
* `lieDerivHom`, `envelopingAction`, `centerAction`: the action of `𝔤𝔩 n ℂ` on `smoothGL n`
  as a homomorphism of Lie algebras, its extension to `U(𝔤𝔩 n ℂ)` by the universal property,
  and the restriction to the centre, which also makes `smoothGL n` a module over the centre.
* `constantsCharacter`: the character by which the centre acts on the line of constant
  functions; its kernel is an ideal of finite codimension annihilating the constants, which
  gives condition (c) for constant automorphic forms.

*References:*
- A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, in Automorphic
  Forms, Representations and L-functions (Corvallis), Proc. Sympos. Pure Math. 33, Part 1,
  Amer. Math. Soc. (1979), 189–207; §4.
-/

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

-- `Matrix n n ℂ` is a Lie ring under the commutator; Mathlib keeps this instance local, since
-- it competes with the bracket of a Lie algebra given abstractly.
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The universal enveloping algebra `U(𝔤𝔩 n ℂ)` of the complexified Lie algebra of `GL n ℝ`.
The complexification of `𝔤𝔩 n ℝ` is `𝔤𝔩 n ℂ = Matrix n n ℂ` with its commutator bracket.

This abbreviation records the choice of `LieRing.ofAssociativeRing` as the bracket, so that
downstream files can name the algebra without re-enabling that local instance. -/
abbrev universalEnveloping (n : Type*) [Fintype n] [DecidableEq n] : Type _ :=
  UniversalEnvelopingAlgebra ℂ (Matrix n n ℂ)

/-- The centre of the universal enveloping algebra of the complexified Lie algebra of `GL n ℝ`.
This is the algebra acting in condition (c) in the definition of an automorphic form. -/
abbrev centerUniversalEnveloping (n : Type*) [Fintype n] [DecidableEq n] :
    Subalgebra ℂ (universalEnveloping n) :=
  Subalgebra.center ℂ (universalEnveloping n)

/-- The action of `𝔤𝔩 n ℂ` on the `C^∞` functions on `GL n ℝ` by left invariant differential
operators, as a homomorphism of `ℂ`-Lie algebras. -/
noncomputable def lieDerivHom : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ (smoothGL n) where
  toFun := lieDerivC
  map_add' := lieDerivC_add
  map_smul' := lieDerivC_smul
  map_lie' {Z W} := by simpa [Ring.lie_def] using lieDerivC_bracket Z W

/-- The action of the universal enveloping algebra `U(𝔤𝔩 n ℂ)` on the `C^∞` functions on
`GL n ℝ`, obtained from `lieDerivHom` by the universal property. A monomial `X₁ ⋯ Xₖ` acts as
the composite of the corresponding left invariant derivatives. -/
noncomputable def envelopingAction :
    universalEnveloping n →ₐ[ℂ] Module.End ℂ (smoothGL n) :=
  UniversalEnvelopingAlgebra.lift ℂ lieDerivHom

/-- The centre of the universal enveloping algebra acting on the `C^∞` functions on `GL n ℝ`.
Restricting `envelopingAction` to the centre, this is the action condition (c) in the definition
of an automorphic form refers to. -/
noncomputable def centerAction :
    ↥(centerUniversalEnveloping n) →ₐ[ℂ] Module.End ℂ (smoothGL n) :=
  envelopingAction.comp (centerUniversalEnveloping n).val

/-- The `C^∞` functions on `GL n ℝ` as a module over the centre of the universal enveloping
algebra, via left invariant differential operators. -/
noncomputable instance instModuleCenterSmoothGL :
    Module ↥(centerUniversalEnveloping n) (smoothGL n) :=
  Module.compHom (smoothGL n) (centerAction (n := n)).toRingHom

lemma centerAction_smul (z : ↥(centerUniversalEnveloping n)) (φ : smoothGL n) :
    z • φ = centerAction z φ := rfl

instance : SMulCommClass ↥(centerUniversalEnveloping n) ℂ (smoothGL n) where
  smul_comm z c φ := by rw [centerAction_smul, centerAction_smul, map_smul]

instance : IsScalarTower ℂ ↥(centerUniversalEnveloping n) (smoothGL n) where
  smul_assoc c z φ := by
    rw [centerAction_smul, centerAction_smul, map_smul, LinearMap.smul_apply]

/-!
### Constant functions span an invariant line

Left invariant derivatives kill constants, so the enveloping algebra maps the line of constant
functions to itself, through the character `constantsCharacter`; its kernel is an ideal of
finite codimension annihilating the constants.
-/

variable (n) in
/-- The constant function `1` as an element of `smoothGL n`; the constant functions are the
line it spans. -/
def oneSmoothGL : smoothGL n := ⟨fun _ => 1, isSmoothOnGL_const 1⟩

/-- An element of the line of constant functions is determined by its value at `1`. -/
lemma eq_smul_oneSmoothGL_of_mem_span {φ : smoothGL n} (hφ : φ ∈ (ℂ ∙ oneSmoothGL n)) :
    φ = (φ : GL n ℝ → ℂ) 1 • oneSmoothGL n := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hφ
  simp [oneSmoothGL]

/-- Left invariant differential operators map the constant functions to constant functions:
the generators `lieDerivC X` kill them. -/
lemma envelopingAction_mem_span_oneSmoothGL (u : universalEnveloping n) :
    ∀ φ ∈ (ℂ ∙ oneSmoothGL n), envelopingAction u φ ∈ (ℂ ∙ oneSmoothGL n) := by
  have hsurj : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ (Matrix n n ℂ)) :=
    RingCon.mkₐ_surjective _
  obtain ⟨t, rfl⟩ := hsurj u
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    exact fun φ hφ => by simpa [Module.algebraMap_end_apply] using Submodule.smul_mem _ c hφ
  | ι X =>
    intro φ hφ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hφ
    have hone : lieDerivC X (oneSmoothGL n) = 0 := by
      simp [lieDerivC, show ∀ Y, lieDeriv Y (oneSmoothGL n) = 0 from fun Y =>
        Subtype.ext (by simpa [oneSmoothGL] using lieDerivFun_const Y 1)]
    simp [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply',
      show lieDerivHom X = lieDerivC X from rfl, hone]
  | mul a b ha hb =>
    exact fun φ hφ => by simpa [Module.End.mul_apply] using ha _ (hb _ hφ)
  | add a b ha hb =>
    exact fun φ hφ => by simpa using Submodule.add_mem _ (ha _ hφ) (hb _ hφ)

lemma smul_oneSmoothGL_mem_span (z : ↥(centerUniversalEnveloping n)) :
    z • oneSmoothGL n ∈ (ℂ ∙ oneSmoothGL n) := by
  rw [centerAction_smul]
  exact envelopingAction_mem_span_oneSmoothGL (z : universalEnveloping n) _
    (Submodule.mem_span_singleton_self _)

variable (n) in
/-- The character by which the centre of the enveloping algebra acts on the constant
functions: `z • 1 = constantsCharacter n z • 1`. Its kernel is an ideal of finite codimension
annihilating the constants, which gives condition (c) for constant automorphic forms. -/
noncomputable def constantsCharacter : ↥(centerUniversalEnveloping n) →ₐ[ℂ] ℂ where
  toFun z := ((z • oneSmoothGL n : smoothGL n) : GL n ℝ → ℂ) 1
  map_one' := by rw [one_smul]; simp [oneSmoothGL]
  map_mul' z w := by
    rw [mul_smul, eq_smul_oneSmoothGL_of_mem_span (smul_oneSmoothGL_mem_span w),
      smul_comm z, Submodule.coe_smul, Pi.smul_apply]
    simp [oneSmoothGL, mul_comm]
  map_zero' := by rw [zero_smul]; simp
  map_add' z w := by rw [add_smul]; simp
  commutes' c := by
    rw [algebraMap_smul, Submodule.coe_smul, Pi.smul_apply]
    simp [oneSmoothGL]

end Matrix.GeneralLinearGroup

end

-- AutomorphicForm/BorelJacquet/Subgroups.lean
@[expose] public section

/-!
# The subgroups in the Borel-Jacquet definition of an automorphic form

The subgroups of `G(𝔸) = G(𝔸_f) × G(ℝ)`, for `G = GL n / ℚ`, that the Borel-Jacquet
definition of an automorphic form quantifies over; see
`FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.BorelJacquet` for that definition,
and Borel and Jacquet's Corvallis article, the reference below, for its source.

## Main declarations

All in the namespace `Matrix.GeneralLinearGroup`:

* `diagonalEmbedding` and `ratDiagonal`: the diagonal copy of the rational points
  `Γ = G(ℚ) = GL n ℚ` in `G(𝔸_f) × G(ℝ)`, the subgroup of condition (a).
* `orthogonalSubgroup`: the orthogonal group `K = O n ℝ` inside `GL n ℝ`, the maximal compact
  subgroup of condition (b2) — mathlib's `Matrix.orthogonalGroup n ℝ`, a submonoid of
  `Matrix n n ℝ`, transported along the coercion to a subgroup of `GL n ℝ`.
* `integralAdeles` and `integralAdelicSubgroup`: the integral adeles `Ẑ` and the compact open
  subgroup `GL n Ẑ` of `G(𝔸_f)` (`isOpen_integralAdelicSubgroup`,
  `isCompact_integralAdelicSubgroup`), which witnesses condition (b1) for constant automorphic
  forms.

## Implementation notes

Compactness of `orthogonalSubgroup n` and its maximality (Cartan-Iwasawa-Malcev, which also
makes it unique up to conjugacy) are asserted in its docstring but not formalised; of
compactness, the boundedness half is proved (`abs_coe_le_one_of_mem_orthogonalSubgroup`).

*References:*
- A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, in Automorphic
  Forms, Representations and L-functions (Corvallis), Proc. Sympos. Pure Math. 33, Part 1,
  Amer. Math. Soc. (1979), 189–207; §4.
-/

namespace Matrix.GeneralLinearGroup

open scoped IsDedekindDomain.FiniteAdeleRing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The subgroups `Γ = G(ℚ)` and `K = O n ℝ`: conditions (a) and (b2) -/

variable (n) in
/-- The diagonal embedding of the rational points `G(ℚ) = GL n ℚ` into
`G(𝔸_f) × G(ℝ) = GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ`, through the inclusions of `ℚ` into the finite
adeles and into `ℝ`. -/
noncomputable def diagonalEmbedding : GL n ℚ →* GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ :=
  (map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ])).prod (map (algebraMap ℚ ℝ))

variable (n) in
/-- The subgroup `Γ = G(ℚ)` of `G(𝔸_f) × G(ℝ)`: the range of the diagonal embedding of
`GL n ℚ`. Condition (a) for an automorphic form is left invariance under this subgroup. -/
noncomputable def ratDiagonal : Subgroup (GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ) :=
  (diagonalEmbedding n).range

/-- The orthogonal group `O n ℝ` as a subgroup of `GL n ℝ`: the units of `Matrix n n ℝ` whose
underlying matrix lies in mathlib's `Matrix.orthogonalGroup n ℝ`, the submonoid of matrices
whose transpose is their inverse. This is the maximal compact subgroup of `GL n ℝ` — up to
conjugacy the only one, by the Cartan-Iwasawa-Malcev theorem — and it is the `K` of the pair
`(G, K)` in the definition of an automorphic form for `GL n`.

Mathlib's `Matrix.orthogonalGroup n ℝ` is a `Submonoid (Matrix n n ℝ)`; what the definition of
an automorphic form needs is a `Subgroup (GL n ℝ)`, so we transport it along the coercion
`GL n ℝ → Matrix n n ℝ` rather than restate the orthogonality condition. -/
def orthogonalSubgroup (n : Type*) [Fintype n] [DecidableEq n] : Subgroup (GL n ℝ) where
  carrier := {y | (y : Matrix n n ℝ) ∈ Matrix.orthogonalGroup n ℝ}
  one_mem' := by simp [Matrix.mem_orthogonalGroup_iff]
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at ha hb ⊢
    exact mul_mem ha hb
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Matrix.mem_orthogonalGroup_iff] at ha ⊢
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_eq_right_inv ha,
      Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' n ℝ).mp ((Matrix.mem_orthogonalGroup_iff n ℝ).mpr ha)

lemma mem_orthogonalSubgroup {y : GL n ℝ} :
    y ∈ orthogonalSubgroup n ↔ (y : Matrix n n ℝ) ∈ Matrix.orthogonalGroup n ℝ :=
  Set.mem_ofPred_eq ▸ Iff.rfl

@[simp]
lemma mem_orthogonalSubgroup_iff_mul_transpose {y : GL n ℝ} :
    y ∈ orthogonalSubgroup n ↔ (y : Matrix n n ℝ) * (y : Matrix n n ℝ)ᵀ = 1 :=
  mem_orthogonalSubgroup.trans (Matrix.mem_orthogonalGroup_iff n ℝ)

lemma mem_orthogonalSubgroup_iff_transpose_eq_coe_inv {y : GL n ℝ} :
    y ∈ orthogonalSubgroup n ↔ (y : Matrix n n ℝ)ᵀ = (↑y⁻¹ : Matrix n n ℝ) := by
  rw [mem_orthogonalSubgroup_iff_mul_transpose]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← Matrix.inv_eq_right_inv h, Matrix.GeneralLinearGroup.coe_inv]
  · rw [h]; exact y.mul_inv

/-- The entries of an orthogonal matrix are bounded by `1`: each row is a unit vector. This is
the boundedness half of the compactness of `orthogonalSubgroup n`; see the implementation notes
on what is and is not formalised about that. -/
lemma abs_coe_le_one_of_mem_orthogonalSubgroup {y : GL n ℝ} (hy : y ∈ orthogonalSubgroup n)
    (i j : n) : |(y : Matrix n n ℝ) i j| ≤ 1 := by
  set M := (y : Matrix n n ℝ) with hM
  have hd : ∑ k, M i k * M i k = 1 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun A => A i i)
      (mem_orthogonalSubgroup_iff_mul_transpose.mp hy)
  exact abs_le_one_iff_mul_self_le_one.mpr (hd ▸ Finset.single_le_sum
    (f := fun k => M i k * M i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j))

/-! ### The compact open subgroup `GL n Ẑ`: condition (b1) -/

section IntegralSubgroup

open IsDedekindDomain RestrictedProduct

/-- The `v`-adic integers of `ℚ` are compact: they are homeomorphic to `ℤ_[p]` for the
corresponding prime `p`. -/
instance (v : HeightOneSpectrum ℤ) : CompactSpace (v.adicCompletionIntegers ℚ) := by
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let _ : Algebra ℤ ↥(v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv
    v).toHomeomorph.symm.compactSpace

instance : T2Space 𝔸ᶠ[ℤ, ℚ] :=
  inferInstanceAs (T2Space (Πʳ v : HeightOneSpectrum ℤ,
    [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]))

/-- The integral adeles `Ẑ = ∏ᵥ ℤᵥ` as a subring of the finite adeles of `ℚ`: the adeles that
are integral at every place. -/
def integralAdeles : Subring 𝔸ᶠ[ℤ, ℚ] where
  carrier := {x | ∀ v, x v ∈ v.adicCompletionIntegers ℚ}
  one_mem' _v := one_mem _
  mul_mem' hx hy v := mul_mem (hx v) (hy v)
  zero_mem' _v := zero_mem _
  add_mem' hx hy v := add_mem (hx v) (hy v)
  neg_mem' hx v := neg_mem (hx v)

lemma isOpen_integralAdeles : IsOpen (integralAdeles : Set 𝔸ᶠ[ℤ, ℚ]) :=
  RestrictedProduct.isOpen_forall_mem fun _ => Valued.isOpen_valuationSubring _

lemma isCompact_integralAdeles : IsCompact (integralAdeles : Set 𝔸ᶠ[ℤ, ℚ]) := by
  have h : (integralAdeles : Set 𝔸ᶠ[ℤ, ℚ])
      = Set.range (structureMap (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
          (fun v => v.adicCompletionIntegers ℚ) Filter.cofinite) := by
    rw [range_structureMap]
    rfl
  rw [h, ← Set.image_univ]
  exact (CompactSpace.isCompact_univ
    (X := Π v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ)).image
    isEmbedding_structureMap.continuous

variable (n) in
/-- `GL n Ẑ` inside `GL n 𝔸ᶠ[ℤ, ℚ]`: the matrices whose entries, and whose inverse's entries,
are integral adeles. It is a compact open subgroup of `G(𝔸_f)`
(`isOpen_integralAdelicSubgroup`, `isCompact_integralAdelicSubgroup`), as condition (b1)
requires. -/
def integralAdelicSubgroup : Subgroup (GL n 𝔸ᶠ[ℤ, ℚ]) where
  carrier := {g | (∀ i j, (g : Matrix n n 𝔸ᶠ[ℤ, ℚ]) i j ∈ integralAdeles) ∧
      ∀ i j, (↑g⁻¹ : Matrix n n 𝔸ᶠ[ℤ, ℚ]) i j ∈ integralAdeles}
  one_mem' := by
    have h1 : ∀ i j : n, (1 : Matrix n n 𝔸ᶠ[ℤ, ℚ]) i j ∈ integralAdeles := fun i j => by
      rcases eq_or_ne i j with rfl | h
      · rw [Matrix.one_apply_eq]; exact one_mem _
      · rw [Matrix.one_apply_ne h]; exact zero_mem _
    exact ⟨fun i j => by simpa using h1 i j, fun i j => by simpa using h1 i j⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ => mul_mem (ha.1 i k) (hb.1 k j)
    · have hrev : ((a * b)⁻¹ : GL n 𝔸ᶠ[ℤ, ℚ]) = b⁻¹ * a⁻¹ := _root_.mul_inv_rev a b
      rw [hrev, Units.val_mul, Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ => mul_mem (hb.2 i k) (ha.2 k j)
  inv_mem' {a} ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

lemma isOpen_integralAdelicSubgroup :
    IsOpen ((integralAdelicSubgroup n) : Set (GL n 𝔸ᶠ[ℤ, ℚ])) := by
  have hW : IsOpen {M : Matrix n n 𝔸ᶠ[ℤ, ℚ] | ∀ i j, M i j ∈ integralAdeles} := by
    have h : {M : Matrix n n 𝔸ᶠ[ℤ, ℚ] | ∀ i j, M i j ∈ integralAdeles}
        = ⋂ i, ⋂ j, (fun M : Matrix n n 𝔸ᶠ[ℤ, ℚ] => M i j) ⁻¹' integralAdeles := by
      ext M; simp
    rw [h]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_integralAdeles.preimage (continuous_id.matrix_elem i j)
  exact (hW.preimage Units.continuous_val).inter (hW.preimage Units.continuous_coe_inv)

lemma isCompact_integralAdelicSubgroup :
    IsCompact ((integralAdelicSubgroup n) : Set (GL n 𝔸ᶠ[ℤ, ℚ])) := by
  set W : Set (Matrix n n 𝔸ᶠ[ℤ, ℚ]) := {M | ∀ i j, M i j ∈ integralAdeles} with hWdef
  have hWc : IsCompact W :=
    (Set.ext fun M => ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩ :
      W = Set.univ.pi fun _ : n => Set.univ.pi fun _ => (integralAdeles : Set 𝔸ᶠ[ℤ, ℚ])) ▸
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_integralAdeles
  have himg : Units.embedProduct _ '' (integralAdelicSubgroup n)
      = (fun p : Matrix n n 𝔸ᶠ[ℤ, ℚ] × Matrix n n 𝔸ᶠ[ℤ, ℚ] => (p.1, MulOpposite.op p.2)) ''
        ((W ×ˢ W) ∩ {p | p.1 * p.2 = 1} ∩ {p | p.2 * p.1 = 1}) := by
    ext p
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨(↑g, ↑g⁻¹), ⟨⟨⟨hg.1, hg.2⟩, g.mul_inv⟩, g.inv_mul⟩, rfl⟩
    · rintro ⟨⟨A, B⟩, ⟨⟨⟨hA, hB⟩, h1⟩, h2⟩, rfl⟩
      exact ⟨⟨A, B, h1, h2⟩, ⟨hA, hB⟩, rfl⟩
  rw [Units.isEmbedding_embedProduct.isCompact_iff, himg]
  exact (((hWc.prod hWc).inter_right (isClosed_eq (continuous_fst.mul continuous_snd)
    continuous_const)).inter_right (isClosed_eq (continuous_snd.mul continuous_fst)
      continuous_const)).image
    (continuous_fst.prodMk (MulOpposite.continuous_op.comp continuous_snd))

end IntegralSubgroup

end Matrix.GeneralLinearGroup

end

-- AutomorphicForm/BorelJacquet.lean
@[expose] public section

/-!
# Automorphic forms in the sense of Borel-Jacquet

*Borel-Jacquet* means the definition of an automorphic form given by Armand Borel and Hervé
Jacquet in their article in the Corvallis proceedings (the first reference below) — the
standard adelic definition. It is formalised here for `G = GL n / ℚ` with maximal compact
subgroup `K = O n ℝ`, in the shape Buzzard states it for `GL₂`.

Writing `G(𝔸) = G(𝔸_f) × G(ℝ)`, where `G(𝔸_f) = GL n 𝔸ᶠ[ℤ, ℚ]` is the points of
`GL n` in the finite adeles of `ℚ`, an automorphic form is a smooth `f : G(𝔸) → ℂ` such that

* (a) `f (γ x) = f x` for all `γ ∈ G(ℚ)`, embedded diagonally;
* (b1) `f (x u) = f x` for all `u` in some compact open subgroup of `G(𝔸_f)`;
* (b2) the `ℂ`-span of the right translates `x ↦ f (x k)`, for `k ∈ K`, is
  finite-dimensional;
* (c) `f` is annihilated by an ideal of finite codimension of the centre of the universal
  enveloping algebra of the complexified Lie algebra of `G(ℝ)`, acting by left invariant
  differential operators;
* (d) for each `x ∈ G(𝔸_f)`, the function `y ↦ f (x, y)` on `G(ℝ)` is slowly increasing.

Smooth means continuous, locally constant in the finite variable and `C^∞` in the archimedean
one. The further condition (e) cutting out cusp forms, that the constant term along every
unipotent radical vanishes, is not formalised here: it needs Haar integration over
`N(ℚ) \ N(𝔸)`.

## Main declarations

All in the namespace `Matrix.GeneralLinearGroup` unless qualified otherwise:

* `AutomorphicForm.IsKFinite` and `AutomorphicForm.IsZFinite`: the finiteness conditions (b2)
  and (c), for an abstract group and module respectively.
* `gnorm` and `IsSlowlyIncreasing`: the norm `‖y‖ = max (|y|, |y⁻¹|)` on `GL n ℝ` and
  condition (d), slow increase.
* `IsSmoothAdelic` and `IsAutomorphicForm`: smoothness on `G(𝔸)`, and the definition itself.
* `isAutomorphicForm_one`: the constant function `1` is an automorphic form — a sanity check
  exercising every condition; condition (c) holds through `constantsCharacter`, the character
  by which the centre acts on constants.
* `automorphicForms` and `rightTranslation`: the automorphic forms as a `ℂ`-submodule of the
  functions on `G(𝔸)`, with the right translation representation of `G(𝔸_f)` on it.

The remaining ingredients of the definition are developed in the `BorelJacquet` subdirectory:

* `BorelJacquet.LieDeriv`: the `C^∞` functions on `GL n ℝ` (`IsSmoothOnGL`, `smoothGL`) and
  the action on them of `𝔤𝔩 n ℝ` and its complexification (`lieDeriv`, `lieDerivC`).
* `BorelJacquet.CenterAction`: the enveloping algebra `universalEnveloping`, its centre
  `centerUniversalEnveloping`, their action (`envelopingAction`, `centerAction`) — the action
  of condition (c) — and the character `constantsCharacter`.
* `BorelJacquet.Subgroups`: the subgroups `ratDiagonal` (condition (a)), `orthogonalSubgroup`
  (condition (b2)) and `integralAdelicSubgroup` (the compact open subgroup witnessing condition
  (b1)).

## Relation to the literature

Buzzard states (b2) through a finite-dimensional representation `σ` of `K`; for compact `K`
that formulation is equivalent to the one used here, since the span of the translates is a
continuous, hence semisimple, finite-dimensional representation of `K`. Conditions (b1) and
(b2) together are the `K`-finiteness of Getz-Hahn's Definition 6.5 for `K = K_∞ K^∞` with
`K^∞ ≤ G(𝔸_f)` compact open.

Condition (d) follows Buzzard in letting the constants depend on the finite variable.
Getz-Hahn's Definition 6.4 instead imposes one global bound `|f g| ≤ c * H g ^ r` for their
adelic height `H`; for `GL n` that height factors as `H (x, y) = H_f x * gnorm y`, so the
global bound implies (d). Only these implications are asserted; no equivalence with
Getz-Hahn's full definition is claimed.

## Implementation notes

The action of condition (c) is constructed, not assumed; see
`FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.BorelJacquet.LieDeriv` and
`FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.BorelJacquet.CenterAction` for the
construction. The action lives on `smoothGL n`, not on all of `G(𝔸) → ℂ` — a differential
operator has nothing to act on at a non-differentiable function — so condition (c) asks for
one ideal annihilating every slice `y ↦ f (x, y)` at once, the finite variable being a
spectator.

*References:*
- A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, in Automorphic
  Forms, Representations and L-functions (Corvallis), Proc. Sympos. Pure Math. 33, Part 1,
  Amer. Math. Soc. (1979), 189–207; §4.
- K. Buzzard, *Automorphic forms for GL2 over Q*, §1.
  https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/automorphic_forms_for_gl2_over_Q.pdf
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, GTM 300, Springer
  (2024), §6.2 and §6.3; in the numbering of that text, Definitions 6.1 (moderate growth),
  6.2 (`Z(𝔤)`-finiteness), 6.4 (adelic moderate growth) and 6.5 (adelic automorphic form).
  https://sites.duke.edu/jgetz/files/2022/04/Graduate_Text.pdf
-/

namespace AutomorphicForm

/-! ### The finiteness conditions (b2) and (c), abstractly -/

section KFinite

variable {G : Type*} [Group G] (K : Subgroup G) (k : Type*) [Field k] (f : G → k)

/-- The `k`-span of the right translates of `f` by the subgroup `K`. -/
def rightTranslateSpan : Submodule k (G → k) :=
  Submodule.span k (Set.range fun u : K => fun x => f (x * (u : G)))

lemma self_mem_rightTranslateSpan : f ∈ rightTranslateSpan K k f :=
  Submodule.subset_span ⟨1, funext fun x => by simp⟩

/-- `f` is `K`-finite: the span of its right `K`-translates is finite-dimensional. This is
condition (b2) in the definition of an automorphic form. -/
abbrev IsKFinite : Prop := FiniteDimensional k (rightTranslateSpan K k f)

variable {K k f}

/-- A function invariant under right translation by `K` is `K`-finite. -/
lemma isKFinite_of_rightInvariant (h : ∀ (x : G) (u : K), f (x * (u : G)) = f x) :
    IsKFinite K k f :=
  FiniteDimensional.span_of_finite k <| (Set.finite_singleton f).subset <|
    Set.range_subset_iff.mpr fun u => funext fun x => h x u

/-- If `K` is finite then every function is `K`-finite. -/
lemma isKFinite_of_finite [Finite K] : IsKFinite K k f :=
  FiniteDimensional.span_of_finite k (Set.finite_range _)

/-- `K`-finiteness is closed under addition: the translate span of `f + g` sits inside the sum
of the translate spans. -/
protected lemma IsKFinite.add {f g : G → k} (hf : IsKFinite K k f) (hg : IsKFinite K k g) :
    IsKFinite K k (f + g) :=
  Submodule.finiteDimensional_of_le
    (S₂ := rightTranslateSpan K k f ⊔ rightTranslateSpan K k g) <|
    Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun u =>
      add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨u, rfl⟩))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨u, rfl⟩))

protected lemma IsKFinite.const_smul {f : G → k} (hf : IsKFinite K k f) (c : k) :
    IsKFinite K k (c • f) :=
  Submodule.finiteDimensional_of_le (S₂ := rightTranslateSpan K k f) <| Submodule.span_le.mpr <|
    Set.range_subset_iff.mpr fun u => Submodule.smul_mem _ c (Submodule.subset_span ⟨u, rfl⟩)

end KFinite

section ZFinite

variable (k : Type*) [Field k] (Z : Type*) [CommRing Z] [Algebra k Z]
  {M : Type*} [AddCommGroup M] [Module Z M]

/-- `m` is *`Z`-finite*: it is annihilated by an ideal of `Z` of finite codimension over `k`.
This is condition (c), with `Z` the centre of the universal enveloping algebra of the
complexified Lie algebra of `G(ℝ)`, i.e.
`Matrix.GeneralLinearGroup.centerUniversalEnveloping n`.

This is Getz-Hahn's Definition 6.2, in the form they state for a vector of an arbitrary
`Z(𝔤)`-module. They note it is equivalent to `Z • m` being finite-dimensional over `k`. -/
def IsZFinite (m : M) : Prop :=
  ∃ I : Ideal Z, FiniteDimensional k (Z ⧸ I) ∧ ∀ z ∈ I, z • m = 0

variable {k Z}

lemma isZFinite_zero : IsZFinite k Z (0 : M) := ⟨⊤, inferInstance, fun z _ => smul_zero z⟩

/-- `Z`-finiteness is closed under addition: the intersection of the two annihilating ideals
works, since `Z ⧸ (I ⊓ J)` embeds in `(Z ⧸ I) × (Z ⧸ J)`. -/
protected lemma IsZFinite.add {m₁ m₂ : M} (h₁ : IsZFinite k Z m₁) (h₂ : IsZFinite k Z m₂) :
    IsZFinite k Z (m₁ + m₂) := by
  obtain ⟨I, hI, hIann⟩ := h₁; obtain ⟨J, hJ, hJann⟩ := h₂
  have hker : LinearMap.ker (I.mkQ.prod J.mkQ) = I ⊓ J := by simp [LinearMap.ker_prod]
  refine ⟨I ⊓ J, FiniteDimensional.of_injective (((I ⊓ J).liftQ (I.mkQ.prod J.mkQ)
    hker.ge).restrictScalars k) ?_, fun z hz => by simp [smul_add, hIann z hz.1, hJann z hz.2]⟩
  simpa [← LinearMap.ker_eq_bot] using Submodule.ker_liftQ_eq_bot _ _ _ hker.le

/-- `Z`-finiteness is preserved by scalar multiplication: the same ideal works. -/
protected lemma IsZFinite.const_smul [Module k M] [IsScalarTower k Z M] {m : M}
    (h : IsZFinite k Z m) (c : k) : IsZFinite k Z (c • m) :=
  h.imp fun _ => And.imp_right fun hann z hz => by
    rw [← algebraMap_smul Z c m, smul_smul, mul_comm, ← smul_smul, hann z hz, smul_zero]

/-- An element on which `Z` acts through a `k`-algebra character is `Z`-finite: the kernel of
the character is an ideal of finite codimension annihilating it. -/
lemma IsZFinite.of_forall_smul_eq_algHom_smul [Module k M] (χ : Z →ₐ[k] k) {m : M}
    (h : ∀ z, z • m = χ z • m) : IsZFinite k Z m :=
  ⟨RingHom.ker χ, FiniteDimensional.of_injective (Ideal.kerLiftAlg χ).toLinearMap
    (Ideal.kerLiftAlg_injective χ), fun z hz => by rw [h z, RingHom.mem_ker.mp hz, zero_smul]⟩

/-- A constant family with `Z`-finite value is `Z`-finite, with the same ideal. -/
protected lemma IsZFinite.pi_const {ι : Type*} {m₀ : M} (h : IsZFinite k Z m₀) :
    IsZFinite k Z (fun _ : ι => m₀) :=
  h.imp fun _ => And.imp_right fun hann z hz => funext fun _ => hann z hz

/-- Precomposition preserves `Z`-finiteness of a family, with the same ideal. -/
protected lemma IsZFinite.comp {ι' ι : Type*} {m : ι → M} (h : IsZFinite k Z m) (σ : ι' → ι) :
    IsZFinite k Z (m ∘ σ) :=
  h.imp fun _ => And.imp_right fun hann z hz => funext fun x => congrFun (hann z hz) (σ x)

end ZFinite

end AutomorphicForm

namespace Matrix.GeneralLinearGroup

open AutomorphicForm

open scoped IsDedekindDomain.FiniteAdeleRing NNReal

variable {n : Type*} [Fintype n]

/-! ### Slow increase: condition (d) -/

/-- The sup norm on the entries of a matrix: for `n = 2` this is
`|(a b; c d)| = max {|a|, |b|, |c|, |d|}`.

The supremum is taken in `ℝ≥0` rather than `ℝ` so that it is also defined when `n` is empty,
where it takes the value `0` — the right answer, since then `Matrix n n ℝ` is the zero ring. -/
noncomputable def entrySup (M : Matrix n n ℝ) : ℝ :=
  ((Finset.univ.sup fun i => Finset.univ.sup fun j => ‖M i j‖₊ : ℝ≥0) : ℝ)

lemma le_entrySup (M : Matrix n n ℝ) (i j : n) : |M i j| ≤ entrySup M := by
  have h : ‖M i j‖₊ ≤ (Finset.univ.sup fun i => Finset.univ.sup fun j => ‖M i j‖₊) :=
    (Finset.le_sup (f := fun j => ‖M i j‖₊) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => Finset.univ.sup fun j => ‖M i j‖₊) (Finset.mem_univ i))
  simpa [entrySup, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr h

lemma entrySup_nonneg (M : Matrix n n ℝ) : 0 ≤ entrySup M := by
  simp only [entrySup]; exact NNReal.coe_nonneg _

variable [DecidableEq n]

/-- The norm `‖y‖ = max (|y|, |y⁻¹|)` on `GL n ℝ`, with `|·|` the sup norm on matrix entries.
This is the norm used to define slow increase.

For `G = GL n` this is exactly the archimedean factor of the norm Getz-Hahn use for a general
reductive `G`: theirs is the sup of the entries of `ι y`, for `ι : G → SL (2 * n)` the embedding
`y ↦ (y, (y⁻¹)ᵗ)`, whose entries are those of `y` together with those of `y⁻¹`. -/
noncomputable def gnorm (y : GL n ℝ) : ℝ :=
  max (entrySup (y : Matrix n n ℝ)) (entrySup ((y⁻¹ : GL n ℝ) : Matrix n n ℝ))

lemma gnorm_nonneg (y : GL n ℝ) : 0 ≤ gnorm y :=
  le_max_of_le_left (entrySup_nonneg _)

@[simp]
lemma gnorm_inv (y : GL n ℝ) : gnorm y⁻¹ = gnorm y := by
  rw [gnorm, gnorm, inv_inv, max_comm]

/-- `gnorm` is uniformly bounded below: since `y * y⁻¹ = 1`, the entries of `y` and `y⁻¹`
cannot all be small. This makes the exponent in a slow-increase bound enlargeable, hence
`IsSlowlyIncreasing` closed under addition. -/
lemma inv_card_le_gnorm (y : GL n ℝ) : (Fintype.card n : ℝ)⁻¹ ≤ gnorm y := by
  rcases isEmpty_or_nonempty n with _ | hn
  · simpa using gnorm_nonneg y
  have hcard : (1 : ℝ) ≤ Fintype.card n := by
    exact_mod_cast Fintype.card_pos_iff.mpr hn
  obtain ⟨i⟩ := hn
  have hy : ∑ k, (y : Matrix n n ℝ) i k * ((y⁻¹ : GL n ℝ) : Matrix n n ℝ) k i = 1 := by
    simpa [Matrix.mul_apply, Matrix.one_apply_eq] using congrFun (congrFun y.mul_inv i) i
  have hk : ∀ k, |(y : Matrix n n ℝ) i k * ((y⁻¹ : GL n ℝ) : Matrix n n ℝ) k i|
      ≤ gnorm y * gnorm y := fun k => by
    rw [abs_mul]; exact mul_le_mul ((le_entrySup _ i k).trans (le_max_left _ _))
      ((le_entrySup _ k i).trans (le_max_right _ _)) (abs_nonneg _) (gnorm_nonneg _)
  have hbound : (1 : ℝ) ≤ Fintype.card n * (gnorm y * gnorm y) := by
    rw [← abs_one, ← hy]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      fun k _ => hk k).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le hcard)]; nlinarith [gnorm_nonneg y]

lemma gnorm_pos [Nonempty n] (y : GL n ℝ) : 0 < gnorm y :=
  ((inv_pos.mpr (by exact_mod_cast Fintype.card_pos)).trans_le (inv_card_le_gnorm y))

/-- A function `φ : GL n ℝ → ℂ` is *slowly increasing*, or of *moderate growth*, if
`‖φ y‖ ≤ C * ‖y‖ ^ r` for some real `C` and natural number `r`. This is condition (d) in the
definition of an automorphic form.

Taking the exponent to be a natural number rather than a real is no loss — a real exponent can
always be rounded up, since `gnorm ≥ 1 / Fintype.card n` — and it makes the definition come out
right for `GL 0`, where `gnorm` is identically `0` and `(0 : ℝ) ^ (0 : ℕ) = 1`. -/
def IsSlowlyIncreasing (φ : GL n ℝ → ℂ) : Prop :=
  ∃ (C : ℝ) (r : ℕ), ∀ y : GL n ℝ, ‖φ y‖ ≤ C * gnorm y ^ r

lemma IsSlowlyIncreasing.of_bounded {φ : GL n ℝ → ℂ} {C : ℝ} (h : ∀ y, ‖φ y‖ ≤ C) :
    IsSlowlyIncreasing φ :=
  ⟨C, 0, fun y => by simpa using h y⟩

lemma isSlowlyIncreasing_const (c : ℂ) : IsSlowlyIncreasing (fun _ : GL n ℝ => c) :=
  IsSlowlyIncreasing.of_bounded fun _ => le_rfl

lemma IsSlowlyIncreasing.const_mul {φ : GL n ℝ → ℂ} (hφ : IsSlowlyIncreasing φ) (c : ℂ) :
    IsSlowlyIncreasing fun y => c * φ y := by
  obtain ⟨C, r, hC⟩ := hφ
  refine ⟨‖c‖ * C, r, fun y => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg c)

/-- A slow-increase bound with exponent `r` gives one with any exponent `r' ≥ r`: `gnorm` is
bounded below by `(Fintype.card n)⁻¹ > 0`, so enlarging the exponent costs only the constant
factor `(Fintype.card n) ^ (r' - r)`. -/
lemma exists_forall_norm_le_pow_of_le [Nonempty n] {φ : GL n ℝ → ℂ} {C : ℝ} {r : ℕ}
    (h : ∀ y, ‖φ y‖ ≤ C * gnorm y ^ r) {r' : ℕ} (hr : r ≤ r') :
    ∃ C', ∀ y, ‖φ y‖ ≤ C' * gnorm y ^ r' := by
  have hcard : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hC0 : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (pow_pos (gnorm_pos 1) r)).mp ((norm_nonneg (φ 1)).trans (h 1))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  refine ⟨C * (Fintype.card n : ℝ) ^ d, fun y => (h y).trans ?_⟩
  have hcg : (1 : ℝ) ≤ (Fintype.card n : ℝ) * gnorm y := by
    have := mul_le_mul_of_nonneg_left (inv_card_le_gnorm y) hcard.le
    rwa [mul_inv_cancel₀ hcard.ne'] at this
  calc C * gnorm y ^ r ≤ ((Fintype.card n : ℝ) * gnorm y) ^ d * (C * gnorm y ^ r) :=
        le_mul_of_one_le_left (mul_nonneg hC0 (pow_nonneg (gnorm_nonneg y) r))
          (one_le_pow₀ hcg)
    _ = C * (Fintype.card n : ℝ) ^ d * gnorm y ^ (r + d) := by rw [pow_add, mul_pow]; ring

protected lemma IsSlowlyIncreasing.add {φ ψ : GL n ℝ → ℂ} (hφ : IsSlowlyIncreasing φ)
    (hψ : IsSlowlyIncreasing ψ) : IsSlowlyIncreasing (φ + ψ) := by
  obtain ⟨C₁, r₁, h₁⟩ := hφ; obtain ⟨C₂, r₂, h₂⟩ := hψ
  rcases isEmpty_or_nonempty n with _ | _
  · -- `GL 0 ℝ` is trivial, so every function on it is bounded.
    have : Subsingleton (GL n ℝ) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
    exact IsSlowlyIncreasing.of_bounded (C := ‖φ 1‖ + ‖ψ 1‖) fun y => by
      obtain rfl : y = 1 := Subsingleton.elim y 1
      exact norm_add_le _ _
  · obtain ⟨C₁', h₁'⟩ := exists_forall_norm_le_pow_of_le h₁ (le_max_left r₁ r₂)
    obtain ⟨C₂', h₂'⟩ := exists_forall_norm_le_pow_of_le h₂ (le_max_right r₁ r₂)
    exact ⟨C₁' + C₂', max r₁ r₂, fun y => ((norm_add_le _ _).trans
      (add_le_add (h₁' y) (h₂' y))).trans_eq (add_mul _ _ _).symm⟩

/-! ### Constant functions are `Z(𝔤)`-finite -/

/-- The constant function `1` is `Z(𝔤)`-finite: the kernel of `constantsCharacter` is an ideal
of finite codimension annihilating it. -/
lemma isZFinite_oneSmoothGL :
    IsZFinite ℂ ↥(centerUniversalEnveloping n) (oneSmoothGL n) :=
  IsZFinite.of_forall_smul_eq_algHom_smul (constantsCharacter n) fun z =>
    eq_smul_oneSmoothGL_of_mem_span (smul_oneSmoothGL_mem_span z)

/-- Every constant function is `Z(𝔤)`-finite. -/
lemma isZFinite_const_smoothGL (c : ℂ) :
    IsZFinite ℂ ↥(centerUniversalEnveloping n)
      (⟨fun _ => c, isSmoothOnGL_const c⟩ : smoothGL n) :=
  (Subtype.ext (funext fun _ => mul_one c) :
    c • oneSmoothGL n = ⟨fun _ => c, _⟩) ▸ isZFinite_oneSmoothGL.const_smul c

/-! ### The definition -/

/-- Smoothness of a function on `G(𝔸) = G(𝔸_f) × G(ℝ)`, with `G(𝔸_f) = GL n 𝔸ᶠ[ℤ, ℚ]`:
continuous, locally constant in the finite variable, and `C^∞` in the archimedean variable. -/
structure IsSmoothAdelic (f : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ → ℂ) : Prop where
  continuous : Continuous f
  locallyConstant : ∀ y : GL n ℝ, IsLocallyConstant fun x : GL n 𝔸ᶠ[ℤ, ℚ] => f (x, y)
  smoothOnGL : ∀ x : GL n 𝔸ᶠ[ℤ, ℚ], IsSmoothOnGL fun y : GL n ℝ => f (x, y)

/-- An automorphic form for `(G, K)` in the sense of Borel-Jacquet, with
`G = GL n / ℚ` and `K = O n ℝ`: `G(𝔸)` is written as
`G(𝔸_f) × G(ℝ) = GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ`, condition (a) is invariance under `ratDiagonal n`,
the rational points embedded diagonally, condition (b2) is finiteness under the maximal compact
`orthogonalSubgroup n`, and condition (c) is with respect to the action of the centre of the
universal enveloping algebra by left invariant differential operators, `centerAction`. -/
structure IsAutomorphicForm (f : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ → ℂ) : Prop where
  /-- `f` is smooth. -/
  smooth : IsSmoothAdelic f
  /-- (a) `f (γ x) = f x` for `γ ∈ G(ℚ)`. -/
  left_invariant : ∀ γ ∈ ratDiagonal n, ∀ x, f (γ * x) = f x
  /-- (b1) `f` is right invariant under some compact open subgroup of `G(𝔸_f)`. -/
  right_invariant : ∃ U : Subgroup (GL n 𝔸ᶠ[ℤ, ℚ]), IsOpen (U : Set (GL n 𝔸ᶠ[ℤ, ℚ])) ∧
    IsCompact (U : Set (GL n 𝔸ᶠ[ℤ, ℚ])) ∧
    ∀ u ∈ U, ∀ x : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ, f (x.1 * u, x.2) = f x
  /-- (b2) `f` is `K`-finite. -/
  kFinite : IsKFinite ((⊥ : Subgroup (GL n 𝔸ᶠ[ℤ, ℚ])).prod (orthogonalSubgroup n)) ℂ f
  /-- (c) `f` is annihilated by an ideal of finite codimension of the centre of the universal
  enveloping algebra, acting in the archimedean variable. One ideal annihilates every
  finite-adelic slice at once. -/
  zFinite : IsZFinite ℂ ↥(centerUniversalEnveloping n)
    (fun x : GL n 𝔸ᶠ[ℤ, ℚ] => (⟨fun y => f (x, y), smooth.smoothOnGL x⟩ : smoothGL n))
  /-- (d) `y ↦ f (x, y)` is slowly increasing for each `x ∈ G(𝔸_f)`. -/
  slowlyIncreasing : ∀ x : GL n 𝔸ᶠ[ℤ, ℚ], IsSlowlyIncreasing fun y => f (x, y)

/-! ### The submodule of automorphic forms and the right translation action -/

lemma isSmoothAdelic_const (c : ℂ) :
    IsSmoothAdelic (fun _ : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ => c) where
  continuous := continuous_const
  locallyConstant _ := IsLocallyConstant.const c
  smoothOnGL _ := isSmoothOnGL_const c

protected lemma IsSmoothAdelic.add {f g : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ → ℂ}
    (hf : IsSmoothAdelic f) (hg : IsSmoothAdelic g) : IsSmoothAdelic (f + g) where
  continuous := hf.continuous.add hg.continuous
  locallyConstant y := (hf.locallyConstant y).add (hg.locallyConstant y)
  smoothOnGL x := (hf.smoothOnGL x).add (hg.smoothOnGL x)

protected lemma IsSmoothAdelic.const_smul {f : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ → ℂ}
    (hf : IsSmoothAdelic f) (c : ℂ) : IsSmoothAdelic (c • f) where
  continuous := hf.continuous.const_smul c
  locallyConstant y := (hf.locallyConstant y).comp (c • ·)
  smoothOnGL x := (hf.smoothOnGL x).const_smul c

variable (n) in
/-- Sanity check: the constant functions are automorphic forms. This exercises every condition
of the definition: condition (b1) is witnessed by the compact open subgroup
`integralAdelicSubgroup n` and condition (c) by the kernel of `constantsCharacter n`. -/
theorem isAutomorphicForm_const (c : ℂ) :
    IsAutomorphicForm (fun _ : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ => c) where
  smooth := isSmoothAdelic_const c
  left_invariant _ _ _ := rfl
  right_invariant := ⟨integralAdelicSubgroup n, isOpen_integralAdelicSubgroup,
    isCompact_integralAdelicSubgroup, fun _ _ _ => rfl⟩
  kFinite := isKFinite_of_rightInvariant fun _ _ => rfl
  zFinite := (isZFinite_const_smoothGL c).pi_const
  slowlyIncreasing _ := isSlowlyIncreasing_const c

variable (n) in
/-- Sanity check: the constant function `1` is an automorphic form. -/
theorem isAutomorphicForm_one :
    IsAutomorphicForm (fun _ : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ => (1 : ℂ)) :=
  isAutomorphicForm_const n 1

protected lemma IsAutomorphicForm.add {f g : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ → ℂ}
    (hf : IsAutomorphicForm f) (hg : IsAutomorphicForm g) : IsAutomorphicForm (f + g) where
  smooth := hf.smooth.add hg.smooth
  left_invariant γ hγ x := by
    simp [hf.left_invariant γ hγ x, hg.left_invariant γ hγ x]
  right_invariant := by
    obtain ⟨⟨U₁, o₁, c₁, h₁⟩, U₂, o₂, c₂, h₂⟩ := And.intro hf.right_invariant hg.right_invariant
    exact ⟨U₁ ⊓ U₂, Subgroup.coe_inf U₁ U₂ ▸ o₁.inter o₂,
      Subgroup.coe_inf U₁ U₂ ▸ c₁.inter_right (U₂.isClosed_of_isOpen o₂),
      fun u hu x => by simp [h₁ u hu.1 x, h₂ u hu.2 x]⟩
  kFinite := hf.kFinite.add hg.kFinite
  zFinite := hf.zFinite.add hg.zFinite
  slowlyIncreasing x := (hf.slowlyIncreasing x).add (hg.slowlyIncreasing x)

protected lemma IsAutomorphicForm.const_smul {f : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ → ℂ}
    (hf : IsAutomorphicForm f) (c : ℂ) : IsAutomorphicForm (c • f) where
  smooth := hf.smooth.const_smul c
  left_invariant γ hγ x := by simp [hf.left_invariant γ hγ x]
  right_invariant := by
    obtain ⟨U, ho, hc', hU⟩ := hf.right_invariant
    exact ⟨U, ho, hc', fun u hu x => by simp [hU u hu x]⟩
  kFinite := hf.kFinite.const_smul c
  zFinite := hf.zFinite.const_smul c
  slowlyIncreasing x := (hf.slowlyIncreasing x).const_mul c

variable (n) in
/-- The automorphic forms for `GL n / ℚ` as a `ℂ`-submodule of the functions on `G(𝔸)`. -/
def automorphicForms : Submodule ℂ (GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ → ℂ) where
  carrier := {f | IsAutomorphicForm f}
  add_mem' hf hg := hf.add hg
  zero_mem' := isAutomorphicForm_const n 0
  smul_mem' c _ hf := hf.const_smul c

@[simp]
lemma mem_automorphicForms {f : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ → ℂ} :
    f ∈ automorphicForms n ↔ IsAutomorphicForm f := Iff.rfl

/-- Automorphy is preserved by right translation in the finite variable. -/
protected lemma IsAutomorphicForm.rightTranslate {f : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ → ℂ}
    (hf : IsAutomorphicForm f) (g : GL n 𝔸ᶠ[ℤ, ℚ]) :
    IsAutomorphicForm (fun p => f (p.1 * g, p.2)) where
  smooth :=
    { continuous := hf.smooth.continuous.comp
        ((continuous_fst.mul continuous_const).prodMk continuous_snd)
      locallyConstant := fun y => (hf.smooth.locallyConstant y).comp_continuous
        (continuous_mul_const g)
      smoothOnGL := fun x => hf.smooth.smoothOnGL (x * g) }
  left_invariant γ hγ x := by
    simpa [Prod.mul_def, mul_assoc] using hf.left_invariant γ hγ (x.1 * g, x.2)
  right_invariant := by
    obtain ⟨U, ho, hc, hU⟩ := hf.right_invariant
    have hset : (Subgroup.map (MulAut.conj g).toMonoidHom U : Set (GL n 𝔸ᶠ[ℤ, ℚ]))
        = (fun x => g * x * g⁻¹) '' U := by rw [Subgroup.coe_map]; rfl
    refine ⟨_, hset ▸ ((Homeomorph.mulRight g⁻¹).isOpenMap.comp
      (Homeomorph.mulLeft g).isOpenMap) _ ho,
      hset ▸ hc.image ((continuous_const_mul g).mul continuous_const), fun u hu x => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hu
    simpa [MulAut.conj_apply, mul_assoc] using hU w hw (x.1 * g, x.2)
  kFinite := by
    have := hf.kFinite
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.map
      (LinearMap.funLeft ℂ ℂ fun p : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ => (p.1 * g, p.2))
      (rightTranslateSpan ((⊥ : Subgroup (GL n 𝔸ᶠ[ℤ, ℚ])).prod (orthogonalSubgroup n)) ℂ f))
      (Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun u => Submodule.mem_map.mpr
        ⟨_, Submodule.subset_span ⟨u, rfl⟩, funext fun p => by
          simp [Subgroup.mem_bot.mp (Subgroup.mem_prod.mp u.2).1, Prod.mul_def]⟩)
  zFinite := hf.zFinite.comp (· * g)
  slowlyIncreasing x := hf.slowlyIncreasing (x * g)

variable (n) in
/-- The right translation representation of `G(𝔸_f)` on the automorphic forms:
`g` acts by `f ↦ fun (x, y) => f (x * g, y)`. -/
noncomputable def rightTranslation :
    GL n 𝔸ᶠ[ℤ, ℚ] →* (automorphicForms n →ₗ[ℂ] automorphicForms n) where
  toFun g :=
    { toFun := fun f => ⟨fun p => (f : GL n 𝔸ᶠ[ℤ, ℚ] × GL n ℝ → ℂ) (p.1 * g, p.2),
        f.2.rightTranslate g⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun p => by simp)
  map_mul' g h := LinearMap.ext fun f => Subtype.ext (funext fun p => by
    simp [mul_assoc])

end Matrix.GeneralLinearGroup

end

-- Hecke/HeckePair.lean
@[expose] public section

/-!
# Hecke pairs and their operators

A *Hecke pair* is a group `G` together with a subgroup `K` commensurable with all of its
conjugates. This is exactly the condition under which the double cosets `K \ G / K` act on
the `K`-invariants of any representation of `G`: for a Hecke pair each double coset `K g K`
is a *finite* union of left cosets `x K`, so the operator summing a representation over those
cosets is well defined. No topology and no Haar measure are involved: the operators are
defined by counting cosets, following Shimura, rather than by integrating against a Haar
measure on a locally profinite group.

The motivating example is `G = GL n F` for `F` a nonarchimedean local field and
`K = GL n 𝒪` its maximal compact; there the resulting operators generate the spherical Hecke
algebra whose Satake parameters describe unramified representations.

## Main declarations

* `Subgroup.IsHeckePair`: every conjugate of `K` is commensurable with `K`; equivalently the
  commensurator of `K` is all of `G`.
* `Subgroup.IsHeckePair.finite_image_mk`: a right coset `K g` meets only finitely many left
  cosets, so `K g K` is a finite union of left cosets.
* `Representation.heckeOperator`: the operator of the double coset `K g K` on the
  `K`-invariants of a representation, sending `v` to the sum of `ρ x v` over the left cosets
  `x K` contained in `K g K`.

## Relation to the FLT project

The FLT project has abstract Hecke operators in
`FLT/AutomorphicForm/QuaternionAlgebra/HeckeOperators/Abstract.lean`: for `U V : Subgroup G`
acting on the `U`-invariants of a module, `AbstractHeckeOperator.heckeOperator` is the
operator attached to a double coset, taking the finiteness
`(QuotientGroup.mk '' (U * {g}) : Set (G ⧸ V)).Finite`
as a *hypothesis* on each operator. This file supplies that hypothesis rather than assuming
it: `finite_image_mk` is stated in exactly the above form and derived from commensurability,
so for a Hecke pair every Hecke operator exists unconditionally.

*References:*
 - G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Chapter 3
 - [The FLT project](https://github.com/ImperialCollegeLondon/FLT),
   `FLT/AutomorphicForm/QuaternionAlgebra/HeckeOperators/Abstract.lean`
-/

open scoped Pointwise

/-! ### Hecke pairs, and the finiteness of their double cosets -/

namespace Subgroup

variable {G : Type*} [Group G]

/-- `K` is a **Hecke subgroup** of `G` when every conjugate of `K` is commensurable with `K`;
equivalently, when the commensurator of `K` is all of `G`.

For such a `K` the double cosets `K \ G / K` carry a convolution product, defined by counting
left cosets; `finite_leftCosets` is the finiteness that makes the count well defined. -/
def IsHeckePair (K : Subgroup G) : Prop :=
  Commensurable.commensurator K = ⊤

theorem isHeckePair_iff {K : Subgroup G} :
    IsHeckePair K ↔ ∀ g : G, Commensurable (ConjAct.toConjAct g • K) K := by
  simp [IsHeckePair, Subgroup.eq_top_iff']; rfl

alias ⟨IsHeckePair.commensurable, isHeckePair_of_commensurable⟩ := isHeckePair_iff

/-- To check that `K` is a Hecke subgroup it is enough to bound one of the two relative
indices: the other follows by conjugating by `g⁻¹`. -/
theorem isHeckePair_of_relIndex {K : Subgroup G}
    (hrel : ∀ g : G, (ConjAct.toConjAct g • K).relIndex K ≠ 0) : IsHeckePair K := by
  refine isHeckePair_of_commensurable fun g => ⟨isFiniteRelIndex_iff_relIndex_ne_zero.mpr (hrel g), isFiniteRelIndex_iff_relIndex_ne_zero.mpr ?_⟩
  have key := Subgroup.relIndex_pointwise_smul (h := ConjAct.toConjAct g)
    ((ConjAct.toConjAct g)⁻¹ • K) K
  rw [smul_inv_smul] at key
  rw [key, ← map_inv]
  exact hrel g⁻¹

/-- A normal subgroup is a Hecke subgroup: it is its own conjugates. -/
theorem isHeckePair_of_normal (K : Subgroup G) [K.Normal] : IsHeckePair K :=
  isHeckePair_of_commensurable fun g => by
    rw [(‹K.Normal›).conjAct (ConjAct.toConjAct g)]


namespace IsHeckePair

variable {K : Subgroup G}

/-- For a Hecke pair, the stabiliser in `K` of the coset `g K` is `K ∩ g K g⁻¹`. -/
theorem stabilizer_eq (g : G) :
    MulAction.stabilizer K (QuotientGroup.mk g : G ⧸ K) =
      (ConjAct.toConjAct g • K).subgroupOf K := by
  ext ⟨k, hk⟩
  have key : ((⟨k, hk⟩ : K) • (QuotientGroup.mk g : G ⧸ K)) = QuotientGroup.mk (k * g) := rfl
  simp only [MulAction.mem_stabilizer_iff, key, QuotientGroup.eq, Subgroup.mem_subgroupOf,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv,
    ConjAct.ofConjAct_toConjAct, inv_inv]
  rw [show (k * g)⁻¹ * g = (g⁻¹ * k * g)⁻¹ by group]
  exact K.inv_mem_iff

/-- The left cosets met by the right coset `K g` are exactly the `K`-orbit of `g K` in
`G ⧸ K`. -/
theorem image_mk_eq_orbit (g : G) :
    ((QuotientGroup.mk : G → G ⧸ K) '' ((K : Set G) * {g}))
      = MulAction.orbit K (QuotientGroup.mk g : G ⧸ K) := by
  rw [Set.mul_singleton, Set.image_image]
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨⟨k, hk⟩, rfl⟩
    exact ⟨k, hk, rfl⟩

/-- **The finiteness underlying the Hecke algebra.** For a Hecke pair, the right coset `K g`
meets only finitely many left cosets of `K`; equivalently `K g K` is a finite union of left
cosets.

This is stated in the form in which the FLT project's `AbstractHeckeOperator.heckeOperator`
takes it as a hypothesis, so that for a Hecke pair that hypothesis is always available. -/
theorem finite_image_mk (hK : IsHeckePair K) (g : G) :
    ((QuotientGroup.mk : G → G ⧸ K) '' ((K : Set G) * {g})).Finite := by
  have himg := image_mk_eq_orbit (K := K) g
  have hfi : (MulAction.stabilizer K (QuotientGroup.mk g : G ⧸ K)).FiniteIndex := by
    rw [stabilizer_eq]
    exact isFiniteRelIndex_iff_finiteIndex.mp (hK.commensurable g).1
  have : Finite (K ⧸ MulAction.stabilizer K (QuotientGroup.mk g : G ⧸ K)) :=
    Subgroup.finite_quotient_of_finiteIndex
  rw [himg]
  exact Set.finite_coe_iff.mp
    (Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer K
      (QuotientGroup.mk g : G ⧸ K)).symm)

end IsHeckePair

end Subgroup

/-! ### The Hecke operator on the `K`-invariants of a representation

For a Hecke pair `(G, K)` and a representation `ρ` of `G`, the Hecke operator attached to
`g : G` sends a `K`-invariant vector `v` to the sum of `ρ x v` over the finitely many left
cosets `x K` contained in the double coset `K g K`. Unlike the corresponding construction in
the FLT project, no finiteness hypothesis is carried: it is supplied by
`Subgroup.IsHeckePair.finite_image_mk`. -/

namespace Representation

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
variable (ρ : Representation R G V) (K : Subgroup G)

/-- The `K`-invariants of `ρ`. -/
noncomputable abbrev subgroupInvariants : Submodule R V :=
  Representation.invariants (ρ.comp K.subtype)

variable {ρ K}

theorem mem_subgroupInvariants {v : V} :
    v ∈ ρ.subgroupInvariants K ↔ ∀ k ∈ K, ρ k v = v :=
  ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩

/-- A `K`-invariant vector may be translated by a coset representative: `ρ x v` depends only on
`x K`. This is the function on `G ⧸ K` that the Hecke operator sums. -/
noncomputable def translateOn (v : ρ.subgroupInvariants K) : G ⧸ K → V :=
  Quotient.lift (fun x : G => ρ x (v : V)) <| by
    intro a b hab
    have hK : a⁻¹ * b ∈ K := by simpa [QuotientGroup.leftRel_apply] using hab
    have := (mem_subgroupInvariants.mp v.2) _ hK
    calc ρ a (v : V) = ρ a (ρ (a⁻¹ * b) (v : V)) := by rw [this]
      _ = ρ b (v : V) := by rw [← Module.End.mul_apply, ← map_mul]; group

@[simp]
theorem translateOn_mk (v : ρ.subgroupInvariants K) (x : G) :
    translateOn v (QuotientGroup.mk x) = ρ x (v : V) := rfl

theorem translateOn_smul (v : ρ.subgroupInvariants K) (k : K) (c : G ⧸ K) :
    translateOn v (k • c) = ρ k (translateOn v (c : G ⧸ K)) := by
  induction c using QuotientGroup.induction_on with
  | _ x =>
    show translateOn v (QuotientGroup.mk ((k : G) * x)) = _
    simp [map_mul]

theorem smul_mem_orbit_of_mem {x : G ⧸ K} {c : G ⧸ K} (hc : c ∈ MulAction.orbit K x) (k : K) :
    k • c ∈ MulAction.orbit K x := by
  obtain ⟨k', rfl⟩ := hc
  exact ⟨k * k', mul_smul k k' x⟩

variable (ρ K)

/-- **The Hecke operator** attached to `g : G`, acting on the `K`-invariants of `ρ`: it sends a
`K`-invariant vector `v` to the sum of `ρ x v` over the left cosets `x K` making up the double
coset `K g K`.

No finiteness hypothesis is needed: it comes from `Subgroup.IsHeckePair.finite_image_mk`. -/
noncomputable def heckeOperator (hK : K.IsHeckePair) (g : G) :
    ρ.subgroupInvariants K →ₗ[R] ρ.subgroupInvariants K where
  toFun v := ⟨∑ c ∈ (hK.finite_image_mk g).toFinset, translateOn v c, by
    rw [mem_subgroupInvariants]
    intro k hk
    rw [map_sum]
    refine Finset.sum_nbij' (i := fun c => (⟨k, hk⟩ : K) • c)
      (j := fun c => (⟨k, hk⟩ : K)⁻¹ • c) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Set.Finite.mem_toFinset, Subgroup.IsHeckePair.image_mk_eq_orbit] at hc ⊢
      exact smul_mem_orbit_of_mem hc _
    · intro c hc
      simp only [Set.Finite.mem_toFinset, Subgroup.IsHeckePair.image_mk_eq_orbit] at hc ⊢
      exact smul_mem_orbit_of_mem hc _
    · intro c _; exact inv_smul_smul (⟨k, hk⟩ : K) c
    · intro c _; exact smul_inv_smul (⟨k, hk⟩ : K) c
    · intro c _; rw [translateOn_smul]⟩
  map_add' v w := by
    ext
    simp only [Submodule.coe_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    induction c using QuotientGroup.induction_on with
    | _ x => simp [translateOn]
  map_smul' r v := by
    ext
    simp only [RingHom.id_apply, SetLike.val_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    induction c using QuotientGroup.induction_on with
    | _ x => simp [translateOn]

/-- The Hecke operator at the identity is the identity: the double coset `K 1 K` is a single
left coset. -/
@[simp]
theorem heckeOperator_one (hK : K.IsHeckePair) :
    heckeOperator ρ K hK 1 = LinearMap.id := by
  ext v
  have hsingleton : (hK.finite_image_mk 1).toFinset = {(QuotientGroup.mk 1 : G ⧸ K)} := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mul_singleton, Set.image_image, mul_one,
      Set.mem_image, Finset.mem_singleton, SetLike.mem_coe]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact QuotientGroup.eq.mpr (by simpa using inv_mem hk)
    · rintro rfl
      exact ⟨1, one_mem K, rfl⟩
  simp only [heckeOperator, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_coe, id_eq,
    Submodule.coe_mk, hsingleton, Finset.sum_singleton]
  show translateOn v (QuotientGroup.mk 1) = (v : V)
  simp

end Representation

end

-- Hecke/GeneralLinearGroup.lean
@[expose] public section

/-!
# `GL n` of an integral domain is a Hecke subgroup of `GL n` of its fraction field

The bridge between the abstract theory of Hecke pairs and the group whose Hecke algebra carries
the Satake parameters. The two instances in mind, both proved at the end of this file, are
`GL n ℤ ≤ GL n ℚ`, the classical Hecke pair of modular forms, and `GL n ℤ_[p] ≤ GL n ℚ_[p]`,
in which the spherical Hecke algebra at `p` and its Satake parameters live.

The proof is by congruence subgroups. Given `g` in `GL n F`, clearing denominators in the
entries of `g` and of `g⁻¹` produces `a ≠ 0` in `R` with `a • g` and `a • g⁻¹` integral, and
then conjugation by `g` carries the principal congruence subgroup of level `a ^ 2` into
`GL n R`. That congruence subgroup has finite index as soon as the residue ring `R ⧸ (a ^ 2)`
is finite, which is the one arithmetic hypothesis needed; it fails, and so does the conclusion,
for a ring like `k[[t]]` with `k` infinite. For `ℤ` the residue rings are finite outright; for
`ℤ_[p]`, a discrete valuation ring, every nonzero `a` is associated to a power of `p`, and
`ℤ_[p] ⧸ (p ^ n) ≃ ZMod (p ^ n)` is finite.

## Main declarations

* `Matrix.GeneralLinearGroup.congruenceSubgroup`: the principal congruence subgroup of level
  an ideal.
* `Matrix.GeneralLinearGroup.finiteIndex_congruenceSubgroup`: it has finite index when the
  residue ring is finite.
* `Matrix.GeneralLinearGroup.isHeckePair_integralSubgroup`: `GL n R` is a Hecke subgroup of
  `GL n F` when every nonzero residue ring of `R` is finite.
* `Matrix.GeneralLinearGroup.isHeckePair_integralSubgroup_int` and
  `Matrix.GeneralLinearGroup.isHeckePair_integralSubgroup_padic`: the two instances.
-/

open scoped Pointwise

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The **principal congruence subgroup** of level `I`: the matrices in `GL n R` congruent to
the identity modulo `I`. -/
def congruenceSubgroup (I : Ideal R) : Subgroup (GL n R) :=
  MonoidHom.ker (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I))

theorem mem_congruenceSubgroup {I : Ideal R} {g : GL n R} :
    g ∈ congruenceSubgroup I ↔
      ∀ i j, (g : Matrix n n R) i j - (1 : Matrix n n R) i j ∈ I := by
  rw [congruenceSubgroup, MonoidHom.mem_ker]
  constructor
  · intro h i j
    have := congrArg (fun u : GL n (R ⧸ I) => (u : Matrix n n (R ⧸ I)) i j) h
    simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply, apply_ite,
      ← Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.Quotient.eq_zero_iff_mem] using this
  · intro h
    ext i j
    have := h i j
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem] at this
    simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply, apply_ite] using this

/-- The principal congruence subgroup has finite index when the residue ring is finite. -/
instance finiteIndex_congruenceSubgroup (I : Ideal R) [Finite (R ⧸ I)] :
    (congruenceSubgroup (n := n) I).FiniteIndex := by
  have : Finite (GL n (R ⧸ I)) := inferInstance
  have : Finite (GL n R ⧸ congruenceSubgroup (n := n) I) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective
      (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)))
  exact ⟨Subgroup.index_ne_zero_of_finite⟩

/-! ### A concrete instance

The classical principal congruence subgroup `Γ(N) ≤ GL n ℤ` has finite index. This is the
`R = ℤ` case, and checks that the `Finite (R ⧸ I)` hypothesis is one that real examples meet. -/

example (N : ℕ) [NeZero N] :
    (congruenceSubgroup (n := Fin 2) (Ideal.span {(N : ℤ)})).FiniteIndex := by
  have : Finite (ℤ ⧸ Ideal.span {(N : ℤ)}) :=
    Finite.of_equiv _ (Int.quotientSpanNatEquivZMod N).symm.toEquiv
  infer_instance

section Integral

variable {S : Type*} [CommRing S]

theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := n) f) := by
  intro g h hgh
  ext i j
  have h2 := congrArg (fun u : GL n S => (u : Matrix n n S) i j) hgh
  simp only [Matrix.GeneralLinearGroup.map_apply] at h2
  exact hf h2

variable (n R)
variable (F : Type*) [Field F] [Algebra R F]

/-- `GL n R` viewed inside `GL n F`. -/
def integralSubgroup : Subgroup (GL n F) :=
  (Matrix.GeneralLinearGroup.map (algebraMap R F)).range

variable {n R F}

theorem mem_integralSubgroup_iff {g : GL n F} :
    g ∈ integralSubgroup n R F ↔
      ∃ u : GL n R, Matrix.GeneralLinearGroup.map (algebraMap R F) u = g :=
  Iff.rfl

/-- A matrix over `F` all of whose entries come from `R`. -/
def HasIntegralEntries (M : Matrix n n F) : Prop :=
  ∀ i j, M i j ∈ (algebraMap R F).range

namespace HasIntegralEntries

variable {M N : Matrix n n F}

omit [DecidableEq n] in
theorem mul (hM : HasIntegralEntries (R := R) M) (hN : HasIntegralEntries (R := R) N) :
    HasIntegralEntries (R := R) (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hM i k) (hN k j)

omit [Fintype n] [DecidableEq n] in
theorem add (hM : HasIntegralEntries (R := R) M) (hN : HasIntegralEntries (R := R) N) :
    HasIntegralEntries (R := R) (M + N) := fun i j =>
  Subring.add_mem _ (hM i j) (hN i j)

omit [Fintype n] in
theorem one : HasIntegralEntries (R := R) (1 : Matrix n n F) := fun i j => by
  rw [Matrix.one_apply]
  split <;> simp

end HasIntegralEntries

/-- A matrix over `F` which is integral and has integral inverse comes from `GL n R`. -/
theorem mem_integralSubgroup_of_integral {g : GL n F}
    (hinj : Function.Injective (algebraMap R F))
    (hg : HasIntegralEntries (R := R) (g : Matrix n n F))
    (hg' : HasIntegralEntries (R := R) ((g⁻¹ : GL n F) : Matrix n n F)) :
    g ∈ integralSubgroup n R F := by
  choose M hM using hg
  choose N hN using hg'
  have hmapinj : Function.Injective ((algebraMap R F).mapMatrix (m := n)) := by
    intro x y hxy
    ext i j
    exact hinj (congrArg (fun P : Matrix n n F => P i j) hxy)
  have hMF : (algebraMap R F).mapMatrix (Matrix.of M) = (g : Matrix n n F) := by
    ext i j; exact hM i j
  have hNF : (algebraMap R F).mapMatrix (Matrix.of N) = ((g⁻¹ : GL n F) : Matrix n n F) := by
    ext i j; exact hN i j
  have h1 : Matrix.of M * Matrix.of N = 1 := by
    apply hmapinj
    rw [map_mul, hMF, hNF, map_one]
    exact g.mul_inv
  have h2 : Matrix.of N * Matrix.of M = 1 := by
    apply hmapinj
    rw [map_mul, hMF, hNF, map_one]
    exact g.inv_mul
  refine ⟨⟨Matrix.of M, Matrix.of N, h1, h2⟩, ?_⟩
  ext i j
  simpa [Matrix.GeneralLinearGroup.map_apply] using hM i j

section Denominators

variable [IsDomain R] [IsFractionRing R F]

/-- Clearing denominators: some nonzero `a : R` makes both `g` and `g⁻¹` integral. -/
theorem exists_common_denom (g : GL n F) :
    ∃ a : R, a ≠ 0 ∧ HasIntegralEntries (R := R) (a • (g : Matrix n n F)) ∧
      HasIntegralEntries (R := R) (a • ((g⁻¹ : GL n F) : Matrix n n F)) := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun x : (n × n) ⊕ (n × n) => Sum.elim
      (fun p : n × n => (g : Matrix n n F) p.1 p.2)
      (fun p : n × n => ((g⁻¹ : GL n F) : Matrix n n F) p.1 p.2) x)
  refine ⟨(b : R), nonZeroDivisors.coe_ne_zero b, fun i j => ?_, fun i j => ?_⟩
  · have h := hb (Sum.inl (i, j))
    obtain ⟨r, hr⟩ := h
    exact ⟨r, by simpa using hr⟩
  · have h := hb (Sum.inr (i, j))
    obtain ⟨r, hr⟩ := h
    exact ⟨r, by simpa using hr⟩

omit [IsDomain R] [IsFractionRing R F] in
/-- The key computation: if `a` clears the denominators of `g` and `g⁻¹`, then conjugation by
`g` carries the congruence subgroup of level `a ^ 2` into the integral matrices. Writing
`k = 1 + a ^ 2 * m`, the conjugate is `1 + (a * g) * m * (a * g⁻¹)`, in which every factor is
integral. -/
theorem hasIntegralEntries_conj {a : R} {g : GL n F}
    (hg : HasIntegralEntries (R := R) (a • (g : Matrix n n F)))
    (hg' : HasIntegralEntries (R := R) (a • ((g⁻¹ : GL n F) : Matrix n n F)))
    {k : GL n R} (hk : k ∈ congruenceSubgroup (n := n) (Ideal.span {a * a})) :
    HasIntegralEntries (R := R) ((g : Matrix n n F) *
      ((Matrix.GeneralLinearGroup.map (algebraMap R F) k : GL n F) : Matrix n n F) *
      ((g⁻¹ : GL n F) : Matrix n n F)) := by
  have hmem := mem_congruenceSubgroup.mp hk
  choose m hm using fun i j => Ideal.mem_span_singleton'.mp (hmem i j)
  set MF : Matrix n n F := Matrix.of fun i j => algebraMap R F (m i j) with hMFdef
  have hMF : HasIntegralEntries (R := R) MF := fun i j => ⟨m i j, rfl⟩
  have hk_eq : ((Matrix.GeneralLinearGroup.map (algebraMap R F) k : GL n F) : Matrix n n F)
      = 1 + (a * a) • MF := by
    ext i j
    have hij : (k : Matrix n n R) i j = (1 : Matrix n n R) i j + m i j * (a * a) := by
      rw [hm i j]; ring
    simp only [Matrix.GeneralLinearGroup.map_apply, Matrix.add_apply, Matrix.smul_apply,
      hMFdef, Matrix.of_apply]
    rw [hij, map_add, map_mul, Algebra.smul_def]
    simp [Matrix.one_apply]
    ring
  rw [hk_eq]
  have hmulinv : (g : Matrix n n F) * ((g⁻¹ : GL n F) : Matrix n n F) = 1 := g.mul_inv
  have e2 : (g : Matrix n n F) * (1 + (a * a) • MF) * ((g⁻¹ : GL n F) : Matrix n n F)
      = 1 + (a • (g : Matrix n n F)) * MF * (a • ((g⁻¹ : GL n F) : Matrix n n F)) := by
    rw [mul_add, mul_one, add_mul, hmulinv]
    congr 1
    simp [smul_smul, Matrix.mul_assoc]
  rw [e2]
  exact HasIntegralEntries.one.add ((hg.mul hMF).mul hg')

omit [IsDomain R] [IsFractionRing R F] in
/-- Conjugation by `g` carries the congruence subgroup of level `a ^ 2` into `GL n R`. -/
theorem conj_map_mem_integralSubgroup {a : R} {g : GL n F}
    (hinj : Function.Injective (algebraMap R F))
    (hg : HasIntegralEntries (R := R) (a • (g : Matrix n n F)))
    (hg' : HasIntegralEntries (R := R) (a • ((g⁻¹ : GL n F) : Matrix n n F)))
    {k : GL n R} (hk : k ∈ congruenceSubgroup (n := n) (Ideal.span {a * a})) :
    g * (Matrix.GeneralLinearGroup.map (algebraMap R F) k) * g⁻¹ ∈ integralSubgroup n R F := by
  refine mem_integralSubgroup_of_integral hinj ?_ ?_
  · simpa using hasIntegralEntries_conj hg hg' hk
  · have hinvform : (g * (Matrix.GeneralLinearGroup.map (algebraMap R F) k) * g⁻¹)⁻¹
        = g * (Matrix.GeneralLinearGroup.map (algebraMap R F) k⁻¹) * g⁻¹ := by
      simp [mul_assoc]
    rw [hinvform]
    simpa using hasIntegralEntries_conj hg hg' (inv_mem hk)

end Denominators

section HeckePair

variable [IsDomain R] [IsFractionRing R F]

/-- **`GL n R` is a Hecke subgroup of `GL n F`**, when every nonzero residue ring of `R` is
finite. This is the hypothesis satisfied by `ℤ` and by the ring of integers of a
nonarchimedean local field, and it cannot be dropped: for `R = k⟦t⟧` with `k` infinite,
`GL n R` is not a Hecke subgroup of `GL n (k⦅t⦆)`. -/
theorem isHeckePair_integralSubgroup
    (hfin : ∀ a : R, a ≠ 0 → Finite (R ⧸ Ideal.span {a})) :
    Subgroup.IsHeckePair (integralSubgroup n R F) := by
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hφinj := map_injective (n := n) hinj
  refine Subgroup.isHeckePair_of_relIndex fun g => ?_
  obtain ⟨a, ha, hga, hga'⟩ := exists_common_denom (n := n) (R := R) g
  have : Finite (R ⧸ Ideal.span {a * a}) := hfin _ (mul_ne_zero ha ha)
  set e : GL n R ≃* ↥(integralSubgroup n R F) := MonoidHom.ofInjective hφinj with he
  set H := (ConjAct.toConjAct g • integralSubgroup n R F).subgroupOf (integralSubgroup n R F)
    with hH
  have hle : congruenceSubgroup (n := n) (Ideal.span {a * a}) ≤
      H.comap (e : GL n R →* ↥(integralSubgroup n R F)) := by
    intro k hk
    simp only [Subgroup.mem_comap, hH, Subgroup.mem_subgroupOf]
    show (↑(e k) : GL n F) ∈ ConjAct.toConjAct g • integralSubgroup n R F
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have hmain := conj_map_mem_integralSubgroup (g := g⁻¹) hinj hga' (by simpa using hga) hk
    have hcoe : ((e k : ↥(integralSubgroup n R F)) : GL n F)
        = Matrix.GeneralLinearGroup.map (algebraMap R F) k := rfl
    rw [hcoe]
    simpa [ConjAct.smul_def] using hmain
  have hdvd := Subgroup.index_dvd_of_le hle
  have hne : (congruenceSubgroup (n := n) (Ideal.span {a * a})).index ≠ 0 :=
    Subgroup.FiniteIndex.index_ne_zero
  have hcomap : (H.comap (e : GL n R →* ↥(integralSubgroup n R F))).index = H.index :=
    Subgroup.index_comap_of_surjective _ e.surjective
  rw [Subgroup.relIndex, ← hH, ← hcomap]
  intro hzero
  exact hne (Nat.eq_zero_of_zero_dvd (hzero ▸ hdvd))

/-- The classical Hecke pair: `GL n ℤ` inside `GL n ℚ`. -/
theorem isHeckePair_integralSubgroup_int :
    Subgroup.IsHeckePair (integralSubgroup n ℤ ℚ) :=
  isHeckePair_integralSubgroup fun a ha => by
    have : NeZero a := ⟨ha⟩
    infer_instance

end HeckePair

end Integral

end Matrix.GeneralLinearGroup

/-! ### The `p`-adic Hecke pair

`GL n ℤ_[p]` is a Hecke subgroup of `GL n ℚ_[p]`. This is the instance of
`Matrix.GeneralLinearGroup.isHeckePair_integralSubgroup` in which the spherical Hecke algebra
and its Satake parameters live, so it is what makes those definitions concrete rather than
hypothetical. The one thing to check is that the residue rings of `ℤ_[p]` are finite. -/

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- The residue rings of `ℤ_[p]` are finite. -/
theorem finite_quotient_span_singleton {a : ℤ_[p]} (ha : a ≠ 0) :
    Finite (ℤ_[p] ⧸ Ideal.span {a}) := by
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha
    (PadicInt.irreducible_p (p := p))
  have hspan : Ideal.span {a} = Ideal.span {(p : ℤ_[p]) ^ n} :=
    Ideal.span_singleton_eq_span_singleton.mpr hn
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Nat.Prime.ne_zero Fact.out)⟩
  rw [hspan, ← PadicInt.ker_toZModPow n]
  exact Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective
    (ZMod.ringHom_surjective (PadicInt.toZModPow n))).symm.toEquiv

end PadicInt

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]

/-- **`GL n ℤ_[p]` is a Hecke subgroup of `GL n ℚ_[p]`**, so the spherical Hecke operators and
Satake parameters exist for it with no further hypotheses. -/
theorem isHeckePair_integralSubgroup_padic :
    Subgroup.IsHeckePair (integralSubgroup n ℤ_[p] ℚ_[p]) :=
  isHeckePair_integralSubgroup fun _ ha => PadicInt.finite_quotient_span_singleton ha

end Matrix.GeneralLinearGroup

end

-- Hecke/Satake.lean
@[expose] public section

/-!
# Spherical Hecke operators and Satake parameters

The spherical Hecke operators of `GL n` are the operators `T (p, i)` attached to the double
cosets of the diagonal matrices `diag (ϖ, …, ϖ, 1, …, 1)` with `i` entries `ϖ`; since
`GL n R` is a Hecke subgroup of `GL n F` by
`Matrix.GeneralLinearGroup.isHeckePair_integralSubgroup`, they exist with no extra
hypotheses. The Satake parameters of a simultaneous eigenvector, with eigensystem `a`
normalised so that `a 0 = 1`, are the multiset of roots of its Hecke polynomial

`∑ i, (-1) ^ i * p ^ (i.choose 2) * a i * X ^ (n - i)`.

The first half of this file is the eigenvalue combinatorics — the Hecke polynomial, its
roots, and the functorial transfers on them — and needs no Hecke theory at all; the second
half constructs the operators and their eigenvectors, whose eigensystems instantiate it.

Defining the parameters this way — as the roots of the Hecke polynomial — rather than through
the Satake isomorphism `ℋ (GL n F, GL n 𝒪) ≃ ℂ[X₁^±, …, Xₙ^±] ^ (Sₙ)` is deliberate. The
isomorphism is a theorem about a general reductive group, and stating it needs the dual group
and root datum, none of which Mathlib has; the roots of the Hecke polynomial are elementary and
are exactly what the local factor

`L (s, π, p) ⁻¹ = ∏ j, (1 - α j * p ^ (-s))`

of an automorphic `L`-function is built from, which is all that is needed to state the global
Langlands correspondence. The Satake isomorphism is then the statement that this parametrisation
is a bijection onto unramified representations, which is a theorem for later rather than part of
the definition.

## Main declarations

* `Satake.heckePolynomial`: the Hecke polynomial of an eigensystem.
* `Satake.satakeParameters`: its roots, with multiplicity, nonzero by
  `zero_notMem_satakeParameters` and so a semisimple conjugacy class in `GL n ℂ`.
* `Satake.tensorTransfer`, `Satake.symPowTransfer`, `Satake.extPowTransfer`: the effect on
  Satake parameters of the tensor product, the symmetric power and the exterior power, three
  instances of the transfer in the fifth question of Langlands.
* `Matrix.GeneralLinearGroup.T`: the spherical Hecke operator `T (ϖ, i)` on the
  `GL n R`-invariants of a representation of `GL n F`.
* `Matrix.GeneralLinearGroup.IsSphericalEigenvector`: a simultaneous eigenvector of the
  `T (ϖ, i)`, whose eigensystem is normalised (`eigenvalue_zero`) and so has exactly `n`
  Satake parameters (`card_satakeParameters`).

## Functoriality

Question 5 of Langlands asks, for quasi-split `G` and `G'` over a global field and a complex
analytic homomorphism of `L`-groups over the Galois group, whether an automorphic `π'` on `G'`
transfers to an automorphic `π` on `G` whose local components correspond under the induced local
homomorphisms. For general linear groups the transfer is visible entirely on Satake parameters:
the dual group of `GL n` is `GL n ℂ`, in which a semisimple conjugacy class is exactly an
unordered tuple of nonzero complex numbers, so an `L`-homomorphism acts as a map of multisets
and no `L`-group need be constructed. `tensorTransfer`, `symPowTransfer` and `extPowTransfer` are three standard
instances.

Langlands notes there that the case `G' = {1}`, `G = GL(1)` of the fourth and fifth questions is
the Artin reciprocity law, so reciprocity is a special case of Question 5 rather than a separate
conjecture.

*References:*
 - R. P. Langlands, *Problems in the theory of automorphic forms*, in Lectures in Modern
   Analysis and Applications III, Lecture Notes in Math. 170, Springer (1970), 18-61;
   Question 5 is global functoriality.
   https://publications.ias.edu/sites/default/files/problems-in-the-theory-of-automorphic-forms.pdf
 - I. Satake, *Theory of spherical functions on reductive algebraic groups over p-adic fields*,
   Publ. Math. IHÉS 18 (1963), 5-69
 - [J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, GTM 300
   (2024)](https://sites.duke.edu/jgetz/files/2022/04/Graduate_Text.pdf), §7
-/

open Polynomial

open scoped Pointwise

/-! ### The Hecke polynomial, its roots, and their transfers

Nothing in this half of the file involves a group: an eigensystem is any tuple
`a : Fin (n + 1) → ℂ`, and everything is multiset combinatorics over `ℂ`. -/

namespace Satake

variable {n : ℕ}

/-- The **Hecke polynomial** of an eigensystem `a` at `p`: the degree `n` polynomial whose
coefficients are the Hecke eigenvalues, normalised by the powers of `p` that make its roots the
Satake parameters. -/
noncomputable def heckePolynomial (p : ℕ) (a : Fin (n + 1) → ℂ) : ℂ[X] :=
  ∑ i : Fin (n + 1), C ((-1) ^ (i : ℕ) * (p : ℂ) ^ (i : ℕ).choose 2 * a i) * X ^ (n - (i : ℕ))

/-- The Hecke polynomial of an eigensystem over an arbitrary commutative ring, with `q` the
residue cardinality.

Every power of `q` appearing here is a nonnegative integer power, so this is the *arithmetic*
normalisation of Clozel and Gross rather than the one induced by the Satake isomorphism itself,
which is twisted by half the sum of the positive roots and so involves a square root of `q`.
Being integral, it transports along an arbitrary ring homomorphism
(`heckePolynomialOver_map`), which is what comparing Hecke eigenvalues with Frobenius
characteristic polynomials over a `p`-adic field requires. -/
noncomputable def heckePolynomialOver {R : Type*} [CommRing R] (q : ℕ) (a : Fin (n + 1) → R) :
    R[X] :=
  ∑ i : Fin (n + 1), C ((-1) ^ (i : ℕ) * (q : R) ^ (i : ℕ).choose 2 * a i) * X ^ (n - (i : ℕ))

/-- Over `ℂ` the two agree, so the exponents of `heckePolynomial` are exactly the arithmetic
ones. -/
theorem heckePolynomial_eq_heckePolynomialOver (p : ℕ) (a : Fin (n + 1) → ℂ) :
    heckePolynomial p a = heckePolynomialOver p a := rfl

/-- The arithmetically normalised Hecke polynomial transports along a ring homomorphism. -/
theorem heckePolynomialOver_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : ℕ)
    (a : Fin (n + 1) → R) :
    (heckePolynomialOver q a).map φ = heckePolynomialOver q (fun i => φ (a i)) := by
  simp [heckePolynomialOver, Polynomial.map_sum]

theorem natDegree_heckePolynomial_le (p : ℕ) (a : Fin (n + 1) → ℂ) :
    (heckePolynomial p a).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (Nat.sub_le _ _))

@[simp]
theorem coeff_heckePolynomial_natDegree (p : ℕ) (a : Fin (n + 1) → ℂ) :
    (heckePolynomial p a).coeff n = a 0 := by
  rw [heckePolynomial, finsetSum_coeff]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have : n - (i : ℕ) ≠ n := by
      have := i.is_lt
      omega
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm this), mul_zero]
  · simp

/-- The Hecke polynomial of a normalised eigensystem is monic of degree `n`. -/
theorem monic_heckePolynomial {p : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 = 1) :
    (heckePolynomial p a).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (natDegree_heckePolynomial_le p a)
    (by rw [coeff_heckePolynomial_natDegree, ha])

theorem natDegree_heckePolynomial {p : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 = 1) :
    (heckePolynomial p a).natDegree = n :=
  le_antisymm (natDegree_heckePolynomial_le p a)
    (le_natDegree_of_ne_zero (by
      rw [coeff_heckePolynomial_natDegree, ha]; exact one_ne_zero))

/-- The **Satake parameters** of an eigensystem: the roots of its Hecke polynomial, with
multiplicity. -/
noncomputable def satakeParameters (p : ℕ) (a : Fin (n + 1) → ℂ) : Multiset ℂ :=
  (heckePolynomial p a).roots

/-- There are `n` Satake parameters, counted with multiplicity: `ℂ` is algebraically closed. -/
theorem card_satakeParameters {p : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 = 1) :
    Multiset.card (satakeParameters p a) = n := by
  rw [satakeParameters,
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)),
    natDegree_heckePolynomial ha]

@[simp]
theorem coeff_zero_heckePolynomial (p : ℕ) (a : Fin (n + 1) → ℂ) :
    (heckePolynomial p a).coeff 0 = (-1) ^ n * (p : ℂ) ^ n.choose 2 * a (Fin.last n) := by
  rw [heckePolynomial, finsetSum_coeff, Finset.sum_eq_single (Fin.last n)]
  · simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, coeff_C_zero]
  · intro i _ hi
    have hi' : (i : ℕ) ≠ n := fun h => hi (Fin.ext (by simpa using h))
    have hne : n - (i : ℕ) ≠ 0 := by have := i.is_lt; omega
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hne), mul_zero]
  · simp

/-- The Satake parameters are nonzero, so the multiset really is a semisimple conjugacy class
in `GL n ℂ`. The hypothesis on the top eigenvalue holds for a spherical eigenvector, the
corresponding Hecke operator being at a central and hence invertible element. -/
theorem zero_notMem_satakeParameters {p : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 = 1)
    (hp : (p : ℂ) ≠ 0) (hlast : a (Fin.last n) ≠ 0) : (0 : ℂ) ∉ satakeParameters p a := by
  intro hmem
  rw [satakeParameters, mem_roots (monic_heckePolynomial ha).ne_zero] at hmem
  have h0 : (heckePolynomial p a).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact hmem
  rw [coeff_zero_heckePolynomial] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    · exact absurd h' (pow_ne_zero _ hp)
  · exact hlast h

/-! ### Transfer of Satake parameters

For `GL n` the dual group is `GL n ℂ`, and a semisimple conjugacy class in `GL n ℂ` is exactly
an unordered `n`-tuple of nonzero complex numbers, which is exactly a multiset of Satake
parameters. So an `L`-homomorphism between general linear groups acts on Satake parameters as
an explicit operation on multisets, and the fifth question of Langlands can be stated for these
groups without constructing `L`-groups at all. -/

/-- Transfer of Satake parameters along the tensor product `GL n ℂ × GL m ℂ → GL (n * m) ℂ`:
the Rankin-Selberg case. -/
def tensorTransfer (α β : Multiset ℂ) : Multiset ℂ := α.bind fun x => β.map (x * ·)

@[simp]
theorem card_tensorTransfer (α β : Multiset ℂ) :
    Multiset.card (tensorTransfer α β) = Multiset.card α * Multiset.card β := by
  simp [tensorTransfer, Multiset.card_bind]

theorem zero_notMem_tensorTransfer {α β : Multiset ℂ} (hα : (0 : ℂ) ∉ α) (hβ : (0 : ℂ) ∉ β) :
    (0 : ℂ) ∉ tensorTransfer α β := by
  intro hmem
  rw [tensorTransfer, Multiset.mem_bind] at hmem
  obtain ⟨x, hx, hmem'⟩ := hmem
  rw [Multiset.mem_map] at hmem'
  obtain ⟨y, hy, hxy⟩ := hmem'
  rcases mul_eq_zero.mp hxy with h | h
  · exact hα (h ▸ hx)
  · exact hβ (h ▸ hy)

/-- Transfer of Satake parameters along the `k`-th symmetric power `GL 2 ℂ → GL (k + 1) ℂ`. -/
def symPowTransfer (k : ℕ) (α β : ℂ) : Multiset ℂ :=
  (Multiset.range (k + 1)).map fun i => α ^ i * β ^ (k - i)

@[simp]
theorem card_symPowTransfer (k : ℕ) (α β : ℂ) :
    Multiset.card (symPowTransfer k α β) = k + 1 := by
  simp [symPowTransfer]

theorem zero_notMem_symPowTransfer {k : ℕ} {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (0 : ℂ) ∉ symPowTransfer k α β := by
  intro hmem
  rw [symPowTransfer, Multiset.mem_map] at hmem
  obtain ⟨i, -, hi⟩ := hmem
  rcases mul_eq_zero.mp hi with h | h
  · exact absurd h (pow_ne_zero _ hα)
  · exact absurd h (pow_ne_zero _ hβ)

/-- Reflecting `{0, …, n}` about its midpoint permutes it. -/
theorem _root_.Multiset.range_map_sub (n : ℕ) :
    (Multiset.range (n + 1)).map (fun i => n - i) = Multiset.range (n + 1) := by
  have h : (List.range (n + 1)).map (fun i => n - i) = (List.range (n + 1)).reverse := by
    rw [List.range_eq_range', List.reverse_range', ← List.range_eq_range']
    congr 1
    funext i
    omega
  calc (Multiset.range (n + 1)).map (fun i => n - i)
      = ↑((List.range (n + 1)).map fun i => n - i) := by rw [Multiset.range, Multiset.map_coe]
    _ = ↑((List.range (n + 1)).reverse) := by rw [h]
    _ = Multiset.range (n + 1) := Multiset.coe_reverse _

/-- The symmetric power transfer does not depend on the ordering of the two parameters:
reindexing `i ↦ k - i` swaps the roles of `α` and `β`. So it is well defined on the
*unordered* pair of Satake parameters of an eigenform on `GL 2`, as a transfer of semisimple
conjugacy classes should be. -/
theorem symPowTransfer_comm (k : ℕ) (α β : ℂ) :
    symPowTransfer k α β = symPowTransfer k β α := by
  rw [symPowTransfer, symPowTransfer]
  conv_rhs => rw [← Multiset.range_map_sub k, Multiset.map_map]
  refine Multiset.map_congr rfl fun i hi => ?_
  rw [Multiset.mem_range] at hi
  have hki : k - (k - i) = i := by omega
  simp only [Function.comp_apply, hki]
  ring

/-- Transfer of Satake parameters along the `k`-th symmetric power
`GL m ℂ → GL ((m + k - 1).choose k) ℂ`, the parameters given as an indexed family
`α : Fin m → ℂ`: the monomials of degree `k` in the parameters, one for each unordered
`k`-tuple of indices. By `symPowTransferFamily_comp_perm` the result depends only on the
multiset of parameters, so this is well defined on semisimple conjugacy classes; for `m = 2`
it is the transfer of `symPowTransfer`. -/
noncomputable def symPowTransferFamily {m : ℕ} (k : ℕ) (α : Fin m → ℂ) : Multiset ℂ :=
  (Finset.univ : Finset (Sym (Fin m) k)).val.map fun s : Sym (Fin m) k =>
    ((s : Multiset (Fin m)).map α).prod

/-- The `k`-th symmetric power of `GL m` lands in `GL ((m + k - 1).choose k)`: there are
`multichoose m k` monomials of degree `k` in `m` variables. -/
@[simp]
theorem card_symPowTransferFamily {m : ℕ} (k : ℕ) (α : Fin m → ℂ) :
    Multiset.card (symPowTransferFamily k α) = (m + k - 1).choose k := by
  rw [symPowTransferFamily, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_fin]

theorem zero_notMem_symPowTransferFamily {m k : ℕ} {α : Fin m → ℂ} (hα : ∀ j, α j ≠ 0) :
    (0 : ℂ) ∉ symPowTransferFamily k α := by
  intro hmem
  rw [symPowTransferFamily, Multiset.mem_map] at hmem
  obtain ⟨s, -, hs⟩ := hmem
  refine Multiset.prod_ne_zero ?_ hs
  intro h0
  rw [Multiset.mem_map] at h0
  obtain ⟨j, -, hj⟩ := h0
  exact hα j hj

/-- The symmetric power transfer depends only on the *multiset* of parameters: reindexing
the family by a permutation leaves it unchanged, since it just permutes the monomials. -/
theorem symPowTransferFamily_comp_perm {m k : ℕ} (α : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    symPowTransferFamily k (α ∘ σ) = symPowTransferFamily k α := by
  rw [symPowTransferFamily, symPowTransferFamily]
  have he : ((Finset.univ : Finset (Sym (Fin m) k)).val.map (Sym.equivCongr σ))
      = (Finset.univ : Finset (Sym (Fin m) k)).val := by
    have h := congrArg Finset.val (Finset.map_univ_equiv (Sym.equivCongr σ (n := k)))
    rw [Finset.map_val, Equiv.coe_toEmbedding] at h
    exact h
  conv_rhs => rw [← he, Multiset.map_map]
  refine Multiset.map_congr rfl fun s _ => ?_
  show ((s : Multiset (Fin m)).map (α ∘ σ)).prod
    = (((Sym.map σ s : Sym (Fin m) k) : Multiset (Fin m)).map α).prod
  rw [Sym.coe_map, Multiset.map_map]

/-- Transfer of Satake parameters along the `k`-th exterior power
`GL n ℂ → GL (n.choose k) ℂ`: the products of the parameters over the `k`-element
sub-multisets. -/
def extPowTransfer (k : ℕ) (α : Multiset ℂ) : Multiset ℂ :=
  (α.powersetCard k).map Multiset.prod

@[simp]
theorem card_extPowTransfer (k : ℕ) (α : Multiset ℂ) :
    Multiset.card (extPowTransfer k α) = (Multiset.card α).choose k := by
  simp [extPowTransfer]

theorem zero_notMem_extPowTransfer {k : ℕ} {α : Multiset ℂ} (hα : (0 : ℂ) ∉ α) :
    (0 : ℂ) ∉ extPowTransfer k α := by
  intro hmem
  rw [extPowTransfer, Multiset.mem_map] at hmem
  obtain ⟨s, hs, hprod⟩ := hmem
  have hsub : s ≤ α := (Multiset.mem_powersetCard.mp hs).1
  exact Multiset.prod_ne_zero (fun h => hα (Multiset.mem_of_le hsub h)) hprod

/-- The top exterior power is the determinant: `Λ ^ n` of an `n`-tuple of parameters is the
single product of them all. -/
theorem extPowTransfer_card (α : Multiset ℂ) :
    extPowTransfer (Multiset.card α) α = {α.prod} := by
  rw [extPowTransfer, Multiset.powersetCard_self, Multiset.map_singleton]

end Satake

/-! ### The spherical Hecke operators `T i`

The Hecke operators of `GL n` attached to the double cosets of the diagonal matrices
`diag (ϖ, …, ϖ, 1, …, 1)`. Their eigenvalues on a spherical vector are the coefficients of
the Hecke polynomial above, whose roots are the Satake parameters. -/

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- The diagonal element of `GL n F` with `u` in the positions in `s` and `1` elsewhere. -/
def diagOn (u : Fˣ) (s : Finset n) : GL n F where
  val := Matrix.diagonal fun j => if j ∈ s then (u : F) else 1
  inv := Matrix.diagonal fun j => if j ∈ s then ((u⁻¹ : Fˣ) : F) else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    split <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    split <;> simp

@[simp]
theorem coe_diagOn (u : Fˣ) (s : Finset n) :
    (diagOn u s : Matrix n n F) = Matrix.diagonal fun j => if j ∈ s then (u : F) else 1 := rfl

@[simp]
theorem diagOn_empty (u : Fˣ) : diagOn u (∅ : Finset n) = 1 := by
  ext i j
  simp [diagOn, Matrix.diagonal, Matrix.one_apply]

section Operators

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra R F] [IsFractionRing R F]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL n F) V)

/-- The **spherical Hecke operator** attached to `diag (ϖ, …, ϖ, 1, …, 1)`, with `ϖ` in the
positions in `s`, acting on the `GL n R`-invariants. -/
noncomputable def sphericalHeckeOperator
    (hfin : ∀ a : R, a ≠ 0 → Finite (R ⧸ Ideal.span {a})) (u : Fˣ) (s : Finset n) :
    ρ.subgroupInvariants (integralSubgroup n R F) →ₗ[ℂ]
      ρ.subgroupInvariants (integralSubgroup n R F) :=
  Representation.heckeOperator ρ _ (isHeckePair_integralSubgroup hfin) (diagOn u s)

end Operators

section Eigenvectors

/-! ### Spherical eigenvectors and their Satake parameters

Indexing the operators needs an order on the coordinates, so this section fixes `n = Fin m`. -/

variable {m : ℕ} {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GL (Fin m) F) V)

/-- The first `i` coordinates. -/
def initSeg (m i : ℕ) : Finset (Fin m) := {j | (j : ℕ) < i}

@[simp]
theorem initSeg_zero : initSeg m 0 = ∅ := by simp [initSeg]

/-- The spherical Hecke operator `T i`, at the double coset of
`diag (ϖ, …, ϖ, 1, …, 1)` with `i` entries equal to `ϖ`. -/
noncomputable def T (hfin : ∀ a : R, a ≠ 0 → Finite (R ⧸ Ideal.span {a})) (ϖ : Fˣ) (i : ℕ) :
    ρ.subgroupInvariants (integralSubgroup (Fin m) R F) →ₗ[ℂ]
      ρ.subgroupInvariants (integralSubgroup (Fin m) R F) :=
  sphericalHeckeOperator ρ hfin ϖ (initSeg m i)

/-- `T 0` is the identity: its double coset is that of `1`. -/
@[simp]
theorem T_zero (hfin : ∀ a : R, a ≠ 0 → Finite (R ⧸ Ideal.span {a})) (ϖ : Fˣ) :
    T ρ hfin ϖ 0 = LinearMap.id := by
  rw [T, sphericalHeckeOperator, initSeg_zero, diagOn_empty]
  exact Representation.heckeOperator_one ρ _ _

/-- `v` is a spherical Hecke eigenvector with system of eigenvalues `a`. -/
structure IsSphericalEigenvector (hfin : ∀ a : R, a ≠ 0 → Finite (R ⧸ Ideal.span {a}))
    (ϖ : Fˣ) (v : ρ.subgroupInvariants (integralSubgroup (Fin m) R F))
    (a : Fin (m + 1) → ℂ) : Prop where
  /-- An eigenvector is nonzero. -/
  ne_zero : v ≠ 0
  /-- `T i` acts by the scalar `a i`. -/
  eigen : ∀ i : Fin (m + 1), T ρ hfin ϖ (i : ℕ) v = a i • v

variable {ρ}

/-- The eigenvalue of `T 0` is `1`, so the eigenvalue system is automatically normalised and
`Satake.heckePolynomial` is monic. -/
theorem IsSphericalEigenvector.eigenvalue_zero
    {hfin : ∀ a : R, a ≠ 0 → Finite (R ⧸ Ideal.span {a})} {ϖ : Fˣ}
    {v : ρ.subgroupInvariants (integralSubgroup (Fin m) R F)} {a : Fin (m + 1) → ℂ}
    (h : IsSphericalEigenvector ρ hfin ϖ v a) : a 0 = 1 := by
  have h0 := h.eigen 0
  rw [show ((0 : Fin (m + 1)) : ℕ) = 0 from rfl, T_zero] at h0
  have : (1 - a 0) • v = 0 := by
    rw [sub_smul, one_smul, h0.symm]
    simp
  rcases smul_eq_zero.mp this with h1 | h1
  · linear_combination (norm := ring_nf) -(sub_eq_zero.mp h1)
  · exact absurd h1 h.ne_zero

/-- The **Satake parameters** of a spherical Hecke eigenvector: the roots of the Hecke
polynomial built from its eigenvalues. There are exactly `m` of them, with multiplicity, by
`Satake.card_satakeParameters` together with `IsSphericalEigenvector.eigenvalue_zero`. -/
noncomputable def IsSphericalEigenvector.satakeParameters (p : ℕ)
    {hfin : ∀ a : R, a ≠ 0 → Finite (R ⧸ Ideal.span {a})} {ϖ : Fˣ}
    {v : ρ.subgroupInvariants (integralSubgroup (Fin m) R F)} {a : Fin (m + 1) → ℂ}
    (_h : IsSphericalEigenvector ρ hfin ϖ v a) : Multiset ℂ :=
  Satake.satakeParameters p a

theorem IsSphericalEigenvector.card_satakeParameters (p : ℕ)
    {hfin : ∀ a : R, a ≠ 0 → Finite (R ⧸ Ideal.span {a})} {ϖ : Fˣ}
    {v : ρ.subgroupInvariants (integralSubgroup (Fin m) R F)} {a : Fin (m + 1) → ℂ}
    (h : IsSphericalEigenvector ρ hfin ϖ v a) :
    Multiset.card (h.satakeParameters p) = m :=
  Satake.card_satakeParameters h.eigenvalue_zero

end Eigenvectors

end Matrix.GeneralLinearGroup

end

-- Hecke/AdelicAction.lean
@[expose] public section

/-!
# The spherical Hecke operators at `p` acting on automorphic forms

The local-to-global layer: the embedding `GL n K_v →* GL n 𝔸ᶠ` placing a local matrix at the
place `v` and the identity matrix at every other place, its specialisation
`GL n ℚ_[p] →* GL n 𝔸ᶠ[ℤ, ℚ]`, and the action of the spherical Hecke algebra at `p` on
automorphic forms obtained by pulling back right translation along it. Since `GL n ℤ_[p]` is
a Hecke pair (`Matrix.GeneralLinearGroup.isHeckePair_integralSubgroup_padic`), the spherical
Hecke operators of `FormalConjecturesForMathlib.NumberTheory.Hecke.Satake` then act on the
`GL n ℤ_[p]`-invariant automorphic forms directly, and no Hecke pair inside `GL n 𝔸ᶠ` is
needed.

The embedding is not induced by a ring homomorphism `K_v → 𝔸ᶠ`: placing an element at one
place and zero elsewhere does not preserve `1`. It is multiplicative on matrices because the
off-`v` components are all the identity matrix, whose products are again the identity.

## Main declarations

* `IsDedekindDomain.FiniteAdeleRing.localGL`: the group homomorphism
  `GL n K_v →* GL n 𝔸ᶠ[R, K]` at a place `v` of a Dedekind domain, built from the matrix
  `IsDedekindDomain.FiniteAdeleRing.localMatrix`.
* `Matrix.GeneralLinearGroup.padicToFiniteAdeles`: its specialisation
  `GL n ℚ_[p] →* GL n 𝔸ᶠ[ℤ, ℚ]`, through Mathlib's identification of `ℚ_[p]` with the
  completion of `ℚ` at the height-one prime `(p)` of `ℤ` (`Padic.adicCompletionEquiv`).
* `Matrix.GeneralLinearGroup.localRepresentation` and
  `Matrix.GeneralLinearGroup.IsUnramifiedAt`: right translation on the automorphic forms
  restricted to `GL n ℚ_[p]`, and invariance under (the image of) `GL n ℤ_[p]`.
* `Matrix.GeneralLinearGroup.adelicHeckeT p i`: the spherical Hecke operator `T_{p,i}`, at
  the double coset of `diag (p, …, p, 1, …, 1)` with `i` entries `p`, acting on the
  unramified-at-`p` automorphic forms.
-/

/-! ### The local embedding `GL n K_v →* GL n 𝔸ᶠ` at one place -/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Classical in
/-- The adele equal to `x` at `v` and to the image of `y : K` at every other place. -/
noncomputable def singleAt (v : HeightOneSpectrum R) (x : v.adicCompletion K) (y : R) :
    𝔸ᶠ[R, K] :=
  RestrictedProduct.mk
    (Function.update (fun w : HeightOneSpectrum R => (algebraMap R (w.adicCompletion K)) y) v x)
    (by
      filter_upwards [Set.Finite.compl_mem_cofinite (Set.finite_singleton v)] with w hw
      have hwv : w ≠ v := by simpa using hw
      simp only [Function.update_of_ne hwv]
      exact coe_mem_adicCompletionIntegers w y)

@[simp]
theorem singleAt_apply_self (v : HeightOneSpectrum R) (x : v.adicCompletion K) (y : R) :
    singleAt v x y v = x := by
  classical
  show Function.update
    (fun w : HeightOneSpectrum R => (algebraMap R (w.adicCompletion K)) y) v x v = x
  simp

open scoped Classical in
@[simp]
theorem singleAt_apply_of_ne {v w : HeightOneSpectrum R} (hw : w ≠ v)
    (x : v.adicCompletion K) (y : R) :
    singleAt v x y w = (algebraMap R (w.adicCompletion K)) y := by
  show Function.update
    (fun u : HeightOneSpectrum R => (algebraMap R (u.adicCompletion K)) y) v x w = _
  simp [Function.update_of_ne hw]

@[simp] theorem mul_apply (a b : 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    (a * b) v = a v * b v := rfl

@[simp] theorem one_apply (v : HeightOneSpectrum R) : (1 : 𝔸ᶠ[R, K]) v = 1 := rfl

@[simp] theorem zero_apply (v : HeightOneSpectrum R) : (0 : 𝔸ᶠ[R, K]) v = 0 := rfl

@[simp] theorem add_apply (a b : 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    (a + b) v = a v + b v := rfl

variable (R K) in
/-- Evaluation of a finite adele at the place `v`, as a ring homomorphism. -/
def evalRingHom (v : HeightOneSpectrum R) : 𝔸ᶠ[R, K] →+* v.adicCompletion K where
  toFun a := a v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v :=
  map_sum (evalRingHom R K v) f s

open scoped Classical in
/-- The matrix over `𝔸ᶠ` equal to `M` at `v` and to the identity matrix elsewhere. -/
noncomputable def localMatrix (v : HeightOneSpectrum R)
    (M : Matrix n n (v.adicCompletion K)) : Matrix n n 𝔸ᶠ[R, K] :=
  Matrix.of fun i j => singleAt v (M i j) (if i = j then 1 else 0)

omit [Fintype n] in
@[simp]
theorem localMatrix_apply_self (v : HeightOneSpectrum R) (M : Matrix n n (v.adicCompletion K))
    (i j : n) : (localMatrix v M i j) v = M i j := by
  simp [localMatrix]

omit [Fintype n] in
theorem localMatrix_apply_of_ne {v w : HeightOneSpectrum R} (hw : w ≠ v)
    (M : Matrix n n (v.adicCompletion K)) (i j : n) :
    (localMatrix v M i j) w = (1 : Matrix n n (w.adicCompletion K)) i j := by
  classical
  rw [localMatrix, Matrix.of_apply, singleAt_apply_of_ne hw, Matrix.one_apply]
  split <;> simp

omit [Fintype n] in
theorem localMatrix_one (v : HeightOneSpectrum R) :
    localMatrix v (1 : Matrix n n (v.adicCompletion K)) = 1 := by
  ext i j w
  rcases eq_or_ne w v with rfl | hw
  · rw [localMatrix_apply_self, Matrix.one_apply, Matrix.one_apply,
      apply_ite (fun x : 𝔸ᶠ[R, K] => x w), one_apply, zero_apply]
  · rw [localMatrix_apply_of_ne hw, Matrix.one_apply, Matrix.one_apply,
      apply_ite (fun x : 𝔸ᶠ[R, K] => x w), one_apply, zero_apply]

theorem localMatrix_mul (v : HeightOneSpectrum R)
    (M N : Matrix n n (v.adicCompletion K)) :
    localMatrix v (M * N) = localMatrix v M * localMatrix v N := by
  ext i j w
  rw [Matrix.mul_apply, sum_apply]
  rcases eq_or_ne w v with rfl | hw
  · rw [localMatrix_apply_self, Matrix.mul_apply]
    simp only [mul_apply, localMatrix_apply_self]
  · rw [localMatrix_apply_of_ne hw]
    simp only [mul_apply, localMatrix_apply_of_ne hw]
    rw [← Matrix.mul_apply, one_mul]

/-- **The local embedding of general linear groups**: the group homomorphism
`GL n K_v →* GL n 𝔸ᶠ` placing a local matrix at the place `v` and the identity matrix at
every other place. It is not induced by a ring homomorphism `K_v → 𝔸ᶠ`, but it is
multiplicative because the off-`v` components are all the identity matrix. -/
noncomputable def localGL (v : HeightOneSpectrum R) :
    GL n (v.adicCompletion K) →* GL n 𝔸ᶠ[R, K] where
  toFun g :=
    ⟨localMatrix v g.val, localMatrix v g.inv,
      by rw [← localMatrix_mul, g.val_inv, localMatrix_one],
      by rw [← localMatrix_mul, g.inv_val, localMatrix_one]⟩
  map_one' := Units.ext (localMatrix_one v)
  map_mul' g h := Units.ext (localMatrix_mul v g.val h.val)

@[simp]
theorem coe_localGL (v : HeightOneSpectrum R) (g : GL n (v.adicCompletion K)) :
    (localGL v g : Matrix n n 𝔸ᶠ[R, K]) = localMatrix v (g : Matrix n n (v.adicCompletion K)) :=
  rfl

end IsDedekindDomain.FiniteAdeleRing

/-! ### The `p`-adic points inside the finite-adelic points, and the Hecke action -/

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Rat.HeightOneSpectrum

open scoped IsDedekindDomain.FiniteAdeleRing

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- The height-one prime of `ℤ` attached to a prime number `p`. -/
noncomputable def placeOfPrime (p : Nat.Primes) : HeightOneSpectrum ℤ :=
  (primesEquiv (R := ℤ)).symm p

/-- **The `p`-adic points inside the finite-adelic points**: the group homomorphism
`GL n ℚ_[p] →* GL n 𝔸ᶠ[ℤ, ℚ]` identifying `ℚ_[p]` with the completion of `ℚ` at the place
`(p)`, then placing the matrix there and the identity matrix at every other place. -/
noncomputable def padicToFiniteAdeles (p : Nat.Primes) : GL n ℚ_[p] →* GL n 𝔸ᶠ[ℤ, ℚ] :=
  (localGL (placeOfPrime p)).comp
    (Matrix.GeneralLinearGroup.map
      (Padic.adicCompletionEquiv ℤ p).toAlgEquiv.toRingEquiv.toRingHom)

/-! ### The local action on automorphic forms -/

section LocalAction

/-- Right translation on the automorphic forms, restricted to `GL n ℚ_[p]` along
`padicToFiniteAdeles`: the representation of `GL n ℚ_[p]` through which the spherical Hecke
algebra at `p` acts on the global object. -/
noncomputable def localRepresentation (p : Nat.Primes) :
    Representation ℂ (GL n ℚ_[p]) (automorphicForms n) :=
  (rightTranslation n).comp (padicToFiniteAdeles p)

/-- An automorphic form is **unramified at `p`** when it is fixed by right translation by
(the image of) `GL n ℤ_[p]`. This is the condition under which the spherical Hecke operators
at `p` act on it. -/
def IsUnramifiedAt (p : Nat.Primes) (f : automorphicForms n) : Prop :=
  f ∈ (localRepresentation p).subgroupInvariants (integralSubgroup n ℤ_[p] ℚ_[p])

theorem isUnramifiedAt_iff {p : Nat.Primes} {f : automorphicForms n} :
    IsUnramifiedAt p f ↔ ∀ g ∈ integralSubgroup n ℤ_[p] ℚ_[p],
      rightTranslation n (padicToFiniteAdeles p g) f = f :=
  Representation.mem_subgroupInvariants

end LocalAction

/-! ### The Hecke operators `T_{p,i}` -/

section HeckeOperator

/-- `p` as a unit of `ℚ_[p]`: the uniformizer at which the spherical Hecke operators sit. -/
noncomputable def padicUnit (p : Nat.Primes) : ℚ_[p]ˣ :=
  Units.mk0 ((p : ℕ) : ℚ_[p]) (Nat.cast_ne_zero.mpr p.2.ne_zero)

@[simp]
theorem val_padicUnit (p : Nat.Primes) : (padicUnit p : ℚ_[p]) = ((p : ℕ) : ℚ_[p]) := rfl

variable {m : ℕ}

/-- **The spherical Hecke operator `T_{p,i}` on automorphic forms**: the Hecke operator at
the double coset of `diag (p, …, p, 1, …, 1)`, with `i` entries `p`, acting on the
`GL m ℤ_[p]`-invariant (i.e. unramified-at-`p`) automorphic forms. It exists with no further
hypotheses because `GL m ℤ_[p]` is a Hecke subgroup of `GL m ℚ_[p]`. -/
noncomputable def adelicHeckeT (p : Nat.Primes) (i : ℕ) :
    (localRepresentation (n := Fin m) p).subgroupInvariants
        (integralSubgroup (Fin m) ℤ_[p] ℚ_[p]) →ₗ[ℂ]
      (localRepresentation (n := Fin m) p).subgroupInvariants
        (integralSubgroup (Fin m) ℤ_[p] ℚ_[p]) :=
  T (localRepresentation p) (fun _ ha => PadicInt.finite_quotient_span_singleton ha)
    (padicUnit p) i

/-- `T_{p,0}` is the identity. -/
@[simp]
theorem adelicHeckeT_zero (p : Nat.Primes) :
    adelicHeckeT (m := m) p 0 = LinearMap.id :=
  T_zero _ _ _

end HeckeOperator

end Matrix.GeneralLinearGroup

end

-- AutomorphicForm/Eigenform.lean
@[expose] public section

/-!
# Automorphic eigenforms

An **automorphic eigenform** for `GL m / ℚ`: an automorphic form in the sense of
Borel-Jacquet which, for all but finitely many primes `p`, is unramified at `p` and a
simultaneous eigenvector of the spherical Hecke operators `T_{p,i}` for all `i`.

This is a deliberately ad hoc definition, made at the level of a single form rather than of
an automorphic representation: no multiplicity one, no decomposition into local components,
and no admissibility enter. What it retains is exactly the data needed to state Langlands
functoriality for general linear groups on Satake parameters: at each unramified prime the
eigensystem `a : Fin (m + 1) → ℂ`, unique for a given form (`HasHeckeEigensystemAt.unique`),
whose Hecke polynomial has the `m` Satake parameters as roots.

## Main declarations

* `HasHeckeEigensystemAt`: the form is unramified at `p` and an eigenvector of every
  `T_{p,i}`, with eigenvalue system `a`.
* `IsAutomorphicEigenform`: the form has a Hecke eigensystem at all but finitely many `p`.
* `HasHeckeEigensystemAt.unique`: the eigensystem at `p` is unique.
* `HasHeckeEigensystemAt.card_satakeParameters`: at an unramified prime an eigenform has
  exactly `m` Satake parameters, counted with multiplicity.
-/

namespace Matrix.GeneralLinearGroup

open scoped IsDedekindDomain.FiniteAdeleRing

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

variable {m : ℕ}

/-- The form `f` has **Hecke eigensystem `a` at `p`**: it is unramified at `p`, and for every
`i` it is an eigenvector of the spherical Hecke operator `T_{p,i}` with eigenvalue `a i`. -/
def HasHeckeEigensystemAt (p : Nat.Primes) (f : automorphicForms (Fin m))
    (a : Fin (m + 1) → ℂ) : Prop :=
  ∃ hf : IsUnramifiedAt p f,
    IsSphericalEigenvector (localRepresentation p)
      (fun _ ha => PadicInt.finite_quotient_span_singleton ha) (padicUnit p) ⟨f, hf⟩ a

/-- **Automorphic eigenform** (ad hoc): an automorphic form which, for all but finitely many
primes `p`, is unramified at `p` and a simultaneous eigenvector of the spherical Hecke
operators `T_{p,i}` for all `i`. The form is automatically nonzero, an eigenvector being
nonzero by definition. -/
def IsAutomorphicEigenform (f : automorphicForms (Fin m)) : Prop :=
  ∃ S : Finset Nat.Primes, ∀ p ∉ S, ∃ a : Fin (m + 1) → ℂ, HasHeckeEigensystemAt p f a

namespace HasHeckeEigensystemAt

variable {p : Nat.Primes} {f : automorphicForms (Fin m)} {a b : Fin (m + 1) → ℂ}

theorem ne_zero (h : HasHeckeEigensystemAt p f a) : f ≠ 0 := by
  obtain ⟨hf, he⟩ := h
  intro hzero
  exact he.ne_zero (Subtype.ext hzero)

/-- The eigensystem of a form at `p` is unique: eigenvalues of a common nonzero eigenvector
agree. This is what makes the Satake parameters of an eigenform at `p` well defined. -/
theorem unique (ha : HasHeckeEigensystemAt p f a) (hb : HasHeckeEigensystemAt p f b) :
    a = b := by
  have hne := ha.ne_zero
  obtain ⟨hf, hae⟩ := ha
  obtain ⟨hf', hbe⟩ := hb
  -- find a point where `f` does not vanish
  have hval : (f : GL (Fin m) 𝔸ᶠ[ℤ, ℚ] × GL (Fin m) ℝ → ℂ) ≠ 0 :=
    fun h => hne (ZeroMemClass.coe_eq_zero.mp h)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hval
  funext i
  -- compare the two eigenvalue equations at that point
  have h3 := (hae.eigen i).symm.trans (hbe.eigen i)
  have h4 := congrArg Subtype.val h3
  rw [SetLike.val_smul, SetLike.val_smul] at h4
  have h5 := congrArg Subtype.val h4
  rw [SetLike.val_smul, SetLike.val_smul] at h5
  have h6 := congrFun h5 x
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h6
  exact mul_right_cancel₀ (by simpa using hx) h6

/-- The eigenvalue of `T_{p,0}` is `1`, so the eigensystem is normalised and its Hecke
polynomial is monic. -/
theorem eigenvalue_zero (h : HasHeckeEigensystemAt p f a) : a 0 = 1 := by
  obtain ⟨hf, he⟩ := h
  exact he.eigenvalue_zero

/-- At an unramified prime an eigenform has exactly `m` Satake parameters, counted with
multiplicity: the roots of the Hecke polynomial of its eigensystem. -/
theorem card_satakeParameters (h : HasHeckeEigensystemAt p f a) :
    Multiset.card (Satake.satakeParameters p a) = m :=
  Satake.card_satakeParameters h.eigenvalue_zero

end HasHeckeEigensystemAt

end Matrix.GeneralLinearGroup

end

-- AutomorphicForm/Algebraic.lean
@[expose] public section

/-!
# Algebraic automorphic forms

Clozel's notion of an **algebraic** automorphic form for `GL m / ℚ`, at the level of a single
form rather than of an automorphic representation. An automorphic form in the sense of
Borel-Jacquet satisfies condition (c), that the centre `Z(𝔤)` of the universal enveloping
algebra of `𝔤𝔩 m ℂ` annihilates it through an ideal of finite codimension. Here we ask for the
stronger condition that `Z(𝔤)` act by a *character* `χ`, the **infinitesimal character** of
the form, and then that `χ` be one of the characters cut out by an integral weight.

## The algebraicity condition

Clozel's condition is that the infinitesimal character be integral. Rather than parametrise
characters of `Z(𝔤)` through the Harish-Chandra isomorphism, which needs the
Poincaré-Birkhoff-Witt theorem and is not available in Mathlib, we use the equivalent
formulation: `χ` is the character by which `Z(𝔤)` acts on the highest weight vector `v_λ` of
the Verma module `M(λ)` of integral highest weight `λ`. Since `v_λ` generates `M(λ)` and `z`
is central, that is the single condition

`z - χ z ∈ Ann (v_λ) = U(𝔤) 𝔫⁺ + ∑_h U(𝔤) (h - λ h)`,

which is `vermaAnnihilator` below. This is literally Clozel's definition, extended to singular
weights, so weight `0` Maass forms are covered. Nothing has to be proved to state it; what PBW
would buy is the agreement of this parametrisation with the usual one.

## Main declarations

All in the namespace `Matrix.GeneralLinearGroup`:

* `IsStrictlyUpper` and `diagWeight`: the raising subalgebra `𝔫⁺` of `𝔤𝔩 m ℂ`, and the linear
  functional on the diagonal Cartan subalgebra `𝔥` attached to a weight.
* `vermaAnnihilator`: the left ideal of `U(𝔤𝔩 m ℂ)` annihilating the highest weight vector of
  the Verma module of highest weight `lam`.
* `HasHighestWeight` and `HasHarishChandraParameter`: a character of the centre is the one
  attached to the weight `lam`, respectively to the shifted weight `ν = lam + ρ`. Neither
  determines the weight: only its orbit under the Weyl group `S m`.
* `symPowWeightFamily`: the effect of the `k`-th symmetric power on a Harish-Chandra
  parameter, the additive analogue of `Satake.symPowTransferFamily`. This is the archimedean
  half of Langlands functoriality; see
  `FormalConjectures.Langlands.SymmetricPowerFunctoriality`.
* `archSlices`: the family of archimedean slices `y ↦ f (x, y)` of an automorphic form, the
  object that `Z(𝔤)` acts on in condition (c).
* `HasInfinitesimalCharacter`: `Z(𝔤)` acts on every archimedean slice by the scalar `χ z`. It
  is unique for a nonzero form (`HasInfinitesimalCharacter.unique`) and it implies condition
  (c) (`HasInfinitesimalCharacter.isZFinite`).
* `IsCAlgebraic` and `IsLAlgebraic`: the form has an infinitesimal character whose highest
  weight, respectively whose Harish-Chandra parameter, is integral. The two differ by the
  shift `ρ`, so they agree for `GL 1` (`isCAlgebraic_iff_isLAlgebraic_one`) and in general are
  exchanged by a twist; `isCAlgebraic_iff` and `isLAlgebraic_iff` state each in the other's
  parametrisation.

## Implementation notes

`IsCAlgebraic` is not exercised on an example here. The natural sanity check, that the constant
function `1` is C-algebraic with `lam = 0`, amounts to identifying `constantsCharacter` with
the character of the trivial representation, and that identification is exactly the
Harish-Chandra computation which needs PBW. The two properties of `HasInfinitesimalCharacter`
that are proved, uniqueness and condition (c), are what pin the definition down without it.

Both algebraicity conditions are defined, and neither is proved to be exchanged by the twist
`f ↦ f * |det| ^ ((m - 1) / 2)`: that twist is an operation on automorphic forms which is not
formalised, so the relation between `IsCAlgebraic` and `IsLAlgebraic` is recorded only through
their weight parametrisations. For the algebraicity conjecture the distinction does not matter,
its conclusion being insensitive to the normalisation; for reciprocity it does, and there
`IsLAlgebraic` is the right hypothesis. See
`FormalConjectures.Langlands.ClozelAlgebraicity`.

*References:*
 - L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*, in
   Automorphic Forms, Shimura Varieties, and `L`-functions I, Perspect. Math. 10 (1990),
   77-159; Définition 1.8 and Conjecture 2.1.
 - K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
   Galois representations*, in Automorphic Forms and Galois Representations I, LMS Lecture Note
   Series 414 (2014), 135-187. https://arxiv.org/abs/1009.0785
-/

namespace Matrix.GeneralLinearGroup

open AutomorphicForm

open scoped IsDedekindDomain.FiniteAdeleRing

-- `Matrix (Fin m) (Fin m) ℂ` is a Lie ring under the commutator; Mathlib keeps this instance
-- local, as in `BorelJacquet.CenterAction`, so each file that needs it enables it itself.
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : ℕ}

/-! ### The raising subalgebra and the weights of the diagonal Cartan subalgebra -/

/-- `X : 𝔤𝔩 m ℂ` is **strictly upper triangular**. These matrices form the raising subalgebra
`𝔫⁺` of `𝔤𝔩 m ℂ`, with respect to the diagonal Cartan subalgebra and the standard order on the
coordinates. -/
def IsStrictlyUpper (X : Matrix (Fin m) (Fin m) ℂ) : Prop := ∀ i j, j ≤ i → X i j = 0

@[simp]
lemma isStrictlyUpper_zero : IsStrictlyUpper (0 : Matrix (Fin m) (Fin m) ℂ) := by
  simp [IsStrictlyUpper]

/-- The value at the diagonal matrix `diagonal d` of the linear functional on the diagonal
Cartan subalgebra `𝔥` of `𝔤𝔩 m ℂ` attached to the weight `lam`. In coordinates
`lam (diagonal d) = ∑ i, d i * lam i`, so the weight `lam` is read off as the tuple of its
values on the standard basis of `𝔥`. -/
def diagWeight (lam : Fin m → ℂ) (d : Fin m → ℂ) : ℂ := ∑ i, d i * lam i

@[simp]
lemma diagWeight_zero (lam : Fin m → ℂ) : diagWeight lam 0 = 0 := by simp [diagWeight]

/-! ### The annihilator of a highest weight vector -/

/-- The image of the raising subalgebra `𝔫⁺` in `U(𝔤𝔩 m ℂ)`. -/
noncomputable def raisingSet (m : ℕ) : Set (universalEnveloping (Fin m)) :=
  {u | ∃ X : Matrix (Fin m) (Fin m) ℂ, IsStrictlyUpper X ∧ u = UniversalEnvelopingAlgebra.ι ℂ X}

/-- The elements `h - lam h` of `U(𝔤𝔩 m ℂ)`, for `h` in the diagonal Cartan subalgebra `𝔥`.
Together with `raisingSet` these generate the annihilator of the highest weight vector of the
Verma module of highest weight `lam`. -/
noncomputable def cartanShiftSet (lam : Fin m → ℂ) : Set (universalEnveloping (Fin m)) :=
  {u | ∃ d : Fin m → ℂ, u = UniversalEnvelopingAlgebra.ι ℂ (Matrix.diagonal d)
    - algebraMap ℂ (universalEnveloping (Fin m)) (diagWeight lam d)}

/-- The left ideal `U(𝔤) 𝔫⁺ + ∑_h U(𝔤) (h - lam h)` of `U(𝔤𝔩 m ℂ)`, the annihilator of the
highest weight vector `v_lam` of the Verma module `M (lam)` of highest weight `lam`.

An element `z` of the centre acts on `v_lam` by a scalar `c` exactly when `z - c` lies in this
left ideal, and then, `v_lam` generating `M (lam)` and `z` being central, `z` acts by `c` on
all of `M (lam)`. This is how `IsCAlgebraic` names a character of the centre without the
Harish-Chandra isomorphism. -/
noncomputable def vermaAnnihilator (lam : Fin m → ℂ) :
    Submodule ℂ (universalEnveloping (Fin m)) :=
  Submodule.span ℂ
    {u | ∃ v : universalEnveloping (Fin m), ∃ w ∈ raisingSet m ∪ cartanShiftSet lam, u = v * w}

lemma mul_mem_vermaAnnihilator {lam : Fin m → ℂ} (v : universalEnveloping (Fin m))
    {w : universalEnveloping (Fin m)} (hw : w ∈ raisingSet m ∪ cartanShiftSet lam) :
    v * w ∈ vermaAnnihilator lam :=
  Submodule.subset_span ⟨v, w, hw, rfl⟩

/-- The raising subalgebra annihilates the highest weight vector. -/
lemma ι_mem_vermaAnnihilator_of_isStrictlyUpper {lam : Fin m → ℂ}
    {X : Matrix (Fin m) (Fin m) ℂ} (hX : IsStrictlyUpper X) :
    UniversalEnvelopingAlgebra.ι ℂ X ∈ vermaAnnihilator lam := by
  have h := mul_mem_vermaAnnihilator (lam := lam) 1 (Or.inl ⟨X, hX, rfl⟩)
  simpa using h

/-- The Cartan subalgebra acts on the highest weight vector through the weight. -/
lemma diagonal_sub_mem_vermaAnnihilator (lam : Fin m → ℂ) (d : Fin m → ℂ) :
    UniversalEnvelopingAlgebra.ι ℂ (Matrix.diagonal d)
      - algebraMap ℂ (universalEnveloping (Fin m)) (diagWeight lam d)
      ∈ vermaAnnihilator lam := by
  have h := mul_mem_vermaAnnihilator (lam := lam) 1 (Or.inr ⟨d, rfl⟩)
  simpa using h

/-! ### Highest weights and Harish-Chandra parameters -/

/-- `χ` is the character by which the centre of `U(𝔤𝔩 m ℂ)` acts on the highest weight vector
of the Verma module of highest weight `lam`.

This does not determine `lam`: two weights give the same character exactly when their
Harish-Chandra parameters `lam + ρ` are in the same orbit of the Weyl group `S m`. Statements
about the weight of a form therefore quantify over all weights it has, the way statements
about Satake parameters use a multiset. -/
def HasHighestWeight (χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ)
    (lam : Fin m → ℂ) : Prop :=
  ∀ z : ↥(centerUniversalEnveloping (Fin m)),
    (z : universalEnveloping (Fin m)) - algebraMap ℂ (universalEnveloping (Fin m)) (χ z)
      ∈ vermaAnnihilator lam

/-- Half the sum of the positive roots of `GL m`, as a weight:
`ρ = ((m - 1) / 2, (m - 3) / 2, …, -(m - 1) / 2)`, so `ρ i = (m - 1) / 2 - i`. Its entries are
half-integers for `m` even. -/
noncomputable def rho (m : ℕ) : Fin m → ℂ := fun i => ((m : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)

/-- `χ` is the infinitesimal character whose **Harish-Chandra parameter** is `ν`, that is the
character of highest weight `ν - ρ`.

The Harish-Chandra parameter is the shifted weight, and it is the parameter on which
functoriality acts additively: an `L`-homomorphism multiplies Satake parameters and adds
Harish-Chandra parameters, the latter being exponents of the former. Like the highest weight
it is determined only up to the Weyl group. -/
def HasHarishChandraParameter
    (χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ) (ν : Fin m → ℂ) : Prop :=
  HasHighestWeight χ (ν - rho m)

/-- The Harish-Chandra parameter of the character of highest weight `lam` is `lam + ρ`. -/
theorem hasHarishChandraParameter_add_rho
    {χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ} {lam : Fin m → ℂ} :
    HasHarishChandraParameter χ (lam + rho m) ↔ HasHighestWeight χ lam := by
  have h : lam + rho m - rho m = lam := add_sub_cancel_right lam (rho m)
  unfold HasHarishChandraParameter
  rw [h]

/-! ### The archimedean symmetric power transfer

The effect of the `k`-th symmetric power on Harish-Chandra parameters. It is the additive
analogue of `Satake.symPowTransferFamily`, which is the same construction with products in
place of sums: an `L`-homomorphism acts on Satake parameters by multiplying them and on
archimedean parameters by adding them, the archimedean parameters being the exponents.

The two land in the same rank, `(m + k - 1).choose k`, indexed the same way by the unordered
`k`-tuples `Sym (Fin m) k`, which is the consistency check that they describe one and the same
transfer `GL m → GL ((m + k - 1).choose k)`.
-/

/-- Transfer of Harish-Chandra parameters along the `k`-th symmetric power
`GL m ℂ → GL ((m + k - 1).choose k) ℂ`, the parameter given as an indexed family
`ν : Fin m → ℂ`: the sums of `k` of the `ν j` with repetition, one for each unordered
`k`-tuple of indices. The additive analogue of `Satake.symPowTransferFamily`. -/
noncomputable def symPowWeightFamily {m : ℕ} (k : ℕ) (ν : Fin m → ℂ) : Multiset ℂ :=
  (Finset.univ : Finset (Sym (Fin m) k)).val.map fun s : Sym (Fin m) k =>
    ((s : Multiset (Fin m)).map ν).sum

/-- The archimedean transfer has the rank of the target group, matching
`Satake.card_symPowTransferFamily`. -/
@[simp]
theorem card_symPowWeightFamily {m : ℕ} (k : ℕ) (ν : Fin m → ℂ) :
    Multiset.card (symPowWeightFamily k ν) = (m + k - 1).choose k := by
  rw [symPowWeightFamily, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_fin]

/-- The archimedean transfer depends only on the *multiset* of parameters: reindexing the
family by a permutation just permutes the sums. This is what makes it well defined on a
Harish-Chandra parameter, which is only given up to the Weyl group. -/
theorem symPowWeightFamily_comp_perm {m k : ℕ} (ν : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    symPowWeightFamily k (ν ∘ σ) = symPowWeightFamily k ν := by
  rw [symPowWeightFamily, symPowWeightFamily]
  have he : ((Finset.univ : Finset (Sym (Fin m) k)).val.map (Sym.equivCongr σ))
      = (Finset.univ : Finset (Sym (Fin m) k)).val := by
    have h := congrArg Finset.val (Finset.map_univ_equiv (Sym.equivCongr σ (n := k)))
    rw [Finset.map_val, Equiv.coe_toEmbedding] at h
    exact h
  conv_rhs => rw [← he, Multiset.map_map]
  refine Multiset.map_congr rfl fun s _ => ?_
  show ((s : Multiset (Fin m)).map (ν ∘ σ)).sum
    = (((Sym.map σ s : Sym (Fin m) k) : Multiset (Fin m)).map ν).sum
  rw [Sym.coe_map, Multiset.map_map]

/-! ### The infinitesimal character of an automorphic form -/

/-- The family of archimedean slices `y ↦ f (x, y)` of an automorphic form, indexed by the
finite-adelic variable `x`. This is the object on which the centre of the universal enveloping
algebra acts in condition (c) of the Borel-Jacquet definition. -/
noncomputable def archSlices (f : automorphicForms (Fin m)) :
    GL (Fin m) 𝔸ᶠ[ℤ, ℚ] → smoothGL (Fin m) :=
  fun x => ⟨fun y => (f : GL (Fin m) 𝔸ᶠ[ℤ, ℚ] × GL (Fin m) ℝ → ℂ) (x, y),
    f.2.smooth.smoothOnGL x⟩

@[simp]
lemma archSlices_apply_apply (f : automorphicForms (Fin m)) (x : GL (Fin m) 𝔸ᶠ[ℤ, ℚ])
    (y : GL (Fin m) ℝ) :
    ((archSlices f x : smoothGL (Fin m)) : GL (Fin m) ℝ → ℂ) y =
      (f : GL (Fin m) 𝔸ᶠ[ℤ, ℚ] × GL (Fin m) ℝ → ℂ) (x, y) := rfl

/-- `f` has **infinitesimal character `χ`**: the centre of the universal enveloping algebra of
`𝔤𝔩 m ℂ` acts on the archimedean slices of `f`, by left invariant differential operators,
through the character `χ`.

This is a strengthening of condition (c) in the Borel-Jacquet definition of an automorphic
form, which only asks that some ideal of finite codimension annihilate `f`
(`HasInfinitesimalCharacter.isZFinite`). Every automorphic representation contains vectors
with an infinitesimal character, so nothing of interest is excluded by asking for one. -/
def HasInfinitesimalCharacter (f : automorphicForms (Fin m))
    (χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ) : Prop :=
  ∀ z : ↥(centerUniversalEnveloping (Fin m)), z • archSlices f = χ z • archSlices f

namespace HasInfinitesimalCharacter

variable {f : automorphicForms (Fin m)}
  {χ χ' : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ}

/-- Having an infinitesimal character implies condition (c): the kernel of the character is an
ideal of finite codimension annihilating the form. -/
theorem isZFinite (h : HasInfinitesimalCharacter f χ) :
    IsZFinite ℂ ↥(centerUniversalEnveloping (Fin m)) (archSlices f) :=
  IsZFinite.of_forall_smul_eq_algHom_smul χ h

/-- The infinitesimal character of a nonzero form is unique. This is what makes the
algebraicity condition `IsCAlgebraic` a condition on the form. -/
theorem unique (hf : f ≠ 0) (h : HasInfinitesimalCharacter f χ)
    (h' : HasInfinitesimalCharacter f χ') : χ = χ' := by
  have hval : (f : GL (Fin m) 𝔸ᶠ[ℤ, ℚ] × GL (Fin m) ℝ → ℂ) ≠ 0 :=
    fun hz => hf (ZeroMemClass.coe_eq_zero.mp hz)
  obtain ⟨⟨x₁, x₂⟩, hx⟩ := Function.ne_iff.mp hval
  ext z
  -- the two eigenvalue equations agree, so compare them where `f` does not vanish
  have h1 := (h z).symm.trans (h' z)
  have h2 := congrFun h1 x₁
  rw [Pi.smul_apply, Pi.smul_apply] at h2
  have h3 := congrArg (fun φ : smoothGL (Fin m) => (φ : GL (Fin m) ℝ → ℂ) x₂) h2
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, archSlices_apply_apply] at h3
  exact mul_right_cancel₀ hx h3

end HasInfinitesimalCharacter

/-! ### C-algebraic forms -/

/-- `f` is **C-algebraic** in the sense of Clozel: it has an infinitesimal character `χ`, and
`χ` is the character by which the centre acts on the highest weight vector of the Verma module
of some *integral* highest weight `lam : Fin m → ℤ`.

Integrality of the weight is the whole content; the Verma module formulation is a way of naming
the character attached to `lam` without the Harish-Chandra isomorphism. Singular weights are
allowed, so this covers weight `0` Maass forms. -/
def IsCAlgebraic (f : automorphicForms (Fin m)) : Prop :=
  ∃ χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ, HasInfinitesimalCharacter f χ ∧
    ∃ lam : Fin m → ℤ, HasHighestWeight χ (fun i => (lam i : ℂ))

/-- A C-algebraic form has an infinitesimal character, hence satisfies condition (c). -/
theorem IsCAlgebraic.isZFinite {f : automorphicForms (Fin m)} (h : IsCAlgebraic f) :
    IsZFinite ℂ ↥(centerUniversalEnveloping (Fin m)) (archSlices f) := by
  obtain ⟨χ, hχ, -⟩ := h
  exact hχ.isZFinite

/-- `f` is **C-algebraic** exactly when its Harish-Chandra parameter lies in `ρ + ℤ ^ m`. This
is the shifted form of the condition, and the one to compare with `IsLAlgebraic`. -/
theorem isCAlgebraic_iff {f : automorphicForms (Fin m)} :
    IsCAlgebraic f ↔ ∃ χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ,
      HasInfinitesimalCharacter f χ ∧ ∃ lam : Fin m → ℤ,
        HasHarishChandraParameter χ ((fun i => (lam i : ℂ)) + rho m) := by
  refine exists_congr fun χ => and_congr_right fun _ => exists_congr fun lam => ?_
  exact hasHarishChandraParameter_add_rho.symm

/-- `f` is **L-algebraic** in the sense of Buzzard-Gee: it has an infinitesimal character whose
Harish-Chandra parameter is *integral*.

Equivalently the highest weight lies in `-ρ + ℤ ^ m`, so for `m` even an L-algebraic form is
never C-algebraic and conversely, while for `m` odd both conditions can hold of the same form,
consistently, since the twist relating them exists in both directions. L-algebraic is the
condition under which the Satake parameters should match Frobenius characteristic polynomials
without a further twist, which is why it, rather than `IsCAlgebraic`, is the hypothesis of the
reciprocity conjecture. The two are related by `f ↦ f * |det| ^ ((m - 1) / 2)`. -/
def IsLAlgebraic (f : automorphicForms (Fin m)) : Prop :=
  ∃ χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ, HasInfinitesimalCharacter f χ ∧
    ∃ ν : Fin m → ℤ, HasHarishChandraParameter χ (fun i => (ν i : ℂ))

/-- An L-algebraic form has an infinitesimal character, hence satisfies condition (c). -/
theorem IsLAlgebraic.isZFinite {f : automorphicForms (Fin m)} (h : IsLAlgebraic f) :
    IsZFinite ℂ ↥(centerUniversalEnveloping (Fin m)) (archSlices f) := by
  obtain ⟨χ, hχ, -⟩ := h
  exact hχ.isZFinite

/-- `f` is **L-algebraic** exactly when its highest weight lies in `-ρ + ℤ ^ m`. -/
theorem isLAlgebraic_iff {f : automorphicForms (Fin m)} :
    IsLAlgebraic f ↔ ∃ χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ,
      HasInfinitesimalCharacter f χ ∧ ∃ ν : Fin m → ℤ,
        HasHighestWeight χ ((fun i => (ν i : ℂ)) - rho m) := by
  refine exists_congr fun χ => and_congr_right fun _ => exists_congr fun ν => ?_
  rfl

/-- For `GL 1` the two conditions agree: `ρ = 0`, so the shift relating them is trivial. -/
theorem isCAlgebraic_iff_isLAlgebraic_one {f : automorphicForms (Fin 1)} :
    IsCAlgebraic f ↔ IsLAlgebraic f := by
  have hrho : rho 1 = 0 := by
    funext i
    simp [rho]
  refine exists_congr fun χ => and_congr_right fun _ => exists_congr fun lam => ?_
  rw [HasHarishChandraParameter, hrho, sub_zero]

end Matrix.GeneralLinearGroup

end

/-!
## The corrected challenge
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix.GeneralLinearGroup
set_option autoImplicit false

abbrev RootRule := ∀ {n : ℕ}, ℕ → (Fin (n + 1) → ℂ) → Multiset ℂ

/-- The common conclusion, with both finite and infinite conditions on one form. -/
def Conclusion (roots : RootRule) (k m N : ℕ) (f : automorphicForms (Fin m)) : Prop :=
    ∃ g : automorphicForms (Fin N), IsAutomorphicEigenform g ∧
      (∃ S : Finset Nat.Primes, ∀ p ∉ S, ∀ (a : Fin (m + 1) → ℂ)
        (b : Fin (N + 1) → ℂ),
        HasHeckeEigensystemAt p f a → HasHeckeEigensystemAt p g b →
          ∃ α : Fin m → ℂ,
            roots (p : ℕ) a = Finset.univ.val.map α ∧
              roots (p : ℕ) b = Satake.symPowTransferFamily k α) ∧
      ∀ (χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ) (ν : Fin m → ℂ),
        HasInfinitesimalCharacter f χ → HasHarishChandraParameter χ ν →
          ∃ (χ' : ↥(centerUniversalEnveloping (Fin N)) →ₐ[ℂ] ℂ)
            (ν' : Fin N → ℂ),
            HasInfinitesimalCharacter g χ' ∧ HasHarishChandraParameter χ' ν' ∧
              Finset.univ.val.map ν' = symPowWeightFamily k ν

def Statement (roots : RootRule) : Prop :=
  ∀ (k m : ℕ) [NeZero m] (f : automorphicForms (Fin m)), IsAutomorphicEigenform f →
    Conclusion roots k m ((m + k - 1).choose k) f

/-- Divide every arithmetic Satake root by the rank-dependent local scale. -/
def analyticRoots {n : ℕ} (p : ℕ) (a : Fin (n + 1) → ℂ) : Multiset ℂ :=
  (Satake.satakeParameters p a).map (fun z => z / (√(p : ℝ) : ℂ) ^ (n - 1))

/-- The corrected symmetric-power conjecture for all FC automorphic eigenforms. -/
def Corrected : Prop := Statement (@analyticRoots)

end GlnChallenge.Draft
end
end

#print axioms GlnChallenge.Draft.Corrected
