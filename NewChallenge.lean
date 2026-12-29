/-
Copyright 2025–2026 The Formal Conjectures Authors.
Licensed under the Apache License 2.0. See LICENSE.

The RH targets adapt google-deepmind/formal-conjectures at 81b9ece3370fcb843744d41c74fa69ae8a125ac4
(Millennium/RiemannHypothesis.lean and the character parity decision).
The adelic primitives adapt constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Challenge.lean 7799–7851). The eigenform interface, transfer conclusions and
combined challenge are formulated here. No dependency on either proof library.
-/
module
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Data.Sym.Card
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic.NoncommRing

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace DirichletBoundary

section Targets

open DirichletCharacter

local instance oddDecision {S : Type*} [DecidableEq S] [CommRing S] {m : ℕ} :
    DecidablePred (Odd (S := S) (m := m)) :=
  fun ψ ↦ decidable_of_iff (ψ (-1) = -1) <| by rfl

noncomputable def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

/-- The statement of GRH.generalized_riemann_hypothesis in Formal Conjectures. -/
def FullGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, χ.LFunction s = 0 → s ∉ Int.cast '' trivialZeros χ → s.re = 1 / 2

/-- The conclusion of the cyclotomic argument, including imprimitive characters. -/
def StripGRH : Prop :=
  ∀ {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (z : ℂ),
    0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2

end Targets
end DirichletBoundary

namespace GlnChallenge
open NumberField IsDedekindDomain MeasureTheory Filter Matrix
open scoped AdeleRing Classical

/-- Holomorphic continuation of the series, with no prescription at its pole. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- Formal Conjectures' ERH, including its arbitrary universe. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

section Adeles
variable {n : ℕ} {E : Type} [Field E] [NumberField E]

def unipotent {R : Type} [CommRing R] (k : ℕ) (x : Fin n → Fin n → R) : GL (Fin n) R :=
  let N : Matrix (Fin n) (Fin n) R := of fun i j => if i < k ∧ k ≤ j then x i j else 0
  have : N * N = 0 := by
    ext i j
    refine mul_apply.trans (Finset.sum_eq_zero fun l _ => ?_)
    rcases lt_or_ge l.1 k with h | h <;> simp [N, h, not_le.2, not_lt.2]
  ⟨1 + N, 1 - N, by simp [add_mul, mul_sub, this], by simp [mul_add, sub_mul, this]⟩

variable (E) in
abbrev AdeleClass := 𝔸[E] ⧸ AdeleRing.principalSubgroup (𝓞 E) E

def IsCuspidal (φ : GL (Fin n) 𝔸[E] → ℂ) : Prop :=
  ∀ [MeasurableSpace (AdeleClass E)] [BorelSpace (AdeleClass E)] (μ : Measure (Fin n → Fin n → AdeleClass E)) [μ.IsAddHaarMeasure],
    ∀ k, 0 < k → k < n → ∀ g, ∫ x, φ (unipotent k (fun i j => (x i j).out) * g) ∂μ = 0

structure IsCuspForm (φ : GL (Fin n) 𝔸[E] → ℂ) : Prop where
  ne_zero : φ ≠ 0
  continuous : Continuous φ
  bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C
  left (γ : GL (Fin n) E) (g) : φ (GeneralLinearGroup.map (algebraMap E 𝔸[E]) γ * g) = φ g
  cuspidal : IsCuspidal φ

variable (v : HeightOneSpectrum (𝓞 E))

open Classical in
def adeleAt : v.adicCompletion E →ₙ+* 𝔸[E] where
  toFun x := (0, RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 E) => w.adicCompletionIntegers E) v x)
  map_zero' := Prod.ext rfl (Subtype.ext (Pi.single_zero v))
  map_add' x y := Prod.ext (add_zero _).symm (Subtype.ext (Pi.single_add v x y))
  map_mul' x y := Prod.ext (mul_zero _).symm (Subtype.ext (Pi.single_mul v x y))

def matrixAt : GL (Fin n) (v.adicCompletion E) →* GL (Fin n) 𝔸[E] := Units.map
  { toFun h := 1 + (h - 1).map (adeleAt v)
    map_one' := by simp
    map_mul' g h := by
      have e : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
      simp only [e, Matrix.map_add _ (map_add _), Matrix.map_mul]
      noncomm_ring }

variable (n) in
def maximalCompact : Subgroup (GL (Fin n) (v.adicCompletion E)) :=
  (GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E))).range

def IsUnramified (φ : GL (Fin n) 𝔸[E] → ℂ) : Prop := ∀ k ∈ maximalCompact n v, ∀ g, φ (g * matrixAt v k) = φ g

def heckeMatrix {R : Type} [CommRing R] (ϖ : Rˣ) (j : ℕ) : GL (Fin n) R :=
  Units.map (diagonalRingHom (Fin n) R).toMonoidHom (MulEquiv.piUnits.symm fun i : Fin n => if i < j then ϖ else 1)

structure HasSatake (φ : GL (Fin n) 𝔸[E] → ℂ) (α : Fin n → ℂ) : Prop where
  unramified : IsUnramified v φ
  hecke (ϖ : (v.adicCompletion E)ˣ) : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → ∀ j, 1 ≤ j → j ≤ n → ∀ g,
    ∑ᶠ x ∈ MulAction.orbit (maximalCompact n v) (QuotientGroup.mk (heckeMatrix ϖ j) : _ ⧸ maximalCompact n v), φ (g * matrixAt v x.out) =
      (√(v.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) * (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α i) * φ g

end Adeles

abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

/-- A bounded cuspidal Hecke eigenfunction. Good places are determined by the equations. -/
structure Cusp (K : Type) [Field K] [NumberField K] (n : ℕ) where
  pos : 0 < n
  vector : GL (Fin n) 𝔸[K] → ℂ
  cuspidal : IsCuspForm vector
  roots : Place K → Fin n → ℂ
  good : ∀ᶠ v in cofinite, HasSatake v vector (roots v)

variable {K : Type} [Field K] [NumberField K]
abbrev Constituent (K : Type) [Field K] [NumberField K] := Σ n, Cusp K n

/-- A single global isobaric output. Repeated constituents count with multiplicity. -/
def parameters (L : Multiset (Constituent K)) (v : Place K) : Multiset ℂ :=
  L.bind fun a => Finset.univ.val.map (a.2.roots v)

def totalRank (L : Multiset (Constituent K)) := (L.map Sigma.fst).sum

/-- Almost-everywhere transfer on products of general linear groups. Existence
of invertible diagonal representatives is part of the conclusion. -/
def WeakTransfer (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (k N : ℕ) (n : Fin k → ℕ) (π : ∀ i, Cusp K (n i))
    (r : (∀ i, GL (Fin (n i)) ℂ) →ₜ* GL (Fin N) ℂ),
    ∃ L : Multiset (Constituent K), totalRank L = N ∧
      ∀ᶠ v in cofinite, ∃ c : ∀ i, GL (Fin (n i)) ℂ,
        (∀ i, (c i).val = diagonal ((π i).roots v)) ∧
        parameters L v = (r c).val.charpoly.roots

/-- Finite-place symmetric-power transfer in analytic normalization.
This uses the monomial indexing from the bwangpj draft, with a cuspidal
source and an isobaric output. It makes no claim about infinity. -/
def SymmetricPowerTransfer (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (m k : ℕ) (f : Cusp K m), ∃ L : Multiset (Constituent K),
    totalRank L = (m + k - 1).choose k ∧ ∀ᶠ v in cofinite,
      parameters L v = Finset.univ.val.map
        (fun t : Sym (Fin m) k => (t.val.map (f.roots v)).prod)

/-- Exterior powers with each k-element subset contributing once. -/
def ExteriorPowerTransfer (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (m k : ℕ) (f : Cusp K m), ∃ L : Multiset (Constituent K),
    totalRank L = m.choose k ∧ ∀ᶠ v in cofinite,
      parameters L v = (Finset.univ.powersetCard k).val.map
        (fun t => ∏ i ∈ t, f.roots v i)

/-- Restore the scalar line to the adjoint action to get the complete ratio list. -/
def AdjointTransfer (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (m : ℕ) (f : Cusp K m), ∃ L : Multiset (Constituent K),
    totalRank L = m * m - 1 ∧ ∀ᶠ v in cofinite,
      1 ::ₘ parameters L v = Finset.univ.val.map
        (fun t : Fin m × Fin m => f.roots v t.1 / f.roots v t.2)

/-- Targets only. There is no placeholder theorem or axiom in this module. -/
structure Targets.{u} : Prop where
  rh : _root_.RiemannHypothesis
  grh : DirichletBoundary.FullGRH
  allCharacters : DirichletBoundary.StripGRH
  erh : ∀ (K : Type u) [Field K] [NumberField K], ExtendedRiemannHypothesis K
  everyRank : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → Nonempty (Cusp K n)
  weak : ∀ (K : Type) [Field K] [NumberField K], WeakTransfer K
  symmetric : ∀ (K : Type) [Field K] [NumberField K], SymmetricPowerTransfer K
  exterior : ∀ (K : Type) [Field K] [NumberField K], ExteriorPowerTransfer K
  adjoint : ∀ (K : Type) [Field K] [NumberField K], AdjointTransfer K

end GlnChallenge
end
end
