/- From analytic parameter transfer to the corrected FC eigenform statement.
This module isolates the two comparison results still needed for this route.
Neither comparison mentions symmetric powers. -/
module
public import DraftStatement
public import CentralHecke
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Cofinite

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix Matrix.GeneralLinearGroup Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

section Eigen
variable {m : ℕ} {p : Nat.Primes} {f : automorphicForms (Fin m)} {a : Fin (m+1) → ℂ}

/-- The central translation has an inverse, so the last Hecke eigenvalue is nonzero. -/
theorem last_ne (h : HasHeckeEigensystemAt p f a) : a (Fin.last m) ≠ 0 := by
  intro hz
  have e := lastEigen h
  rw [hz, zero_smul] at e
  apply h.ne_zero
  let g := GeneralLinearGroup.scalar (Fin m) (padicUnit p)
  have h' := congrArg (localRepresentation p g⁻¹) e
  change localRepresentation p g⁻¹ (localRepresentation p g f) = _ at h'
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    map_zero] at h'

/-- The characteristic polynomial below has exactly the FC roots after rescaling.
In particular the transfer hypothesis on invertible matrices always applies. -/
theorem diagonalWitness (h : HasHeckeEigensystemAt p f a) :
    ∃ (g : GL (Fin m) ℂ) (α : Fin m → ℂ),
      g.val.charpoly.roots = analyticRoots p.val a ∧
      g.val.charpoly.roots = Finset.univ.val.map α := by
  let s := analyticRoots p.val a
  have hp : p.val ≠ 0 := p.2.ne_zero
  have hs : (0 : ℂ) ∉ s := by
    have hu : (√(p.val : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast p.2.pos)).ne'
    intro he
    obtain ⟨x, hx, h0⟩ := Multiset.mem_map.mp he
    have hx0 := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero _ hu)
    exact Satake.zero_notMem_satakeParameters h.eigenvalue_zero
      (by exact_mod_cast hp) (last_ne h) (hx0 ▸ hx)
  have hcard : s.card = m := by
    unfold s
    rw [analyticRoots, Multiset.card_map]
    exact h.card_satakeParameters
  have enum (t : Multiset ℂ) (n : ℕ) (hc : t.card = n) :
      ∃ α : Fin n → ℂ, Finset.univ.val.map α = t := by
    have hl : t.toList.length = n := by simpa only [Multiset.length_toList] using hc
    rw [← hl]
    exact ⟨t.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  obtain ⟨α, hα⟩ := enum s m hcard
  have hu : IsUnit (diagonal α) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    apply isUnit_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi hzero
    apply hs
    rw [← hα]
    exact Multiset.mem_map.mpr ⟨i, hi, hzero⟩
  refine ⟨hu.unit, α, ?_, ?_⟩
  all_goals
    change (diagonal α).charpoly.roots = _
    rw [Matrix.charpoly_diagonal]
    have e := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map α)
    rw [Multiset.map_map] at e
  · exact e.trans hα
  · exact e

end Eigen

/-- Global data before identifying each object with an FC eigenfunction. -/
structure Spectrum (ι : Type) where
  rank : ι → ℕ
  finite : ι → Nat.Primes → Multiset ℂ
  infinity : ι → {n : ℕ} → (Fin n → ℂ) → Prop

namespace Spectrum
variable {ι : Type} (D : Spectrum ι)

def Agrees {m : ℕ} (f : automorphicForms (Fin m)) (A : ι) : Prop :=
  ∀ᶠ p in cofinite, ∀ a, HasHeckeEigensystemAt p f a →
    analyticRoots p.val a = D.finite A p

/-- Every FC input has a matching global object, carrying its parameters. -/
def Recognizes : Prop :=
  ∀ (m : ℕ) [NeZero m] (f : automorphicForms (Fin m)), IsAutomorphicEigenform f →
    ∃ A : ι, D.rank A = m ∧ D.Agrees f A ∧
      ∀ χ ν, HasInfinitesimalCharacter f χ → HasHarishChandraParameter χ ν → D.infinity A ν

/-- Each positive-rank global object is realized by one FC eigenform.
The archimedean comparison allows all orderings of a parameter. -/
def Realizes : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ A : ι, D.rank A = n →
    ∃ g : automorphicForms (Fin n), IsAutomorphicEigenform g ∧ D.Agrees g A ∧
      ∀ ν : Fin n → ℂ, D.infinity A ν →
        ∃ χ, HasInfinitesimalCharacter g χ ∧ HasHarishChandraParameter χ ν

/-- A single global output with both parameter identities. -/
def Transfers : Prop :=
  ∀ (m j : ℕ) (A : ι), D.rank A = m →
    ∃ Y : ι, D.rank Y = (m + j - 1).choose j ∧
      (∀ᶠ p in cofinite, ∀ (g : GL (Fin m) ℂ) (α : Fin m → ℂ),
        g.val.charpoly.roots = D.finite A p → g.val.charpoly.roots = Finset.univ.val.map α →
        D.finite Y p = Satake.symPowTransferFamily j α) ∧
      ∀ ν : Fin m → ℂ, D.infinity A ν →
        ∃ ν' : Fin ((m + j - 1).choose j) → ℂ, D.infinity Y ν' ∧
          Finset.univ.val.map ν' = symPowWeightFamily j ν

theorem corrected (input : D.Recognizes) (output : D.Realizes) (transfer : D.Transfers) :
    Corrected := by
  intro j m hm f hf
  obtain ⟨A, hA, hfin, hinf⟩ := input m f hf
  obtain ⟨Y, hY, ht, hw⟩ := transfer m j A hA
  have hn : 0 < (m + j - 1).choose j := Nat.choose_pos (by have := NeZero.pos m; omega)
  obtain ⟨g, hg, hgfin, hginf⟩ := output _ hn Y hY
  refine ⟨g, hg, ?_, ?_⟩
  · have H := eventually_cofinite.mp ((hfin.and hgfin).and ht)
    refine ⟨H.toFinset, ?_⟩
    intro p hp a b ha hb
    have h := of_not_not (fun h => hp (H.mem_toFinset.mpr h))
    obtain ⟨c, α, hc, hα⟩ := diagonalWitness ha
    exact ⟨α, hc.symm.trans hα, (h.1.2 b hb).trans
      (h.2 c α (hc.trans (h.1.1 a ha)) hα)⟩
  · intro χ ν hχ hν
    obtain ⟨ν', hν', e⟩ := hw ν (hinf χ ν hχ hν)
    obtain ⟨χ', hχ', hν''⟩ := hginf ν' hν'
    exact ⟨χ', ν', hχ', hν'', e⟩

end Spectrum

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.diagonalWitness
#print axioms GlnChallenge.Draft.Spectrum.corrected
