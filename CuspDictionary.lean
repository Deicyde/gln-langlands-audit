import Challenge

/-!
# Two presentations of unitary isobaric sums in gln

The real shifts of a unitary sum are zero. The two directions of the cusp
form dictionary can therefore be applied separately to every constituent.
The finite-place assertion in the reverse direction is cofinite because
the dictionary gives Satake parameters at spherical places.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open scoped Classical

noncomputable section
namespace GlnChallenge.Draft

open NumberField Filter
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob cf satI)
open RamanujanSelberg (RealIsobaricSum)
open LocalLanglandsTheory (isobaricInfinityType₂)

variable {k : Fld} [NumberField k]

private theorem bindTuple {r : ℕ} (g : Fin r → CF k) (a : CF k → Multiset ℂ) :
    (Finset.univ.val.map g).bind a = ∑ i, a (g i) := by
  have hb (s : Multiset (CF k)) : s.bind a = (s.map a).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x t ih => simp [ih]
  simp only [hb, Multiset.map_map, Finset.sum_map_val, Function.comp_apply]

private theorem rankTuple {r : ℕ} (g : Fin r → CF k) :
    AutomorphicTensorProduct.rank (Finset.univ.val.map g) = ∑ i, (g i).rk := by
  simp only [AutomorphicTensorProduct.rank, Multiset.map_map, Finset.sum_map_val, Function.comp_apply]

/-- Read a unitary real isobaric sum as a multiset of unitary cuspidal
representations. Every given local parameter is preserved. -/
theorem readUnitary (h : type_of% Results.ramanujan_selberg)
    (S : RealIsobaricSum k) (hS : S.Unitary) :
    ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = S.rank ∧
      (∀ v a, S.HasIsobaricSatakeParameters v a → satI A v = a) ∧
      ∀ τ l, S.HasIsobaricInfinitesimalCharacter τ l → isobaricInfinityType₂ A τ = l := by
  choose σ hu ha using fun i =>
    (h.2.1 k (S.f i).n (S.f i).pos).forms.every (S.f i).φ (S.f i).cusp
  let g : Fin S.r → CF k := fun i => cf (σ i) (S.f i).pos
  refine ⟨Finset.univ.val.map g, ?_, rankTuple g, ?_, ?_⟩
  · intro π hπ
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hπ
    exact hu i
  · rintro v a ⟨b, hb, rfl⟩
    rw [satI, bindTuple]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hS i, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
    exact ((ha i).satake v _ (hb i)).2
  · rintro τ l ⟨b, hb, rfl⟩
    rw [isobaricInfinityType₂, bindTuple]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hS i, Complex.ofReal_zero, add_zero, Multiset.map_id']
    exact (ha i).infinite τ _ (hb i)

/-- Write a multiset of unitary cuspidal representations as a real isobaric sum
using cusp forms with the prescribed infinitesimal characters and almost all
prescribed Satake parameters. Enumeration retains all multiplicities. -/
theorem writeUnitary (h : type_of% Results.ramanujan_selberg) (h' : type_of% Results.words)
    (A : Isob k) (hA : AutomorphicTensorProduct.Unit A) :
    ∃ S : RealIsobaricSum k, S.Unitary ∧ AutomorphicTensorProduct.rank A = S.rank ∧
      (∀ᶠ v in cofinite, S.HasIsobaricSatakeParameters v (satI A v)) ∧
      ∀ τ, S.HasIsobaricInfinitesimalCharacter τ (isobaricInfinityType₂ A τ) := by
  let g : Fin A.toList.length → CF k := A.toList.get
  have he : Finset.univ.val.map g = A := by
    unfold g
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hu (i : Fin A.toList.length) : (g i).f.Unitary := by
    apply hA (g i)
    rw [← he]
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  choose φ cusp eig vec hfin hinf using fun i =>
    (h.2.1 k (g i).rk (g i).2).forms.back (g i).f (hu i)
  let S : RealIsobaricSum k :=
    ⟨A.toList.length, fun i => ⟨(g i).rk, (g i).2, φ i, cusp i⟩, fun _ => 0⟩
  refine ⟨S, fun _ => rfl, (congrArg AutomorphicTensorProduct.rank he.symm).trans (rankTuple g),
    ?_, ?_⟩
  · have hgood : ∀ᶠ v in cofinite, ∀ i, ((g i).f.loc v).Sph :=
      eventually_all.mpr fun i => h'.1.2.2.2.2.1.unramified k (g i)
    filter_upwards [hgood] with v hv
    refine ⟨fun i => AutomorphicTensorProduct.sat ((g i).f.loc v),
      fun i => hfin i v (hv i), ?_⟩
    rw [← he, satI, bindTuple]
    simp only [S, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
  · intro τ
    refine ⟨fun i => (g i).f.inf τ, fun i => hinf i τ, ?_⟩
    rw [← he, isobaricInfinityType₂, bindTuple]
    simp only [S, Complex.ofReal_zero, add_zero, Multiset.map_id']

#print axioms readUnitary
#print axioms writeUnitary

end GlnChallenge.Draft
