import ArchUniqueness
import IsobaricWitnesses

/-!
# Identification of the archimedean parameter

The trace identity in complex local reciprocity determines the entire
multiset of pairs on the universal cover. Projection to the first coordinate
recovers the isobaric infinity type, independently of the choice of witness.
-/
noncomputable section
namespace GlnChallenge.Draft
open NumberField Matrix
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob)
open MainClauses.ArithmeticGeometry.FunctorialOperations (IsLocalReciprocityComplex)
open AutomorphicRepresentationsGL (pz)
open BaseChangeAndInduction (pE)
open LocalLanglandsTheory (isobaricInfinityType₂ characterOnComplexUnits)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {k : Fld} [NumberField k] {A : Isob k} {w : InfinitePlace k}
variable {m n : ℕ} {ν β : Fin m → ℂ} {μ : Fin n → ℂ}

/-- Identify both lists jointly, including their pairing and multiplicities. -/
theorem archPairs_eq {l : ℂˣ →* GL (Fin m) ℂ}
    (hl : IsLocalReciprocityComplex A w l)
    (hν : ∀ z : ℂ, (l (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))).val.charpoly.roots =
      Finset.univ.val.map fun i => Complex.exp (ν i * z + β i * star z)) :
    (Finset.univ.val.map fun i => (ν i, β i)) =
      (pE A w.embedding).map fun a =>
        (a.2 + (a.1 : ℂ) / 2, a.2 - (a.1 : ℂ) / 2) := by
  apply archPairs_unique
  intro z
  have hz := hl (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))
  rw [Matrix.trace_eq_sum_roots_charpoly, hν z, characterOnComplexUnits] at hz
  rw [Multiset.map_map, Multiset.map_map]
  refine hz.trans (congrArg Multiset.sum ?_)
  exact Multiset.map_congr rfl (fun a _ => ch_exp a.1 a.2 z)

/-- The first exponents are exactly the isobaric infinity type. -/
theorem ArchMatch.exponents (h : ArchMatch A w ν) :
    Finset.univ.val.map ν = isobaricInfinityType₂ A w.embedding := by
  obtain ⟨l, b, hl, hν⟩ := h
  have he := congrArg (Multiset.map Prod.fst) (archPairs_eq hl hν)
  rw [Multiset.map_map, Multiset.map_map] at he
  rw [← archType]
  exact he

theorem ArchMatch.unique (hν : ArchMatch A w ν) (hμ : ArchMatch A w μ) :
    Finset.univ.val.map ν = Finset.univ.val.map μ :=
  hν.exponents.trans hμ.exponents.symm

/-- Any ordering of the exponent multiset is allowed. The auxiliary
antiholomorphic exponents must be permuted in the same way. -/
theorem ArchMatch.reorder (hν : ArchMatch A w ν)
    (he : Finset.univ.val.map ν = Finset.univ.val.map μ) : ArchMatch A w μ := by
  have hc : n = m := by simpa using congrArg Multiset.card he.symm
  subst n
  obtain ⟨l, b, hl, h⟩ := hν
  obtain ⟨e, he'⟩ := equiv_of_values_eq he.symm
  refine ⟨l, b ∘ e, hl, fun z => ?_⟩
  rw [h z]
  let t i := Complex.exp (ν i * z + b i * star z)
  have hp : Finset.univ.val.map (t ∘ e) = Finset.univ.val.map t := by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  refine hp.symm.trans (Multiset.map_congr rfl ?_)
  intro i _
  simp only [Function.comp_apply, t, he']

/-- The comparison has no representation-existence or transfer hypotheses. -/
theorem archMatch_iff : ArchMatch A w ν ↔
    Finset.univ.val.map ν = isobaricInfinityType₂ A w.embedding := by
  refine ⟨ArchMatch.exponents, fun h => ?_⟩
  have hc := congrArg Multiset.card h.symm
  rw [← archType, pz] at hc
  obtain ⟨a, ha, he⟩ := archWitnessOfCard A w m (by simpa using hc)
  exact ha.reorder (he.trans h.symm)

#print axioms archPairs_eq
#print axioms ArchMatch.exponents
#print axioms ArchMatch.unique
#print axioms ArchMatch.reorder
#print axioms archMatch_iff
end GlnChallenge.Draft
end
