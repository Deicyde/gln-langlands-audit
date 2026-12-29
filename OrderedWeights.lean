import ArchComparison

/-!
# Recovering the real exponents from an ordered Weil basis

Restriction to the complex units gives the same trace function from the
ordered weight basis and the isobaric parameter. Character independence on
the universal cover identifies both exponents with multiplicities.
-/

noncomputable section
namespace GlnChallenge.Draft
open NumberField Matrix
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentationsGL (Cusp pz chC restrictRealParameterToComplex)
open BaseChangeAndInduction (pE)
open LocalLanglandsTheory (realParameter isobaricInfinityType₂)
open ArchimedeanLanglandsParameter (W IsOrderedWeightBasis)
open ArchimedeanWeilGroup (InC trR trC)
open scoped Quaternion Classical

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {k : Fld} [NumberField k] {n : ℕ}

omit [NumberField k] in
private theorem rationalEmbedding (σ : k ≃+* ℚ) (t t' : k →+* ℂ) : t = t' := by
  have h := Subsingleton.elim (t.comp σ.symm.toRingHom) (t'.comp σ.symm.toRingHom)
  ext1 x
  have e : t (σ.symm (σ x)) = t' (σ.symm (σ x)) := DFunLike.congr_fun h (σ x)
  rwa [σ.symm_apply_apply] at e

/-- Every nonzero complex scalar lies in the archimedean Weil group. -/
private theorem complexElement (τ : ℚ →+* ℂ) (z : ℂˣ) :
    ∃ x : W τ, x.1.val = (z.val : ℍ) := by
  let x : ℍˣ := Units.map Quaternion.ofComplex.toMonoidHom z
  have hx : x.val = (z.val : ℍ) := rfl
  have hc : x ∈ Subgroup.centralizer {y : ℍˣ | ∃ t : ℂ, y.val = t} := by
    rw [Subgroup.mem_centralizer_iff]
    rintro y ⟨t, ht⟩
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, ht, hx, ← Quaternion.coeComplex_mul,
      ← Quaternion.coeComplex_mul, mul_comm]
  refine ⟨⟨x, Subgroup.centralizer_le_normalizer _ hc, ?_⟩, hx⟩
  change x ∈ Subgroup.centralizer {y : ℍˣ | ∃ a : ℚ, y.val = τ a}
  rw [Subgroup.mem_centralizer_iff]
  rintro y ⟨a, ha⟩
  exact Subgroup.mem_centralizer_iff.mp hc y ⟨τ a, ha⟩

private theorem basisTrace (T : Module.End ℂ (Fin n → ℂ))
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (d : Fin n → ℂ)
    (h : ∀ i, T (b i) = d i • b i) :
    LinearMap.trace ℂ _ T = (Finset.univ.val.map d).sum := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  change (∑ i, LinearMap.toMatrix b b T i i) = ∑ i, d i
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply, h, map_smul, b.repr_self]
  simp

private theorem restriction (A : Isob k) (t : k →+* ℂ) (hr : (InfinitePlace.mk t).IsReal) :
    pE A t = restrictRealParameterToComplex (realParameter A ⟨_, hr⟩) := by
  rw [pE, realParameter, restrictRealParameterToComplex, Multiset.bind_assoc]
  refine Multiset.bind_congr fun π _ => ?_
  rw [Cusp.parameterAtEmbedding, dite_eq_left hr]
  rfl

/-- The ordered basis supplies the exponents required for the real
infinitesimal character. Only the family match itself is used. -/
theorem orderedWeights (σ : k ≃+* ℚ) (w : InfinitePlace k)
    (A : Isob k) (ψ : Fam ℚ n) (hm : MainClauses.ArithmeticGeometry.Model.Has σ ψ A)
    (τ : ℚ →+* ℂ) (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (l : Fin n → ℤ)
    (u : Fin n → ℂ) (hord : IsOrderedWeightBasis (ψ.inf τ) b l u) :
    (Finset.univ.val.map fun i => u i + (l i : ℂ) / 2) =
      isobaricInfinityType₂ A w.embedding := by
  let t := τ.comp σ.toRingHom
  have hr : (InfinitePlace.mk t).IsReal :=
    InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr
      (rationalEmbedding σ _ _))
  have ht := ((hm.2 τ).1 hr).2
  have pairs :
      (Finset.univ.val.map fun i => (u i + (l i : ℂ) / 2, u i - (l i : ℂ) / 2)) =
      (pE A t).map fun a => (a.2 + (a.1 : ℂ) / 2, a.2 - (a.1 : ℂ) / 2) := by
    apply archPairs_unique
    intro z
    obtain ⟨x, hx⟩ := complexElement τ (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))
    change x.1.val = (Complex.exp z : ℍ) at hx
    have hc : InC x.1 := by rw [InC, hx]; exact ⟨rfl, rfl⟩
    have hs := ht x
    rw [basisTrace (ψ.inf τ x) b (fun i => chC (l i) (u i) (Complex.exp z))
        (fun i => hord.1 x (Complex.exp z) i hx),
      trR, ite_eq_left hc, trC, hx] at hs
    rw [Multiset.map_map, Multiset.map_map, restriction A t hr]
    refine Eq.trans (congrArg Multiset.sum ?_) (hs.trans (congrArg Multiset.sum ?_))
    · exact Multiset.map_congr rfl (fun i _ => (ch_exp (l i) (u i) z).symm)
    · exact Multiset.map_congr rfl (fun a _ => ch_exp a.1 a.2 z)
  have he := congrArg (Multiset.map Prod.fst) pairs
  rw [Multiset.map_map, Multiset.map_map] at he
  rw [← archType, rationalEmbedding σ w.embedding t]
  exact he

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.orderedWeights
