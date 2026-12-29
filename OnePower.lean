import FamilySupport
import DerivativeFlows

/-!
# The corrected comparison in rank one, for every symmetric power

Only rank-one compact multiplicity is used. All irreducible subquotients
of this rank have cuspidal parameters. The determinant is the full Satake
parameter, and every target has rank one as well.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.RankOne
open NumberField Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Rep Fam IsAut Stable jArch finiteAdelicInclusion)
open RamanujanSelberg (lie)
open AutomorphicTensorProduct (Isob satI)
open MainClauses.ArithmeticGeometry
open JointCenter Transport
open Smooth (ev)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {k : Fld} [NumberField k] (σ : k ≃+* ℚ) (w : InfinitePlace k)

private theorem rank_card (A : Isob k) (h : AutomorphicTensorProduct.rank A = 1) :
    A.card = 1 := by
  have ht (S : Isob k) : S.card ≤ AutomorphicTensorProduct.rank S := by
    induction S using Multiset.induction_on with
    | empty => simp [AutomorphicTensorProduct.rank]
    | cons a s ih =>
      have hp : 0 < a.rk := a.2
      simp only [AutomorphicTensorProduct.rank, Multiset.map_cons,
        Multiset.sum_cons, Multiset.card_cons] at ih ⊢
      omega
  have he : A.card ≠ 0 := by
    intro e
    rw [Multiset.card_eq_zero.mp e] at h
    simp [AutomorphicTensorProduct.rank] at h
  exact le_antisymm ((ht A).trans h.le) (Nat.one_le_iff_ne_zero.mpr he)

private theorem stable_one : AutomorphicRepresentation.Stable (evalForm (groupEquiv 1)).range := by
  rintro _ ⟨f,rfl⟩
  refine ⟨infinity_test ?_, ?_, ?_⟩
  · intro X
    change lie (arch 1) X (realize (groupEquiv 1) (archSlices f)) ∈ _
    rw [real_lie]
    have hx : X ∈ growthDirections 1 := by intro f x; exact firstGrowth_one f X x
    obtain ⟨g,hg⟩ := derivative_form hx f
    exact ⟨g,congrArg (realize (groupEquiv 1)) (funext hg)⟩
  · intro k hk
    refine ⟨⟨_, compact_translate f (mixedGL k) (mixedGL_orthogonal k hk)⟩, ?_⟩
    funext g
    change f.val (groupEquiv 1 g * (1, mixedGL k)) = f.val (groupEquiv 1 (g * jArch k))
    rw [map_mul, mixed_map]
  · intro t
    refine ⟨⟨_, f.property.rightTranslate (matrixEquiv finEquiv 1 t)⟩, ?_⟩
    funext g
    change f.val ((groupEquiv 1 g).1 * matrixEquiv finEquiv 1 t, (groupEquiv 1 g).2) =
      f.val (groupEquiv 1 (g * finiteAdelicInclusion t))
    rw [map_mul, finite_group_map]
    change _ = f.val ((groupEquiv 1 g).1 * matrixEquiv finEquiv 1 t, (groupEquiv 1 g).2 * 1)
    rw [mul_one]

include σ w in
/-- Every FC eigenform of rank one transfers, for all powers. -/
theorem corrected (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (hmul : Multiplicity) (j : ℕ) (f : automorphicForms (Fin 1))
    (hf : IsAutomorphicEigenform f) :
    Conclusion (@analyticRoots) j 1 ((1 + j - 1).choose j) f := by
  obtain ⟨Y,χ,s,hp,hfin,hi⟩ := probeOfForm hf
  obtain ⟨g,z,hz⟩ := hp.origin
  let B := (evalForm (groupEquiv 1)).range
  have haut : ∀ φ ∈ B, IsAut φ := by
    rintro _ ⟨x,rfl⟩
    exact form_isAut x
  have hx : realize (groupEquiv 1) Y ∈ B := by
    rw [hz]
    exact realize_act_mem (groupEquiv 1) B (arch 1) arch_map (derivativeStable stable_one)
      z.val (archSlices g) ⟨g,rfl⟩
  obtain ⟨π,_,hv,hw,_,hs,a,ε,rec,hr,ψ,hψ,_,_⟩ :=
    classifiedQuotient h stable_one haut hx (Transport.nonzero _ hp.nonzero)
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  have hformal := formal σ h hmul a ε rec hr π ψ hψ
  obtain ⟨A,hm⟩ := (forms.isobaric 1 ψ).2.1.mp (((forms.isobaric 1 ψ).1 .univ).1.mpr hformal)
  have hrank := (forms.unique 1 ψ A hm).1
  obtain ⟨b,l,u,hb,he⟩ := orderedCentral π ψ hψ (algebraMap ℚ ℂ)
  let μ := fun i => u i + (l i : ℂ) / 2
  have hμ : ArchMatch A w μ := archMatch_iff.mpr (orderedWeights σ w A ψ hm _ b l u hb)
  have e : χ = HC.Character.character (μ - rho 1) := by
    ext z
    have hZ := Smooth.locus_mem (groupEquiv 1) π.W _ Y (he hv) z
    rw [hp.central z, map_smul (ev (groupEquiv 1)) (χ z), ← sub_smul] at hZ
    by_contra hne
    exact hw ((π.W.smul_mem_iff (sub_ne_zero.mpr hne)).mp hZ)
  have hinf : ∀ ξ ν, HasInfinitesimalCharacter f ξ → HasHarishChandraParameter ξ ν →
      ArchMatch A w ν := by
    intro ξ ν hξ hν
    rw [hi ξ hξ,e] at hν
    exact (parameterComparison hμ ν).mp hν
  have hff : (glnSpectrum (indexing σ) w).Agrees f A := by
    filter_upwards [hfin, (coordinates 1).spherical hp,
      finiteAgreementOne σ h transfer coordinates A a ε rec hr ψ π hm hψ] with p hvp hsph hlocal
    exact fun b hbb => (hvp b hbb).trans (hlocal _ (hs _ _ hsph))
  obtain ⟨Z,hrZ,ht,hw'⟩ := transferOnSpectrum (indexing σ) w (strongFromOriginal transfer)
    1 j A hrank
  have hcard := rank_card Z (hrZ.trans (by rw [Nat.add_comm 1, Nat.add_sub_cancel, Nat.choose_self]))
  obtain ⟨out,hout,hgf,hgi⟩ := cuspRealizes σ w h Z hcard hrZ
  have H := eventually_cofinite.mp ((Eventually.and hff hgf).and ht)
  refine ⟨out,hout,⟨H.toFinset,?_⟩,?_⟩
  · intro p hp a b ha hb
    have ok := of_not_not (fun hm => hp (H.mem_toFinset.mpr hm))
    obtain ⟨c,α,hc,hα⟩ := diagonalWitness ha
    exact ⟨α,hc.symm.trans hα,(ok.1.2 b hb).trans (ok.2 c α (hc.trans (ok.1.1 a ha)) hα)⟩
  · intro ξ ν hξ hν
    obtain ⟨ν',hν',he'⟩ := hw' ν (hinf ξ ν hξ hν)
    obtain ⟨χ',hχ',hν''⟩ := (hgi ν').mp hν'
    exact ⟨χ',ν',hχ',hν'',he'⟩

end GlnChallenge.Draft.Rational.RankOne
end
#print axioms GlnChallenge.Draft.Rational.RankOne.corrected
