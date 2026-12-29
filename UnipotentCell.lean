import CuspidalSpan
import RationalCell

/-!
# Vanishing on all adelic fundamental domains

The normalized cell is a valid test for every additive Haar measure.
Periodicity under the rational lattice makes its integral independent
of the fundamental domain. Thus the undetected subspace really consists
of cuspidal functions in the sense of the challenge.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents

open NumberField Matrix MeasureTheory
open RamanujanSelberg (Ad G Blk uni blk)
open AutomorphicRepresentation (IsAut Rep HasVanishingConstantTerms)
open KTypes (Space)
open Unipotent (lattice boxes)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
variable {n i : ℕ}
local instance : BorelSpace (Domain n i) := ⟨rfl⟩

private lemma lattice_param (u : lattice (Blk n i)) :
    ∃ y : Blk n i → ℚ, u.val = fun b => algebraMap ℚ (Ad ℚ) (y b) := by
  choose y hy using fun b => (show ∃ q : ℚ, algebraMap ℚ (Ad ℚ) q = u.val b from
    u.property b (Set.mem_univ b))
  exact ⟨y,funext fun b => (hy b).symm⟩

private instance : Countable (lattice (Blk n i)) := by
  let P : (Blk n i → ℚ) → lattice (Blk n i) := fun y =>
    ⟨fun b => algebraMap ℚ (Ad ℚ) (y b),fun b _ => ⟨y b,rfl⟩⟩
  apply Function.Surjective.countable (f := P)
  intro u
  obtain ⟨y,hy⟩ := lattice_param u
  exact ⟨y,Subtype.ext hy.symm⟩

theorem uni_add {A : Type} [CommRing A] (x y : Blk n i → A) :
    uni (x+y) = uni x * uni y := by
  have ha : blk (x + y) = blk x + blk y := by
    ext a b
    simp only [blk,Matrix.of_apply,Matrix.add_apply]
    split <;> simp
  have hz : blk x * blk y = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    simp only [blk, Matrix.of_apply]
    split_ifs <;> first | omega | simp
  apply Units.ext
  change 1 + blk (x+y) = (1+blk x) * (1+blk y)
  rw [add_mul,one_mul,mul_add,mul_one,hz,add_zero,ha,add_assoc,add_comm (blk x)]

private theorem rational (q : Blk n i → ℚ) :
    GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ)) (uni q) =
      uni (fun b => algebraMap ℚ (Ad ℚ) (q b)) := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  change algebraMap ℚ (Ad ℚ) ((1 + blk q) a b) =
    (1 + blk (fun b : Blk n i => algebraMap ℚ (Ad ℚ) (q b))) a b
  simp only [Matrix.add_apply, Matrix.one_apply, blk, Matrix.of_apply, map_add]
  split_ifs <;> simp

theorem term_periodic (f : Space n) (hf : IsAut f) (g : G ℚ n)
    (u : lattice (Blk n i)) (x : Domain n i) :
    f (uni (u +ᵥ x) * g) = f (uni x * g) := by
  obtain ⟨q,hq⟩ := lattice_param u
  change f (uni (u.val + x) * g) = _
  rw [uni_add,hq,← rational,mul_assoc,hf.inv]

def standard (μ : Measure (Domain n i)) [μ.IsAddHaarMeasure] : Cell n i :=
  ⟨μ,inferInstance,boxes _,Unipotent.fundamental μ,Unipotent.compact _⟩

theorem integral_eq_term (f : Space n) (hf : IsAut f) (g : G ℚ n)
    (μ : Measure (Domain n i)) [μ.IsAddHaarMeasure] (E : Set (Domain n i))
    (hE : IsAddFundamentalDomain (lattice (Blk n i)) E μ) :
    (∫ x in E, f (uni x * g) ∂μ) = term (standard μ) f g := by
  exact hE.setIntegral_eq (Unipotent.fundamental μ) (term_periodic f hf g)

open scoped Pointwise in
/-- The resulting function descends to the left quotient by the full
adelic unipotent radical, even when the domain itself is not invariant. -/
theorem term_left (c : Cell n i) (f : Space n) (hf : IsAut f)
    (x : Domain n i) (g : G ℚ n) :
    term c f (uni x * g) = term c f g := by
  let _ := c.haar
  let H := fun y : Domain n i => f (uni y * g)
  have he : (∫ y in x +ᵥ c.D, H y ∂c.μ) = ∫ y in c.D, H (x + y) ∂c.μ :=
    (measurePreserving_vadd x c.μ).setIntegral_image_emb
      (measurableEmbedding_const_vadd x) H c.D
  calc
    term c f (uni x * g) = ∫ y in c.D, H (x + y) ∂c.μ := by
      simp only [term,H,add_comm x,uni_add,mul_assoc]
    _ = _ := he.symm.trans ((c.domain.vadd_of_comm x).setIntegral_eq c.domain
      (term_periodic f hf g))

theorem cuspidal_iff (f : Space n) (hf : IsAut f) :
    HasVanishingConstantTerms f ↔
      ∀ i, 0 < i → i < n → ∀ c : Cell n i, term c f = 0 := by
  constructor
  · intro h i hi hin c
    let _ := c.haar
    exact funext (h i hi hin c.μ c.D c.domain)
  · intro h i hi hin μ _ E hE g
    rw [integral_eq_term f hf g μ E hE,h i hi hin]
    rfl


open IsDedekindDomain Rat.HeightOneSpectrum
open scoped IsDedekindDomain.FiniteAdeleRing
private instance lcf : LocallyCompactSpace 𝔸ᶠ[𝓞 ℚ, ℚ] := by
  let I := HeightOneSpectrum (𝓞 ℚ)
  have hc (v : I) : CompactSpace (v.adicCompletionIntegers ℚ) := by
    have : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).2⟩
    let _ : Algebra ℤ ↥(v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
    exact (adicCompletionIntegers.padicIntEquiv v).toHomeomorph.symm.compactSpace
  have ho : Fact (∀ v : I, IsOpen (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) :=
    ⟨fun _ => Valued.isOpen_valuationSubring _⟩
  unfold FiniteAdeleRing
  infer_instance

private instance lci : LocallyCompactSpace (InfiniteAdeleRing ℚ) := by
  unfold InfiniteAdeleRing
  infer_instance

private instance lca : LocallyCompactSpace (Ad ℚ) := by
  change LocallyCompactSpace (AdeleRing (𝓞 ℚ) ℚ)
  unfold AdeleRing
  infer_instance

def canonical (n i : ℕ) : Cell n i := standard Measure.addHaar

theorem term_zero (f : Space n) (hf : IsAut f) (h : term (canonical n i) f = 0)
    (c : Cell n i) : term c f = 0 := by
  let _ := c.haar
  let ν := (canonical n i).μ
  let _ : ν.IsAddHaarMeasure := (canonical n i).haar
  let D := boxes (Blk n i)
  let a := Measure.addHaarScalarFactor c.μ ν
  have he : c.μ.restrict D = a • ν.restrict D := by
    ext s hs
    rw [Measure.smul_apply,Measure.restrict_apply hs,Measure.restrict_apply hs]
    exact Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure c.μ ν
      ((Unipotent.compact _).closure_of_subset (Set.inter_subset_right.trans subset_closure))
  funext g
  have hz : (∫ x in D, f (uni x * g) ∂ν) = 0 := congrFun h g
  change (∫ x in c.D, f (uni x * g) ∂c.μ) = 0
  rw [integral_eq_term f hf g c.μ c.D c.domain]
  change (∫ x in D, f (uni x * g) ∂c.μ) = 0
  rw [he,integral_smul_nnreal_measure,hz,smul_zero]

theorem cuspidal_iff_canonical (f : Space n) (hf : IsAut f) :
    HasVanishingConstantTerms f ↔
      ∀ i, 0 < i → i < n → term (canonical n i) f = 0 :=
  (cuspidal_iff f hf).trans ⟨fun h i hi hin => h i hi hin _,
    fun h i hi hin => term_zero f hf (h i hi hin)⟩

/-- The constant-term criterion for a cyclic representative chosen from
a noncuspidal parameter family. The first alternative cannot occur when
the lower space is zero. -/
def ParabolicCase (π : Rep ℚ n) : Prop :=
  (π.W ≠ ⊥ ∧ ∀ f ∈ π.V, HasVanishingConstantTerms f) ∨
    (∃ i, 0 < i ∧ i < n ∧ ∀ f ∈ π.V, f ∉ π.W → term (canonical n i) f ≠ 0)

theorem locate_parabolic (π : Rep ℚ n) (hn : 0 < n) (hs : ¬π.Cuspidal) (hl : Located π) :
    ParabolicCase π := by
  rcases hl with h | h
  · have van : ∀ f ∈ π.V, HasVanishingConstantTerms f := fun f hf =>
      (cuspidal_iff f (π.aut _ hf)).mpr fun i hi hi' => h i hi hi' f hf
    exact .inl ⟨fun he => hs ⟨hn,he,van⟩,van⟩
  · obtain ⟨i,hi,hin,d⟩ := h
    refine .inr ⟨i,hi,hin,fun f hf hn hz => ?_⟩
    obtain ⟨c,hc⟩ := d f hf hn
    exact hc (term_zero f (π.aut _ hf) hz c)

theorem detected_of_subspace (π : Rep ℚ n) (hn : 0 < n) (hw : π.W = ⊥)
    (hs : ¬π.Cuspidal) :
    ∃ i, 0 < i ∧ i < n ∧ ∀ f ∈ π.V, f ≠ 0 → term (canonical n i) f ≠ 0 := by
  have ex : ∃ i, 0 < i ∧ i < n ∧ ¬π.V ≤ kernel π i := by
    by_contra! h
    exact hs ⟨hn,hw,fun f hf => (cuspidal_iff f (π.aut _ hf)).mpr
      fun i hi hin => (h i hi hin hf).2⟩
  obtain ⟨i,hi,hin,hk⟩ := ex
  have eq : kernel π i = π.W := by
    have le : kernel π i ≤ π.V := fun _ h => h.1
    have inv := (invariant_iff (fun _ h => π.aut _ (le h))).mp (kernel_invariant π i)
    exact (π.irr.2.2.2 (kernel π i) inv (by rw [hw];exact bot_le) le).resolve_right
      (fun h => hk h.ge)
  refine ⟨i,hi,hin,fun f hf hn => ?_⟩
  intro h
  have hm : f ∈ kernel π i := ⟨hf,term_zero f (π.aut _ hf) h⟩
  rw [eq,hw,Submodule.mem_bot] at hm
  exact hn hm


open AutomorphicRepresentation (Stable rt)
open KTypes (Part)
open RamanujanSelberg (lie)

def termImage (π : Rep ℚ n) (c : Cell n i) (U : Part n) (hu : U ≤ π.V) : Part n where
  carrier := { g | ∃ f ∈ U, term c f = g }
  zero_mem' := ⟨0,U.zero_mem,by ext; simp [term]⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,U.add_mem hf hg,term_add c f g (π.aut _ (hu hf)) (π.aut _ (hu hg))⟩
  smul_mem' := by
    rintro a _ ⟨f,hf,rfl⟩
    exact ⟨_,U.smul_mem a hf,term_smul c a f⟩

theorem termImage_stable (π : Rep ℚ n) (c : Cell n i) {U : Part n} (hu : U ≤ π.V)
    (hs : Stable U) : Stable (termImage π c U hu) := by
  rintro _ ⟨f,hf,rfl⟩
  refine ⟨infinity_test ?_,fun k hk => ⟨_,(hs f hf).2.1 k hk,term_right _ _ _⟩,
    fun g => ⟨_,(hs f hf).2.2 g,term_right _ _ _⟩⟩
  intro X
  have h := derivativeStable hs _ hf X
  exact ⟨_,h,term_lie c f (π.aut _ (hu hf)) X (π.aut _ (hu h))⟩

theorem iso_termImage (π : Rep ℚ n) (c : Cell n i)
    (hd : ∀ f ∈ π.V, f ∉ π.W → term c f ≠ 0) :
    π.IsoTo (termImage π c π.W π.irr.2.2.1.le) (termImage π c π.V le_rfl) := by
  let P : π.V →ₗ[ℂ] Space n :=
    { toFun := fun x => term c x.val
      map_add' := fun x y => term_add c _ _ (π.aut _ x.property) (π.aut _ y.property)
      map_smul' := fun a x => term_smul c a x.val }
  obtain ⟨S,hS⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  let Q := (LinearMap.range P).subtype
  let T := π.V.subtype.comp (S.comp Q.leftInverse)
  have ht (x) : T x ∈ π.V := (S _).property
  have he (x) (hx : x ∈ π.V) : term c (T (term c x)) = term c x := by
    let y := P.rangeRestrict ⟨x,hx⟩
    change P (S (Q.leftInverse (Q y))) = Q y
    rw [LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))]
    exact congrArg Subtype.val (LinearMap.congr_fun hS y)
  have hm (x) (hx : x ∈ π.V) : T (term c x) - x ∈ π.W := by
    let y := T (term c x)
    have hy := ht (term c x)
    by_contra h
    apply hd _ (π.V.sub_mem hy hx) h
    change term c (y - x) = 0
    rw [sub_eq_add_neg,term_add c y _ (π.aut _ hy) (π.aut _ (π.V.neg_mem hx)),
      ← neg_one_smul ℂ x,term_smul,neg_one_smul,show term c y = _ from he x hx,add_neg_cancel]
  refine ⟨T,le_antisymm (sup_le (Submodule.map_le_iff_le_comap.mpr (fun x _ => ht x))
    π.irr.2.2.1.le) ?_,?_⟩
  · intro x hx
    exact Submodule.mem_sup.mpr ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,π.W.neg_mem (hm x hx),by abel⟩
  rintro _ ⟨x,hx,rfl⟩
  have commute (a : Action n) : T (term c (op a x)) - op a (T (term c x)) ∈ π.W := by
    have h := π.W.sub_mem (hm _ (upper π a x hx)) (lower π a _ (hm _ hx))
    rwa [map_sub,sub_sub_sub_cancel_right] at h
  refine ⟨⟨fun h => ⟨_,h,he _ hx⟩,?_⟩,infinity_test ?_,?_,?_⟩
  · rintro ⟨y,hy,hy'⟩
    rw [← hy']
    simpa only [sub_add_cancel] using π.W.add_mem (hm _ (π.irr.2.2.1.le hy)) hy
  · intro X
    have h := commute (.infinitesimal X)
    have h' := upper π (.infinitesimal X) x hx
    rw [derivative X (π.aut _ hx)] at h'
    rwa [derivative X (π.aut _ hx),term_lie c x (π.aut _ hx) X (π.aut _ h'),
      derivative X (π.aut _ (ht _))] at h
  · intro k hk
    rw [← term_right]
    exact commute (.compact k hk)
  · intro g
    rw [← term_right]
    exact commute (.finite g)


theorem irr_termImage (π : Rep ℚ n) (c : Cell n i)
    (hd : ∀ f ∈ π.V, f ∉ π.W → term c f ≠ 0) :
    AutomorphicRepresentation.IrrSub (termImage π c π.W π.irr.2.2.1.le)
      (termImage π c π.V le_rfl) := by
  refine ⟨termImage_stable π c _ π.irr.1,termImage_stable π c _ π.irr.2.1,
    lt_of_le_not_ge ?_ ?_,?_⟩
  · rintro g ⟨f,hf,rfl⟩
    exact ⟨f,π.irr.2.2.1.le hf,rfl⟩
  · intro h
    apply (not_le_of_gt π.irr.2.2.1)
    intro f hf
    obtain ⟨g,hg,he⟩ := h (show term c f ∈ termImage π c π.V le_rfl from ⟨_,hf,rfl⟩)
    have hv := π.irr.2.2.1.le hg
    have hw : f - g ∈ π.W := by
      by_contra hn
      apply hd _ (π.V.sub_mem hf hv) hn
      rw [sub_eq_add_neg,term_add c f _ (π.aut _ hf) (π.aut _ (π.V.neg_mem hv)),
        ← neg_one_smul ℂ g,term_smul,neg_one_smul,he,add_neg_cancel]
    simpa using π.W.add_mem hw hg
  intro U hU hw hv
  let L : Part n := {
    carrier := { f | f ∈ π.V ∧ term c f ∈ U }
    zero_mem' := ⟨π.V.zero_mem,by
      rw [show term c 0 = 0 by ext; simp [term]]
      exact U.zero_mem⟩
    add_mem' := by
      intro f g hf hg
      refine ⟨π.V.add_mem hf.1 hg.1,?_⟩
      rw [term_add c _ _ (π.aut _ hf.1) (π.aut _ hg.1)]
      exact U.add_mem hf.2 hg.2
    smul_mem' := by
      intro a f hf
      refine ⟨π.V.smul_mem a hf.1,?_⟩
      rw [term_smul]
      exact U.smul_mem a hf.2 }
  have hl : Stable L := by
    intro f hf
    refine ⟨infinity_test ?_,?_,?_⟩
    · intro X
      have hx := derivativeStable π.irr.2.1 _ hf.1 X
      refine ⟨hx,?_⟩
      rw [term_lie c _ (π.aut _ hf.1) X (π.aut _ hx)]
      exact derivativeStable hU _ hf.2 X
    · intro k hk
      refine ⟨(π.irr.2.1 _ hf.1).2.1 k hk,?_⟩
      rw [term_right]
      exact (hU _ hf.2).2.1 k hk
    · intro g
      refine ⟨(π.irr.2.1 _ hf.1).2.2 g,?_⟩
      rw [term_right]
      exact (hU _ hf.2).2.2 g
  have hw' : π.W ≤ L := fun f hf => ⟨π.irr.2.2.1.le hf,hw ⟨f,hf,rfl⟩⟩
  rcases π.irr.2.2.2 L hl hw' (fun _ h => h.1) with he|he
  · refine .inl (le_antisymm ?_ hw)
    intro g hg
    obtain ⟨f,hf,rfl⟩ := hv hg
    exact ⟨f,he.le ⟨hf,hg⟩,rfl⟩
  · refine .inr (le_antisymm hv ?_)
    rintro g ⟨f,hf,rfl⟩
    exact (he.ge hf).2

/-- A noncuspidal quotient in the detection branch has a realization
as an irreducible subquotient of functions on the unipotent quotient.
No automorphy under the full rational group is claimed for these functions. -/
theorem parabolic_dichotomy (π : Rep ℚ n) (hp : ParabolicCase π) :
    (π.W ≠ ⊥ ∧ ∀ f ∈ π.V, HasVanishingConstantTerms f) ∨
      ∃ i, 0 < i ∧ i < n ∧ ∃ W V : Part n,
        AutomorphicRepresentation.IrrSub W V ∧ π.IsoTo W V ∧
        ∀ f ∈ V, ∀ x : Domain n i, ∀ g, f (uni x * g) = f g := by
  rcases hp with h | ⟨i,hi,hin,hd⟩
  · exact .inl h
  refine .inr ⟨i,hi,hin,_,_,irr_termImage π _ hd,iso_termImage π _ hd,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact term_left _ _ (π.aut _ hf)

end GlnChallenge.Draft.Rational.Constituents
end

noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField
open AutomorphicRepresentation (Rep Fam Formal)
open CharactersWithLocalConditions (Fld)
open MainClauses.ArithmeticGeometry
open Constituents
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

def ParabolicSupport : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (π : Rep ℚ n), π.Admissible → ¬π.Cuspidal →
    (∃ f ∉ π.W, π.V = generated f) → π.V ⊓ cuspidalSpan n ≤ π.W → ParabolicCase π →
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
    ∀ ψ : Fam ℚ n, π.Rec rec ψ → ¬ Formal rec ψ .univ →
    (∃ c : FlathDecomposition.Components ℚ n, c.HasLocalComponents π ∧ c.Rec rec ψ) →
    ∀ s, Exponents ψ s → ¬GeometricDatum ψ s → ¬GeometricTwist rec ψ s →
      ¬ProperReduction rec ψ s → Realized rec ψ s

theorem constant_terms_of_parabolic (support : ParabolicSupport) : ConstantTermSupport := by
  intro n hn π ha hs hc hv hl
  exact support n hn π ha hs hc hv (locate_parabolic π (by omega) hs hl)

theorem indecomposable_of_parabolic {k : Fld} [NumberField k] (σ : k ≃+* ℚ)
    (h : type_of% Results.words) (support : ParabolicSupport) : IndecomposableSupport :=
  indecomposable_of_constant_terms σ h (constant_terms_of_parabolic support)

end GlnChallenge.Draft.Rational
end

#print axioms GlnChallenge.Draft.Rational.Constituents.cuspidal_iff_canonical
#print axioms GlnChallenge.Draft.Rational.Constituents.parabolic_dichotomy
#print axioms GlnChallenge.Draft.Rational.Constituents.detected_of_subspace
#print axioms GlnChallenge.Draft.Rational.indecomposable_of_parabolic
