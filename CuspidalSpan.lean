import FamilySupport

/-!
# Cuspidal support inside a reducible space

Cuspidality in the challenge is a property of an actual irreducible space
of functions. A given subquotient can have nonzero lower space even if it
comes from cuspidal functions. A simple subquotient meeting the sum of
the cuspidal spaces nontrivially modulo its lower space already occurs
in one summand. This allows arbitrary sums and arbitrary lower spaces.
-/

noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Matrix Matrix.GeneralLinearGroup
open AutomorphicRepresentation (Rep IsAut Stable rt jArch finiteAdelicInclusion
  UnitaryMatrices InfiniteAdeleSpace FiniteAdeleRingOf Fam Formal)
open RamanujanSelberg (lie)
open CharactersWithLocalConditions (Fld)
open MainClauses.ArithmeticGeometry
open KTypes (Part Space right)
open Smooth (ev)
open JointCenter (Slices)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

namespace Constituents
variable {n : ℕ}

inductive Action (n : ℕ)
  | infinitesimal (X : Matrix (Fin n) (Fin n) ℝ)
  | compact (k : GL (Fin n) (InfiniteAdeleSpace ℚ)) (hk : k ∈ UnitaryMatrices n (InfiniteAdeleSpace ℚ))
  | finite (g : GL (Fin n) (FiniteAdeleRingOf ℚ))

def differential (X : Matrix (Fin n) (Fin n) ℝ) : Module.End ℂ (Slices n) where
  toFun := Smooth.D X
  map_add' _ _ := funext fun _ => map_add (lieDeriv X) _ _
  map_smul' _ _ := funext fun _ => map_smul (lieDeriv X) _ _

/-- Extend the derivative linearly away from smooth functions. Its values
there have no role in the argument. -/
def op : Action n → Module.End ℂ (Space n)
  | .infinitesimal X =>
    let E := ev (groupEquiv n)
    E.comp ((differential X).comp E.leftInverse)
  | .compact k _ => right (jArch k)
  | .finite g => right (finiteAdelicInclusion g)

theorem derivative (X : Matrix (Fin n) (Fin n) ℝ) {f : Space n} (hf : IsAut f) :
    op (.infinitesimal X) f = lie (arch n) X f := by
  obtain ⟨Y,rfl⟩ := slices_of_aut hf
  simp only [op,LinearMap.comp_apply,
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (Smooth.ev_inj (groupEquiv n)))]
  exact (real_lie X Y).symm

def Invariant (U : Part n) : Prop := ∀ i f, f ∈ U → op i f ∈ U

theorem invariant_iff {U : Part n} (ha : ∀ f ∈ U, IsAut f) : Invariant U ↔ Stable U := by
  constructor
  · intro h f hf
    refine ⟨infinity_test ?_,fun k hk => h (.compact k hk) f hf,fun g => h (.finite g) f hf⟩
    intro X
    rw [← derivative _ (ha _ hf)]
    exact h _ f hf
  intro hs i f hf
  cases i with
  | infinitesimal X =>
    rw [derivative _ (ha _ hf)]
    exact derivativeStable hs _ hf X
  | compact k hk => exact (hs f hf).2.1 k hk
  | finite g => exact (hs f hf).2.2 g

theorem upper (π : Rep ℚ n) : Invariant π.V := (invariant_iff π.aut).mpr π.irr.2.1

theorem lower (π : Rep ℚ n) : Invariant π.W :=
  (invariant_iff (fun _ hf => π.aut _ (π.irr.2.2.1.le hf))).mpr π.irr.1

theorem Invariant.inf {U V : Part n} (hu : Invariant U) (hv : Invariant V) :
    Invariant (U ⊓ V) :=
  fun i _ hx => ⟨hu i _ hx.1,hv i _ hx.2⟩

theorem Invariant.sup {U V : Part n} (hu : Invariant U) (hv : Invariant V) :
    Invariant (U ⊔ V) := by
  intro i f hf
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  exact Submodule.add_mem_sup (hu i _ hx) (hv i _ hy)

theorem irreducible (π : Rep ℚ n) {V : Part n} (h : Invariant V) (hl : π.W ≤ V)
    (hu : V ≤ π.V) (hne : ¬ V ≤ π.W) : V = π.V :=
  (π.irr.2.2.2 V ((invariant_iff (fun _ hf => π.aut _ (hu hf))).mp h) hl hu).resolve_left
    (fun e => hne e.le)

private theorem section_mod (U V : Part n) :
    ∃ T : Module.End ℂ (Space n), (∀ x, T x ∈ V) ∧ ∀ x ∈ U ⊔ V, x - T x ∈ U := by
  let P := U.mkQ.comp V.subtype
  obtain ⟨S,hS⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  let Q := (LinearMap.range P).subtype
  let T := V.subtype.comp (S.comp (Q.leftInverse.comp U.mkQ))
  refine ⟨T, fun x => (S _).property,?_⟩
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  apply (Submodule.Quotient.eq U).mp
  change U.mkQ (u + v) = P (S (Q.leftInverse (U.mkQ (u + v))))
  have hu' : U.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hu
  rw [map_add,hu',zero_add]
  let y := P.rangeRestrict ⟨v,hv⟩
  change Q y = P (S (Q.leftInverse (Q y)))
  rw [LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))]
  exact congrArg Subtype.val (LinearMap.congr_fun hS y).symm

/-- A simple summand contributing modulo U is isomorphic to the
subquotient, even when the sum of the spaces is not direct. -/
theorem last_summand (π ρ : Rep ℚ n) (hr : ρ.W = ⊥) (U : Part n)
    (hu : Invariant U) (hU : π.V ⊓ U ≤ π.W)
    (hit : ¬ π.V ⊓ (ρ.V ⊔ U) ≤ π.W) : π.IsoTo ρ.W ρ.V := by
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp (show ¬ ((π.V ⊓ (ρ.V ⊔ U) : Part n) :
    Set (Space n)) ⊆ π.W from hit)
  obtain ⟨y,hy,u,huid,rfl⟩ := Submodule.mem_sup.mp hv.2
  have yV : y ∈ U ⊔ π.V :=
    Submodule.mem_sup.mpr ⟨-u,U.neg_mem huid,_,hv.1,by abel⟩
  have yn : y ∉ U ⊔ π.W := by
    intro h
    obtain ⟨x,hx,w,hw,rfl⟩ := Submodule.mem_sup.mp h
    apply hn
    have hm : x + u ∈ π.W := hU ⟨by
        have h' := π.V.sub_mem hv.1 (π.irr.2.2.1.le hw)
        rw [show x + w + u - w = x + u by abel] at h'
        exact h', U.add_mem hx huid⟩
    rw [add_right_comm]
    exact π.W.add_mem hm hw
  have he : ρ.V ⊓ (U ⊔ π.V) = ρ.V := irreducible ρ
    ((upper ρ).inf (hu.sup (upper π))) (by rw [hr]; exact bot_le)
    inf_le_left (fun h => by
      have h0 := h ⟨hy,yV⟩
      rw [hr,Submodule.mem_bot] at h0
      exact yn (h0.symm ▸ Submodule.zero_mem _))
  have he' : ρ.V ⊓ (U ⊔ π.W) = ρ.W := by
    by_contra h
    have heq := irreducible ρ ((upper ρ).inf (hu.sup (lower π)))
      (by rw [hr]; exact bot_le) inf_le_left
      (fun h' => h (le_antisymm h' (by rw [hr]; exact bot_le)))
    exact yn ((le_inf_iff.mp heq.ge).2 hy)
  obtain ⟨T,ht,hm⟩ := section_mod U π.V
  have aux {x} (hx : x ∈ ρ.V) : x - T x ∈ U := hm x ((le_inf_iff.mp he.ge).2 hx)
  have kernel (x) (hx : x ∈ ρ.V) : T x ∈ π.W ↔ x ∈ ρ.W := by
    constructor
    · intro hx'
      rw [← he']
      exact ⟨hx,Submodule.mem_sup.mpr ⟨_,aux hx,T x,hx',sub_add_cancel _ _⟩⟩
    rw [hr,Submodule.mem_bot]
    rintro rfl
    rw [map_zero]
    exact π.W.zero_mem
  have commute (i : Action n) (x) (hx : x ∈ ρ.V) :
      T (op i x) - op i (T x) ∈ π.W := by
    apply hU
    refine ⟨π.V.sub_mem (ht _) (upper π i _ (ht _)),?_⟩
    have hh := U.sub_mem (hu i _ (aux hx)) (aux (upper ρ i _ hx))
    rw [map_sub, sub_sub_sub_cancel_left] at hh
    exact hh
  refine ⟨T, ?_,fun x hx => ⟨kernel x hx,infinity_test ?_,
    fun k hk => commute (.compact k hk) x hx,fun g => commute (.finite g) x hx⟩⟩
  · apply irreducible π _ le_sup_right (sup_le (Submodule.map_le_iff_le_comap.mpr
      (fun x _ => ht x)) π.irr.2.2.1.le)
    · intro h
      have hy' := (kernel y hy).mp (h (Submodule.mem_sup_left (Submodule.mem_map_of_mem hy)))
      rw [hr,Submodule.mem_bot] at hy'
      exact yn (hy'.symm ▸ Submodule.zero_mem _)
    intro i f hf
    obtain ⟨_,⟨x,hx,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_map_of_mem (upper ρ i _ hx),
      _,π.W.sub_mem (lower π i _ hw) (commute i x hx),by abel⟩
  · intro X
    rw [← derivative X (ρ.aut _ hx),← derivative X (π.aut _ (ht x))]
    exact commute _ x hx

def cuspidalSpan (n : ℕ) : Part n := ⨆ ρ : {ρ : Rep ℚ n // ρ.Cuspidal}, ρ.val.V

/-- Every irreducible subquotient detected in the sum of all genuine
cuspidal subspaces is isomorphic to a genuine cuspidal subspace. -/
theorem cusp_of_meets_span (π : Rep ℚ n) (hit : ¬π.V ⊓ cuspidalSpan n ≤ π.W) :
    ∃ ρ : Rep ℚ n, ρ.Cuspidal ∧ π.IsoTo ρ.W ρ.V := by
  by_contra absent
  apply hit
  intro f hf
  let C := {ρ : Rep ℚ n // ρ.Cuspidal}
  let F : C → Part n := fun ρ => ρ.val.V
  have aux (s : Finset C) : Invariant (s.sup F) ∧ π.V ⊓ s.sup F ≤ π.W := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty,inf_bot_eq]
      refine ⟨?_,bot_le⟩
      intro i x hx
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx,map_zero]
    | @insert ρ s _ ih =>
      rw [Finset.sup_insert]
      refine ⟨(upper ρ.val).sup ih.1,?_⟩
      by_contra h
      exact absent ⟨ρ.val,ρ.property,last_summand π ρ.val ρ.property.2.1 _ ih.1 ih.2 h⟩
  obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp
    (show f ∈ ⨆ ρ, F ρ from hf.2)
  rw [← Finset.sup_eq_iSup] at hs
  exact (aux s).2 ⟨hf.1,hs⟩

theorem formal_of_meets_span {k : Fld} [NumberField k] (σ : k ≃+* ℚ)
    (h : type_of% Results.words) (a ε rec) (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (π : Rep ℚ n) (ψ : Fam ℚ n) (hπ : π.Rec rec ψ)
    (hit : ¬π.V ⊓ cuspidalSpan n ≤ π.W) : Formal rec ψ .univ := by
  obtain ⟨ρ,hρ,he⟩ := cusp_of_meets_span π hit
  have fl := (h.2.2.2.2.2.2.1.2 ℚ).2 a ε rec hr n
  obtain ⟨⟨χ,hχ⟩, hu⟩ := fl ρ
  have hπ' := ((hu _ hχ).2.2 π).mpr he
  have e := (((fl π).2 _ hπ').1 ψ).mp hπ
  exact formal_of_cuspidal σ h a ε rec hr (((hu _ hχ).1 ψ).mpr e) hρ

end Constituents
end GlnChallenge.Draft.Rational
end

#print axioms GlnChallenge.Draft.Rational.Constituents.formal_of_meets_span

/-! ## Intertwining property of the actual constant term -/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents
open NumberField Matrix Matrix.GeneralLinearGroup MeasureTheory Filter
open AutomorphicRepresentation (Rep IsAut Stable rt jArch finiteAdelicInclusion
  InfiniteAdeleSpace FiniteAdeleRingOf Fam Formal)
open RamanujanSelberg (lie uni blk Blk G Ad)
open KTypes (Part Space)
open Smooth (ev)
open JointCenter (Slices)
open scoped Classical Matrix.Norms.Frobenius Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {n i : ℕ}

private def fin (n : ℕ) : G ℚ n →* GL (Fin n) (FiniteAdeleRingOf ℚ) :=
  GeneralLinearGroup.map (RingHom.snd _ _)

private theorem fin_cont : Continuous (fin n) := by
  apply Continuous.of_coeHom_comp
  exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) (Ad ℚ))).matrix_map continuous_snd

private theorem real_cont : Continuous (fun g : G ℚ n => (groupEquiv n g).2.val) := by
  have h : Continuous infty :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal
      (v := (default : InfinitePlace ℚ)) Rat.isReal_infinitePlace).continuous.comp
      (continuous_apply default)
  exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) (Ad ℚ))).matrix_map
    (h.comp continuous_fst)

/-- The open stabilizer and the real smoothness condition together imply
continuity on the full adelic group. -/
theorem continuous {f : Space n} (hf : IsAut f) : Continuous f := by
  obtain ⟨Y,rfl⟩ := slices_of_aut hf
  let E := groupEquiv n
  apply continuous_iff_continuousAt.mpr
  intro x
  let F := Y (E x).1
  have hc : Continuous (fun g : G ℚ n => F.val (E g).2) :=
    ((contDiffOn_extendGL F.property).continuousOn.comp_continuous real_cont
      (fun g => isUnit_coe (E g).2)).congr fun g => extendGL_coe F.property _
  apply hc.continuousAt.congr_of_eventuallyEq
  have ho := hf.level.preimage (fin_cont.inv.mul continuous_const :
    Continuous (fun g : G ℚ n => (fin n g)⁻¹ * fin n x))
  have hx : (fin n x)⁻¹ * fin n x ∈ {k |
      rt (finiteAdelicInclusion k) (ev E Y) = ev E Y} := by
    simp only [Set.mem_ofPred_eq,inv_mul_cancel,map_one]
    funext b
    simp [rt]
  filter_upwards [ho.mem_nhds (x := x) hx] with y hy
  let h := (fin n y)⁻¹ * fin n x
  have he : ev E Y (y * finiteAdelicInclusion h) = ev E Y y := congrFun hy y
  rw [← he]
  have eq : E (y * finiteAdelicInclusion h) = ((E x).1,(E y).2) := by
    rw [map_mul]
    unfold E
    rw [finite_group_map]
    change (matrixEquiv finEquiv n (fin n y) * matrixEquiv finEquiv n h,
      (groupEquiv n y).2 * 1) = (matrixEquiv finEquiv n (fin n x),_)
    rw [← map_mul, show fin n y * h = fin n x from mul_inv_cancel_left _ _,mul_one]
  change JointCenter.flatten n Y (E _) = _
  rw [eq]
  rfl

abbrev Domain (n i : ℕ) := Blk n i → Ad ℚ

/-- A relatively compact additive fundamental domain for the unipotent
radical of the standard parabolic with block sizes i and n-i. -/
structure Cell (n i : ℕ) where
  μ : Measure (Domain n i)
  haar : μ.IsAddHaarMeasure
  D : Set (Domain n i)
  domain : IsAddFundamentalDomain
    (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 ℚ) ℚ) D μ
  compact : IsCompact (closure D)

def term (c : Cell n i) (f : Space n) : Space n :=
  fun g => ∫ x in c.D, f (uni x * g) ∂c.μ

private theorem uni_cont : Continuous (uni : Domain n i → G ℚ n) := by
  have h : Continuous (blk : Domain n i → Matrix (Fin n) (Fin n) (Ad ℚ)) := by
    apply continuous_matrix
    intro a b
    simp only [blk,Matrix.of_apply]
    split
    · exact continuous_apply _
    · exact continuous_const
  exact Units.continuous_iff.mpr ⟨continuous_const.add h,continuous_const.sub h⟩

private instance : BorelSpace (Domain n i) := ⟨rfl⟩

private theorem integrable (c : Cell n i) (f : Domain n i → ℂ) (h : Continuous f) :
    IntegrableOn f c.D c.μ := by
  let _ := c.haar
  obtain ⟨C,hC⟩ := c.compact.exists_bound_of_continuousOn h.continuousOn
  apply (integrableOn_const (C := C) (μ := c.μ) (s := c.D) (ne_of_lt
    (lt_of_le_of_lt (measure_mono subset_closure) c.compact.measure_lt_top))).mono'
    h.aestronglyMeasurable
  filter_upwards [ae_restrict_mem₀ c.domain.nullMeasurableSet] with x hx
  exact hC _ (subset_closure hx)

set_option maxHeartbeats 175000
private theorem arch_cont : Continuous (arch n) := by
  apply Continuous.of_coeHom_comp
  let r := InfinitePlace.Completion.isometryEquivRealOfIsReal
    (v := (default : InfinitePlace ℚ)) Rat.isReal_infinitePlace
  let ι : ℝ → Ad ℚ := fun x =>
    (Pi.single (M := fun w : InfinitePlace ℚ => w.Completion) default (r.symm x),0)
  have hi : Continuous ι := by
    refine Continuous.prodMk (continuous_pi fun w => ?_) continuous_const
    obtain rfl : w = default := Subsingleton.elim _ _
    simp only [Pi.single_eq_same]
    exact r.symm.continuous
  exact continuous_const.add (((Units.continuous_val (M := Matrix (Fin n) (Fin n) ℝ)).sub
    continuous_const).matrix_map hi)

private theorem exp_cont (X : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun t : ℝ => expGL (t • X)) := by
  apply Units.continuous_iff.mpr
  refine ⟨NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const),?_⟩
  have eq (t : ℝ) : (expGL (t • X))⁻¹.val = NormedSpace.exp (-(t • X)) := by
    apply left_inv_eq_right_inv (expGL (t • X)).inv_mul
    rw [← show NormedSpace.exp (t • X) = (expGL (t • X)).val from rfl,
      ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,
      NormedSpace.exp_zero]
  simp only [eq]
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg

private theorem path (f : Space n) (hf : IsAut f) (X : Matrix (Fin n) (Fin n) ℝ)
    (g : G ℚ n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (g * arch n (expGL (s • X))))
      (lie (arch n) X f (g * arch n (expGL (t • X)))) t := by
  obtain ⟨Y,rfl⟩ := slices_of_aut hf
  let E := groupEquiv n
  change HasDerivAt (fun s : ℝ => JointCenter.flatten n Y (E (g * arch n (expGL (s • X)))))
    (lie (arch n) X (Transport.realize E Y) _) t
  rw [real_lie]
  change HasDerivAt _
    (JointCenter.flatten n (fun x => lieDeriv X (Y x)) (E (g * arch n (expGL (t • X))))) _
  simp only [E,map_mul,arch_map]
  change HasDerivAt
    (fun s => (Y ((E g).1 * 1)).val ((E g).2 * expGL (s • X)))
    ((lieDeriv X (Y ((E g).1 * 1))).val ((E g).2 * expGL (t • X))) t
  rw [mul_one]
  exact Principal.path_derivative (Y (E g).1).property X (E g).2 t

private theorem deriv_integral (c : Cell n i) (F D : ℝ → Domain n i → ℂ)
    (hF : ∀ t, Continuous (F t)) (hD : Continuous (Function.uncurry D))
    (hd : ∀ x t, HasDerivAt (fun t => F t x) (D t x) t) :
    HasDerivAt (fun t => ∫ x in c.D, F t x ∂c.μ) (∫ x in c.D, D 0 x ∂c.μ) 0 := by
  let _ := c.haar
  have hD0 : Continuous (D 0) := hD.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod c.compact).exists_bound_of_continuousOn
    hD.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C) (μ := c.μ.restrict c.D)
    (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (integrable c _ (hF 0)) hD0.aestronglyMeasurable ?_
    (integrableOn_const (ne_of_lt
      (lt_of_le_of_lt (measure_mono subset_closure) c.compact.measure_lt_top)))
    (Eventually.of_forall fun x t _ => hd x t)).2
  filter_upwards [ae_restrict_mem₀ c.domain.nullMeasurableSet] with x hx
  exact fun t ht => hC (t,x) ⟨ht,subset_closure hx⟩

private theorem path_cont (X : Matrix (Fin n) (Fin n) ℝ) (g : G ℚ n) :
    Continuous (fun tx : ℝ × Domain n i => uni tx.2 * g * arch n (expGL (tx.1 • X))) := by
  apply Continuous.mul
  · exact (uni_cont.comp continuous_snd).mul continuous_const
  · exact arch_cont.comp ((exp_cont X).comp continuous_fst)

set_option maxHeartbeats 450000 in
theorem term_lie (c : Cell n i) (f : Space n) (hf : IsAut f)
    (X : Matrix (Fin n) (Fin n) ℝ) (hd : IsAut (lie (arch n) X f)) :
    term c (lie (arch n) X f) = lie (arch n) X (term c f) := by
  funext g
  let P (t : ℝ) (x : Domain n i) := uni x * g * arch n (expGL (t • X))
  let F (t : ℝ) (x : Domain n i) := f (P t x)
  let D (t : ℝ) (x : Domain n i) := lie (arch n) X f (P t x)
  have hc : Continuous (Function.uncurry P) := path_cont X g
  have hF (t) : Continuous (F t) := by
    have hP : Continuous (P t) :=
      (uni_cont.mul (continuous_const (y := g))).mul
        (continuous_const (y := arch n (expGL (t • X))))
    exact (continuous hf).comp hP
  have hD : Continuous (Function.uncurry D) := (continuous hd).comp hc
  have h := deriv_integral c F D hF hD (fun x t => path f hf X (uni x * g) t)
  have hF' (t : ℝ) : (∫ x in c.D, F t x ∂c.μ) = term c f (g * arch n (expGL (t • X))) := by
    simp only [F,P,term,mul_assoc]
  have hD' : (∫ x in c.D, D 0 x ∂c.μ) = term c (lie (arch n) X f) g := by
    simp only [D,P,term,zero_smul,expGL_zero,map_one,mul_one]
  rw [hD',funext hF'] at h
  change _ = deriv (fun t : ℝ => term c f (g * arch n (expGL (t • X)))) 0
  exact h.deriv.symm

theorem term_right (c : Cell n i) (f : Space n) (h : G ℚ n) :
    term c (rt h f) = rt h (term c f) := by
  funext g
  simp only [term,rt,mul_assoc]

theorem term_add (c : Cell n i) (f g : Space n) (hf : IsAut f) (hg : IsAut g) :
    term c (f + g) = term c f + term c g := by
  funext x
  exact integral_add (integrable c _
    ((continuous hf).comp (uni_cont.mul (continuous_const (y := x)))))
    (integrable c _ ((continuous hg).comp (uni_cont.mul (continuous_const (y := x)))))

theorem term_smul (c : Cell n i) (a : ℂ) (f : Space n) :
    term c (a • f) = a • term c f := by
  funext g
  exact integral_smul a _

def kernel (π : Rep ℚ n) (i : ℕ) : Part n where
  carrier := {f | f ∈ π.V ∧ ∀ c : Cell n i, term c f = 0}
  zero_mem' := ⟨π.V.zero_mem,fun c => by ext; simp [term]⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨π.V.add_mem hf.1 hg.1, fun c => by
      rw [term_add c f g (π.aut _ hf.1) (π.aut _ hg.1),hf.2 c,hg.2 c,add_zero]⟩
  smul_mem' := by
    intro a f hf
    exact ⟨π.V.smul_mem a hf.1, fun c => by rw [term_smul,hf.2 c,smul_zero]⟩

theorem kernel_invariant (π : Rep ℚ n) (i : ℕ) : Invariant (kernel π i) := by
  intro a f hf
  have hv := upper π a f hf.1
  refine ⟨hv, fun c => ?_⟩
  have move (g : G ℚ n) : term c (rt g f) = 0 := by
    rw [term_right,hf.2 c]
    rfl
  cases a with
  | infinitesimal X =>
    rw [derivative X (π.aut _ hf.1)] at hv ⊢
    rw [term_lie c f (π.aut _ hf.1) X (π.aut _ hv),hf.2 c]
    funext x
    simp [lie]
  | compact k _ => exact move _
  | finite g => exact move _

/-- Filter the upper space by the kernels of the constant terms along
proper standard parabolics. A simple quotient survives in the last
kernel or is already detected at a single stage. -/
private theorem locate (π : Rep ℚ n) (s : Finset ℕ) :
    ∃ U : Part n, U ≤ π.V ∧ Invariant U ∧ ¬U ≤ π.W ∧
    ((∀ i ∈ s, U ≤ kernel π i) ∨ (∃ i ∈ s, U ⊓ kernel π i ≤ π.W)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨π.V,le_rfl,upper π,not_le_of_gt π.irr.2.2.1,.inl (by simp)⟩
  | @insert i s _ ih =>
    obtain ⟨U,hU,hI,hn,h⟩ := ih
    rcases h with h | ⟨j,hj,hj'⟩
    · by_cases e : U ⊓ kernel π i ≤ π.W
      · exact ⟨U,hU,hI,hn,.inr ⟨i,Finset.mem_insert_self _ _,e⟩⟩
      refine ⟨U ⊓ kernel π i,inf_le_left.trans hU,hI.inf (kernel_invariant π i),e,.inl ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact inf_le_right
      · exact inf_le_left.trans (h _ hj)
    · exact ⟨U,hU,hI,hn,.inr ⟨j,Finset.mem_insert_of_mem hj,hj'⟩⟩

/-- Shrinking the upper space while preserving a nonzero class gives
an equivalent subquotient with exactly the same parameter families. -/
theorem shrink (π : Rep ℚ n) {U : Part n} (hu : U ≤ π.V) (hi : Invariant U)
    (hn : ¬ U ≤ π.W) :
    ∃ ρ : Rep ℚ n, ρ.V = U ∧ ρ.W = U ⊓ π.W ∧ π.IsoTo ρ.W ρ.V := by
  have sup_eq (T : Part n) (ht : T ≤ π.V) (inv : Invariant T) (hne : ¬ T ≤ π.W) :
      T ⊔ π.W = π.V := irreducible π (inv.sup (lower π)) le_sup_right
        (sup_le ht π.irr.2.2.1.le) (fun e => hne (le_sup_left.trans e))
  have irr : AutomorphicRepresentation.IrrSub (U ⊓ π.W) U := by
    refine ⟨(invariant_iff (U := U ⊓ π.W) (fun _ hf => π.aut _ (hu hf.1))).mp (hi.inf (lower π)),
      (invariant_iff (fun _ hf => π.aut _ (hu hf))).mp hi,
      lt_of_le_not_ge inf_le_left (fun e => hn (e.trans inf_le_right)),?_⟩
    intro V hv hV hU
    by_cases h : V ≤ π.W
    · exact Or.inl (le_antisymm (le_inf hU h) hV)
    have e := sup_eq V (hU.trans hu)
      ((invariant_iff (fun _ hf => π.aut _ (hu (hU hf)))).mpr hv) h
    refine Or.inr (le_antisymm hU ?_)
    intro f hf
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (show f ∈ V ⊔ π.W from e.symm ▸ hu hf)
    apply V.add_mem hv
    apply hV
    exact ⟨by have h := U.sub_mem hf (hU hv); rw [add_sub_cancel_left] at h; exact h,hw⟩
  let ρ : Rep ℚ n := ⟨U,U ⊓ π.W,fun _ hf => π.aut _ (hu hf),irr⟩
  refine ⟨ρ,rfl,rfl,LinearMap.id,?_,?_⟩
  · change U.map _ ⊔ π.W = π.V
    rw [Submodule.map_id]
    exact sup_eq U hu hi hn
  intro f hf
  refine ⟨⟨fun h => ⟨hf,h⟩,fun h => h.2⟩,infinity_test ?_,?_,?_⟩ <;>
    intros <;> simp only [LinearMap.id_apply,sub_self,Submodule.zero_mem]

set_option maxHeartbeats 2500000

/-- One proper parabolic detects all nonzero classes, or the upper space
has vanishing constant terms on all relatively compact cells. -/
def Located (π : Rep ℚ n) : Prop :=
  (∀ i, 0 < i → i < n → ∀ f ∈ π.V, ∀ c : Cell n i, term c f = 0) ∨
  (∃ i, 0 < i ∧ i < n ∧ ∀ f ∈ π.V, f ∉ π.W → ∃ c : Cell n i, term c f ≠ 0)

theorem reduce (π : Rep ℚ n) :
    ∃ ρ : Rep ℚ n, π.IsoTo ρ.W ρ.V ∧ (∃ f ∉ ρ.W, ρ.V = generated f) ∧ Located ρ := by
  obtain ⟨U,hU,hI,hn,h⟩ := locate π (Finset.Ioo 0 n)
  obtain ⟨f,hf,hnf⟩ := Set.not_subset.mp (show ¬ (U : Set (Space n)) ⊆ π.W from hn)
  have le : generated f ≤ U :=
    sInf_le (show U ∈ {B : Part n | Stable B ∧ f ∈ B} from
      ⟨(invariant_iff (fun _ h => π.aut _ (hU h))).mp hI,hf⟩)
  have hv := le.trans hU
  have hm : f ∈ generated f := Submodule.mem_sInf.mpr fun _ h => h.2
  obtain ⟨ρ,hV,hW,he⟩ := shrink π hv
    ((invariant_iff (fun _ h => π.aut _ (hv h))).mpr (generated_stable f))
    (fun e => hnf (e hm))
  refine ⟨ρ,he,⟨f,fun h => ?_,hV⟩,?_⟩
  · rw [hW] at h
    exact hnf h.2
  unfold Located
  rw [hV,hW]
  rcases h with hall|⟨i,hi,hk⟩
  · exact .inl fun i hi hi' g hg => (hall i (Finset.mem_Ioo.mpr ⟨hi,hi'⟩) (le hg)).2
  obtain ⟨hi,hi'⟩ := Finset.mem_Ioo.mp hi
  refine .inr ⟨i,hi,hi',fun g hg hng => ?_⟩
  by_contra! he
  exact hng ⟨hg,hk ⟨le hg,hv hg,he⟩⟩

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
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

/-- The remaining support question only concerns cyclic quotients which
cannot be detected in the span of any number of cuspidal spaces. -/
def ConstantTermSupport : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (π : Rep ℚ n), π.Admissible → ¬π.Cuspidal →
    (∃ f ∉ π.W, π.V = generated f) → π.V ⊓ cuspidalSpan n ≤ π.W → Located π →
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
    ∀ ψ : Fam ℚ n, π.Rec rec ψ → ¬ Formal rec ψ .univ →
    (∃ c : FlathDecomposition.Components ℚ n, c.HasLocalComponents π ∧ c.Rec rec ψ) →
    ∀ s, Exponents ψ s → ¬GeometricDatum ψ s → ¬GeometricTwist rec ψ s →
      ¬ProperReduction rec ψ s → Realized rec ψ s

theorem indecomposable_of_constant_terms {k : Fld} [NumberField k] (σ : k ≃+* ℚ)
    (h : type_of% Results.words) (support : ConstantTermSupport) : IndecomposableSupport := by
  intro n hn π _ _ a ε rec hr ψ hπ hnψ _ s hs hg ht hd
  obtain ⟨ρ,he,cyc,loc⟩ := Constituents.reduce π
  have fl := h.2.2.2.2.2.2.1.2 ℚ
  have f := fl.2 a ε rec hr n
  obtain ⟨⟨χ,hχ⟩, hu⟩ := f ρ
  have hπ' := ((hu _ hχ).2.2 π).mpr he
  have hρ := ((hu _ hχ).1 ψ).mpr ((((f π).2 _ hπ').1 ψ).mp hπ)
  obtain ⟨ha,⟨c,hc⟩,_⟩ := fl.1 n ρ
  have hc' := (((f ρ).2 ψ hρ).2.1 c).mp hc
  have hdis : ρ.V ⊓ cuspidalSpan n ≤ ρ.W := by
    by_contra hit
    exact hnψ (formal_of_meets_span σ h a ε rec hr ρ ψ hρ hit)
  exact support n hn ρ ha (fun hcusp =>
      hnψ (formal_of_cuspidal σ h a ε rec hr hρ hcusp)) cyc hdis loc
    a ε rec hr ψ hρ hnψ ⟨c,hc,hc'⟩ s hs hg ht hd

end GlnChallenge.Draft.Rational
end

#print axioms GlnChallenge.Draft.Rational.Constituents.term_lie
#print axioms GlnChallenge.Draft.Rational.Constituents.reduce
#print axioms GlnChallenge.Draft.Rational.indecomposable_of_constant_terms
