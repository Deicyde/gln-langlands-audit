module
public import RationalUnits
public import SplitGL
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# A relatively compact fundamental domain for rational adelic addition

At each exceptional prime subtract a fraction with prime-power denominator.
It is integral at every other finite place. The remaining ambiguity is
integral, so a final integer shift puts the real coordinate in [0,1).
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational.Unipotent
open NumberField IsDedekindDomain Filter Rat.HeightOneSpectrum MeasureTheory
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "QA" => AdeleRing (𝓞 ℚ) ℚ
local notation "P" => project (𝓞 ℚ)
local notation "principal" => AdeleRing.principalSubgroup (𝓞 ℚ) ℚ

private lemma approx (p : Nat.Primes) (x : ℚ_[p]) :
    ∃ r : ℚ, ‖x - (r : ℚ_[p])‖ ≤ 1 ∧ ∀ q : Nat.Primes, q ≠ p → ‖(r : ℚ_[q])‖ ≤ 1 := by
  obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt (p := p.val)
    (show 0 < (‖x‖+1)⁻¹ by positivity)
  have h : ‖(p.val : ℚ_[p]) ^ k * x‖ ≤ 1 := by
    rw [norm_mul,Padic.norm_p_pow]
    exact le_trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
      ((inv_mul_le_iff₀ (by positivity : 0 < ‖x‖+1)).mpr (by simp))
  let y : ℤ_[p] := ⟨_,h⟩
  let b : ℕ := (PadicInt.toZModPow k y).val
  have hd : (p.val : ℤ_[p]) ^ k ∣ y - b := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm
  obtain ⟨z,hz⟩ := hd
  refine ⟨(b : ℚ) / p.val ^ k,?_,fun q hq => ?_⟩
  · have he : (p.val : ℚ_[p]) ^ k * x - b = (p.val : ℚ_[p]) ^ k * (z : ℚ_[p]) := by
      simpa only [PadicInt.coe_sub,PadicInt.coe_natCast,PadicInt.coe_mul,PadicInt.coe_pow]
        using congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hz
    have hp : (p.val : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)
    have e : x - ↑((b : ℚ) / p.val ^ k) = (z : ℚ_[p]) := by
      apply mul_left_cancel₀ hp
      rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_natCast,
        mul_sub,mul_div_cancel₀ _ hp,he]
    rw [e]
    exact z.property
  · rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_natCast,norm_div,norm_pow,
      Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes q.2 p.2).mpr
        (fun e => hq (Subtype.ext e))),one_pow,div_one]
    simpa only [PadicInt.coe_natCast] using (b : ℤ_[q]).property

def integralPart : Subring AF where
  carrier := {a | ∀ p : Nat.Primes, ‖P p a‖ ≤ 1}
  zero_mem' := fun _ => by simp
  one_mem' := fun _ => by simp
  add_mem' := by
    intro a b ha hb p
    rw [map_add]
    exact (Padic.nonarchimedean _ _).trans (max_le (ha p) (hb p))
  mul_mem' := by
    intro a b ha hb p
    rw [map_mul,norm_mul]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (ha p)) (hb p)
  neg_mem' := by
    intro a ha p
    rw [map_neg,norm_neg]
    exact ha p

private lemma proj_rat (p : Nat.Primes) (q : ℚ) : P p (algebraMap ℚ AF q) = (q : ℚ_[p]) :=
  DFunLike.congr_fun (RingHom.ext_rat ((P p).comp (algebraMap ℚ AF))
    (Rat.castHom ℚ_[p])) q

private lemma int_of_good (q : ℚ) (hq : algebraMap ℚ AF q ∈ integralPart) :
    ∃ z : ℤ, q = z := by
  have h : q.den = 1 := by
    by_contra h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    let _ : Fact p.Prime := ⟨hp⟩
    have hh : ‖(q : ℚ_[p])‖ ≤ 1 := by
      have he := hq ⟨p,hp⟩
      rwa [proj_rat] at he
    have he := PadicInt.isUnit_iff.mp (PadicInt.isUnit_den q hh)
    have hl := PadicInt.norm_natCast_lt_one_iff.mpr hd
    exact hl.ne he
  exact ⟨q.num,by simpa [h] using Rat.mul_den_eq_num q⟩

private lemma padic_sub {p : Nat.Primes} (x y : ℚ_[p]) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using Padic.nonarchimedean x (-y)

private theorem clear_finite (a : AF) : ∃ r : ℚ, a - algebraMap ℚ AF r ∈ integralPart := by
  choose r hr hgood using fun p => approx p (P p a)
  let S := (eventually_cofinite.mp (integral (𝓞 ℚ) a)).toFinset
  refine ⟨∑ p ∈ S, r p,fun p => ?_⟩
  rw [map_sub,proj_rat,Rat.cast_sum]
  have good (T : Finset Nat.Primes) (h : p ∉ T) :
      ‖∑ q ∈ T, (r q : ℚ_[p])‖ ≤ 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T hq ih =>
      rw [Finset.sum_insert hq]
      rw [Finset.mem_insert,not_or] at h
      exact (Padic.nonarchimedean _ _).trans (max_le (hgood q p h.1) (ih h.2))
  by_cases h : p ∈ S
  · rw [← Finset.add_sum_erase S _ h,← sub_sub]
    exact (padic_sub _ _).trans
      (max_le (hr p) (good _ (Finset.notMem_erase _ _)))
  · obtain ⟨x,hx⟩ : ∃ x : ℤ_[p], P p a = (x : ℚ_[p]) := by
      by_contra he
      exact h ((Set.Finite.mem_toFinset _).mpr he)
    rw [hx]
    exact (padic_sub _ _).trans (max_le x.property (good _ h))

private lemma compactFinite : IsCompact (integralPart : Set AF) := by
  let I := HeightOneSpectrum (𝓞 ℚ)
  have hc (v : I) : CompactSpace (v.adicCompletionIntegers ℚ) := by
    have : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).2⟩
    let _ : Algebra ℤ ↥(v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
    exact (adicCompletionIntegers.padicIntEquiv v).toHomeomorph.symm.compactSpace
  let inc := RestrictedProduct.structureMap (fun v : I => v.adicCompletion ℚ)
    (fun v => v.adicCompletionIntegers ℚ) cofinite
  have h : Topology.IsOpenEmbedding inc :=
    RestrictedProduct.isOpenEmbedding_structureMap
      (R := fun v : I => v.adicCompletion ℚ)
      (A := fun v => v.adicCompletionIntegers ℚ) (fun _ => Valued.isOpen_valuationSubring _)
  have e : Set.range inc = (integralPart : Set AF) := by
    rw [show Set.range inc = {a : AF | ∀ v : I, a v ∈ v.adicCompletionIntegers ℚ}
      from RestrictedProduct.range_structureMap _ _]
    ext a
    constructor
    · intro ha p
      let y : ((primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletionIntegers ℚ := ⟨_, ha _⟩
      have he : P p a =
          (((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).symm y : ℤ_[p]) : ℚ_[p]) :=
        (PadicInt.coe_adicCompletionIntegersEquiv_symm_apply (𝓞 ℚ) p y).symm
      rw [he]
      exact ((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).symm y).property
    · intro ha v
      obtain ⟨p,rfl⟩ := (primesEquiv (R := 𝓞 ℚ)).symm.surjective v
      let y : ℤ_[p] := ⟨P p a,ha p⟩
      have he : a ((primesEquiv (R := 𝓞 ℚ)).symm p) =
          Padic.adicCompletionEquiv (𝓞 ℚ) p (y : ℚ_[p]) :=
        ((Padic.adicCompletionEquiv (𝓞 ℚ) p).apply_symm_apply _).symm
      rw [he,← PadicInt.coe_adicCompletionIntegersEquiv_apply]
      exact (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p y).property
  rw [← e]
  exact isCompact_range h.continuous

def box : Set QA := {x | infty x.1 ∈ Set.Ico (0 : ℝ) 1 ∧ x.2 ∈ integralPart}

private lemma inside (x : QA) : ∃ q : ℚ, x - algebraMap ℚ QA q ∈ box := by
  obtain ⟨q,hq⟩ := clear_finite x.2
  let t := infty x.1 - q
  refine ⟨q + ⌊t⌋,?_⟩
  change infty (x.1 - algebraMap ℚ (InfiniteAdeleRing ℚ) (q + ⌊t⌋)) ∈ Set.Ico _ _ ∧
    x.2 - algebraMap ℚ AF (q + ⌊t⌋) ∈ integralPart
  rw [map_sub,infty_algebraMap,Rat.cast_add,Rat.cast_intCast,← sub_sub,map_add,map_intCast,← sub_sub]
  exact ⟨⟨Int.fract_nonneg t,Int.fract_lt_one t⟩,integralPart.sub_mem hq (intCast_mem integralPart _)⟩

private lemma same (x : QA) (u v : principal) (hu : u +ᵥ x ∈ box) (hv : v +ᵥ x ∈ box) :
    u = v := by
  obtain ⟨a,ha⟩ := u.property
  obtain ⟨b,hb⟩ := v.property
  change u.val + x ∈ box at hu
  change v.val + x ∈ box at hv
  rw [← ha] at hu
  rw [← hb] at hv
  have hg := integralPart.sub_mem hu.2 hv.2
  change (algebraMap ℚ AF a + x.2) - (algebraMap ℚ AF b + x.2) ∈ integralPart at hg
  rw [add_sub_add_right_eq_sub, ← map_sub] at hg
  obtain ⟨z,hz⟩ := int_of_good _ hg
  have floor (r : ℚ) (hr : algebraMap ℚ QA r + x ∈ box) :
      ⌊(r : ℝ) + infty x.1⌋ = 0 := by
    have hh := hr.1
    change infty (algebraMap ℚ (InfiniteAdeleRing ℚ) r + x.1) ∈ Set.Ico _ _ at hh
    rw [map_add,infty_algebraMap] at hh
    exact Int.floor_eq_zero_iff.mpr hh
  have he := floor a hu
  rw [sub_eq_iff_eq_add.mp hz,Rat.cast_add,Rat.cast_intCast, add_assoc,
    Int.floor_intCast_add,floor b hv,add_zero] at he
  rw [he,Int.cast_zero,sub_eq_zero] at hz
  exact Subtype.ext (ha.symm.trans ((congrArg (algebraMap ℚ QA) hz).trans hb))

private lemma infty_cont : Continuous infty :=
  (InfinitePlace.Completion.isometryEquivRealOfIsReal
    (v := (default : InfinitePlace ℚ)) Rat.isReal_infinitePlace).continuous.comp
      (continuous_apply default)

private lemma infty_symm_cont : Continuous infty.symm := by
  apply continuous_pi
  intro v
  obtain rfl : v = default := Subsingleton.elim _ _
  exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
    (v := (default : InfinitePlace ℚ)) Rat.isReal_infinitePlace).symm.continuous

private instance finiteT2 : T2Space AF := by
  unfold FiniteAdeleRing
  infer_instance

private instance infiniteT2 : T2Space (InfiniteAdeleRing ℚ) := by
  unfold InfiniteAdeleRing
  infer_instance

private instance adeleT2 : T2Space QA := by
  unfold AdeleRing
  infer_instance

private lemma box_compact : IsCompact (closure box) := by
  have hh : IsCompact (((infty.symm '' Set.Icc 0 1) ×ˢ (integralPart : Set AF)) : Set QA) :=
    (isCompact_Icc.image infty_symm_cont).prod compactFinite
  apply hh.of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ hh.isClosed
  exact fun x hx => ⟨⟨_,Set.Ico_subset_Icc_self hx.1,infty.symm_apply_apply _⟩,hx.2⟩

def boxes (B : Type) : Set (B → QA) := Set.univ.pi fun _ => box

theorem compact (B : Type) : IsCompact (closure (boxes B)) := by
  have h := isCompact_univ_pi (ι := B) (X := fun _ => QA) (s := fun _ => closure box)
    (fun _ => box_compact)
  apply h.of_isClosed_subset isClosed_closure
  exact closure_minimal (fun _ hx i hi => subset_closure (hx i hi)) h.isClosed

variable {B : Type} [Fintype B] [MeasurableSpace (B → QA)] [BorelSpace (B → QA)]

private lemma meas : MeasurableSet (boxes B) := by
  have e : boxes B = ⋂ i : B, {x : B → QA |
      infty (x i).1 ∈ Set.Ico 0 1 ∧ (x i).2 ∈ integralPart} := by
    ext x
    simp [boxes,Set.mem_pi,box]
  rw [e]
  apply MeasurableSet.iInter
  intro i
  have h : Continuous (fun x : B → QA => infty (x i).1) :=
    infty_cont.comp (continuous_apply i).fst
  exact (measurableSet_Ico.preimage h.measurable).inter
    (compactFinite.isClosed.preimage (continuous_apply i).snd).measurableSet

abbrev lattice (B : Type) : AddSubgroup (B → QA) :=
  AddSubgroup.pi Set.univ fun _ => principal

theorem fundamental (μ : Measure (B → QA)) :
    IsAddFundamentalDomain (lattice B) (boxes B) μ := by
  apply IsAddFundamentalDomain.mk' meas.nullMeasurableSet
  intro x
  choose q hq using fun b => inside (x b)
  let u : lattice B := ⟨fun b => algebraMap ℚ QA (-q b),fun b _ => ⟨-q b,rfl⟩⟩
  have hu : u +ᵥ x ∈ boxes B := by
    intro b _
    change algebraMap ℚ QA (-q b) + x b ∈ box
    rw [map_neg,add_comm,← sub_eq_add_neg]
    exact hq b
  refine ⟨u,hu,fun v hv => Subtype.ext (funext fun b => ?_)⟩
  exact congrArg Subtype.val (same (x b)
    ⟨v.val b,v.property b (Set.mem_univ _)⟩ ⟨u.val b,u.property b (Set.mem_univ _)⟩
    (hv b (Set.mem_univ _)) (hu b (Set.mem_univ _)))

end GlnChallenge.Draft.Rational.Unipotent
end
end
#print axioms GlnChallenge.Draft.Rational.Unipotent.fundamental
