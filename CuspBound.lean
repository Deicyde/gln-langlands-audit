import SupportComparison

/-!
# Uniform bounds on ordinary cuspidal spaces over the rationals

A single integer kills all finite integral translations on the compact
orbit of a fixed automorphic vector. Rescale the additive fundamental
domain by this integer. Vanishing of adelic constant terms then gives
real cancellation on bounded parts of every unipotent radical. The
Laplace system and the weighted Siegel estimate give the bound.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents
open NumberField Matrix Matrix.GeneralLinearGroup AutomorphicForm MeasureTheory IsDedekindDomain
open AutomorphicRepresentation (Rep IsAut rt finiteAdelicInclusion HasVanishingConstantTerms)
open RamanujanSelberg (G Ad Blk blk uni blockScalarDiagonal capelli)
open KTypes (Space Part integerGL orbit act finK)
open JointCenter.System JointCenter.Sampling
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {n r : ℕ}
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "Greal" => GL (Fin n) ℝ
local notation "Z" => GL (Fin n) ℤ
local notation "V" => smoothGL (Fin n)
local notation "dQ" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))
local notation "zR" => GeneralLinearGroup.map (Int.castRingHom ℝ)
local notation "zF" => GeneralLinearGroup.map (Int.castRingHom AF)
local notation "zQ" => GeneralLinearGroup.map (Int.castRingHom ℚ)

namespace CuspBound
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

theorem period {f : Space n} (hf : IsAut f) :
    ∃ M : ℕ, 0 < M ∧ ∀ a ∈ integerGL n, ∀ y : orbit f,
      rt (finiteAdelicInclusion (a ^ M)) y.val = y.val := by
  let h : integerGL n →* KTypes.K n :=
    { toFun := finK
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul finiteAdelicInclusion a.val b.val) }
  let P := ((act f).comp h).toHomUnits
  have hP : (P.range : Set (Module.End ℂ (orbit f))ˣ).Finite := by
    refine Set.Finite.of_injOn (f := Units.val) ?_ Units.val_injective.injOn
      (KTypes.finite_actions hf)
    rintro _ ⟨a,rfl⟩
    exact ⟨a,rfl⟩
  have : Finite P.range := hP.to_subtype
  refine ⟨Nat.card P.range,Nat.card_pos,fun a ha y => ?_⟩
  let u : integerGL n := ⟨a,ha⟩
  let k : P.range := ⟨P u,⟨u,rfl⟩⟩
  have e : k ^ Nat.card P.range = 1 := pow_card_eq_one'
  have e' : P (u ^ Nat.card P.range) = 1 := by
    rw [map_pow]
    exact congrArg Subtype.val e
  have e'' : act f (finK (u ^ Nat.card P.range)) = 1 := congrArg Units.val e'
  exact congrArg Subtype.val (LinearMap.congr_fun e'' y)

theorem integral_uni (x : Domain n r) (hx : x ∈ (canonical n r).D) :
    uni (fun b => (x b).2) ∈ integerGL n := by
  have he (b : Blk n r) : (x b).2 ∈ KTypes.integralRing := by
    intro v
    obtain ⟨p,rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.surjective v
    let y : ℤ_[p] := ⟨project (𝓞 ℚ) p (x b).2,
      (hx b (Set.mem_univ _)).2 p⟩
    have hy : (x b).2 ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p) =
        Padic.adicCompletionEquiv (𝓞 ℚ) p (y : ℚ_[p]) :=
      ((Padic.adicCompletionEquiv (𝓞 ℚ) p).apply_symm_apply _).symm
    rw [hy,← PadicInt.coe_adicCompletionIntegersEquiv_apply]
    exact (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p y).property
  apply (KTypes.integral_iff KTypes.integralRing _).mpr
  intro a b
  have h1 : (1 : Matrix (Fin n) (Fin n) AF) a b ∈ KTypes.integralRing := by
    rw [Matrix.one_apply]; split <;> simp
  have hb : blk (fun j => (x j).2) a b ∈ KTypes.integralRing := by
    simp only [blk,Matrix.of_apply]
    split
    · exact he _
    · exact KTypes.integralRing.zero_mem
  exact ⟨KTypes.integralRing.add_mem h1 hb,KTypes.integralRing.sub_mem h1 hb⟩

theorem power_uni {A : Type} [CommRing A] (x : Blk n r → A) (M : ℕ) :
    uni (M • x) = uni x ^ M := by
  induction M with
  | zero =>
    rw [zero_smul,pow_zero]
    apply Units.ext
    ext i j
    simp only [uni,Matrix.add_apply,blk,Matrix.of_apply]
    split <;> simp
  | succ M ih => rw [succ_nsmul,uni_add,ih,pow_succ]

theorem map_uni {A B : Type} [CommRing A] [CommRing B] (e : A →+* B) (x : Blk n r → A) :
    GeneralLinearGroup.map e (uni x) = uni (fun b => e (x b)) := by
  apply Units.ext
  ext a b
  change e ((1 + blk x) a b) = (1 + blk (fun b : Blk n r => e (x b))) a b
  simp only [Matrix.add_apply,Matrix.one_apply,blk,Matrix.of_apply,map_add]
  split_ifs <;> simp

def unip (M : ℕ) (x : Domain n r) : Greal := uni (fun b => M • infty (x b).1)

theorem split_uni (M : ℕ) (x : Domain n r) :
    uni (M • x) = arch n (unip M x) * finiteAdelicInclusion (uni (fun b => (x b).2) ^ M) := by
  rw [← power_uni]
  apply (groupEquiv n).injective
  rw [map_mul,arch_map,finite_group_map]
  apply Prod.ext
  · rw [Prod.fst_mul,one_mul]
    change matrixEquiv finEquiv n (GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) AF)
      (uni (M • x))) = _
    rw [map_uni]
    rfl
  · rw [Prod.snd_mul,mul_one]
    change GeneralLinearGroup.map infty.toRingHom (GeneralLinearGroup.map
      (RingHom.fst (InfiniteAdeleRing ℚ) AF) (uni (M • x))) = _
    rw [map_uni,map_uni,unip]
    congr 1
    funext b
    change infty (M • (x b).1) = M • infty (x b).1
    rw [map_nsmul]

theorem dilate {M : ℕ} (hM : 0 < M) (r : ℕ) :
    ∃ γ : GL (Fin n) ℚ, ∀ x : Domain n r,
      dQ γ * uni x = uni (M • x) * dQ γ := by
  let u : ℚˣ := Units.mk0 (M : ℚ) (Nat.cast_ne_zero.mpr hM.ne')
  let γ : GL (Fin n) ℚ := blockScalarDiagonal r u
  refine ⟨γ,fun x => ?_⟩
  have hz : (dQ γ).val = Matrix.diagonal (fun a => if a.val < r then (M : Ad ℚ) else 1) := by
    ext a b
    change algebraMap ℚ (Ad ℚ) (Matrix.diagonal (fun j : Fin n => if j.val < r then (M : ℚ) else 1) a b)
      = _
    simp only [Matrix.diagonal_apply]
    split_ifs <;> simp
  apply Units.ext
  change (dQ γ).val * (1 + blk x) = (1 + blk (M • x)) * (dQ γ).val
  rw [mul_add,add_mul,mul_one,one_mul,hz]
  congr 1
  ext a b
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  simp only [blk,Matrix.of_apply]
  split_ifs <;> first | omega | simp [nsmul_eq_mul]

theorem comm_finite (a : GL (Fin n) AF) (x : Greal) :
    finiteAdelicInclusion a * arch n x = arch n x * finiteAdelicInclusion a := by
  apply (groupEquiv n).injective
  rw [map_mul,map_mul,arch_map,finite_group_map]
  simp

theorem cont (M : ℕ) : Continuous (unip (n := n) (r := r) M) := by
  have h0 : Continuous infty :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal
      (v := (default : InfinitePlace ℚ)) Rat.isReal_infinitePlace).continuous.comp
        (_root_.continuous_apply default)
  have h : Continuous (fun x : Domain n r => blk (fun b => M • infty (x b).1)) := by
    apply continuous_matrix
    intro a b
    simp only [blk,Matrix.of_apply]
    split
    · rename_i h
      have hh : Continuous (fun x : Domain n r => x (⟨(a,b),h⟩ : Blk n r)) :=
        _root_.continuous_apply _
      simp only [nsmul_eq_mul]
      exact (continuous_const (y := (M : ℝ))).mul (h0.comp hh.fst)
    · exact continuous_const
  exact Units.continuous_iff.mpr ⟨continuous_const.add h,continuous_const.sub h⟩

theorem rad (M : ℕ) (x : Domain n r) : Radical r (unip M x) := by
  intro a b hab
  simp [unip,uni,blk,hab]

open Unipotent (lattice)
local instance : BorelSpace (Domain n r) := ⟨rfl⟩

private instance : Countable (lattice (Blk n r)) := by
  let P : (Blk n r → ℚ) → lattice (Blk n r) := fun y =>
    ⟨fun b => algebraMap ℚ (Ad ℚ) (y b),fun b _ => ⟨y b,rfl⟩⟩
  apply Function.Surjective.countable (f := P)
  intro u
  choose y hy using fun b => (show ∃ q : ℚ, algebraMap ℚ (Ad ℚ) q = u.val b from
    u.property b (Set.mem_univ b))
  exact ⟨y,Subtype.ext (funext hy)⟩

private lemma positive (c : Cell n r) :
    IsFiniteMeasure (c.μ.restrict c.D) ∧ 0 < (c.μ.restrict c.D).real Set.univ := by
  let _ := c.haar
  have hz : c.μ c.D ≠ 0 :=
    (show IsAddFundamentalDomain (lattice (Blk n r)) c.D c.μ from c.domain).measure_ne_zero
      (NeZero.ne _)
  have ht : c.μ c.D < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) c.compact.measure_lt_top
  refine ⟨⟨by rwa [Measure.restrict_apply_univ]⟩,?_⟩
  rw [Measure.real,Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos hz ht.ne

private theorem vanish {M : ℕ} (hM : 0 < M)
    {f : Space n} (hf : IsAut f) (hv : HasVanishingConstantTerms f)
    (hp : ∀ a ∈ integerGL n, rt (finiteAdelicInclusion (a ^ M)) f = f)
    (hr : 0 < r) (hrn : r < n) (y : Greal) :
    ∫ x in (canonical n r).D, f (arch n (unip M x * y)) ∂(canonical n r).μ = 0 := by
  let c := canonical n r
  obtain ⟨γ,hγ⟩ := dilate (n := n) hM r
  suffices (∫ x in c.D, f (arch n (unip M x * y)) ∂c.μ) = term c f ((dQ γ)⁻¹ * arch n y) by
    rw [this,(cuspidal_iff_canonical f hf).mp hv r hr hrn]
    rfl
  apply setIntegral_congr_ae₀ c.domain.nullMeasurableSet
  filter_upwards with x hx
  have he := congrFun (hp _ (integral_uni x hx)) (arch n (unip M x * y))
  rw [← hf.inv γ (uni x * ((dQ γ)⁻¹ * arch n y)), ← mul_assoc, hγ, mul_assoc,
    mul_inv_cancel_left,split_uni, mul_assoc,comm_finite,← mul_assoc,← map_mul]
  exact he.symm

lemma integral_map (γ : Z) : zF γ ∈ integerGL n := by
  apply (KTypes.atFinite _).mpr
  intro i j v
  let f := (FiniteAdeleRing.evalRingHom (𝓞 ℚ) ℚ v).comp (Int.castRingHom AF)
  have hv (z : ℤ) : f z ∈ v.adicCompletionIntegers ℚ := by
    rw [show f z = (z : v.adicCompletion ℚ) by simpa only [Int.cast_id] using map_intCast f z]
    exact intCast_mem (v.adicCompletionIntegers ℚ).toSubring z
  rw [← map_inv]
  exact ⟨hv (γ.val i j), hv (γ⁻¹.val i j)⟩

lemma diag (γ : Z) : groupEquiv n (dQ (zQ γ)) =
    (matrixEquiv finEquiv n (zF γ), zR γ) := by
  rw [diagonal_map]
  apply Prod.ext <;> apply Units.ext <;> apply Matrix.ext <;> intro i j
  · change algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] ((γ.val i j : ℤ) : ℚ) =
      finEquiv ((γ.val i j : ℤ) : AF)
    rw [map_intCast,map_intCast]
  · change algebraMap ℚ ℝ ((γ.val i j : ℤ) : ℚ) = ((γ.val i j : ℤ) : ℝ)
    rw [map_intCast]

lemma move (γ : Z) (x : Greal) :
    dQ (zQ γ) * (arch n x * finiteAdelicInclusion ((zF γ)⁻¹)) = arch n (zR γ * x) := by
  apply (groupEquiv n).injective
  rw [map_mul,diag,map_mul _ (arch _ _),arch_map,arch_map,finite_group_map,map_inv]
  apply Prod.ext <;> simp

private theorem translates {f : Space n} {π : Rep ℚ n} (hf : f ∈ π.V)
    (γ : Z) (b : orbit f) (y : Greal) :
    b.val (arch n (zR γ * y)) =
      (act f (finK ⟨(zF γ)⁻¹,(integerGL n).inv_mem (integral_map γ)⟩) b).val (arch n y) := by
  rw [← move, (π.aut _ (KTypes.orbit_le π.irr.2.1 hf b.property)).inv]
  rfl

private theorem regular [NeZero n] (π : Rep ℚ n) (ho : Ordinary π) :
    ∃ (c : ℂ) (F : π.V →ₗ[ℂ] (G ℚ n → V)),
      (∀ y g x, (F y g).val x = y.val (arch n x * g)) ∧
      Eigen F ∧ (∀ y g, IsSlowlyIncreasing (F y g).val) ∧
      ∀ y g, lieDeriv 1 (F y g) = c • F y g := by
  obtain ⟨χ,hχ⟩ := ho
  choose v hv hg hz using fun (y : π.V) (g : G ℚ n) =>
    Restriction.translate_real (π.aut _ y.property) (hc := hχ y y.property) g
  let F : π.V →ₗ[ℂ] (G ℚ n → V) :=
    { toFun := v
      map_add' := by
        intro a b
        funext g
        apply Subtype.ext
        funext x
        change (v (a+b) g).val x = (v a g).val x + (v b g).val x
        rw [hv,hv,hv]
        rfl
      map_smul' := by
        intro a b
        funext g
        apply Subtype.ext
        funext x
        change (v (a • b) g).val x = a • (v b g).val x
        rw [hv,hv]
        rfl }
  have he : Eigen F := fun t => ⟨χ t,fun y g => hz y g t⟩
  obtain ⟨c,hc⟩ := scalar_eigen F he
  exact ⟨c,F,hv,he,hg,hc⟩

private theorem cancellation {π : Rep ℚ n} (hv : ∀ f ∈ π.V, HasVanishingConstantTerms f)
    {f : Space n} (hf : f ∈ π.V)
    {ι : Type} (b : ι → orbit f) (F : ℂ →ₗ[ℂ] (ι → V))
    (he : ∀ z i x, (F z i).val x = z * (b i).val (arch n x))
    (P : Set Z) : RadicalCancellation F (zR '' P) := by
  obtain ⟨M,hM,hp⟩ := period (π.aut _ hf)
  let J := {r : ℕ // r < n}
  have : Finite J := (Set.finite_Iio n).to_subtype
  let N := ⋃ r : J, unip M '' closure (canonical n r.val).D
  have hn : IsCompact N := isCompact_iUnion fun r =>
    (canonical n r.val).compact.image (cont M)
  apply radicalCancellation_of_integrals F _ N hn
  rintro _ ⟨γ,_,rfl⟩ r hr hrn z i y
  let c := canonical n r
  obtain ⟨hμ,hpos⟩ := positive c
  refine ⟨Domain n r,inferInstance,c.μ.restrict c.D,hμ,unip M,hpos,?_,?_,?_⟩
  · filter_upwards [ae_restrict_mem₀ c.domain.nullMeasurableSet] with x hx
    exact ⟨Set.mem_iUnion.mpr ⟨⟨r,hrn⟩,_,subset_closure hx,rfl⟩,rad _ _⟩
  · let _ := c.haar
    have h : Continuous (fun x : Domain n r => (F z i).val (zR γ * (unip M x*y))) :=
      (JointCenter.Bernstein.cont (F z i)).comp
        (continuous_const.mul ((cont M).mul continuous_const))
    obtain ⟨C,hC⟩ := c.compact.exists_bound_of_continuousOn h.continuousOn
    apply (integrableOn_const (C := C) (μ := c.μ) (s := c.D) (ne_of_lt
      (lt_of_le_of_lt (measure_mono subset_closure) c.compact.measure_lt_top))).mono'
      h.aestronglyMeasurable
    filter_upwards [ae_restrict_mem₀ c.domain.nullMeasurableSet] with x hx
    exact hC _ (subset_closure hx)
  · let a := act f (finK ⟨(zF γ)⁻¹,(integerGL n).inv_mem (integral_map γ)⟩) (b i)
    have ha := KTypes.orbit_le π.irr.2.1 hf a.property
    have h0 := vanish hM (π.aut _ ha) (hv _ ha) (fun u hu => hp _ hu a) hr hrn y
    have H (x : Domain n r) :
        (F z i).val (zR γ * (unip M x * y)) = z * a.val (arch n (unip M x * y)) := by
      rw [he, translates hf γ]
    simp_rw [H]
    rw [integral_const_mul, h0, mul_zero]

private lemma turns {g : G ℚ n} (t : ℝ) :
    arch n (scale n t) * g = g * arch n (scale n t) := by
  apply (groupEquiv n).injective
  rw [map_mul,map_mul,arch_map]
  apply Prod.ext <;> simp [commute_scale]

private theorem basis_bound [NeZero n] {π : Rep ℚ n}
    (hv : ∀ f ∈ π.V, HasVanishingConstantTerms f)
    {f : Space n} (hf : f ∈ π.V)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ (orbit f))
    (F : ℂ →ₗ[ℂ] (ι → V))
    (he : ∀ z i x, (F z i).val x = z * (b i).val (arch n x))
    (A : Matrix ι ι ℂ)
    (hl : ∀ z i, JointCenter.laplace n (F z i) = ∑ j, A i j • F z j)
    (hg : ∀ z i, IsSlowlyIncreasing (F z i).val)
    {c : ℂ} (hc : ∀ z i, lieDeriv 1 (F z i) = c • F z i) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i x, ‖(b i).val (arch n x)‖ ≤ B * ‖Complex.exp (c * time x)‖ := by
  have ha : Arithmetic F := by
    let pick := fun T : Module.End ℂ (orbit f) =>
      fun (z : ℂ) (i : ι) (x : Greal) => z * (T (b i)).val (arch n x)
    apply ((KTypes.finite_actions (π.aut _ hf)).image pick).subset
    rintro _ ⟨γ,rfl⟩
    refine ⟨_,⟨⟨(zF γ)⁻¹,(integerGL n).inv_mem (integral_map γ)⟩,rfl⟩,?_⟩
    funext z i x
    simp only [pick,shift,he,translates hf γ]
  obtain ⟨P,hP,hcov⟩ := cover F (reduction n) ha hc
  have hsh := shrinking_of_siegel F (weight c) (weight_one c) _
    (hP.image _).isCompact hcov (cancellation hv hf b F he P)
  let : Infinite (Greal) :=
    Infinite.of_injective (scale n) (fun x y e => by simpa only [time_scale] using congrArg time e)
  obtain ⟨K,hK,hkb⟩ := Escape.global_control F A hl hg (weight c)
    (weight_continuous c) (weight_one c) (weight_mul c) hsh
  obtain ⟨B,hB,hb⟩ := Escape.compact_bound (F 1) K hK
  refine ⟨B,hB,fun i x => ?_⟩
  have h := hkb 1 B hB hb i (x * scale n (-time x))
  rw [weight,time_mul,time_scale,add_neg_cancel,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    norm_one,max_self,mul_one,character (hc 1 i),Complex.ofReal_neg,mul_neg,Complex.exp_neg,
    norm_mul,norm_inv,he,one_mul] at h
  rw [mul_comm B]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _))).mp h

private lemma combine {f : Space n} (hf : IsAut f) {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℂ (orbit f)) (c : ℂ) {B : ℝ}
    (hb : ∀ i x, ‖(b i).val (arch n x)‖ ≤ B * ‖Complex.exp (c * time x)‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Greal, ∀ a : integerGL n,
      ‖f (arch n x * finiteAdelicInclusion a.val)‖ ≤ C * ‖Complex.exp (c * time x)‖ := by
  let cost := fun y : orbit f => ∑ i, ‖b.repr y i‖ * B
  let y₀ : orbit f := ⟨f,KTypes.orbit_mem f⟩
  obtain ⟨C,hC⟩ := ((KTypes.finite_actions hf).image fun T => cost (T y₀)).bddAbove
  refine ⟨|C|, abs_nonneg _,fun x a => ?_⟩
  let y := act f (finK a) y₀
  have hcy : cost y ≤ C := hC ⟨_,⟨a,rfl⟩,rfl⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (hcy.trans (le_abs_self _)) (norm_nonneg _))
  change ‖y.val (arch n x)‖ ≤ _
  conv => lhs; rw [← b.sum_repr y]
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    cost,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i x) (norm_nonneg _)

private theorem bound [NeZero n] {π : Rep ℚ n}
    (hv : ∀ f ∈ π.V, HasVanishingConstantTerms f)
    {c : ℂ} (W : π.V →ₗ[ℂ] (G ℚ n → V))
    (hw : ∀ y g x, (W y g).val x = y.val (arch n x * g))
    (he : Eigen W) (hg : ∀ y g, IsSlowlyIncreasing (W y g).val)
    (hc : ∀ y g, lieDeriv 1 (W y g) = c • W y g)
    {f : Space n} (hf : f ∈ π.V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Greal, ∀ a : integerGL n,
      ‖f (arch n x * finiteAdelicInclusion a.val)‖ ≤ C * ‖Complex.exp (c * time x)‖ := by
  let := KTypes.orbit_finite (π.aut _ hf)
  let ι := Fin (Module.finrank ℂ (orbit f))
  let b : Module.Basis ι ℂ (orbit f) := Module.finBasis ℂ _
  let j := Submodule.inclusion (KTypes.orbit_le π.irr.2.1 hf)
  let U : orbit f →ₗ[ℂ] (Unit → V) := LinearMap.pi fun _ => ((LinearMap.proj 1).comp W).comp j
  have hu (y : orbit f) (x : Greal) : (U y ()).val x = y.val (arch n x) := by
    change (W (j y) 1).val x = _
    rw [hw,mul_one]
    rfl
  have hk : CompactStable U := by
    intro k hk y
    refine ⟨act f ⟨arch n k,Restriction.orthogonal hk⟩ y,?_⟩
    rintro ⟨⟩ x
    rw [hu,hu,map_mul]
    rfl
  have hz : Eigen U := by
    intro t
    obtain ⟨a,ha⟩ := he t
    exact ⟨a,fun y _ => ha (j y) 1⟩
  obtain ⟨A,hA⟩ := laplace_system U hk hz b
  let F := LinearMap.toSpanSingleton ℂ (ι → V) (fun i => U (b i) ())
  suffices ∃ B : ℝ, 0 ≤ B ∧ ∀ i x,
      ‖(b i).val (arch n x)‖ ≤ B * ‖Complex.exp (c * time x)‖ by
    obtain ⟨B,_,hb⟩ := this
    exact combine (π.aut _ hf) b c hb
  refine basis_bound hv hf b F ?_ A ?_ ?_ ?_
  · intro z i x
    change z * (U (b i) ()).val x = _
    rw [hu]
  · intro z i
    change JointCenter.laplace n (z • U (b i) ()) = ∑ k, A i k • z • U (b k) ()
    rw [map_smul,hA,Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  · intro z i
    exact (hg (j (b i)) 1).const_mul z
  · intro z i
    change lieDeriv 1 (z • W (j (b i)) 1) = c • z • W (j (b i)) 1
    rw [map_smul,hc,smul_comm]

end CuspBound

/-- An ordinary cuspidal space has a common scalar exponent. Each vector
is bounded, uniformly over the integral finite subgroup, after dividing
by the absolute value of the corresponding real central character. -/
theorem cuspBound [NeZero n] (π : Rep ℚ n) (ho : Ordinary π)
    (hv : ∀ f ∈ π.V, HasVanishingConstantTerms f) :
    ∃ c : ℂ, (∀ f ∈ π.V, ∀ g : G ℚ n, ∀ t : ℝ,
      f (g * arch n (scale n t)) = Complex.exp (c * t) * f g) ∧
      ∀ f ∈ π.V, ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Greal, ∀ a : integerGL n,
        ‖f (arch n y * finiteAdelicInclusion a.val)‖ ≤ B * ‖Complex.exp (c * time y)‖ := by
  obtain ⟨c,F,hf,he,hg,hc⟩ := CuspBound.regular π ho
  refine ⟨c,?_, fun f h => CuspBound.bound hv F hf he hg hc h⟩
  intro f h g t
  have e := character (hc ⟨f,h⟩ g) 1 t
  rw [hf,hf,one_mul,map_one,one_mul,CuspBound.turns] at e
  exact e

end GlnChallenge.Draft.Rational.Constituents
end

#print axioms GlnChallenge.Draft.Rational.Constituents.cuspBound
