import CuspidalOrdinary

/-!
# A twisted Petersson pairing for ordinary cuspidal spaces

Integrate compact-central averages of products. Their invariance gives
continuous functions on the quotient by the rational group and the centre.
A probability measure on this quotient comes from the explicit gln input.
The proof uses compact exhaustion for positivity, and the same global bound
on first derivatives for the Lie algebra identity.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents
open NumberField Matrix Matrix.GeneralLinearGroup MeasureTheory Filter
open AutomorphicRepresentation (Rep IsAut rt jArch finiteAdelicInclusion
  UnitaryMatrices InfiniteAdeleSpace)
open RamanujanSelberg (G Ad lie RationalTimesCentre)
open KTypes (Space)
open scoped Classical Matrix.Norms.Frobenius Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {ι : Type} [Fintype ι]

def matrixWeight (u : ι → G ℚ n) (d : G ℚ n →* ℝ) (x y : Space n) (g : G ℚ n) : ℂ :=
  ∑ i, (d g : ℂ) * x (u i * g) * star (y (u i * g))

namespace Petersson
local notation "Q" => G ℚ n ⧸ RationalTimesCentre ℚ n
local instance : BorelSpace Q := ⟨rfl⟩

private theorem sigma (n : ℕ) : SigmaCompactSpace (G ℚ n) := by
  have : T2Space (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ) := by
    unfold IsDedekindDomain.FiniteAdeleRing
    infer_instance
  have : T2Space (InfiniteAdeleRing ℚ) := by unfold InfiniteAdeleRing; infer_instance
  have : T2Space (Ad ℚ) := by unfold Ad AdeleRing; infer_instance
  have : SigmaCompactSpace (Ad ℚ) := by
    let F (r : ℚ) := (fun f : Unit → Ad ℚ => f () - algebraMap ℚ (Ad ℚ) r) ''
      closure (Unipotent.boxes Unit)
    have h (r : ℚ) : IsCompact (F r) :=
      (Unipotent.compact Unit).image ((_root_.continuous_apply ()).sub continuous_const)
    have eq : (⋃ r : ℚ, F r) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      let : MeasurableSpace (Unit → Ad ℚ) := borel _
      let : BorelSpace (Unit → Ad ℚ) := ⟨rfl⟩
      have hh := (Unipotent.fundamental (Measure.dirac (fun _ : Unit => x))).ae_covers
      rw [ae_dirac_eq] at hh
      obtain ⟨z,hz⟩ := hh
      obtain ⟨r,hr⟩ := z.property () (Set.mem_univ _)
      refine Set.mem_iUnion.mpr ⟨r,_,subset_closure hz,?_⟩
      change z.val () + x - algebraMap ℚ (Ad ℚ) r = x
      rw [hr,add_sub_cancel_left]
    exact isSigmaCompact_univ_iff.mp (eq ▸ isSigmaCompact_iUnion_of_isCompact F h)
  let M := Matrix (Fin n) (Fin n) (Ad ℚ)
  have : SigmaCompactSpace M := inferInstanceAs (SigmaCompactSpace (Fin n → Fin n → Ad ℚ))
  have : T1Space M := inferInstanceAs (T1Space (Fin n → Fin n → Ad ℚ))
  have : SigmaCompactSpace (MulOpposite M) := MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  exact Units.isClosedEmbedding_embedProduct.sigmaCompactSpace

private theorem openPos (μ : Measure Q) [IsProbabilityMeasure μ] [SMulInvariantMeasure (G ℚ n) Q μ] :
    Measure.IsOpenPosMeasure μ := by
  have : SigmaCompactSpace (G ℚ n) := sigma n
  have : SigmaCompactSpace Q := by
    apply isSigmaCompact_univ_iff.mp
    rw [← Set.range_eq_univ.mpr (QuotientGroup.mk_surjective (s := RationalTimesCentre ℚ n))]
    exact isSigmaCompact_range QuotientGroup.continuous_mk
  constructor
  rintro U hU ⟨x,hx⟩ hz
  let S := fun g : G ℚ n => (fun q : Q => g • q) ⁻¹' U
  have ho (g) : IsOpen (S g) := hU.preimage (continuous_const_smul g)
  have cover : Set.univ ⊆ ⋃ g, S g := by
    intro y _
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (M := G ℚ n) y x
    exact Set.mem_iUnion.mpr ⟨g,show g • y ∈ U from hg.symm ▸ hx⟩
  obtain ⟨g,hg⟩ := isLindelof_univ.indexed_countable_subcover S ho cover
  have null : μ (⋃ j, S (g j)) = 0 :=
    measure_iUnion_null fun j => (SMulInvariantMeasure.measure_preimage_smul _ hU.measurableSet).trans hz
  exact one_ne_zero (by simpa only [measure_univ] using measure_mono_null hg null)

variable (π : Rep ℚ n) (u : ι → G ℚ n) (d : G ℚ n →* ℝ)

private structure Data : Prop where
  base : ∃ i, u i = 1
  cont : Continuous d
  pos : ∀ g, 0 < d g
  inv : ∀ x ∈ π.V, ∀ y ∈ π.V, ∀ z ∈ RationalTimesCentre ℚ n, ∀ g,
    matrixWeight u d x y (z*g) = matrixWeight u d x y g
  bound : ∀ x ∈ π.V, ∀ y ∈ π.V, ∃ B : ℝ, ∀ g, ‖matrixWeight u d x y g‖ ≤ B

private def product (x y : Space n) (q : Q) : ℂ := matrixWeight u d x y q.out⁻¹
private def translated (x y : Space n) (g : G ℚ n) (q : Q) : ℂ :=
  matrixWeight u d (rt g x) (rt g y) q.out⁻¹

variable {π u d} (h : Data π u d)
variable {x y : Space n} (hx : x ∈ π.V) (hy : y ∈ π.V)
include h hx hy

private theorem at_mk (g : G ℚ n) :
    product u d x y (g : Q) = matrixWeight u d x y g⁻¹ := by
  have e := QuotientGroup.eq.mp (QuotientGroup.out_eq' (g : Q))
  have t := h.inv _ hx _ hy _ e g⁻¹
  rw [mul_inv_cancel_right] at t
  exact t

private theorem product_cont : Continuous (product u d x y) := by
  apply (QuotientGroup.isQuotientMap_mk (RationalTimesCentre ℚ n)).continuous_iff.mpr
  simp only [Function.comp_def,at_mk h hx hy,matrixWeight]
  apply continuous_finsetSum
  intro i _
  have ht : Continuous (fun g : G ℚ n => u i * g⁻¹) := continuous_const.mul continuous_inv
  exact ((Complex.continuous_ofReal.comp (h.cont.comp continuous_inv)).mul
    ((continuous (π.aut _ hx)).comp ht)).mul ((continuous (π.aut _ hy)).comp ht).star

private theorem translated_eq (g : G ℚ n) (q : Q) :
    translated u d x y g q = (d g : ℂ)⁻¹ * product u d x y (g⁻¹ • q) := by
  have e : g⁻¹ • q = ((g⁻¹ * q.out : G ℚ n) : Q) := by
    change _ = g⁻¹ • (q.out : Q)
    rw [QuotientGroup.out_eq']
  rw [e,at_mk h hx hy,_root_.mul_inv_rev,inv_inv]
  have hd : (d g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.pos g).ne'
  unfold translated matrixWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, Complex.ofReal_mul, rt, mul_assoc]
  rw [mul_left_comm (d g : ℂ)⁻¹ _ _,inv_mul_cancel_left₀ hd]

variable (μ : Measure (G ℚ n ⧸ RationalTimesCentre ℚ n)) [IsProbabilityMeasure μ]
  [SMulInvariantMeasure (G ℚ n) (G ℚ n ⧸ RationalTimesCentre ℚ n) μ]

omit [SMulInvariantMeasure (G ℚ n) (G ℚ n ⧸ RationalTimesCentre ℚ n) μ] in
private theorem product_int : Integrable (product u d x y) μ := by
  obtain ⟨B,hB⟩ := h.bound _ hx _ hy
  exact (integrable_const B).mono' (product_cont h hx hy).aestronglyMeasurable
    (Eventually.of_forall fun _ => hB _)

omit [IsProbabilityMeasure μ] in
private theorem integral_translate (g : G ℚ n) :
    (∫ q, translated u d x y g q ∂μ) = (d g : ℂ)⁻¹ * ∫ q, product u d x y q ∂μ := by
  simp only [translated_eq h hx hy,integral_const_mul,integral_smul_eq_self]

private theorem translate_cont (g : G ℚ n) : Continuous (translated u d x y g) := by
  simp_rw [show translated u d x y g = _ from funext (translated_eq h hx hy g)]
  exact continuous_const.mul ((product_cont h hx hy).comp (continuous_const_smul g⁻¹))

omit hy in
private theorem definite (hz : (∫ q, product u d x x q ∂μ) = 0) : x = 0 := by
  have : Measure.IsOpenPosMeasure μ := openPos μ
  have hc : Continuous fun q => (product u d x x q).re := Complex.continuous_re.comp (product_cont h hx hx)
  have hi := product_int h hx hx μ
  have hr : (∫ q, (product u d x x q).re ∂μ) = 0 := by
    change (∫ q, Complex.reCLM (product u d x x q) ∂μ) = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hi,hz,map_zero]
  have eq (g : G ℚ n) :
      (matrixWeight u d x x g).re = ∑ i, d g * ‖x (u i * g)‖ ^ 2 := by
    unfold matrixWeight
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc,show star (x (u i * g)) = starRingEnd ℂ (x (u i * g)) from rfl,
      Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hn : 0 ≤ fun q => (product u d x x q).re := by
    intro q
    change 0 ≤ (matrixWeight u d x x q.out⁻¹).re
    rw [eq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h.pos _).le (sq_nonneg _)
  funext g
  by_contra hne
  have pos : 0 < (product u d x x (g⁻¹ : G ℚ n)).re := by
    rw [at_mk h hx hx,inv_inv,eq]
    obtain ⟨i,hi⟩ := h.base
    refine Finset.sum_pos' (fun _ _ => mul_nonneg (h.pos _).le (sq_nonneg _))
      ⟨i,Finset.mem_univ i,?_⟩
    rw [hi,one_mul]
    exact mul_pos (h.pos _) (pow_pos (norm_pos_iff.mpr hne) _)
  exact (integral_pos_of_integrable_nonneg_nonzero hc hi.re hn pos.ne').ne' hr

omit h hx hy

/- The scalar for derivative skewness is the logarithmic derivative
of the translating character. The next three lemmas use the same real
flow as the differentiation of the unipotent average in CuspidalSpan. -/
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

private def flow (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : G ℚ n :=
  arch n (expGL (t • X))

private theorem flow_add (X : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    flow X (s+t) = flow X s * flow X t := by
  unfold flow
  rw [← map_mul]
  apply congrArg
  apply Units.ext
  rw [Units.val_mul,coe_expGL,coe_expGL,coe_expGL,add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t)

include h

private theorem character (X : Matrix (Fin n) (Fin n) ℝ) :
    ∃ c : ℂ, HasDerivAt (fun t => (d (flow X t) : ℂ)⁻¹) c 0 := by
  let L : ℝ →+ ℝ := {
    toFun := fun t => Real.log (d (flow X t))
    map_zero' := by simp [flow]
    map_add' := fun s t => by rw [flow_add,map_mul,Real.log_mul (h.pos _).ne' (h.pos _).ne'] }
  have hc : Continuous L :=
    (h.cont.comp (arch_cont.comp (exp_cont X))).log (fun _ => (h.pos _).ne')
  have e : (fun t => (d (flow X t) : ℂ)⁻¹) = fun t => (Real.exp (t * (-L 1)) : ℂ) := by
    funext t
    have ht : L t = t * L 1 := by simpa using map_real_smul L hc t 1
    rw [mul_neg,← ht,Real.exp_neg]
    change _ = Complex.ofReal (Real.exp (Real.log (d (flow X t))))⁻¹
    rw [Real.exp_log (h.pos _),Complex.ofReal_inv]
  rw [e]
  exact ⟨_,((hasDerivAt_id' (0 : ℝ)).mul_const (-L 1)).exp.ofReal_comp⟩

include hx hy

private theorem translated_bound (X : Matrix (Fin n) (Fin n) ℝ) :
    ∃ B : ℝ, ∀ q : Q, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖translated u d x y (flow X t) q‖ ≤ B := by
  obtain ⟨B,hB⟩ := h.bound _ hx _ hy
  have hc : Continuous (fun t => (d (flow X t) : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.comp (h.cont.comp (arch_cont.comp (exp_cont X)))).inv₀
      (fun _ => Complex.ofReal_ne_zero.mpr (h.pos _).ne')
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨C * B,fun q t ht => ?_⟩
  rw [translated_eq h hx hy,norm_mul]
  exact mul_le_mul (hC _ ht) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hC t ht))

omit h in
private theorem translated_deriv (X : Matrix (Fin n) (Fin n) ℝ) (q : Q) (t : ℝ) :
    HasDerivAt (fun s => translated u d x y (flow X s) q)
      (translated u d (lie (arch n) X x) y (flow X t) q +
        translated u d x (lie (arch n) X y) (flow X t) q) t := by
  unfold translated matrixWeight
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact ((path x (π.aut _ hx) X (u i * q.out⁻¹) t).const_mul (d q.out⁻¹ : ℂ)).mul
    (path y (π.aut _ hy) X (u i * q.out⁻¹) t).star

private theorem skew (X : Matrix (Fin n) (Fin n) ℝ) (c : ℂ)
    (hc : HasDerivAt (fun t => (d (flow X t) : ℂ)⁻¹) c 0) :
    (∫ q, product u d (lie (arch n) X x) y q ∂μ) +
      (∫ q, product u d x (lie (arch n) X y) q ∂μ) = c * ∫ q, product u d x y q ∂μ := by
  let dx := lie (arch n) X x
  let dy := lie (arch n) X y
  have hdx : dx ∈ π.V := derivativeStable π.irr.2.1 _ hx X
  have hdy : dy ∈ π.V := derivativeStable π.irr.2.1 _ hy X
  let F := fun t => translated u d x y (flow X t)
  let D := fun t q => translated u d dx y (flow X t) q + translated u d x dy (flow X t) q
  obtain ⟨a,ha⟩ := translated_bound h hdx hy X
  obtain ⟨b,hb⟩ := translated_bound h hx hdy X
  have e0 : flow X 0 = 1 := by simp [flow]
  have zero (x y : Space n) : translated u d x y (flow X 0) = product u d x y := by
    rw [e0]
    funext q
    simp [product,translated,matrixWeight,rt]
  have de : D 0 = fun q => product u d dx y q + product u d x dy q := by
    simp only [D,zero]
  have f0 : Integrable (F 0) μ := by
    unfold F
    rw [zero]
    exact product_int h hx hy μ
  have d0 : Integrable (D 0) μ := by
    rw [de]
    exact (product_int h hdx hy μ).add (product_int h hx hdy μ)
  have der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => a+b) (μ := μ)
    (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
    (Eventually.of_forall fun _ => (translate_cont h hx hy _).aestronglyMeasurable)
    f0 d0.aestronglyMeasurable
    (Eventually.of_forall fun q t ht => (norm_add_le _ _).trans
      (add_le_add (ha q t ht) (hb q t ht)))
    (integrable_const _) (Eventually.of_forall fun q t _ => translated_deriv hx hy X q t)).2
  have e : (fun t => ∫ q, F t q ∂μ) =
      fun t => (d (flow X t) : ℂ)⁻¹ * ∫ q, product u d x y q ∂μ :=
    funext fun _ => integral_translate h hx hy μ _
  rw [e,de,integral_add (product_int h hdx hy μ) (product_int h hx hdy μ)] at der
  exact der.unique (hc.mul_const _)

omit h hx hy

private def proj (π : Rep ℚ n) : Module.End ℂ (Space n) :=
  π.V.subtype.comp π.V.subtype.leftInverse

private theorem proj_mem (π : Rep ℚ n) (x : Space n) : proj π x ∈ π.V :=
  (π.V.subtype.leftInverse x).property

include hx in
private theorem proj_eq : proj π x = x := by
  let a : π.V := ⟨x,hx⟩
  change π.V.subtype (π.V.subtype.leftInverse (π.V.subtype a)) = π.V.subtype a
  rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr π.V.subtype_injective)]

private def form (H : Data π u d) (ν : Measure (G ℚ n ⧸ RationalTimesCentre ℚ n))
    [IsProbabilityMeasure ν] : Space n →ₗ[ℂ] Space n →ₗ⋆[ℂ] ℂ where
  toFun x := {
    toFun := fun y => ∫ q, product u d (proj π x) (proj π y) q ∂ν
    map_add' := fun y z => by
      rw [map_add,← integral_add (product_int H (proj_mem π x) (proj_mem π y) ν)
        (product_int H (proj_mem π x) (proj_mem π z) ν)]
      apply integral_congr_ae
      filter_upwards with q
      simp only [product,matrixWeight,Pi.add_apply,star_add,mul_add,Finset.sum_add_distrib]
    map_smul' := fun a y => by
      change _ = star a * (∫ q, product u d (proj π x) (proj π y) q ∂ν)
      rw [map_smul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with q
      simp only [product,matrixWeight,Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change (∫ q, product u d (proj π (x+y)) (proj π z) q ∂ν) =
      (∫ q, product u d (proj π x) (proj π z) q ∂ν) +
      (∫ q, product u d (proj π y) (proj π z) q ∂ν)
    rw [map_add,← integral_add (product_int H (proj_mem π x) (proj_mem π z) ν)
      (product_int H (proj_mem π y) (proj_mem π z) ν)]
    apply integral_congr_ae
    filter_upwards with q
    simp only [product,matrixWeight,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    change (∫ q, product u d (proj π (a • x)) (proj π y) q ∂ν) =
      a * ∫ q, product u d (proj π x) (proj π y) q ∂ν
    rw [map_smul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    simp only [product,matrixWeight,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

include h hx hy

omit [SMulInvariantMeasure (G ℚ n) (G ℚ n ⧸ RationalTimesCentre ℚ n) μ] in
private theorem form_eq :
    form h μ x y = ∫ q, product u d x y q ∂μ := by
  change (∫ q, product u d (proj π x) (proj π y) q ∂μ) = _
  rw [proj_eq hx,proj_eq hy]

end Petersson

set_option maxHeartbeats 2500000

/-- Construct the required sesquilinear pairing using only the invariant
probability measure from the challenge and the indicated normalized bounds. -/
theorem pairing_of_average [NeZero n]
    (foundation : type_of% Results.cusp_forms_equiv_irreducible_representations)
    (π : Rep ℚ n) {κ : Type} [Fintype κ] (u : κ → G ℚ n)
    (hu : ∃ i, u i = 1) (d : G ℚ n →* ℝ) (hc : Continuous d) (hp : ∀ g, 0 < d g)
    (hk : ∀ k ∈ UnitaryMatrices n (InfiniteAdeleSpace ℚ), d (jArch k) = 1)
    (hi : ∀ x ∈ π.V, ∀ y ∈ π.V, ∀ z ∈ RationalTimesCentre ℚ n, ∀ g,
      matrixWeight u d x y (z*g) = matrixWeight u d x y g)
    (hb : ∀ x ∈ π.V, ∀ y ∈ π.V, ∃ B : ℝ, ∀ g, ‖matrixWeight u d x y g‖ ≤ B) :
    Nonempty (Pairing π) := by
  obtain ⟨μ,hμ,_⟩ := ((foundation.2.2.2.2 ℚ).2.2.2.1).measure n (NeZero.pos n)
  have : IsProbabilityMeasure μ := hμ.1
  have : SMulInvariantMeasure (G ℚ n) (G ℚ n ⧸ RationalTimesCentre ℚ n) μ := hμ.2
  let h : Petersson.Data π u d := ⟨hu,hc,hp,hi,hb⟩
  refine ⟨⟨Petersson.form h μ,?_,?_,?_,?_⟩⟩
  · intro y hy hz
    have hy' := π.irr.2.2.1.le hy
    rw [Petersson.form_eq h hy' hy' μ] at hz
    exact Petersson.definite h hy' μ hz
  · intro k hK x hx y hy
    have hy' := π.irr.2.2.1.le hy
    rw [Petersson.form_eq h ((π.irr.2.1 _ hx).2.1 k hK) ((π.irr.2.1 _ hy').2.1 k hK) μ,
      Petersson.form_eq h hx hy' μ]
    have e := Petersson.integral_translate h hx hy' μ (jArch k)
    rw [hk k hK,Complex.ofReal_one,inv_one,one_mul] at e
    exact e
  · intro g
    refine ⟨(d (finiteAdelicInclusion g) : ℂ)⁻¹,fun x hx y hy => ?_⟩
    have hy' := π.irr.2.2.1.le hy
    rw [Petersson.form_eq h ((π.irr.2.1 _ hx).2.2 g) ((π.irr.2.1 _ hy').2.2 g) μ,
      Petersson.form_eq h hx hy' μ]
    exact Petersson.integral_translate h hx hy' μ _
  · intro X
    obtain ⟨c,hc'⟩ := Petersson.character h X
    refine ⟨c,fun x hx y hy => ?_⟩
    have hy' := π.irr.2.2.1.le hy
    have dx : lie (arch n) X x ∈ π.V := derivativeStable π.irr.2.1 _ hx X
    have dy : lie (arch n) X y ∈ π.V := derivativeStable π.irr.2.1 _ hy' X
    rw [Petersson.form_eq h dx hy' μ,Petersson.form_eq h hx dy μ,Petersson.form_eq h hx hy' μ]
    exact Petersson.skew h hx hy' μ X c hc'

end GlnChallenge.Draft.Rational.Constituents
end

#print axioms GlnChallenge.Draft.Rational.Constituents.pairing_of_average
