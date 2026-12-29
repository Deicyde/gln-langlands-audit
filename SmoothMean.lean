module
public import RealSpectrum
public import CanonicalMean
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating bounded radical averages

For a smooth integrand with parameters in a compact set, partial
derivatives are locally uniformly bounded over all the parameters.
Differentiating under a finite measure and inducting on the order of
differentiability then gives a smooth integral.

For a compact family of left translations this operation commutes with
the full universal enveloping algebra. Applying it to the bounded
representatives from `CanonicalMean` preserves the Capelli equations
and moderate growth.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup Sampling MeasureTheory AutomorphicForm Filter
open scoped Classical Matrix.Norms.Frobenius ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false
namespace Integration

section Calculus

variable {A B Y β : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace β] {μ : Measure β} [IsFiniteMeasure μ]
    {s : Set A} {p K : Set B} {u : β → B}
    [MeasurableSpace B] [BorelSpace B]

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedSpace ℝ B] in
lemma integrableOn_slice (hu : Measurable u) (hK : IsCompact K) (hku : ∀ t, u t ∈ K)
    {f : B × A → Y} (hf : ContinuousOn f (K ×ˢ s)) {x : A} (hx : x ∈ s) :
    Integrable (fun t => f (u t,x)) μ := by
  have hc : ContinuousOn (fun y => f (y,x)) K :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => ⟨hy,hx⟩)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  borelize Y
  have hm : Measurable (fun t => f (u t,x)) :=
    hc.domRestrict.measurable.comp (hu.subtype_mk (h := hku))
  exact (integrable_const C).mono' hm.aestronglyMeasurable (.of_forall fun t => hC _ (hku t))

def partialRight (f : B × A → Y) (z : B × A) : A →L[ℝ] Y :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ B A)

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ Y]
  [MeasurableSpace B] [BorelSpace B] in
lemma smooth_partialRight {f : B × A → Y} (hp : IsOpen p) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f (p ×ˢ s)) :
    ContDiffOn ℝ ∞ (partialRight f) (p ×ˢ s) := by
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen (hp.prod hs)).mp hf).2.clm_comp contDiffOn_const

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ Y]
  [MeasurableSpace B] [BorelSpace B] in
lemma deriv_partialRight {f : B × A → Y} (hp : IsOpen p) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f (p ×ˢ s)) {x : A} (hx : x ∈ s) {y : B} (hy : y ∈ p) :
    HasFDerivAt (fun a => f (y,a)) (partialRight f (y,x)) x := by
  have h := ((hf.contDiffAt ((hp.prod hs).mem_nhds (show (y,x) ∈ p ×ˢ s from ⟨hy,hx⟩))).differentiableAt (by simp)).hasFDerivAt
  exact h.comp x ((hasFDerivAt_const (𝕜 := ℝ) y x).prodMk (hasFDerivAt_id x))

/-- Differentiate in the second variable over a fixed compact set of parameters. -/
lemma hasFDerivAt_average (hu : Measurable u) (hK : IsCompact K) (hku : ∀ t, u t ∈ K)
    (hkp : K ⊆ p) (hp : IsOpen p) (hs : IsOpen s)
    {f : B × A → Y} (hf : ContDiffOn ℝ ∞ f (p ×ˢ s)) {x : A} (hx : x ∈ s) :
    HasFDerivAt (fun a => ∫ t, f (u t,a) ∂μ) (∫ t, partialRight f (u t,x) ∂μ) x := by
  obtain ⟨L,hL,hi,hl⟩ := exists_compact_subset hs hx
  have hD := (smooth_partialRight hp hs hf).continuousOn
  obtain ⟨C,hC⟩ := (hK.prod hL).exists_bound_of_continuousOn
    (hD.mono (Set.prod_mono hkp hl))
  have hint (a : A) (ha : a ∈ s) := integrableOn_slice (μ := μ) hu hK hku
    (hf.continuousOn.mono (Set.prod_mono hkp (Set.Subset.refl s))) ha
  have hDint := integrableOn_slice (μ := μ) hu hK hku
    (hD.mono (Set.prod_mono hkp (Set.Subset.refl s))) hx
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun a t => f (u t,a)) (F' := fun a t => partialRight f (u t,a))
    (mem_interior_iff_mem_nhds.mp hi) ?_ (hint _ hx) hDint.aestronglyMeasurable ?_
    (integrable_const C) ?_
  · filter_upwards [hs.mem_nhds hx] with a ha using (hint a ha).aestronglyMeasurable
  · exact .of_forall fun t a ha => hC _ ⟨hku t,ha⟩
  · exact .of_forall fun t a ha => deriv_partialRight hp hs hf (hl ha) (hkp (hku t))

lemma smooth_average (hu : Measurable u) (hK : IsCompact K) (hku : ∀ t, u t ∈ K)
    (hkp : K ⊆ p) (hp : IsOpen p) (hs : IsOpen s)
    {f : B × A → Y} (hf : ContDiffOn ℝ ∞ f (p ×ˢ s)) :
    ContDiffOn ℝ ∞ (fun a => ∫ t, f (u t,a) ∂μ) s := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing Y with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (hasFDerivAt_average hu hK hku hkp hp hs hf hx).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hasFDerivAt_average hu hK hku hkp hp hs hf hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h,?_⟩
    exact (ih (smooth_partialRight hp hs hf)).congr fun x hx =>
      (hasFDerivAt_average hu hK hku hkp hp hs hf hx).fderiv


lemma average_derivative (hu : Measurable u) (hK : IsCompact K) (hku : ∀ t, u t ∈ K)
    (hkp : K ⊆ p) (hp : IsOpen p) (hs : IsOpen s)
    {f : B × A → Y} (hf : ContDiffOn ℝ ∞ f (p ×ˢ s)) {x : A} (hx : x ∈ s) (v : A) :
    fderiv ℝ (fun a => ∫ t, f (u t,a) ∂μ) x v =
      ∫ t, fderiv ℝ (fun a => f (u t,a)) x v ∂μ := by
  have hi := integrableOn_slice (μ := μ) hu hK hku
    ((smooth_partialRight hp hs hf).continuousOn.mono (Set.prod_mono hkp (Set.Subset.refl s))) hx
  rw [(hasFDerivAt_average hu hK hku hkp hp hs hf hx).fderiv,
    ContinuousLinearMap.integral_apply hi]
  exact integral_congr_ae (.of_forall fun t =>
    congrArg (fun L : A →L[ℝ] Y => L v) (deriv_partialRight hp hs hf hx (hkp (hku t))).fderiv.symm)

end Calculus

variable {n : ℕ} {β : Type} [MeasurableSpace β]
local notation "G" => GL (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "V" => smoothGL (Fin n)
local notation "O" => Set.ofPred (fun x : M => IsUnit x)
local notation "U" => universalEnveloping (Fin n)
local notation "Z" => GL (Fin n) ℤ
local notation "ιℤ" => GeneralLinearGroup.map (Int.castRingHom ℝ)

local instance matMeasure : MeasurableSpace M := borel _
local instance matBorel : BorelSpace M := ⟨rfl⟩

/-- Measurable left translations confined to a compact subset. -/
structure Family (n : ℕ) (β : Type) [MeasurableSpace β] where
  a : β → GL (Fin n) ℝ
  measurable : Measurable fun t => (a t).val
  K : Set (GL (Fin n) ℝ)
  compact : IsCompact K
  mem : ∀ t, a t ∈ K

namespace Family

variable (a : Family n β) (μ : Measure β) [IsFiniteMeasure μ]

def integrand (f : V) (z : M × M) := extendGL f.val (z.1 * z.2)

lemma smooth (f : V) : ContDiffOn ℝ ∞ (integrand f) (O ×ˢ O) :=
  (contDiffOn_extendGL f.property).comp
    (contDiff_fst.mul contDiff_snd).contDiffOn (fun _ h => IsUnit.mul h.1 h.2)

lemma compact_val : IsCompact (Units.val '' a.K) := a.compact.image Units.continuous_val
lemma mem_val (t : β) : (a.a t).val ∈ Units.val '' a.K := ⟨_,a.mem t,rfl⟩
lemma subset : Units.val '' a.K ⊆ O := by
  rintro _ ⟨v,_,rfl⟩
  exact isUnit_coe v

def extension (f : V) (x : M) := ∫ t, integrand f ((a.a t).val,x) ∂μ

lemma smooth_extension (f : V) : ContDiffOn ℝ ∞ (a.extension μ f) O :=
  smooth_average a.measurable a.compact_val a.mem_val a.subset isOpen_setOf_isUnit
    isOpen_setOf_isUnit (smooth f)

lemma eq_val (f : V) (x y : G) :
    integrand f (y.val,x.val) = f.val (y*x) := extendGL_coe f.property (y*x)

omit [IsFiniteMeasure μ] in
lemma extension_val (f : V) (x : G) :
    a.extension μ f x.val = ∫ t, f.val (a.a t * x) ∂μ := by
  unfold extension
  simp only [eq_val]

lemma integrable (f : V) (x : G) : Integrable (fun t => f.val (a.a t * x)) μ := by
  have h := integrableOn_slice (μ := μ) a.measurable a.compact_val a.mem_val
    ((smooth f).continuousOn.mono (Set.prod_mono a.subset (Set.Subset.refl O))) (isUnit_coe x)
  simpa only [eq_val] using h

def avg : V →ₗ[ℂ] V where
  toFun f := ⟨fun x => ∫ t, f.val (a.a t * x) ∂μ, a.extension μ f,
    a.smooth_extension μ f, a.extension_val μ f⟩
  map_add' f g := by
    ext x
    exact integral_add (a.integrable μ f x) (a.integrable μ g x)
  map_smul' c f := by
    ext x
    exact integral_smul c (fun t => f.val (a.a t * x))

lemma avg_apply (f : V) (x : G) :
    (a.avg μ f).val x = ∫ t, f.val (a.a t * x) ∂μ := rfl

private lemma left_derivative (f : V) (y x : G) (X : M) :
    fderiv ℝ (fun z => integrand f (y.val,z)) x.val (x.val * X) =
      (lieDeriv X f).val (y*x) := by
  have h (g : G) : integrand f (y.val,g.val) = (Escape.left f y).val g :=
    (eq_val _ _ _).trans (Escape.left_apply _ _ _).symm
  rw [← fderiv_extendGL_eq (Escape.left f y).property h,
    ← lieDerivFun_eq_fderiv (Escape.left f y).property]
  rw [coe_lieDeriv]
  simp only [lieDerivFun,Escape.left_apply,mul_assoc]

/-- Averaging left translations commutes with every left-invariant
vector field. -/
theorem avg_lie (f : V) (X : M) :
    lieDeriv X (a.avg μ f) = a.avg μ (lieDeriv X f) := by
  apply Subtype.ext
  funext x
  rw [coe_lieDeriv,lieDerivFun_eq_fderiv (a.avg μ f).property,
    fderiv_extendGL_eq (a.avg μ f).property (a.extension_val μ f),avg_apply]
  unfold extension
  rw [average_derivative a.measurable a.compact_val a.mem_val a.subset isOpen_setOf_isUnit
    isOpen_setOf_isUnit (smooth f) (isUnit_coe x) _]
  exact integral_congr_ae (.of_forall fun _ => left_derivative _ _ _ _)

theorem avg_action (u : U) (f : V) :
    envelopingAction u (a.avg μ f) = a.avg μ (envelopingAction u f) := by
  let : LieRing (Matrix (Fin n) (Fin n) ℂ) := LieRing.ofAssociativeRing
  obtain ⟨z,rfl⟩ := (show Function.Surjective
    (UniversalEnvelopingAlgebra.mkAlgHom ℂ (Matrix (Fin n) (Fin n) ℂ)) from RingCon.mkₐ_surjective _) u
  induction z using TensorAlgebra.induction generalizing f with
  | algebraMap c =>
    rw [AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    change c • a.avg μ f = a.avg μ (c • f)
    exact (map_smul _ _ _).symm
  | «ι» X =>
    change envelopingAction (UniversalEnvelopingAlgebra.ι ℂ X) (a.avg μ f) =
      a.avg μ (envelopingAction (UniversalEnvelopingAlgebra.ι ℂ X) f)
    rw [envelopingAction,UniversalEnvelopingAlgebra.lift_ι_apply]
    change lieDerivC X (a.avg μ f) = a.avg μ (lieDerivC X f)
    rw [lieDerivC, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, map_add, map_smul, avg_lie, avg_lie]
  | add x y hx hy =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hx,hy]
  | mul x y hx hy =>
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,hy,hx]

lemma growth {f : V} (hg : IsSlowlyIncreasing f.val) :
    IsSlowlyIncreasing (a.avg μ f).val := by
  obtain ⟨C,m,hC⟩ := hg
  obtain ⟨D,hD,hd⟩ := Escape.weight_bound gnorm Bernstein.continuous_gnorm _ a.compact
  refine ⟨|C| * ((n:ℝ)*D)^m * μ.real Set.univ, m, fun y => ?_⟩
  rw [avg_apply]
  have h (t : β) : ‖f.val (a.a t * y)‖ ≤ |C| * (((n:ℝ)*D) * gnorm y)^m := by
    have he := (Rational.gnorm_product (a.a t) y).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd _ (a.mem t)) (Nat.cast_nonneg _)) (gnorm_nonneg y))
    exact (hC _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (gnorm_nonneg _) he m)
      (pow_nonneg (gnorm_nonneg _) _) (abs_nonneg _))
  exact (norm_integral_le_of_norm_le_const (μ := μ) (.of_forall h)).trans_eq (by rw [mul_pow]; ring)

end Family

open RadicalAverage
local notation "J" => Fin n × Fin n
local notation "Torus" => J → UnitAddCircle

def torusFamily (γ : Z) (r d : ℕ) : Family n Torus where
  a t := ιℤ γ * normalized r d (rep t)
  measurable := by
    have h : Continuous (fun x : J → ℝ => (ιℤ γ * normalized r d x).val) :=
      Units.continuous_val.comp (continuous_const.mul (continuous_normalized r d))
    exact h.measurable.comp measurable_rep
  K := (fun x : J → ℝ => ιℤ γ * normalized r d x) '' Set.Icc 0 1
  compact := isCompact_Icc.image (continuous_const.mul (continuous_normalized r d))
  mem t := ⟨_,rep_mem t,rfl⟩

end Integration

open Integration
variable {n : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E]
local notation "G" => GL (Fin n) ℝ
local notation "V" => smoothGL (Fin n)
local notation "Z" => GL (Fin n) ℤ
local notation "ιℤ" => GeneralLinearGroup.map (Int.castRingHom ℝ)
variable (F : E →ₗ[ℂ] (ι → smoothGL (Fin n)))

def values : E →ₗ[ℂ] (ι → G → ℂ) where
  toFun e i x := (F e i).val x
  map_add' e f := by funext i x; simp
  map_smul' c e := by funext i x; simp

def smoothFamily (γ : Z) (r d : ℕ) : E →ₗ[ℂ] (ι → V) where
  toFun e i := (torusFamily γ r d).avg Measure.addHaar (F e i)
  map_add' e f := by funext i; simp
  map_smul' c e := by funext i; simp

lemma values_smoothFamily (γ : Z) (r d : ℕ) :
    values (smoothFamily F γ r d) = RadicalAverage.average F r d γ := by
  apply LinearMap.ext
  intro e
  funext i x
  change ((torusFamily γ r d).avg Measure.addHaar (F e i)).val x =
    ∫ t, RadicalAverage.sample F r d γ e i x t ∂Measure.addHaar
  rw [Family.avg_apply]
  simp only [RadicalAverage.sample,torusFamily,mul_assoc]

/-- A single bounded average produces smooth functions with the original
growth exponents and joint Capelli eigenvalues, invariant on the left
under the full real radical. -/
theorem smoothMean [Fintype ι] (h : Data F) (γ : Z) (r : ℕ) :
    ∃ N : Set G, IsCompact N ∧ ∃ H : E →ₗ[ℂ] (ι → V),
      Mean F (ιℤ γ) r N (values H) ∧
      (∀ v : G, Radical r v → ∀ e i g, (H e i).val (v*g) = (H e i).val g) ∧
      (∀ e i, IsSlowlyIncreasing (H e i).val) ∧
      ∀ t, ∃ c : ℂ, ∀ e i, envelopingAction (HC.Capelli.det n t) (H e i) = c • H e i := by
  obtain ⟨d,hd,hp⟩ := RadicalAverage.common_period F h.arithmetic
  obtain ⟨N,hN,hm⟩ := RadicalAverage.mean F r d γ
  refine ⟨N,hN,smoothFamily F γ r d,?_,?_,?_,?_⟩
  · rwa [values_smoothFamily]
  · intro v hv e i g
    change values (smoothFamily F γ r d) e i (v*g) = values (smoothFamily F γ r d) e i g
    rw [values_smoothFamily]
    exact RadicalAverage.invariant F r d hd γ (hp γ) v hv e i g
  · exact fun e i => (torusFamily γ r d).growth Measure.addHaar (h.growth e i)
  · intro t
    obtain ⟨c,hc⟩ := h.eigen t
    refine ⟨c,fun e i => ?_⟩
    change envelopingAction _ ((torusFamily γ r d).avg Measure.addHaar (F e i)) =
      c • ((torusFamily γ r d).avg Measure.addHaar (F e i))
    rw [Family.avg_action,hc,map_smul]

end GlnChallenge.Draft.JointCenter.System
end
end

#print axioms GlnChallenge.Draft.JointCenter.System.Integration.smooth_average
#print axioms GlnChallenge.Draft.JointCenter.System.Integration.Family.avg_action
#print axioms GlnChallenge.Draft.JointCenter.System.smoothMean
