module
public import CompactSampling
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite multiplicity from cancellation in shrinking neighbourhoods

Fix a system of Laplace equations and a submultiplicative weight w at least
one. Suppose each value, divided by w, is bounded by a value on a compact
set or the function has a vanishing average on a small right translate.
The compact set may be enlarged as the translates shrink. Under this
hypothesis and individual moderate growth we prove finite dimension.

The uniform Bernstein estimate bounds oscillations on a small translate
by ε times a supremum on a fixed larger translate. For any prescribed
growth order N choose ε small enough that the oscillation estimate halves
the coefficient of the growth term. Iteration proves a global weighted
bound from a compact restriction. This first argument allows the compact
set to depend on N. Now use the same result with growth order zero, so a
single compact set works for every member of the family. The finite
sampling theorem then applies.

This theorem isolates the geometric input in `Shrinking`. It does not
assume a common growth order across the space of solutions.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.Sampling
open Matrix Matrix.GeneralLinearGroup Filter Bernstein MeasureTheory
open scoped Classical Matrix.Norms.Frobenius Topology ContDiff Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E]
local notation "G" => GL (Fin n) ℝ
local notation "V" => smoothGL (Fin n)
local notation "J" => Fin n × Fin n

/-- Oscillations on the small right translate yU control the value at y.
For instance, this follows from a vanishing average on that translate. -/
def Cancellation (g : G → ℂ) (y : G) (U : Set G) : Prop :=
  ∀ B : ℝ, 0 ≤ B → (∀ h ∈ U, ‖g (y*h) - g y‖ ≤ B) → ‖g y‖ ≤ B

theorem cancellation_of_sum {g : G → ℂ} {y : G} {U : Set G} {β : Type}
    (s : Finset β) (u : β → G) (a : β → ℝ)
    (ha : ∀ t ∈ s, 0 ≤ a t) (hp : 0 < ∑ t ∈ s, a t)
    (hu : ∀ t ∈ s, u t ∈ U) (hz : ∑ t ∈ s, a t • g (y * u t) = 0) :
    Cancellation g y U := by
  intro B _ hb
  have he : ∑ t ∈ s, a t • (g (y * u t) - g y) = -(∑ t ∈ s, a t) • g y := by
    simp only [smul_sub, Finset.sum_sub_distrib,hz,zero_sub,Finset.sum_smul,neg_smul]
  have hm : ‖∑ t ∈ s, a t • (g (y * u t) - g y)‖ ≤ (∑ t ∈ s, a t) * B := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha _ ht)]
    exact mul_le_mul_of_nonneg_left (hb _ (hu _ ht)) (ha _ ht)
  rw [he,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hp] at hm
  exact (mul_le_mul_iff_right₀ hp).mp hm

theorem cancellation_of_integral {g : G → ℂ} {y : G} {U : Set G}
    {β : Type*} [MeasurableSpace β] (μ : Measure β) [IsFiniteMeasure μ]
    (hp : 0 < μ.real Set.univ) (u : β → G) (hu : ∀ᵐ t ∂μ, u t ∈ U)
    (hint : Integrable (fun t => g (y * u t)) μ)
    (hz : ∫ t, g (y * u t) ∂μ = 0) :
    Cancellation g y U := by
  intro B _ hb
  have h : ∀ᵐ t ∂μ, ‖g (y * u t) - g y‖ ≤ B := by
    filter_upwards [hu] with t ht using hb _ ht
  have hm := norm_integral_le_of_norm_le_const h
  rw [integral_sub hint (integrable_const _),hz,zero_sub,norm_neg,integral_const,
    norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hm
  exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_comm B] using hm)

/-- Outside the part represented by a compact set, cancellation takes
place on arbitrarily small translates. The compact set may depend on U.
The comparison allows rescaling by a weight, for example to account for
the character of the positive real centre. -/
def Shrinking (F : E →ₗ[ℂ] (ι → V)) (w : G → ℝ) : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ K : Set G, IsCompact K ∧ ∀ e i y,
    (∃ j, ∃ x ∈ K, ‖(F e i).val y‖ / w y ≤ ‖(F e j).val x‖ / w x) ∨
      Cancellation (F e i).val y U

namespace Escape

def left (f : V) (y : G) := weight 0 0 f y

@[simp] lemma left_apply (f : V) (y x : G) : (left f y).val x = f.val (y*x) := by
  simp [left,weight]

lemma d_left (f : V) (j : J) (y x : G) :
    (D j (left f y)).val x = (D j f).val (y*x) := by
  have he (t : ℝ) : path (y*x) j t = y * path x j t := mul_assoc _ _ _
  have ha := along (left f y) x j 0
  have hb := along f (y*x) j 0
  simp only [left_apply,path_zero,he] at ha hb
  exact ha.unique hb

variable [Fintype ι]

/-- The same compact neighbourhood works for all error thresholds.
The smaller oscillation neighbourhood shrinks as ε decreases. -/
theorem translated_oscillation [Infinite G] (F : E →ₗ[ℂ] (ι → V)) (A : Matrix ι ι ℂ)
    (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j) :
    ∃ S : Set G, IsCompact S ∧ ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (1 : G),
      ∀ e y B, 0 ≤ B → (∀ i, ∀ x ∈ S, ‖(F e i).val (y*x)‖ ≤ B) →
        ∀ i, ∀ u ∈ U, ‖(F e i).val (y*u) - (F e i).val y‖ ≤ ε * B := by
  obtain ⟨c⟩ := exists_cutoff n
  obtain ⟨C,hC,hc⟩ := uniform_gradient F A h c
  obtain ⟨L,hL,h1⟩ := exists_compact_mem_nhds (1 : G)
  have ho : IsOpen (Units.val '' interior L) :=
    Units.isOpenEmbedding_val.isOpenMap _ isOpen_interior
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho (1 : G).val ⟨1,mem_interior_iff_mem_nhds.mpr h1,rfl⟩
  obtain ⟨T,hT⟩ := hL.exists_bound_of_continuousOn
    (f := fun x : G => x⁻¹.val) (Units.continuous_val.comp continuous_inv).continuousOn
  let d := cost n * |T| * C
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg cost_nonneg (abs_nonneg _)) hC
  refine ⟨L*c.K,hL.mul c.compact,fun ε hε => ?_⟩
  let δ := min r (ε/(d+1))
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨Units.val ⁻¹' Metric.ball (1 : G).val δ,
    Units.continuous_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hp), ?_⟩
  intro e y B hB hb i u hu
  obtain ⟨hur,hud⟩ := lt_min_iff.mp
    (Metric.mem_ball.mp (show u.val ∈ Metric.ball (1 : G).val δ from hu))
  have hs : d * ‖u.val - (1 : G).val‖ ≤ ε := by
    rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at hud
    linarith [norm_nonneg (u.val-(1 : G).val)]
  have hl (m) (hm : m ∈ Metric.ball (1 : G).val r) :
      ∃ z : G, z.val = m ∧ ‖fderiv ℝ (extendGL (left (F e i) y).val) z.val‖ ≤ d * B := by
    obtain ⟨z,hz,rfl⟩ := hr' hm
    have hz' : z ∈ L := interior_subset hz
    refine ⟨z,rfl,?_⟩
    have hg (j : J) : ‖(D j (left (F e i) y)).val z‖ ≤ C * B := by
      rw [d_left]
      exact hc e (y*z) B hB (fun l x hx => by
        rw [mul_assoc]; exact hb l _ (Set.mul_mem_mul hz' hx)) i j
    refine (fderiv_bound _ _ (mul_nonneg hC hB) hg).trans ?_
    unfold d
    rw [mul_assoc (cost n * |T|)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((hT _ hz').trans (le_abs_self _)) cost_nonneg) (mul_nonneg hC hB)
  have hf := local_oscillation _ _ hr hl (x := u) (Metric.mem_ball.mpr hur)
  simp only [left_apply,mul_one] at hf
  exact hf.trans (by linarith only [mul_le_mul_of_nonneg_right hs hB])

def ht (x : G) := 1 + gnorm x

lemma ht_ge (x : G) : 1 ≤ ht x := le_add_of_nonneg_right (gnorm_nonneg _)
lemma ht_nonneg (x : G) : 0 ≤ ht x := zero_le_one.trans (ht_ge x)

lemma height_bound (S : Set G) (hS : IsCompact S) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ y, ∀ x ∈ S, ht (y*x) ≤ D₀ * ht y := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn continuous_gnorm.continuousOn
  refine ⟨1 + n * |C|, le_add_of_nonneg_right (by positivity), fun y x hx => ?_⟩
  have h1 : gnorm x ≤ |C| := by
    have he := hC x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (gnorm_nonneg _)] at he
    exact he.trans (le_abs_self _)
  have h2 := (Rational.gnorm_product y x).trans
    (mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg _) (gnorm_nonneg _)))
  unfold ht
  linarith only [h2, gnorm_nonneg y, show 0 ≤ (n:ℝ) * |C| by positivity]

lemma weight_bound (w : G → ℝ) (hw : Continuous w) (S : Set G) (hS : IsCompact S) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x ∈ S, w x ≤ T := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨max C 1,le_max_right _ _,fun x hx => ?_⟩
  exact (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))

private lemma barrier_step {B C x y u v D₀ T : ℝ} {N : ℕ}
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hd : 1 ≤ D₀) (hxy : x ≤ D₀ * y) (huv : u ≤ T * v) :
    (B+C*x^N) * u ≤ T * D₀^N * (B+C*y^N) * v := by
  have hd' : 1 ≤ D₀^N := one_le_pow₀ hd
  have he : B + C*x^N ≤ D₀^N * (B+C*y^N) := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy N) hc
    rw [mul_pow] at h1
    linarith only [h1,mul_le_mul_of_nonneg_right hd' hb]
  have hd0 := zero_le_one.trans hd
  refine (mul_le_mul he huv hu (by positivity)).trans ?_
  exact le_of_eq (by ring)

private lemma absorb_error {α : Type} {f H : α → ℝ} {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (h : ∀ x, f x ≤ C * H x)
    (step : ∀ c : ℝ, 0 ≤ c → (∀ x, f x ≤ B + c * H x) →
       ∀ x, f x ≤ B + (c/2) * H x) :
    ∀ x, f x ≤ B := by
  have iter (m : ℕ) (x : α) : f x ≤ B + (C * (1/2)^m) * H x := by
    induction m generalizing x with
    | zero =>
      rw [pow_zero,mul_one]
      exact (h x).trans (le_add_of_nonneg_left hB)
    | succ m ih =>
      rw [pow_succ,← mul_assoc C,← mul_div_assoc, mul_one]
      exact step _ (by positivity) ih x
  intro x
  have lim := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C).mul_const (H x)).const_add B
  simpa only [mul_zero,zero_mul,add_zero] using ge_of_tendsto lim
    (Eventually.of_forall fun m => iter m x)

/-- At any fixed polynomial growth order the coefficient of the growth
term can be halved over and over. The limiting bound needs only a compact
set that depends on the order and the differential system. -/
theorem detect [Infinite G] (F : E →ₗ[ℂ] (ι → V)) (A : Matrix ι ι ℂ)
    (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j)
    (w : G → ℝ) (hw : Continuous w) (hw1 : ∀ x, 1 ≤ w x)
    (hm : ∀ x y, w (x*y) ≤ w x * w y) (hs : Shrinking F w) (N : ℕ) :
    ∃ K : Set G, IsCompact K ∧ ∀ e B, 0 ≤ B →
      (∀ i, ∀ x ∈ K, ‖(F e i).val x‖ / w x ≤ B) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ i y, ‖(F e i).val y‖ / w y ≤ C * ht y ^ N) →
      ∀ i y, ‖(F e i).val y‖ / w y ≤ B := by
  obtain ⟨S,hS,hδ⟩ := translated_oscillation F A h
  obtain ⟨D₀,hD₀,hD⟩ := height_bound S hS
  obtain ⟨T,hT,hT'⟩ := weight_bound w hw S hS
  have hpos : 0 < T * D₀ ^ N := mul_pos (zero_lt_one.trans_le hT)
    (pow_pos (zero_lt_one.trans_le hD₀) N)
  let ε := (1/2) / (T * D₀ ^ N)
  obtain ⟨U,hU,ho⟩ := hδ ε (by unfold ε; positivity)
  obtain ⟨K,hK,hk⟩ := hs U hU
  have hw' (y : G) : 0 < w y := zero_lt_one.trans_le (hw1 _)
  refine ⟨K,hK,?_⟩
  rintro e B hB hb ⟨C,hC,hc⟩ i y
  refine absorb_error (α := ι × G) (H := fun p => ht p.2 ^ N)
    (f := fun p => ‖(F e p.1).val p.2‖ / w p.2) hB hC (fun p => hc _ _) ?_ (i,y)
  rintro c hc' step ⟨j,z⟩
  have hg := ht_nonneg z
  rcases hk e j z with ⟨l,x,hx,hh⟩ | hcancel
  · exact (hh.trans (hb l x hx)).trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg hc' (by norm_num)) (pow_nonneg hg _)))
  let R := T * D₀ ^ N * (B+c*ht z ^ N) * w z
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg hpos.le (by positivity)) (hw' z).le
  have hnear (l) (x) (hx : x ∈ S) : ‖(F e l).val (z*x)‖ ≤ R := by
    have hlocal : w (z*x) ≤ T * w z := by
      rw [mul_comm]
      exact (hm _ _).trans (mul_le_mul_of_nonneg_left (hT' _ hx) (hw' _).le)
    have hstep : ‖(F e l).val (z*x)‖ / w (z*x) ≤ B + c * ht (z*x)^N := step (l,z*x)
    exact ((div_le_iff₀ (hw' _)).mp hstep).trans
      (barrier_step hB hc' (ht_nonneg _) hg (hw' _).le hD₀ (hD _ _ hx) hlocal)
  have hcancel' := hcancel (ε*R) (mul_nonneg (by unfold ε; positivity) hR)
    (fun u hu => ho e z R hR hnear j u hu)
  have he : ε*R = (1/2) * (B+c*ht z ^ N) * w z := by
    unfold R ε
    rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hpos.ne']
  rw [he] at hcancel'
  exact (div_le_iff₀ (hw' z)).mpr (hcancel'.trans
    (mul_le_mul_of_nonneg_right (by dsimp; linarith) (hw' z).le))

lemma weighted_moderate (f : ι → V) (hg : ∀ i, IsSlowlyIncreasing (f i).val)
    (w : G → ℝ) (hw1 : ∀ x, 1 ≤ w x) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i y, ‖(f i).val y‖ / w y ≤ C * ht y ^ N := by
  have hyp (i) : ∃ (C : ℝ) (m : ℕ), ∀ y, ‖(f i).val y‖ ≤ C * gnorm y ^ m := hg i
  choose c m hc using hyp
  obtain ⟨B,hB⟩ := (Set.finite_range c).bddAbove
  refine ⟨Finset.univ.sup m, |B|, abs_nonneg _, fun i y => ?_⟩
  calc
    _ ≤ ‖(f i).val y‖ := div_le_self (norm_nonneg _) (hw1 y)
    _ ≤ _ := hc i y
    _ ≤ _ := mul_le_mul ((hB (Set.mem_range_self i)).trans (le_abs_self _))
      ((pow_le_pow_left₀ (gnorm_nonneg y) (le_add_of_nonneg_left zero_le_one) (m i)).trans
        (pow_le_pow_right₀ (ht_ge y) (Finset.le_sup (f := m) (Finset.mem_univ i))))
      (pow_nonneg (gnorm_nonneg _) _) (abs_nonneg _)

lemma compact_bound (f : ι → V) (K : Set G) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ x ∈ K, ‖(f i).val x‖ ≤ B := by
  have he (i : ι) := hK.exists_bound_of_continuousOn (cont (f i)).continuousOn
  choose c hc using he
  obtain ⟨B,hB⟩ := (Set.finite_range c).bddAbove
  exact ⟨|B|,abs_nonneg _,fun i x hx =>
    ((hc i x hx).trans (hB (Set.mem_range_self i))).trans (le_abs_self _)⟩

/-- Compact detection is applied twice. First use the individual growth
exponent to get boundedness for each solution. Then use exponent zero
to obtain a single compact set that works for the whole family. -/
theorem global_control [Infinite G] (F : E →ₗ[ℂ] (ι → V)) (A : Matrix ι ι ℂ)
    (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j)
    (hg : ∀ e i, IsSlowlyIncreasing (F e i).val)
    (w : G → ℝ) (hw : Continuous w) (hw1 : ∀ x, 1 ≤ w x)
    (hm : ∀ x y, w (x*y) ≤ w x * w y) (hs : Shrinking F w) :
    ∃ K : Set G, IsCompact K ∧ ∀ e B, 0 ≤ B →
      (∀ i, ∀ x ∈ K, ‖(F e i).val x‖ ≤ B) → ∀ i y, ‖(F e i).val y‖ ≤ B * w y := by
  obtain ⟨K,hK,hk⟩ := detect F A h w hw hw1 hm hs 0
  refine ⟨K,hK,fun e B hB hb i y => ?_⟩
  obtain ⟨N,hN⟩ := weighted_moderate (F e) (hg e) w hw1
  obtain ⟨S,hS,hδ⟩ := detect F A h w hw hw1 hm hs N
  obtain ⟨C,hC,hc⟩ := compact_bound (F e) S hS
  have hglobal := hδ e C hC (fun j x hx =>
    (div_le_self (norm_nonneg _) (hw1 x)).trans (hc j x hx)) hN
  apply (div_le_iff₀ (zero_lt_one.trans_le (hw1 y))).mp
  refine hk e B hB (fun j x hx => (div_le_self (norm_nonneg _) (hw1 x)).trans
    (hb j x hx)) ⟨C,hC,fun j x => ?_⟩ i y
  simpa only [pow_zero,mul_one] using hglobal j x

end Escape

variable [Fintype ι]

/-- A compact comparison criterion from a shrinking cancellation condition
and moderate growth with no uniformity requirement on its exponents. -/
theorem control_of_shrinking (F : E →ₗ[ℂ] (ι → V))
    (A : Matrix ι ι ℂ) (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j)
    (hF : Function.Injective F)
    (hg : ∀ e i, IsSlowlyIncreasing (F e i).val)
    (w : G → ℝ) (hw : Continuous w) (hw1 : ∀ x, 1 ≤ w x)
    (hm : ∀ x y, w (x*y) ≤ w x * w y) (hs : Shrinking F w) : CompactControl F := by
  rcases finite_or_infinite G with hf | hi
  · exact control_of_injective F hF Set.univ Set.finite_univ.isCompact
      (fun _ _ => ⟨1,zero_le_one,fun e B _ hb i x _ => by
        rw [one_mul]; exact hb i x (Set.mem_univ _)⟩)
  obtain ⟨K,hK,hk⟩ := Escape.global_control F A h hg w hw hw1 hm hs
  refine control_of_injective F hF K hK (fun S hS => ?_)
  obtain ⟨T,hT,ht⟩ := Escape.weight_bound w hw S hS
  refine ⟨T,zero_le_one.trans hT,fun e B hB hb i x hx => ?_⟩
  rw [mul_comm T]
  exact (hk e B hB hb i x).trans (mul_le_mul_of_nonneg_left (ht x hx) hB)

theorem finite_of_shrinking (F : E →ₗ[ℂ] (ι → V))
    (A : Matrix ι ι ℂ) (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j)
    (hF : Function.Injective F)
    (hg : ∀ e i, IsSlowlyIncreasing (F e i).val)
    (w : G → ℝ) (hw : Continuous w) (hw1 : ∀ x, 1 ≤ w x)
    (hm : ∀ x y, w (x*y) ≤ w x * w y) (hs : Shrinking F w) : FiniteDimensional ℂ E :=
  finite_of_control F A h (control_of_shrinking F A h hF hg w hw hw1 hm hs)

end GlnChallenge.Draft.JointCenter.Sampling
end
end

#print axioms GlnChallenge.Draft.JointCenter.Sampling.cancellation_of_integral
#print axioms GlnChallenge.Draft.JointCenter.Sampling.Escape.global_control
#print axioms GlnChallenge.Draft.JointCenter.Sampling.control_of_shrinking
#print axioms GlnChallenge.Draft.JointCenter.Sampling.finite_of_shrinking
