module
public import SmoothMean
public import RealParabolic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Arithmeticity of the smooth average on the Levi

The same period works at every integral translate. Conjugation by a
Levi element preserves the radical. Taking the double torus average
in the two possible orders identifies the Levi translate of an average
with the average at the translated cusp. The original finite orbit
therefore bounds the number of possible translates on the Levi.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup Sampling MeasureTheory AutomorphicForm
open scoped Classical Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E]
local notation "G" => GL (Fin n) ℝ
local notation "Z" => GL (Fin n) ℤ
local notation "V" => smoothGL (Fin n)
local notation "ιℤ" => GeneralLinearGroup.map (Int.castRingHom ℝ)
local notation "J" => Fin n × Fin n
local notation "W" => J → ℝ
local notation "Torus" => J → UnitAddCircle
namespace RadicalAverage

private def upper (r : ℕ) (u : G) : Prop :=
  ∀ i j : Fin n, r ≤ i.val → j.val < r → u.val i j = 0

private lemma upper_inv {r : ℕ} {u : G} (hu : upper r u) : upper r u⁻¹ := by
  let b (i : Fin n) : ℕ := if i.val < r then 0 else 1
  have h : u.val.BlockTriangular b := by
    intro i j hij
    unfold b at hij
    split_ifs at hij <;> first | omega | exact hu i j (by omega) (by omega)
  have hi : (u⁻¹).val.BlockTriangular b := by
    let _ : Invertible u.val := u.invertible
    rw [GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular h
  intro i j hri hjr
  exact hi (by simp [b,not_lt.mpr hri,hjr])

private lemma normalize {r : ℕ} {u v : G} (hu : upper r u) (hv : Radical r v) :
    Radical r (u⁻¹*v*u) := by
  have he : (u⁻¹*v*u).val - 1 = (u⁻¹).val * (v.val - 1) * u.val := by
    rw [mul_sub, mul_one, sub_mul, ← Units.val_mul u⁻¹ u, inv_mul_cancel, Units.val_one]
    rfl
  intro i j hij
  apply sub_eq_zero.mp
  rw [← Matrix.sub_apply, he, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : r ≤ t.val ∧ j.val < r
  · rw [hu t j ht.1 ht.2,mul_zero]
  suffices ((u⁻¹).val * (v.val-1)) i t = 0 by rw [this, zero_mul]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : r ≤ i.val ∧ s.val < r
  · rw [upper_inv hu i s hs.1 hs.2,zero_mul]
  rw [Matrix.sub_apply,hv s t (by omega),sub_self,mul_zero]

variable (F : E →ₗ[ℂ] (ι → smoothGL (Fin n)))

private lemma integrable_compact {α γ : Type} [MeasurableSpace α] [TopologicalSpace γ]
    [MeasurableSpace γ] [BorelSpace γ] {μ : Measure α} [IsFiniteMeasure μ]
    {f : γ → ℂ} (hf : Continuous f) {K : Set γ} (hK : IsCompact K)
    {u : α → γ} (hu : Measurable u) (huK : ∀ t, u t ∈ K) :
    Integrable (fun t => f (u t)) μ := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' (hf.measurable.comp hu).aestronglyMeasurable
    (.of_forall fun t => hC _ (huK t))

private lemma integral_representatives (f : W × W → ℂ) (hf : Continuous f)
    (μ : Measure Torus) [IsFiniteMeasure μ] :
    Integrable (fun p : Torus × Torus => f (rep p.1,rep p.2)) (μ.prod μ) := by
  have h : IsCompact (Set.Icc (0 : W) 1) := isCompact_Icc
  have hm : Measurable (fun p : Torus × Torus => (rep p.1,rep p.2)) :=
    (measurable_rep.comp measurable_fst).prodMk (measurable_rep.comp measurable_snd)
  exact integrable_compact hf (h.prod h) hm fun p => ⟨rep_mem p.1,rep_mem p.2⟩

private lemma integrable_pair (r d : ℕ) (γ δ : Z) (e : E) (i : ι) (x : G)
    (μ : Measure Torus) [IsFiniteMeasure μ] :
    Integrable (fun p : Torus × Torus =>
      sample F r d γ e i (ιℤ δ * (normalized r d (rep p.2) * x)) p.1)
      (μ.prod μ) := by
  let f (p : W × W) := (F e i).val (ιℤ γ * (normalized r d p.1 *
      (ιℤ δ * (normalized r d p.2 * x))))
  have hf : Continuous f := (Bernstein.cont (F e i)).comp
    (continuous_const.mul (((continuous_normalized r d).comp continuous_fst).mul
      (continuous_const.mul (((continuous_normalized r d).comp continuous_snd).mul continuous_const))))
  exact integral_representatives f hf μ

/-- Covariance under the integral Levi. Average twice and use Fubini.
Integrating in one order uses the invariance at γ, the other uses the
invariance at γδ. This avoids choosing compatible fundamental domains. -/
lemma covariant (r d : ℕ) (hd : 0 < d) (hp : ∀ γ u : Z, shift F (γ*u^d) = shift F γ)
    (γ δ : Z) (hδ : Levi r (ιℤ δ)) (e : E) (i : ι) (x : G) :
    average F r d γ e i (ιℤ δ * x) = average F r d (γ*δ) e i x := by
  let v (t : Torus) := normalized r d (rep t)
  let b := ιℤ δ
  have hv (t : Torus) : Radical r (v t) := uni_radical _ _
  have hb : upper r b := by
    intro j k hj hk
    exact hδ _ _ (by omega)
  let μ : Measure Torus := Measure.addHaar
  let f (s t : Torus) := sample F r d γ e i (b * (v t * x)) s
  have hswap := integral_integral_swap (f := f) (μ := μ) (ν := μ)
    (integrable_pair F r d γ δ e i x μ)
  have left (t : Torus) : (∫ s, f s t ∂μ) = average F r d γ e i (b*x) := by
    have hv' : Radical r (b * v t * b⁻¹) := by simpa using normalize (upper_inv hb) (hv t)
    change average F r d γ e i (b * (v t * x)) = _
    rw [show b * (v t * x) = (b * v t * b⁻¹) * (b*x) by group]
    exact invariant F r d hd γ (hp γ) _ hv' _ _ _
  have right (s : Torus) : (∫ t, f s t ∂μ) = average F r d (γ*δ) e i x := by
    have hv' := normalize hb (hv s)
    rw [← invariant F r d hd (γ*δ) (hp _) _ hv' e i x]
    change (∫ t, f s t ∂μ) = ∫ t, sample F r d (γ*δ) e i ((b⁻¹ * v s * b)*x) t ∂μ
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    have comm : v t * (b⁻¹ * v s * b) = (b⁻¹ * v s * b) * v t := by
      obtain ⟨w,hw⟩ := uni_surj hv'
      rw [← hw]
      unfold v normalized
      rw [← uni_add,← uni_add,add_comm]
    unfold f sample
    rw [map_mul]
    change (F e i).val (ιℤ γ * (v s * (b * (v t * x)))) =
      (F e i).val (ιℤ γ * b * (v t * ((b⁻¹ * v s * b) * x)))
    rw [← mul_assoc (v t) (b⁻¹ * v s * b),comm]
    group
  simp only [left,right,integral_const] at hswap
  exact (smul_right_injective ℂ (measureReal_univ_pos (μ := μ)).ne') hswap.symm

lemma finite_translates (ha : Arithmetic F) (γ : Z) (r d : ℕ) (hd : 0 < d)
    (hp : ∀ γ u : Z, shift F (γ*u^d) = shift F γ) :
    (Set.range fun δ : {δ : Z // Levi r (ιℤ δ)} =>
      shift (smoothFamily F γ r d) δ.val).Finite := by
  let A (f : E → ι → G → ℂ) := fun e i (x : G) =>
    ∫ t : Torus, f e i (normalized r d (rep t) * x) ∂Measure.addHaar
  refine (ha.image A).subset ?_
  rintro _ ⟨δ,rfl⟩
  refine ⟨_,⟨γ * δ.val,rfl⟩,?_⟩
  funext e i x
  change average F r d (γ * δ.val) e i x =
    values (smoothFamily F γ r d) e i (ιℤ δ.val * x)
  rw [values_smoothFamily]
  exact (covariant F r d hd hp γ _ δ.property e i x).symm

end RadicalAverage

open Integration
variable (F : E →ₗ[ℂ] (ι → smoothGL (Fin n)))

/-- The smooth mean has a finite arithmetic orbit under the integral
Levi as well as left invariance under the real radical. -/
theorem leviMean [Fintype ι] (h : Data F) (γ : Z) (r : ℕ) :
    ∃ N : Set G, IsCompact N ∧ ∃ H : E →ₗ[ℂ] (ι → V),
      Mean F (ιℤ γ) r N (values H) ∧
      (∀ v : G, Radical r v → ∀ e i g, (H e i).val (v*g) = (H e i).val g) ∧
      (∀ e i, IsSlowlyIncreasing (H e i).val) ∧
      (∀ t, ∃ c : ℂ, ∀ e i, envelopingAction (HC.Capelli.det n t) (H e i) = c • H e i) ∧
      (Set.range fun δ : {δ : Z // Levi r (ιℤ δ)} => shift H δ.val).Finite := by
  obtain ⟨d,hd,hp⟩ := RadicalAverage.common_period F h.arithmetic
  obtain ⟨N,hN,hm⟩ := RadicalAverage.mean F r d γ
  refine ⟨N,hN,smoothFamily F γ r d,?_,?_,?_,?_,
    RadicalAverage.finite_translates F h.arithmetic γ r d hd hp⟩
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

#print axioms GlnChallenge.Draft.JointCenter.System.RadicalAverage.covariant
#print axioms GlnChallenge.Draft.JointCenter.System.leviMean
