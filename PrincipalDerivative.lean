module
public import KFiniteLie
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Differentiating the real principal series conditions

The right derivative preserves each vanishing Fourier coefficient on a
left rotation orbit. Compactness of a rectangle in the two real variables
supplies a common integrable bound for differentiation under the integral.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Principal
open Matrix Matrix.GeneralLinearGroup AutomorphicForm JointCenter MeasureTheory Filter
open scoped Topology Matrix.Norms.Frobenius ContDiff IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "G" => GL (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ

private theorem integral_zero_deriv (F D : ℝ → ℝ → ℂ) (a b : ℝ)
    (hF : ∀ t, Continuous (F t)) (hD : Continuous (Function.uncurry D))
    (hd : ∀ t s, HasDerivAt (fun x => F x s) (D t s) t)
    (hz : ∀ t, (∫ s in a..b, F t s) = 0) :
    (∫ s in a..b, D 0 s) = 0 := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hD.continuousOn
  have h0 : Continuous (D 0) := hD.comp (continuous_const.prodMk continuous_id)
  have d : HasDerivAt (fun t => ∫ s in a..b, F t s) (∫ s in a..b, D 0 s) 0 := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := fun _ => C)
      (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
      (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
      ((hF 0).intervalIntegrable _ _) h0.aestronglyMeasurable
      (Eventually.of_forall fun s hs t ht => hC (t,s) ⟨ht, Set.uIoc_subset_uIcc hs⟩)
      intervalIntegrable_const (Eventually.of_forall fun s _ t _ => hd t s)).2
  rw [funext hz] at d
  exact d.unique (hasDerivAt_const _ _)

variable {f : GL (Fin n) ℝ → ℂ}

theorem path_derivative (hf : IsSmoothOnGL f) (X : M) (g : G) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f (g * expGL (u • X)))
      (lieDerivFun X f (g * expGL (t • X))) t := by
  have ht := (hasDerivAt_exp_smul_const X t).const_mul g.val
  rw [← mul_assoc] at ht
  have h : (fun u : ℝ => f (g * expGL (u • X))) =
      fun u : ℝ => extendGL f (g.val * NormedSpace.exp (u • X)) := by
    funext u
    exact (extendGL_coe hf _).symm
  rw [h, lieDerivFun_eq_fderiv hf]
  exact HasFDerivAt.comp_hasDerivAt_of_eq
    (hl := ((contDiffAt_extendGL hf (g * expGL (t • X))).differentiableAt (by simp)).hasFDerivAt)
    (hf := ht) (hy := rfl)

private theorem continuous_comp {T : Type} [TopologicalSpace T] (hf : IsSmoothOnGL f)
    (g : T → G) (hg : Continuous fun t => (g t).val) : Continuous (fun t => f (g t)) := by
  have H := (contDiffOn_extendGL hf).continuousOn.comp_continuous hg
    (fun t => isUnit_coe (g t))
  exact H.congr fun t => extendGL_coe hf _

theorem rotation (hf : IsSmoothOnGL f) (X : M) (r : ℝ → G)
    (hr : Continuous fun t => (r t).val) (w : ℝ → ℂ) (hw : Continuous w)
    (a b : ℝ) (h : ∀ g, (∫ s in a..b, f (r s * g) * w s) = 0) (g : G) :
    (∫ s in a..b, lieDerivFun X f (r s * g) * w s) = 0 := by
  let F (t s : ℝ) := f (r s * g * expGL (t • X)) * w s
  let D (t s : ℝ) := lieDerivFun X f (r s * g * expGL (t • X)) * w s
  have hF (t) : Continuous (F t) := (continuous_comp hf
    (fun s => r s * g * expGL (t • X)) ((hr.mul continuous_const).mul continuous_const)).mul hw
  have hD : Continuous (Function.uncurry D) := by
    have hE : Continuous (fun p : ℝ × ℝ => (expGL (p.1 • X)).val) :=
      NormedSpace.exp_continuous.comp (continuous_fst.smul continuous_const)
    exact (continuous_comp (hf.lieDerivFun X)
      (fun p : ℝ × ℝ => r p.2 * g * expGL (p.1 • X))
      (((hr.comp continuous_snd).mul continuous_const).mul hE)).mul (hw.comp continuous_snd)
  have hz (t) : (∫ s in a..b, F t s) = 0 := by
    simpa only [F, mul_assoc] using h (g * expGL (t • X))
  have hd (t s) : HasDerivAt (fun x => F x s) (D t s) t :=
    (path_derivative hf X (r s * g) t).mul_const (w s)
  simpa only [D, zero_smul, expGL_zero, mul_one] using integral_zero_deriv F D a b hF hD hd hz

theorem covariant (hf : IsSmoothOnGL f) (X : M) (b : G) (c : ℂ)
    (h : ∀ g, f (b * g) = c * f g) (g : G) :
    lieDerivFun X f (b * g) = c * lieDerivFun X f g := by
  have hd := (path_derivative hf X g 0).const_mul c
  have hd' := path_derivative hf X (b * g) 0
  simp only [zero_smul, expGL_zero, mul_one, mul_assoc, h] at hd' hd
  exact hd'.unique hd

def RealSmooth (f : G → ℂ) : Prop :=
  ∀ g : G, ∃ Φ : (Fin n → Fin n → ℝ) → ℂ,
    ContDiffOn ℝ ∞ Φ {x | (Matrix.of x).det ≠ 0} ∧ ∀ h : G, f (g * h) = Φ h.val

theorem smooth_iff : RealSmooth f ↔ IsSmoothOnGL f := by
  let e := (Matrix.ofLinearEquiv ℝ : (Fin n → Fin n → ℝ) ≃ₗ[ℝ] M)
  constructor
  · intro h
    obtain ⟨F,hF,he⟩ := h 1
    refine ⟨F ∘ e.symm, ?_, fun g => (he g).symm.trans (congrArg f (one_mul g))⟩
    apply hF.comp e.symm.toLinearMap.toContinuousLinearMap.contDiff.contDiffOn
    intro X hX
    exact isUnit_iff_ne_zero.mp (X.isUnit_iff_isUnit_det.mp hX)
  · rintro ⟨F,hF,he⟩ g
    refine ⟨fun x => F (g.val * e x), ?_, fun h => (he (g * h)).symm⟩
    apply hF.comp (contDiff_const.mul e.toLinearMap.toContinuousLinearMap.contDiff).contDiffOn
    intro X hX
    exact (isUnit_coe g).mul ((e X).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hX))

def CompactFinite (f : G → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ {u | ∃ k : G, k.val ∈ unitaryGroup _ ℝ ∧
    u = fun g => f (g * k)})

/-- Apply the family version to a function constant in the finite variable,
then evaluate the differentiated family at the identity. -/
theorem compact_deriv (hf : IsSmoothOnGL f) (hk : CompactFinite f) (X : M) :
    CompactFinite (lieDerivFun X f) := by
  let K := (⊥ : Subgroup (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])).prod (orthogonalSubgroup (Fin n))
  let Y : Slices n := fun _ => ⟨f,hf⟩
  let U := Submodule.span ℂ {u | ∃ k : G, k.val ∈ unitaryGroup _ ℝ ∧ u = fun g => f (g * k)}
  have hU : FiniteDimensional ℂ U := hk
  have hY : IsKFinite K ℂ (flatten n Y) := by
    let L := LinearMap.funLeft ℂ ℂ (Prod.snd : Points n → G)
    apply Submodule.finiteDimensional_of_le (S₂ := U.map L)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨fun g => f (g * k.val.2),
      Submodule.subset_span ⟨k.val.2, k.property.2, rfl⟩,rfl⟩
  let Z := flatten n (fun x => lieDeriv X (Y x))
  have hZ : FiniteDimensional ℂ (rightTranslateSpan K ℂ Z) := kFinite_deriv Y hY X
  let P := LinearMap.funLeft ℂ ℂ (fun g : G => ((1,g) : Points n))
  apply Submodule.finiteDimensional_of_le (S₂ := (rightTranslateSpan K ℂ Z).map P)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, hk, rfl⟩
  let u : K := ⟨(1,k), Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _,hk⟩⟩
  exact ⟨fun x => Z (x * u.val), Submodule.subset_span ⟨u,rfl⟩,rfl⟩

end GlnChallenge.Draft.Principal
end
end
#print axioms GlnChallenge.Draft.Principal.compact_deriv
#print axioms GlnChallenge.Draft.Principal.smooth_iff
#print axioms GlnChallenge.Draft.Principal.rotation
#print axioms GlnChallenge.Draft.Principal.covariant
