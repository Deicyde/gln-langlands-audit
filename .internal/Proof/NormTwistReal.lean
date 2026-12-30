module
public import Proof.ScalarSystem
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Real determinant powers

The determinant has differential trace at the identity, by its polynomial
expansion. This computes the infinitesimal action of the twisting character
without a global formula for the determinant of an exponential.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational.NormTwist
open Matrix Matrix.GeneralLinearGroup Filter
open scoped Classical Matrix.Norms.Frobenius ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "G" => GL (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ

private theorem smooth_det : ContDiff ℝ ∞ (fun A : M => A.det) := by
  have hp (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
      ContDiff ℝ ∞ (fun A : M => ∏ i ∈ s, A (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiff_const
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (entryLinearMap ℝ ℝ (σ i) i).toContinuousLinearMap.contDiff.mul ih
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (hp σ _)

private theorem det_linear (X : M) :
    HasDerivAt (fun s : ℝ => (1 + s • X).det) X.trace 0 := by
  simp only [Matrix.det_one_add_smul _ X]
  generalize Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • X.map Polynomial.C) = P
  have p := P.divX.divX.hasDerivAt 0
  have z := hasDerivAt_id' (0 : ℝ)
  simpa using (((z.const_mul X.trace).const_add 1).fun_add (p.fun_mul (z.fun_pow 2)))

private theorem det_flow (X : M) :
    HasDerivAt (fun s : ℝ => (expGL (s • X)).val.det) X.trace 0 := by
  have hd := (smooth_det (n := n)).differentiable (by simp) 1 |>.hasFDerivAt
  have hl := ((hasDerivAt_id' (0 : ℝ)).smul_const X).const_add (1 : M)
  have he := hasDerivAt_exp_smul_const X (0 : ℝ)
  simp only [one_smul] at hl
  simp only [zero_smul, NormedSpace.exp_zero,one_mul] at he
  have ha := HasFDerivAt.comp_hasDerivAt_of_eq 0 hd hl (by simp)
  have hb := HasFDerivAt.comp_hasDerivAt_of_eq 0 hd he (by simp)
  rw [← ha.unique (det_linear X)]
  exact hb

theorem real_flow (t : ℝ) (X : M) :
    HasDerivAt (fun s : ℝ => |(expGL (s • X)).val.det| ^ t) (X.trace * t) 0 := by
  have hz : (expGL ((0 : ℝ) • X)).val.det = 1 := by simp
  have hd := det_flow X
  have hp : ∀ᶠ s : ℝ in 𝓝 0, 0 < (expGL (s • X)).val.det :=
    hd.continuousAt.eventually (lt_mem_nhds (by simp))
  have ha : HasDerivAt (fun s : ℝ => |(expGL (s • X)).val.det|) X.trace 0 :=
    hd.congr_of_eventuallyEq (hp.mono fun _ h => abs_of_pos h)
  simpa only [hz,abs_one,Real.one_rpow,mul_one] using
    (ha.rpow_const (p := t) (Or.inl (by simp)))

theorem real_smooth (t : ℝ) {φ : G → ℂ} (h : IsSmoothOnGL φ) :
    IsSmoothOnGL fun x => (↑(|x.val.det| ^ t : ℝ) : ℂ) * φ x := by
  obtain ⟨F,hF,hv⟩ := h
  have hn : ∀ x : M, IsUnit x → x.det ≠ 0 := fun x h =>
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)
  have ha : ContDiffOn ℝ ∞ (fun x : M => Real.log |x.det|) {x | IsUnit x} :=
    (smooth_det.contDiffOn.abs hn).log fun x hx => abs_ne_zero.mpr (hn x hx)
  refine ⟨fun x => (↑(Real.exp (Real.log |x.det| * t)) : ℂ) * F x,
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (ha.mul contDiffOn_const).exp).mul hF,?_⟩
  intro x
  simp only [hv,Real.rpow_def_of_pos (abs_pos.mpr x.det_ne_zero)]

private theorem det_le (x : G) :
    |x.val.det| ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * gnorm x ^ n := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hp (σ : Equiv.Perm (Fin n)) : |∏ i, x.val (σ i) i| ≤ gnorm x ^ n := by
    rw [Finset.abs_prod]
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => abs_nonneg (x.val (σ i) i))
      (fun i _ => (le_entrySup x.val (σ i) i).trans (show entrySup x.val ≤ gnorm x from le_max_left _ _))
    simpa only [Finset.prod_const, Finset.card_univ,Fintype.card_fin] using h
  refine (Finset.sum_le_sum (g := fun _ => gnorm x ^ n) ?_).trans (le_of_eq ?_)
  · intro σ _
    rcases Int.units_eq_one_or σ.sign with h|h <;> simpa [h] using hp σ
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]

private theorem rpow_bound {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (hi : a⁻¹ ≤ b) (t : ℝ) :
    a ^ t ≤ b ^ ⌈|t|⌉₊ := by
  have hb : 1 ≤ b := by
    rcases le_total 1 a with hl|hl
    · exact hl.trans h
    exact (one_le_inv₀ ha).mpr hl |>.trans hi
  rw [← Real.rpow_natCast]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil |t|))
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact Real.rpow_le_rpow ha.le h ht
  rw [abs_of_nonpos ht]
  have hi' := Real.rpow_le_rpow (inv_nonneg.mpr ha.le) hi (neg_nonneg.mpr ht)
  rwa [Real.inv_rpow ha.le,Real.rpow_neg ha.le,inv_inv] at hi'

theorem real_growth (t : ℝ) {φ : G → ℂ} (h : IsSlowlyIncreasing φ) :
    IsSlowlyIncreasing fun x => (↑(|x.val.det| ^ t : ℝ) : ℂ) * φ x := by
  obtain ⟨C,r,hC⟩ := h
  let B := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let m := ⌈|t|⌉₊
  refine ⟨B ^ m * C,n*m+r,fun x => ?_⟩
  have hi : |x.val.det|⁻¹ ≤ B * gnorm x ^ n := by
    have he : (x⁻¹.val).det = x.val.det⁻¹ := by
      rw [← GeneralLinearGroup.val_det_apply,map_inv,Units.val_inv_eq_inv_val]
      rfl
    simpa only [he,abs_inv,gnorm_inv] using det_le x⁻¹
  have hb := rpow_bound (abs_pos.mpr x.det_ne_zero) (det_le x) hi t
  rw [mul_pow,← pow_mul] at hb
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    pow_add,mul_mul_mul_comm]
  exact mul_le_mul hb (hC x) (norm_nonneg _) ((Real.rpow_nonneg (abs_nonneg _) t).trans hb)

end GlnChallenge.Draft.Rational.NormTwist
end
end
