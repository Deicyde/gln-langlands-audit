module
public import CompactSystem

/-!
# Positive scalar matrices in a joint eigensystem

The first Capelli coefficient gives a single complex exponent. The
absolute value of its character provides the weight needed away from
the determinant-one slice.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup
open scoped Classical Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Y E : Type} [AddCommGroup Y] [Module ℂ Y]
local notation "G" => GL (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "V" => smoothGL (Fin n)

theorem scalar_eigen (F : Y →ₗ[ℂ] (E → smoothGL (Fin n))) (hz : Eigen F) :
    ∃ c : ℂ, ∀ y e, lieDeriv 1 (F y e) = c • F y e := by
  obtain ⟨c,hc⟩ := adjoin_eigen F hz _ (HC.Capelli.diagonal_mem n)
  refine ⟨c,fun y e => ?_⟩
  have h : (1 : M).map Complex.ofReal = 1 := by
    ext i j
    simp [Matrix.one_apply, apply_ite Complex.ofReal]
  rw [← complex_direction, h, ← SemanticAudit.scalarLieGenerator_action, ← hc]
  let : LieRing (Matrix (Fin n) (Fin n) ℂ) := LieRing.ofAssociativeRing
  simp only [HC.E, ← map_sum, Matrix.sum_single_one]
  rfl

def scale (n : ℕ) (t : ℝ) : GL (Fin n) ℝ := expGL (t • (1 : Matrix (Fin n) (Fin n) ℝ))

lemma scale_add (n : ℕ) (t s : ℝ) : scale n (t + s) = scale n t * scale n s := by
  apply Units.ext
  rw [Units.val_mul, scale, scale, scale, coe_expGL, coe_expGL, coe_expGL, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left t).smul_right s)

lemma flow {f : V} {c : ℂ} (hf : lieDeriv 1 f = c • f) (x : G) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f.val (x * scale n s)) (c * f.val (x * scale n t)) t := by
  have base (z : G) : HasDerivAt (fun s : ℝ => f.val (z * scale n s)) (c * f.val z) 0 := by
    change HasDerivAt _ ((c • f).val z) 0
    rw [← hf, coe_lieDeriv, lieDerivFun_eq_fderiv f.property]
    exact hasDerivAt_lieDerivFun f.property 1 _
  have h := base (x * scale n t)
  have he := HasDerivAt.comp_sub_const t t ((sub_self t).symm ▸ h)
  simpa only [mul_assoc, ← scale_add, add_sub_cancel] using he

theorem character {f : V} {c : ℂ} (hf : lieDeriv 1 f = c • f) (x : G) (t : ℝ) :
    f.val (x * scale n t) = Complex.exp (c * t) * f.val x := by
  let A : Module.End ℂ ℂ := c • LinearMap.id
  have he : (fun s : ℝ => f.val (x * scale n s)) =
      fun s : ℝ => Complex.exp (c * s) * f.val x := by
    apply ODE_solution_unique_univ (t₀ := (0 : ℝ)) (s := fun _ => Set.univ) (v := fun _ => A)
      (fun _ => (LinearMap.toContinuousLinearMap A).lipschitzWith.lipschitzOnWith)
    · exact fun s => ⟨flow hf x s, Set.mem_univ _⟩
    · intro s
      refine ⟨?_, Set.mem_univ _⟩
      change HasDerivAt _ (c * (Complex.exp (c * s) * f.val x)) s
      simpa only [Complex.ofReal_one,one_mul,mul_one,mul_assoc,mul_comm,mul_left_comm] using
        ((((hasDerivAt_id' s).ofReal_comp.const_mul c).cexp).mul_const (f.val x))
    · simp [scale, expGL_zero]
  exact congrFun he t

theorem val_scale (n : ℕ) (t : ℝ) : (scale n t).val = Real.exp t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [scale,coe_expGL,smul_one_eq_diagonal,Matrix.exp_diagonal,smul_one_eq_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

lemma commute_scale (x : G) (t : ℝ) : scale n t * x = x * scale n t := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_scale, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

def time (x : G) : ℝ := Real.log |x.val.det| / n

lemma time_mul (x y : G) : time (x*y) = time x + time y := by
  rw [time,time,time,Units.val_mul,Matrix.det_mul,abs_mul,
    Real.log_mul (abs_ne_zero.mpr x.det_ne_zero) (abs_ne_zero.mpr y.det_ne_zero),add_div]

lemma time_scale [NeZero n] (t : ℝ) : time (scale n t) = t := by
  rw [time,val_scale,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,abs_pow,
    abs_of_pos (Real.exp_pos _),Real.log_pow,Real.log_exp,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

def weight (c : ℂ) (x : G) : ℝ := max 1 ‖Complex.exp (c * time x)‖

lemma weight_continuous (c : ℂ) : Continuous (weight (n := n) c) := by
  have h : Continuous fun x : G => x.val.det := Units.continuous_val.matrix_det
  have hl : Continuous (time (n := n)) :=
    (h.abs.log (fun x => abs_ne_zero.mpr x.det_ne_zero)).div_const _
  unfold weight
  fun_prop

lemma weight_one (c : ℂ) (x : G) : 1 ≤ weight c x := le_max_left _ _

lemma weight_mul (c : ℂ) (x y : G) : weight c (x*y) ≤ weight c x * weight c y := by
  unfold weight
  rw [time_mul, Complex.ofReal_add,mul_add,Complex.exp_add,norm_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
      (le_trans zero_le_one (le_max_left _ _)))

end GlnChallenge.Draft.JointCenter.System
end
end -- section
#print axioms GlnChallenge.Draft.JointCenter.System.character
#print axioms GlnChallenge.Draft.JointCenter.System.scalar_eigen
