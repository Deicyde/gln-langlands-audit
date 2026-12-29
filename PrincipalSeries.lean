module
public import PrincipalCharacter
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The Borel transformation law implies the two one-parameter relations -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC
open Matrix Matrix.GeneralLinearGroup AutomorphicForm
open scoped Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}
local notation "𝔯" => Matrix (Fin m) (Fin m) ℝ
local notation "G" => GL (Fin m) ℝ
local notation "V" => smoothGL (Fin m)

private lemma up_exp {i j : Fin m} (h : i < j) (t : ℝ) :
    (expGL (t • single i j 1)).val = 1 + single i j t := by
  rw [coe_expGL, smul_single, smul_eq_mul, mul_one, NormedSpace.exp_eq_tsum ℝ]
  have hsq : (single i j t : 𝔯) ^ 2 = 0 := by
    rw [sq, single_mul_single_of_ne _ _ _ _ h.ne']
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    rw [pow_eq_zero_of_le (show 2 ≤ k by simp only [Finset.mem_range, not_lt] at hk; exact hk) hsq, smul_zero]

private lemma torus_exp (i : Fin m) (t : ℝ) :
    (expGL (t • single i i 1)).val =
      diagonal (fun a => Real.exp (Pi.single (M := fun _ => ℝ) i t a)) := by
  rw [coe_expGL, smul_single, smul_eq_mul, mul_one, ← diagonal_single, Matrix.exp_diagonal]
  congr 1
  funext a
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

def inducing (e : Fin m → ℕ) (μ : Fin m → ℂ) (i : Fin m) (x : ℝ) : ℂ :=
  (((SignType.sign x : ℝ) : ℂ) ^ e i * (|x| : ℝ) ^ μ i) * (‖x‖ : ℂ) ^ rho m i

lemma inducing_exp (e : Fin m → ℕ) (μ : Fin m → ℂ) (i : Fin m) (t : ℝ) :
    inducing e μ i (Real.exp t) = Complex.exp ((t : ℂ) * (μ i + rho m i)) := by
  have ht := Real.exp_pos t
  have hn : (Real.exp t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [inducing, Real.norm_eq_abs, abs_of_pos ht, sign_pos ht]
  simp only [SignType.coe_one, Complex.ofReal_one, one_pow, one_mul,
    Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log ht.le, Real.log_exp,
    ← Complex.exp_add, mul_add]

lemma inducing_one (e : Fin m → ℕ) (μ : Fin m → ℂ) (i : Fin m) :
    inducing e μ i 1 = 1 := by simpa using inducing_exp e μ i 0

theorem induced_of_borel (e : Fin m → ℕ) (μ : Fin m → ℂ) (f : V)
    (h : ∀ b g : G, b.val.BlockTriangular id →
      f.val (b * g) = (∏ a, inducing e μ a (b.val a a)) * f.val g) :
    Induced μ f := by
  constructor
  · intro i j hij t g
    have hb : (expGL (t • single i j 1)).val.BlockTriangular id := by
      rw [up_exp hij]
      exact blockTriangular_one.add (blockTriangular_single hij.le _)
    rw [h _ _ hb, up_exp hij]
    have he (a : Fin m) : ((1 : 𝔯) + single i j t) a a = 1 := by
      rw [Matrix.add_apply, Matrix.one_apply_eq,
        single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl,rfl⟩; exact hij.false), add_zero]
    simp only [he, inducing_one, Finset.prod_const_one, one_mul]
  · intro i t g
    have hb : (expGL (t • single i i 1)).val.BlockTriangular id := by
      rw [torus_exp]
      exact blockTriangular_diagonal _
    rw [h _ _ hb, torus_exp, Finset.prod_eq_single i]
    · rw [diagonal_apply_eq, Pi.single_eq_same, inducing_exp]
    · intro a _ ha
      rw [diagonal_apply_eq, Pi.single_eq_of_ne ha, Real.exp_zero, inducing_one]
    · simp

end GlnChallenge.Draft.HC
end
end
#print axioms GlnChallenge.Draft.HC.induced_of_borel
