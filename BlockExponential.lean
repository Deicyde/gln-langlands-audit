module
public import LeviBlocks

/-! # The two coordinate embeddings preserve elementary exponential paths -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup AutomorphicForm
open scoped Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {r s n : ℕ}

private lemma elementary (i j : Fin n) (t : ℝ) :
    (expGL (t • single i j 1)).val = 1 + single i j (if i = j then Real.exp t - 1 else t) := by
  rw [coe_expGL, smul_single, smul_eq_mul, mul_one]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ← diagonal_single, Matrix.exp_diagonal]
    ext a b
    by_cases e : a = b
    · subst b
      by_cases ha : a = i
      · subst a
        simp [Real.exp_eq_exp_ℝ]
      · simp [ha, Ne.symm ha, Real.exp_eq_exp_ℝ]
    · simp [e, Matrix.single_apply]
      aesop
  rw [ite_eq_right h,NormedSpace.exp_eq_tsum ℝ]
  have hsq : (single i j t : Matrix (Fin n) (Fin n) ℝ) ^ 2 = 0 := by
    rw [sq, single_mul_single_of_ne _ _ _ _ (Ne.symm h)]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    rw [pow_eq_zero_of_le (show 2 ≤ k by simp only [Finset.mem_range,not_lt] at hk; exact hk) hsq,smul_zero]

private lemma apart (a : Fin r) (b : Fin s) : Fin.castAdd s a ≠ Fin.natAdd r b := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem blocks_exp_top (s : ℕ) (i j : Fin r) (t : ℝ) :
    blocks (expGL (t • single i j 1)) (1 : GL (Fin s) ℝ) =
      expGL (t • single (Fin.castAdd s i) (Fin.castAdd s j) 1) := by
  apply Units.ext
  rw [blocks_val,elementary,elementary]
  ext a b
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective b
  cases a <;> cases b <;>
    simp [Matrix.one_apply, Matrix.single_apply,apart, Ne.symm (apart _ _)]

theorem blocks_exp_bottom (r : ℕ) (i j : Fin s) (t : ℝ) :
    blocks (1 : GL (Fin r) ℝ) (expGL (t • single i j 1)) =
      expGL (t • single (Fin.natAdd r i) (Fin.natAdd r j) 1) := by
  apply Units.ext
  rw [blocks_val,elementary,elementary]
  ext a b
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective b
  cases a <;> cases b <;>
    simp [Matrix.one_apply, Matrix.single_apply, apart, Ne.symm (apart _ _)]

end GlnChallenge.Draft.JointCenter.System
end
end

#print axioms GlnChallenge.Draft.JointCenter.System.blocks_exp_top
#print axioms GlnChallenge.Draft.JointCenter.System.blocks_exp_bottom
