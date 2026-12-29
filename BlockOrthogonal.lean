module
public import LeviBlocks

/-! # The block embedding respects the maximal compact subgroups -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System

open Matrix Matrix.GeneralLinearGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {r s : ℕ}

theorem blocks_orthogonal {a : GL (Fin r) ℝ} {b : GL (Fin s) ℝ}
    (ha : a ∈ orthogonalSubgroup (Fin r)) (hb : b ∈ orthogonalSubgroup (Fin s)) :
    blocks a b ∈ orthogonalSubgroup (Fin (r+s)) := by
  apply mem_orthogonalSubgroup_iff_mul_transpose.mpr
  rw [blocks_val,Matrix.transpose_reindex]
  let e : Fin r ⊕ Fin s ≃ Fin (r+s) := finSumFinEquiv
  let E := Matrix.reindexRingEquiv ℝ e
  change E (Matrix.fromBlocks a.val 0 0 b.val) * E ((Matrix.fromBlocks a.val 0 0 b.val)ᵀ) = 1
  rw [← map_mul, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [transpose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
    mem_orthogonalSubgroup_iff_mul_transpose.mp ha,
    mem_orthogonalSubgroup_iff_mul_transpose.mp hb, Matrix.fromBlocks_one, map_one]

end GlnChallenge.Draft.JointCenter.System
end
end

#print axioms GlnChallenge.Draft.JointCenter.System.blocks_orthogonal
