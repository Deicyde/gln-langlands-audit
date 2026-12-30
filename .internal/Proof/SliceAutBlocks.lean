module
public import Proof.LeviBlocks
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.Matrix

/-! # Compact and topological properties of the block embedding -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents.SliceAut
open Matrix Matrix.GeneralLinearGroup JointCenter.System
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {r s : ℕ} {R : Type} [CommRing R]

private theorem eq_star [StarRing R] (x : GL (Fin r) R) (hx : x.val ∈ unitaryGroup (Fin r) R) :
    star x.val = x⁻¹.val := by
  rw [mem_unitaryGroup_iff] at hx
  exact left_inv_eq_right_inv x.inv_val hx |>.symm

theorem unitary_blocks [StarRing R] {x : GL (Fin r) R} {y : GL (Fin s) R}
    (hx : x.val ∈ unitaryGroup (Fin r) R) (hy : y.val ∈ unitaryGroup (Fin s) R) :
    (blocksOver x y).val ∈ unitaryGroup (Fin (r+s)) R := by
  have he : star (blocksOver x y).val = (blocksOver x y)⁻¹.val := by
    rw [← blocksOver_inv,blocksOver_val,blocksOver_val,star_eq_conjTranspose,
      conjTranspose_reindex,fromBlocks_conjTranspose,conjTranspose_zero,conjTranspose_zero,
      ← star_eq_conjTranspose,← star_eq_conjTranspose,eq_star x hx,eq_star y hy]
  rw [mem_unitaryGroup_iff,he]
  exact (blocksOver x y).val_inv

variable [TopologicalSpace R] [IsTopologicalRing R]
theorem continuous_blocks (r s : ℕ) :
    Continuous (fun p : GL (Fin r) R × GL (Fin s) R => blocksOver p.1 p.2) := by
  let f : GL (Fin r) R × GL (Fin s) R →* GL (Fin (r+s)) R :=
    { toFun := fun p => blocksOver p.1 p.2
      map_one' := blocksOver_one r s
      map_mul' := fun _ _ => blocksOver_mul _ _ _ _ }
  change Continuous f
  apply Continuous.of_coeHom_comp
  apply continuous_matrix
  intro i j
  change Continuous (fun p : GL (Fin r) R × GL (Fin s) R =>
    fromBlocks p.1.val 0 0 p.2.val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
  · exact (Units.continuous_val.comp continuous_fst).matrix_elem _ _
  · exact continuous_const
  · exact continuous_const
  · exact (Units.continuous_val.comp continuous_snd).matrix_elem _ _

end GlnChallenge.Draft.Rational.Constituents.SliceAut
end
end
