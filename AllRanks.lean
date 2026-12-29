module
public import RegularSlices
public import BlockGrowth
public import BlockOrbit

/-!
# Compact multiplicity on real GL in all positive ranks

Closed induction on the two factors of every proper maximal parabolic.
This file uses real functions and integral matrices only.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

theorem block_regular : BlockRegularity := by
  intro r s hr hs ι E _ _ _ H h
  have : NeZero r := ⟨hr.ne'⟩
  have : NeZero s := ⟨hs.ne'⟩
  obtain ⟨hl,hr'⟩ := block_orbits h
  refine regularSlices hr hs h hl hr' ?_ ?_
  · intro z e i b
    change IsSlowlyIncreasing (envelopingAction z.val.val (sliceFirst b (H e i))).val
    rw [← sliceFirst_action]
    exact growth_blocks_left (h.growth_action _ e i) b
  · intro z e i a
    change IsSlowlyIncreasing (envelopingAction z.val.val (sliceSecond a (H e i))).val
    rw [← sliceSecond_action]
    exact growth_blocks_right (h.growth_action _ e i) a

theorem boundary_all (n : ℕ) : BoundaryEstimate n := boundary block_regular n

theorem finite_all {n : ℕ} [NeZero n] {E ι : Type}
    [AddCommGroup E] [Module ℂ E] [Fintype ι]
    (F : E →ₗ[ℂ] (ι → smoothGL (Fin n))) (h : Data F) (hi : Function.Injective F) :
    FiniteDimensional ℂ E :=
  ordinary (boundary_all n) F h hi

end GlnChallenge.Draft.JointCenter.System
end
end -- section

#print axioms GlnChallenge.Draft.JointCenter.System.finite_all
