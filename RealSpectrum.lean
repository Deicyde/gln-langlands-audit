module
public import BoundarySystem
public import ReducedSets
public import SiegelReduction

/-! # Real systems with arithmetic periods, a fixed compact action and joint eigenvalues -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup AutomorphicForm
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι]
local notation "G" => GL (Fin n) ℝ
local notation "V" => smoothGL (Fin n)
variable (F : E →ₗ[ℂ] (ι → smoothGL (Fin n)))

structure Data : Prop where
  arithmetic : Arithmetic F
  growth : ∀ e i, IsSlowlyIncreasing (F e i).val
  compact : ∀ k ∈ orthogonalSubgroup (Fin n), ∃ A : Matrix ι ι ℂ, ∀ e i x,
    (F e i).val (x*k) = ∑ j, A i j * (F e j).val x
  eigen : ∀ t, ∃ c : ℂ, ∀ e i,
    envelopingAction (HC.Capelli.det n t) (F e i) = c • F e i

/-- Boundary averages only. No adelic or representation-theoretic hypotheses. -/
def BoundaryEstimate (n : ℕ) : Prop :=
  ∀ {ι E : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι],
    ∀ F : E →ₗ[ℂ] (ι → smoothGL (Fin n)), Data F → BoundaryFinite F


theorem reduction (n : ℕ) : Reduction n := reduction_of_rough rough

end GlnChallenge.Draft.JointCenter.System
end
end -- section

#print axioms GlnChallenge.Draft.JointCenter.System.reduction
