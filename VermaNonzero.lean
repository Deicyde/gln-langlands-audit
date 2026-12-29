/- The polynomial model kills the defining left ideal on the vector 1. -/
module
public import FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.Algebraic
public import VermaModel

@[expose] public section
noncomputable section
namespace VermaModel
open Matrix.GeneralLinearGroup
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem proper {m : ℕ} (lam : Fin m → ℂ) :
    (1 : universalEnveloping (Fin m)) ∉ vermaAnnihilator lam := by
  let φ := UniversalEnvelopingAlgebra.lift ℂ (rep lam)
  have hgen (x : universalEnveloping (Fin m))
      (hx : x ∈ raisingSet m ∪ cartanShiftSet lam) : φ x (1 : P m) = 0 := by
    rcases hx with ⟨X, h, rfl⟩ | ⟨d, rfl⟩
    · unfold φ
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      exact rep_upper _ _ h
    · unfold φ
      rw [map_sub, UniversalEnvelopingAlgebra.lift_ι_apply, AlgHom.commutes,
        LinearMap.sub_apply, Module.algebraMap_end_apply, rep_diag, diagWeight, sub_self]
  have hz (u : universalEnveloping (Fin m)) (hu : u ∈ vermaAnnihilator lam) : φ u (1 : P m) = 0 := by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, w, hw, rfl⟩ := hx
      rw [map_mul, Module.End.mul_apply, hgen w hw, map_zero]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  intro h
  have hn := hz 1 h
  simp at hn

end VermaModel
end
end
#print axioms VermaModel.proper
