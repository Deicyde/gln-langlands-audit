module
public import BlockAlgebra
public import CapelliLevi
public import LeviBridge

/-! # The annihilator of a family restricted to the Levi subgroup -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {r s n : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E]
local notation "V" => smoothGL (Fin (r+s))

def vanishes (r s : ℕ) (f : smoothGL (Fin (r+s))) : Prop :=
  ∀ a b, f.val (blocks a b) = 0

theorem preserves (z : Pair r s) (f : V) (h : vanishes r s f) :
    vanishes r s (envelopingAction (joint r s z) f) := by
  induction z using pair_induction generalizing f with
  | hl x =>
    intro a b
    have hs : sliceFirst b f = 0 := Subtype.ext (funext fun a => h a b)
    rw [joint_first,← sliceFirst_val,sliceFirst_action,hs,map_zero]
    rfl
  | hr y =>
    intro a b
    have hs : sliceSecond a f = 0 := Subtype.ext (funext fun b => h a b)
    rw [joint_second,← sliceSecond_val,sliceSecond_action,hs,map_zero]
    rfl
  | ha x y hx hy =>
    intro a b
    rw [map_add,map_add,LinearMap.add_apply]
    exact (congrArg₂ (· + ·) (hx f h a b) (hy f h a b)).trans (zero_add _)
  | hm x y hx hy =>
    rw [map_mul,map_mul,Module.End.mul_apply]
    exact hx _ (hy f h)

variable (H : E →ₗ[ℂ] (ι → smoothGL (Fin (r+s))))

def ann : Ideal (Pair r s) where
  carrier := {z | ∀ e i, vanishes r s (envelopingAction (joint r s z) (H e i))}
  zero_mem' := fun _ _ => by rw [map_zero,map_zero]; exact fun _ _ => rfl
  add_mem' := fun {x y} hx hy e i a b => by
    rw [map_add,map_add,LinearMap.add_apply]
    exact (congrArg₂ (· + ·) (hx e i a b) (hy e i a b)).trans (zero_add _)
  smul_mem' := fun z {x} hx e i => by
    rw [smul_eq_mul,map_mul,map_mul,Module.End.mul_apply]
    exact preserves _ _ (hx e i)

end GlnChallenge.Draft.JointCenter.System
end
end -- section
#print axioms GlnChallenge.Draft.JointCenter.System.preserves
