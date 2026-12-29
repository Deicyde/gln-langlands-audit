module
public import RealInduction
public import CapelliSplit
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # The joint algebra of the two diagonal blocks -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup HC.Capelli
open scoped Classical TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

variable {r s n : ℕ}
local notation "U" => universalEnveloping (Fin n)

private theorem commutes_with (f : Fin r ↪ Fin n) (b : U)
    (h : ∀ X : Matrix (Fin r) (Fin r) ℂ,
      Commute (UniversalEnvelopingAlgebra.ι ℂ (blockLie f X)) b)
    (a : universalEnveloping (Fin r)) : Commute (blockMap f a) b := by
  obtain ⟨x,rfl⟩ := (show Function.Surjective
    (UniversalEnvelopingAlgebra.mkAlgHom ℂ (Matrix (Fin r) (Fin r) ℂ)) from RingCon.mkₐ_surjective _) a
  induction x using TensorAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes,AlgHom.commutes]; exact Algebra.commutes _ _
  | «ι» X =>
    change Commute (blockMap f (UniversalEnvelopingAlgebra.ι ℂ X)) b
    rw [blockMap,UniversalEnvelopingAlgebra.lift_ι_apply]
    exact h X
  | add x y hx hy => rw [map_add,map_add]; exact hx.add_left hy
  | mul x y hx hy => rw [map_mul,map_mul]; exact hx.mul_left hy

private lemma orthog (f : Fin r ↪ Fin n) (g : Fin s ↪ Fin n) (h : ∀ i j, f i ≠ g j) :
    (inclusion f)ᵀ * inclusion g = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [transpose_apply,inclusion,of_apply]
  split
  · subst k
    simp [h i j]
  · rw [zero_mul]

theorem block_commute (f : Fin r ↪ Fin n) (g : Fin s ↪ Fin n) (h : ∀ i j, f i ≠ g j)
    (x : universalEnveloping (Fin r)) (y : universalEnveloping (Fin s)) :
    Commute (blockMap f x) (blockMap g y) := by
  refine commutes_with f _ (fun X => (commutes_with g _ (fun Y => ?_) y).symm) x
  have h0 : ⁅blockLie g Y,blockLie f X⁆ = 0 := by
    change inclusion g * Y * (inclusion g)ᵀ * (inclusion f * X * (inclusion f)ᵀ) -
      inclusion f * X * (inclusion f)ᵀ * (inclusion g * Y * (inclusion g)ᵀ) = 0
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (inclusion g)ᵀ (inclusion f),
      ← Matrix.mul_assoc (inclusion f)ᵀ (inclusion g), orthog f g h,
      orthog g f (fun i j => (h j i).symm),Matrix.zero_mul,Matrix.mul_zero,sub_zero]
  have hh := (UniversalEnvelopingAlgebra.ι ℂ).map_lie (blockLie g Y) (blockLie f X)
  rw [h0,map_zero,Ring.lie_def] at hh
  exact sub_eq_zero.mp hh.symm

def blockCenter (f : Fin r ↪ Fin n) : detAlg r →ₐ[ℂ] U :=
  (blockMap f).comp ((centerUniversalEnveloping (Fin r)).val.comp (detAlg r).val)

abbrev Pair (r s : ℕ) := (detAlg r) ⊗[ℂ] (detAlg s)

def joint (r s : ℕ) : Pair r s →ₐ[ℂ] universalEnveloping (Fin (r+s)) :=
  Algebra.TensorProduct.lift (blockCenter (Fin.castAddEmb s)) (blockCenter (Fin.natAddEmb r))
    (fun x y => block_commute _ _ (by intro i j he; have : i.val = r + j.val := congrArg Fin.val he; omega) x.val.val y.val.val)

def first (r s : ℕ) : detAlg r →ₐ[ℂ] Pair r s := Algebra.TensorProduct.includeLeft
def second (r s : ℕ) : detAlg s →ₐ[ℂ] Pair r s := Algebra.TensorProduct.includeRight

theorem joint_first (s : ℕ) (x : detAlg r) :
    joint r s (first r s x) = blockMap (Fin.castAddEmb s) x.val.val := by
  rw [first,Algebra.TensorProduct.includeLeft_apply,joint,
    Algebra.TensorProduct.lift_tmul,map_one,mul_one]
  rfl

theorem joint_second (r : ℕ) (x : detAlg s) :
    joint r s (second r s x) = blockMap (Fin.natAddEmb r) x.val.val := by
  rw [second,Algebra.TensorProduct.includeRight_apply,joint,
    Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  rfl

theorem pair_induction (P : Pair r s → Prop) (z : Pair r s)
    (hl : ∀ x, P (first r s x)) (hr : ∀ y, P (second r s y))
    (ha : ∀ a b, P a → P b → P (a+b)) (hm : ∀ a b, P a → P b → P (a*b)) : P z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact ha _ _ hx hy
  | tmul x y =>
    simpa only [first,second,Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
      mul_one,one_mul] using hm _ _ (hl x) (hr y)

end GlnChallenge.Draft.JointCenter.System
end
end -- section

#print axioms GlnChallenge.Draft.JointCenter.System.block_commute
