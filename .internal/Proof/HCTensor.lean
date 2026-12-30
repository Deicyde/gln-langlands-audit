/- Splitting a weight over two polynomial representations ensures that
the lowering string is nonzero even on integral walls. -/
module
public import Proof.HCWeights
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC
open Matrix Matrix.GeneralLinearGroup TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}

section Grading
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F T H : Module.End ℂ V} (ht : H * T = T * H + F)
    (hc : F * T = T * F)
include ht hc in
lemma graded_pow (n : ℕ) : H * T ^ (n+1) =
    T ^ (n+1) * H + ((n : ℂ) + 1) • (T ^ n * F) := by
  induction n with
  | zero => simpa using ht
  | succ n ih =>
    rw [pow_succ T (n+1), ← mul_assoc, ih, add_mul, mul_assoc, ht, mul_add,
      smul_mul_assoc, mul_assoc (T ^ n), hc, ← mul_assoc (T ^ n), ← pow_succ,
      ← mul_assoc (T ^ (n+1)), Nat.cast_succ, add_smul, one_smul]
    module

include ht hc in
/-- A zero in a string for the total lowering operator forces a zero
in the component of highest degree in the first factor. -/
theorem graded_zero (hf : H * F = F * H + F) {v : V} {c : ℂ}
    (hv : H v = c • v) (n : ℕ) (h : (T ^ n) v = 0) : (F ^ n) v = 0 := by
  induction n generalizing v c with
  | zero => simpa using h
  | succ n ih =>
    have he := congrArg (fun A : Module.End ℂ V => A v) (graded_pow ht hc n)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, hv,
      map_smul, h, map_zero, smul_zero, zero_add] at he
    have hp : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h' := (smul_eq_zero.mp he.symm).resolve_left hp
    have hv' : H (F v) = (c+1) • F v := by
      rw [← Module.End.mul_apply, hf, LinearMap.add_apply, Module.End.mul_apply, hv, map_smul,
        add_smul, one_smul]
    rw [pow_succ, Module.End.mul_apply]
    exact ih hv' h'
end Grading

local notation "𝔤" => Matrix (Fin m) (Fin m) ℂ
local notation "𝒰" => universalEnveloping (Fin m)
local notation "𝒫" => VermaModel.P m
local notation "𝒯" => (𝒫 ⊗[ℂ] 𝒫)

def left (lam : Fin m → ℂ) : 𝒰 →ₐ[ℂ] Module.End ℂ 𝒯 :=
  (Module.End.rTensorAlgHom ℂ 𝒫 𝒫).comp (action lam)
def right (lam : Fin m → ℂ) : 𝒰 →ₐ[ℂ] Module.End ℂ 𝒯 :=
  (Module.End.lTensorAlgHom ℂ 𝒫 𝒫).comp (action lam)

lemma left_right (lam μ : Fin m → ℂ) (A B : 𝒰) :
    left lam A * right μ B = right μ B * left lam A := by
  apply TensorProduct.ext
  ext a b
  rfl

local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)

def tensorLie (lam μ : Fin m → ℂ) : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ 𝒯 where
  toFun A := left lam (ι A) + right μ (ι A)
  map_add' A B := by simp only [map_add]; abel
  map_smul' c A := by simp only [map_smul, smul_add, RingHom.id_apply]
  map_lie' {A B} := by
    rw [LieHom.map_lie]
    simp only [Ring.lie_def, map_sub, map_mul, mul_add, add_mul, left_right]
    abel

def tensorAct (lam μ : Fin m → ℂ) : 𝒰 →ₐ[ℂ] Module.End ℂ 𝒯 :=
  UniversalEnvelopingAlgebra.lift ℂ (tensorLie lam μ)

lemma tensorAct_entry (lam μ : Fin m → ℂ) (i j : Fin m) :
    tensorAct lam μ (E i j) = left lam (E i j) + right μ (E i j) := by
  rw [tensorAct, E, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

lemma tensorAct_apply (lam μ : Fin m → ℂ) (i j : Fin m) :
    tensorAct lam μ (E i j) ((1 : 𝒫) ⊗ₜ[ℂ] (1 : 𝒫)) =
      (highest lam (E i j)) ⊗ₜ[ℂ] (1 : 𝒫) + (1 : 𝒫) ⊗ₜ[ℂ] (highest μ (E i j)) := by
  rw [tensorAct_entry]
  rfl

end GlnChallenge.Draft.HC
end
end
