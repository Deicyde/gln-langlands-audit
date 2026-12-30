/- Elementary root strings. At an integral difference of adjacent shifted
weights a lowering operator creates a second highest weight vector. -/
module
public import Proof.HCTrace
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC
open Matrix Matrix.GeneralLinearGroup
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "𝒰" => universalEnveloping (Fin m)
local notation "RepTy" => (𝒰 →ₐ[ℂ] Module.End ℂ V)

/-- The matrix-unit equations for a highest weight vector. -/
structure IsHighest (act : RepTy) (lam : Fin m → ℂ) (v : V) : Prop where
  upper : ∀ a b : Fin m, a < b → act (E a b) v = 0
  diag : ∀ a : Fin m, act (E a a) v = lam a • v

def chain (act : RepTy) (i j : Fin m) (v : V) : ℕ → V
  | 0 => v
  | n+1 => act (E j i) (chain act i j v n)

lemma chain_succ (act : RepTy) (i j : Fin m) (v : V) (n : ℕ) :
    chain act i j v (n+1) = act (E j i) (chain act i j v n) := rfl

lemma chain_zero (act : RepTy) (i j : Fin m) (v : V) : chain act i j v 0 = v := rfl

def shifted (lam : Fin m → ℂ) (i j : Fin m) (n : ℕ) (a : Fin m) : ℂ :=
  lam a + (n : ℂ) * ((if a = j then 1 else 0) - (if a = i then 1 else 0))

lemma commute_op (act : RepTy) (a b i j : Fin m) (v : V) :
    act (E a b) (act (E i j) v) =
    act (E i j) (act (E a b) v) +
      ((if b = i then act (E a j) v else 0) - (if a = j then act (E i b) v else 0)) := by
  have h := congrArg (fun u => act u v) (comm_unit a b i j)
  apply sub_eq_iff_eq_add'.mp
  by_cases hi : b = i <;> by_cases hj : a = j <;> simpa [hi, hj, Module.End.mul_apply] using h

namespace IsHighest
variable {act : universalEnveloping (Fin m) →ₐ[ℂ] Module.End ℂ V} {lam : Fin m → ℂ} {v : V} (h : IsHighest act lam v)
include h

lemma diag_chain (i j : Fin m) (n : ℕ) (a : Fin m) :
    act (E a a) (chain act i j v n) = shifted lam i j n a • chain act i j v n := by
  induction n with
  | zero => simpa [shifted, chain] using h.diag a
  | succ n ih =>
    rw [chain_succ act, commute_op act, ih, map_smul]
    by_cases hj : a = j <;> by_cases hi : a = i <;>
      simp [shifted, hj, hi] <;> subst_vars <;> simp_all [shifted] <;> module

lemma raise_chain (i j : Fin m) (hij : i < j) (n : ℕ) :
    act (E i j) (chain act i j v (n+1)) =
      (((n : ℂ) + 1) * (lam i - lam j - n)) • chain act i j v n := by
  induction n with
  | zero =>
    rw [chain_succ act, commute_op act, chain_zero act, h.upper i j hij, map_zero, h.diag, h.diag]
    simp [sub_smul]
  | succ n ih =>
    rw [chain_succ act, commute_op act, ih, map_smul, h.diag_chain, h.diag_chain,
      ite_eq_left rfl, ite_eq_left rfl, chain_succ act i j v n]
    simp only [shifted, ↓reduceIte, ite_eq_right hij.ne, ite_eq_right hij.ne',
      Nat.cast_add, Nat.cast_one]
    module

lemma upper_chain (i j : Fin m) (hadj : i.val + 1 = j.val) (n : ℕ)
    (a b : Fin m) (hab : a < b) (hne : ¬ (a = i ∧ b = j)) :
    act (E a b) (chain act i j v n) = 0 := by
  induction n generalizing a b with
  | zero => exact h.upper _ _ hab
  | succ n ih =>
    rw [chain_succ act, commute_op act, ih a b hab hne, map_zero, zero_add]
    by_cases hb : b = j
    · subst b
      rw [ite_eq_left rfl, ite_eq_right (show a ≠ i by omega), ih a i (by omega) (by omega)]
      simp
    · rw [ite_eq_right hb]
      by_cases ha : a = i
      · subst a
        rw [ite_eq_left rfl, ih j b (by omega) (by omega)]
        simp
      · simp [ha]

lemma singular {i j : Fin m} (hadj : i.val + 1 = j.val) (n : ℕ)
    (he : lam i - lam j = (n : ℂ)) :
    IsHighest act (shifted lam i j (n+1)) (chain act i j v (n+1)) := by
  refine ⟨?_, h.diag_chain i j (n+1)⟩
  intro a b hab
  by_cases heq : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := heq
    rw [h.raise_chain _ _ hab n, he, sub_self, mul_zero, zero_smul]
  · exact h.upper_chain i j hadj _ a b hab heq

lemma nonzero_chain {i j : Fin m} (hij : i < j) (hv : v ≠ 0)
    (hd : lam i - lam j = -1) (n : ℕ) : chain act i j v n ≠ 0 := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    intro hz
    have he := h.raise_chain i j hij n
    rw [hz, map_zero, hd, show (-1 : ℂ) - n = -((n : ℂ) + 1) by ring] at he
    have hp : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (smul_ne_zero (mul_ne_zero hp (neg_ne_zero.mpr hp)) ih) he.symm

end IsHighest
end GlnChallenge.Draft.HC
end
end
