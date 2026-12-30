/-
A polynomial model for a highest weight vector of arbitrary complex weight.
For each initial segment use the chart B = [I X; 0 0]. Its vector field
for A is BA - BAB. The trace of BA is a Lie algebra cocycle. Successive
differences of these cocycles allow arbitrary diagonal weights.
-/
module
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.NoncommRing

@[expose] public section
noncomputable section
namespace VermaModel
open Matrix MvPolynomial
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

abbrev Idx (m : ℕ) := ℕ × Fin m × Fin m
abbrev P (m : ℕ) := MvPolynomial (Idx m) ℂ
abbrev M (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
abbrev MP (m : ℕ) := Matrix (Fin m) (Fin m) (P m)
variable {m : ℕ}

def B (t : ℕ) : MP m := of fun i j =>
  if i.val < t then
    if j.val < t then (if i = j then 1 else 0) else X (t,i,j)
  else 0

def embed : M m →ₐ[ℂ] MP m :=
  (Algebra.ofId ℂ (P m)).mapMatrix

def field (A : M m) (t : ℕ) : MP m :=
  B (m := m) t * embed A - B (m := m) t * embed A * B (m := m) t

def D (A : M m) : Derivation ℂ (P m) (P m) :=
  mkDerivation ℂ fun x : Idx m => field A x.1 x.2.1 x.2.2

def diff (A : M m) (F : MP m) : MP m := F.map (D A)

theorem diff_apply (A : M m) (F : MP m) (i j : Fin m) :
    diff A F i j = D A (F i j) := rfl

theorem diff_sub (A : M m) (F G : MP m) :
    diff A (F - G) = diff A F - diff A G := by
  apply Matrix.ext
  intro i j
  simp only [diff_apply, Matrix.sub_apply, map_sub]

theorem diff_mul (A : M m) (F G : MP m) :
    diff A (F * G) = diff A F * G + F * diff A G := by
  apply Matrix.ext
  intro i j
  simp only [diff_apply, Matrix.add_apply, Matrix.mul_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem diff_embed (A T : M m) : diff A (embed T) = 0 := by
  apply Matrix.ext
  intro i j
  change D A (algebraMap ℂ (P m) (T i j)) = 0
  simp

theorem diff_B (A : M m) (t : ℕ) : diff A (B t) = field A t := by
  apply Matrix.ext
  intro i j
  rw [diff_apply]
  by_cases hi : i.val < t
  · by_cases hj : j.val < t
    · have h : (B (m := m) t * embed A * B (m := m) t) i j = (B (m := m) t * embed A) i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [B, hj]
        · intro k _ hk
          simp [B, hj, hk]
        · simp
      rw [field, Matrix.sub_apply, h, sub_self]
      simp [B, hi, hj, apply_ite (D A)]
    · simp [B, hi, hj, D, mkDerivation_X]
  · have he (F : MP m) (k : Fin m) : (B (m := m) t * F) i k = 0 := by
      simp [Matrix.mul_apply, B, hi]
    rw [field, Matrix.sub_apply, Matrix.mul_assoc, he, he]
    simp [B, hi]

theorem diff_field (A T : M m) (t : ℕ) :
    diff A (field T t) = field A t * embed T -
      (field A t * embed T * B (m := m) t + B (m := m) t * embed T * field A t) := by
  unfold field
  simp only [diff_sub, diff_mul, diff_B, diff_embed, mul_zero, add_zero, field]

theorem commutator (A T : M m) : D (A*T - T*A) = ⁅D A, D T⁆ := by
  apply MvPolynomial.derivation_ext
  rintro ⟨t,i,j⟩
  have h : field (A*T - T*A) t = diff A (field T t) - diff T (field A t) := by
    rw [diff_field, diff_field]
    simp only [field, map_sub, map_mul]
    noncomm_ring
  rw [Derivation.commutator_apply]
  simp only [D, mkDerivation_X]
  exact congrArg (fun F : MP m => F i j) h


def wt (t : ℕ) (A : M m) : P m := trace (B (m := m) t * embed A)

lemma wt_deriv (A T : M m) (t : ℕ) :
    D A (wt t T) = trace (field A t * embed T) := by
  have h (F : MP m) : D A (trace F) = trace (diff A F) := by
    simp only [trace, diag_apply, diff_apply, map_sum]
  rw [wt, h, diff_mul, diff_embed, mul_zero, add_zero, diff_B]

lemma cocycle (A T : M m) (t : ℕ) :
    wt t (A*T - T*A) = D A (wt t T) - D T (wt t A) := by
  rw [wt_deriv, wt_deriv]
  simp only [wt, field, map_mul, map_sub, mul_sub, sub_mul, trace_sub]
  have he := trace_mul_comm (B (m := m) t * embed A) (B (m := m) t * embed T)
  simp only [← Matrix.mul_assoc] at he ⊢
  rw [he]
  abel

def potential (lam : Fin m → ℂ) (A : M m) : P m :=
  ∑ i : Fin m, lam i • (wt (i.val+1) A - wt i.val A)

lemma potential_bracket (lam : Fin m → ℂ) (A T : M m) :
    potential lam (A*T - T*A) =
      D A (potential lam T) - D T (potential lam A) := by
  simp only [potential, cocycle, map_sum, Derivation.map_smul, map_sub, ← Finset.sum_sub_distrib,
    smul_sub]
  apply Finset.sum_congr rfl
  intro i _
  abel

def act (lam : Fin m → ℂ) (A : M m) : Module.End ℂ (P m) :=
  (D A).toLinearMap + Algebra.lmul ℂ (P m) (potential lam A)

theorem act_apply (lam : Fin m → ℂ) (A : M m) (f : P m) :
    act lam A f = D A f + potential lam A * f := rfl

def rep (lam : Fin m → ℂ) : M m →ₗ⁅ℂ⁆ Module.End ℂ (P m) where
  toFun := act lam
  map_add' A T := by
    have hd : D (A + T) = D A + D T := by
      apply MvPolynomial.derivation_ext
      intro x
      simp only [D, mkDerivation_X, Derivation.add_apply, field, map_add, mul_add, add_mul,
        Matrix.add_apply, Matrix.sub_apply]
      abel
    have hp : potential lam (A + T) = potential lam A + potential lam T := by
      simp only [potential, wt, map_add, mul_add, trace_add, smul_sub, smul_add,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      abel
    apply LinearMap.ext
    intro f
    simp only [LinearMap.add_apply, act_apply, hd, hp, Derivation.add_apply, add_mul]
    abel
  map_smul' c A := by
    have hd : D (c • A) = c • D A := by
      apply MvPolynomial.derivation_ext
      intro x
      simp only [D, mkDerivation_X, Derivation.smul_apply, field, map_smul,
        Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.smul_apply]
    have hp : potential lam (c • A) = c • potential lam A := by
      simp only [potential, wt, map_smul, Matrix.mul_smul, trace_smul, ← smul_sub,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    apply LinearMap.ext
    intro f
    simp only [RingHom.id_apply, LinearMap.smul_apply, act_apply, hd, hp, Derivation.smul_apply,
      smul_mul_assoc, smul_add]
  map_lie' {A T} := by
    apply LinearMap.ext
    intro f
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, act_apply,
      commutator, Derivation.commutator_apply, potential_bracket, map_add,
      Derivation.leibniz, smul_eq_mul]
    ring


lemma embed_apply (A : M m) (i j : Fin m) : embed A i j = C (A i j) := rfl

theorem wt_upper (t : ℕ) (A : M m) (h : ∀ i j, j ≤ i → A i j = 0) : wt t A = 0 := by
  unfold wt
  apply Finset.sum_eq_zero
  intro i _
  rw [diag_apply, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  rcases le_or_gt i j with e|e
  · rw [embed_apply, h _ _ e, map_zero, mul_zero]
  · by_cases hi : i.val < t
    · simp [B, hi, lt_trans (show j.val < i.val from e) hi, e.ne']
    · simp [B, hi]

lemma wt_diag (t : ℕ) (d : Fin m → ℂ) : wt t (diagonal d) =
    ∑ i : Fin m, if i.val < t then C (d i) else 0 := by
  unfold wt
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply, Finset.sum_eq_single i]
  · by_cases hi : i.val < t <;> simp [B, hi, embed_apply]
  · intro j _ hj
    simp [embed_apply, diagonal_apply_ne _ hj]
  · simp

lemma wt_diff (i : Fin m) (d : Fin m → ℂ) :
    wt (i.val+1) (diagonal d) - wt i.val (diagonal d) = C (d i) := by
  rw [wt_diag, wt_diag, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · simp [show j.val < i.val from h, show j.val < i.val + 1 by omega]
    · simp [show ¬ j.val < i.val by omega, show ¬ j.val < i.val + 1 by omega]
  · simp

theorem rep_upper (lam : Fin m → ℂ) (A : M m) (h : ∀ i j, j ≤ i → A i j = 0) :
    rep lam A 1 = 0 := by
  change act lam A 1 = _
  simp [act_apply, potential, wt_upper _ A h]

theorem rep_diag (lam d : Fin m → ℂ) :
    rep lam (diagonal d) 1 = (∑ i, d i * lam i) • (1 : P m) := by
  change act lam (diagonal d) 1 = _
  rw [act_apply, Derivation.map_one_eq_zero, zero_add, mul_one, potential, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wt_diff, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul, mul_comm]
  rfl

end VermaModel
end
end
