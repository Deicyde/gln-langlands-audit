/- Central elements for gl(m) given by traces of powers of the generator
matrix. The entries need not commute. Equivariance follows directly from
the matrix-unit bracket, and implies centrality of all the traces. -/
module
public import FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.Algebraic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.NoncommRing

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC
open Matrix Matrix.GeneralLinearGroup
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}
local notation "𝔤" => Matrix (Fin m) (Fin m) ℂ
local notation "𝒰" => universalEnveloping (Fin m)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)

def E (i j : Fin m) : 𝒰 := ι (single i j 1)

def entry : ℕ → Fin m → Fin m → 𝒰
  | 0, i, j => if i = j then 1 else 0
  | k+1, i, j => ∑ t, E i t * entry k t j

lemma unit_mul (a b i j : Fin m) :
    (single a b 1 : 𝔤) * single i j 1 = if b = i then single a j 1 else 0 := by
  split
  · subst i; simp
  · exact single_mul_single_of_ne _ _ _ _ (by assumption) _

lemma comm_unit (a b i j : Fin m) :
    E a b * E i j - E i j * E a b =
      (if b = i then E a j else 0) - (if a = j then E i b else 0) := by
  have H := (ι).map_lie (single a b 1) (single i j 1)
  rw [Ring.lie_def, Ring.lie_def, unit_mul, unit_mul, map_sub] at H
  simpa only [E, apply_ite (ι), map_zero, eq_comm (a := j) (b := a)] using H.symm

/-- Powers transform under the same adjoint action as the generators. -/
lemma comm_entry (k : ℕ) (a b i j : Fin m) :
    E a b * entry k i j - entry k i j * E a b =
      (if b = i then entry k a j else 0) - (if a = j then entry k i b else 0) := by
  induction k generalizing i j with
  | zero =>
    by_cases hi : b = i <;> by_cases hj : a = j <;>
      simp [entry, hi, hj, Ne.symm, ite_mul, mul_ite]
  | succ k ih =>
    rw [entry, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ t, (((if b = i then E a t else 0) * entry k t j -
                  E i t * (if a = j then entry k t b else 0)) +
               (E i t * (if b = t then entry k a j else 0) -
                  (if a = t then E i b else 0) * entry k t j)) := by
        apply Finset.sum_congr rfl
        intro t _
        have H := comm_unit a b i t
        have K := ih t j
        calc
          _ = (E a b * E i t - E i t * E a b) * entry k t j +
              E i t * (E a b * entry k t j - entry k t j * E a b) := by noncomm_ring
          _ = _ := by rw [H, K]; noncomm_ring
      _ = _ := by
        by_cases hi : b = i <;> by_cases hj : a = j <;>
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, mul_ite, hi, hj, entry]

def traceElement (m k : ℕ) : universalEnveloping (Fin m) := ∑ i, entry k i i

lemma comm_trace_unit (k : ℕ) (a b : Fin m) :
    E a b * traceElement m k = traceElement m k * E a b := by
  apply sub_eq_zero.mp
  simp only [traceElement, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    comm_entry]
  simp [Finset.sum_sub_distrib]

lemma comm_trace_matrix (k : ℕ) (A : 𝔤) :
    ι A * traceElement m k = traceElement m k * ι A := by
  rw [matrix_eq_sum_single A]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : ι (single i j (A i j)) = A i j • E i j := by
    rw [E, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, smul_mul_assoc, mul_smul_comm, comm_trace_unit]

/-- The k-th trace is an actual element of the center used by the draft. -/
def traceCentral (m k : ℕ) : ↥(centerUniversalEnveloping (Fin m)) := by
  refine ⟨traceElement m k, Subalgebra.mem_center_iff.mpr ?_⟩
  intro x
  obtain ⟨t, rfl⟩ := (show Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ (Matrix (Fin m) (Fin m) ℂ))
    from RingCon.mkₐ_surjective _) x
  induction t using TensorAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes]; exact Algebra.commutes _ _
  | «ι» X => exact comm_trace_matrix k X
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, ha, hb, mul_add]

end GlnChallenge.Draft.HC
end
end
#print axioms GlnChallenge.Draft.HC.traceCentral
