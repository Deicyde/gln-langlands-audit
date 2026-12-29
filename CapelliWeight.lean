module
public import Capelli
public import HCWeights

/-!
# The shifted column determinant on Harish-Chandra parameters
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC.Capelli
open Matrix Matrix.GeneralLinearGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "𝒫" => VermaModel.P n
local notation "𝒰" => universalEnveloping (Fin n)

/-- Starting at the last column, any first non-diagonal entry is strictly
upper triangular and hence annihilates the highest-weight vector. -/
private lemma triangular (ν : Fin n → ℂ) (v : ℂ) (σ : Equiv.Perm (Fin n))
    (l : List (Fin n)) (hl : l.Pairwise (· < ·))
    (hu : ∀ i ∈ l, ∀ j : Fin n, i < j → j ∈ l) :
    highest (ν - rho n) (word v σ id l) =
      if ∀ i ∈ l, σ i = i then (l.map fun i => v + ν i).prod • (1 : 𝒫) else 0 := by
  induction l with
  | nil =>
    change highest (ν - rho n) 1 = _
    simp [highest_one]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.pairwise_cons.mp hl
    have hu' (a : Fin n) (ha : a ∈ l) (b : Fin n) (hab : a < b) : b ∈ l :=
      (List.mem_cons.mp (hu a (List.mem_cons_of_mem _ ha) b hab)).resolve_left
        ((hi a ha).trans hab).ne'
    have eq : word v σ id (i :: l) = op (shift v i) (σ i) i * word v σ id l := rfl
    rw [eq, highest_mul, ih ht hu']
    simp only [List.forall_mem_cons]
    by_cases h : ∀ j ∈ l, σ j = j
    · rw [ite_eq_left h, map_smul]
      change (l.map fun j => v + ν j).prod • highest (ν - rho n) (op (shift v i) (σ i) i) = _
      by_cases e : σ i = i
      · rw [ite_eq_left ⟨e,h⟩, e, op, ite_eq_left rfl, map_add, highest_diag,
          Algebra.algebraMap_eq_smul_one, map_smul, highest_one, ← add_smul, ← mul_smul,
          List.map_cons, List.prod_cons, mul_comm]
        have hc : (ν - rho n) i + shift v i = v + ν i := by
          rw [Pi.sub_apply, rho, shift]
          ring
        rw [hc]
      · have he : σ i < i := by
          apply lt_of_le_of_ne _ e
          by_contra! hi'
          exact e (σ.injective (h _ ((List.mem_cons.mp
            (hu i List.mem_cons_self _ hi')).resolve_left e)))
        rw [ite_eq_right (fun hl => e hl.1), op, ite_eq_right e, add_zero, highest_upper _ he,
          smul_zero]
    · rw [ite_eq_right h, ite_eq_right (fun hl => h hl.2), map_zero]

def centralElement (n : ℕ) (v : ℂ) : ↥(centerUniversalEnveloping (Fin n)) :=
  ⟨det n v, central n v⟩

/-- The scalar is precisely the product of the shifted FC parameters. -/
theorem value {χ : ↥(centerUniversalEnveloping (Fin n)) →ₐ[ℂ] ℂ}
    {ν : Fin n → ℂ} (h : HasHarishChandraParameter χ ν) (v : ℂ) :
    χ (centralElement n v) = ∏ i, (v + ν i) := by
  have hz := highest_ideal _ (h (centralElement n v))
  change highest (ν - rho n) (det n v - algebraMap ℂ 𝒰 (χ (centralElement n v))) = 0 at hz
  rw [map_sub, sub_eq_zero, Algebra.algebraMap_eq_smul_one, map_smul, highest_one,
    det, map_sum] at hz
  have hw (σ : Equiv.Perm (Fin n)) : highest (ν - rho n) (word v σ id (List.finRange n)) =
      if σ = 1 then (∏ i, (v + ν i)) • (1 : 𝒫) else 0 := by
    rw [triangular _ _ _ _ (List.sortedLT_finRange _).pairwise (fun _ _ j _ => List.mem_finRange j)]
    have he : (∀ i ∈ List.finRange n, σ i = i) ↔ σ = 1 :=
      ⟨fun hf => Equiv.ext fun i => hf i (List.mem_finRange i), by rintro rfl; intros; rfl⟩
    rw [← List.prod_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    simp only [he]
  simp only [map_smul, hw, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, map_one, Units.val_one, Int.cast_one, one_smul] at hz
  exact smul_left_injective ℂ (one_ne_zero : (1 : 𝒫) ≠ 0) hz.symm

end GlnChallenge.Draft.HC.Capelli
end
end
#print axioms GlnChallenge.Draft.HC.Capelli.value
