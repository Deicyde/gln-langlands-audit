/-
The definitions heckePolynomial, satakeParameters and symPowTransferFamily below
adapt FormalConjecturesForMathlib/NumberTheory/Hecke/Satake.lean at
https://github.com/bwangpj/formal-conjectures/blob/4eec9b3599e94f916f5cff2c8b8bdbcb3af16cad/FormalConjecturesForMathlib/NumberTheory/Hecke/Satake.lean
Copyright 2026 The Formal Conjectures Authors. Licensed under Apache 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Changes: isolated the formulas under GlnChallenge.Draft and added proofs comparing
them with the normalized Hecke eigenvalues in constantterm/gln, Challenge.lean 7847–7851.
-/
module
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Data.Sym.Card
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Polynomial
variable {m : ℕ}

def symPowTransferFamily (k : ℕ) (α : Fin m → ℂ) : Multiset ℂ :=
  (Finset.univ : Finset (Sym (Fin m) k)).val.map fun s : Sym (Fin m) k =>
    ((s : Multiset (Fin m)).map α).prod

theorem symPowTransferFamily_scale (k : ℕ) (α : Fin m → ℂ) (c : ℂ) :
    symPowTransferFamily k (fun i => c * α i) =
      (symPowTransferFamily k α).map (fun z => c ^ k * z) := by
  rw [symPowTransferFamily, symPowTransferFamily, Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro s _
  rw [Function.comp_apply, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    show (s : Multiset (Fin m)).card = k from s.property]

def heckePolynomial (p : ℕ) (a : Fin (m + 1) → ℂ) : ℂ[X] :=
  ∑ i : Fin (m + 1), C ((-1) ^ (i : ℕ) * (p : ℂ) ^ (i : ℕ).choose 2 * a i) *
    X ^ (m - (i : ℕ))

def satakeParameters (p : ℕ) (a : Fin (m + 1) → ℂ) : Multiset ℂ :=
  (heckePolynomial p a).roots

/-- The challenge uses these scalars for 1 ≤ j ≤ m, and T₀ is the identity. -/
def normalizedHecke (p : ℕ) (α : Fin m → ℂ) (j : Fin (m + 1)) : ℂ :=
  (√(p : ℝ) : ℂ) ^ (j.val * (m - j.val)) *
    (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard j.val, ∏ i ∈ s, α i)

theorem shift_exponent (j : ℕ) (hj : j ≤ m) :
    2 * j.choose 2 + j * (m - j) = (m - 1) * j := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' j.even_mul_pred_self.two_dvd,
    ← Nat.mul_add, Nat.mul_comm (m - 1)]
  by_cases h : j = 0
  · simp [h]
  · rw [show j - 1 + (m - j) = m - 1 by omega]

theorem heckePolynomial_normalized (p : ℕ) (α : Fin m → ℂ) :
    heckePolynomial p (normalizedHecke p α) =
      ((Finset.univ.val.map α).map fun z =>
        X - C ((√(p : ℝ) : ℂ) ^ (m - 1) * z)).prod := by
  let r : ℂ := (√(p : ℝ) : ℂ)
  have hr : r ^ 2 = (p : ℂ) := by
    simp [r, ← Complex.ofReal_pow, Real.sq_sqrt]
  let t := Finset.univ.val.map α
  have ht : t.card = m := by simp [t]
  let b := t.map (r ^ (m - 1) * ·)
  have hb : b.card = m := by simp [b, ht]
  have he (j : ℕ) : b.esymm j =
      (r ^ (m - 1)) ^ j * (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α i) := by
    rw [← Finset.esymm_map_val]
    exact (Multiset.pow_smul_esymm (r ^ (m - 1)) j t).symm
  have hd : (t.map fun z => X - C (r ^ (m - 1) * z)).prod =
      (b.map fun z => X - C z).prod := by
    simp [b, Multiset.map_map]
  rw [hd, Multiset.prod_X_sub_X_eq_sum_esymm, hb, heckePolynomial, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hp : (p : ℂ) ^ i.val.choose 2 * r ^ (i.val * (m - i.val)) =
      (r ^ (m - 1)) ^ i.val := by
    rw [← hr, ← pow_mul, ← pow_add, shift_exponent i.val (Nat.le_of_lt_succ i.isLt), pow_mul]
  rw [he, ← hp, normalizedHecke]
  change C ((-1) ^ i.val * (p : ℂ) ^ i.val.choose 2 *
    (r ^ (i.val * (m - i.val)) * _)) * _ = _
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

theorem satakeParameters_normalized (p : ℕ) (α : Fin m → ℂ) :
    satakeParameters p (normalizedHecke p α) =
      Finset.univ.val.map (fun i => (√(p : ℝ) : ℂ) ^ (m - 1) * α i) := by
  rw [satakeParameters, heckePolynomial_normalized, ← roots_multiset_prod_X_sub_C
    (Finset.univ.val.map (fun i => (√(p : ℝ) : ℂ) ^ (m - 1) * α i))]
  simp [Function.comp_def]


/-- All six monomials are counted, including repeated roots. -/
theorem symSq_three_prod (α : Fin 3 → ℂ) :
    (symPowTransferFamily 2 α).prod = (α 0 * α 1 * α 2) ^ 4 := by
  let pair (i j : Fin 3) : Sym (Fin 3) 2 :=
    ⟨i ::ₘ j ::ₘ 0, by simp⟩
  let l : Multiset (Sym (Fin 3) 2) :=
    pair 0 0 ::ₘ pair 0 1 ::ₘ pair 0 2 ::ₘ pair 1 1 ::ₘ pair 1 2 ::ₘ pair 2 2 ::ₘ 0
  have nodup : l.Nodup := by
    unfold l pair
    decide
  have hu : (Finset.univ : Finset (Sym (Fin 3) 2)).val = l := by
    let s : Finset (Sym (Fin 3) 2) := ⟨l, nodup⟩
    have hs : s = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Sym.card_sym_eq_choose, Fintype.card_fin]
      change l.card = _
      simp [l]
      decide
    rw [← hs]
  rw [symPowTransferFamily, hu]
  unfold l
  repeat rw [Multiset.map_cons]
  simp only [Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero]
  have pair_prod (i j : Fin 3) : ((pair i j : Multiset (Fin 3)).map α).prod = α i * α j := by
    change ((i ::ₘ j ::ₘ 0).map α).prod = _
    simp
  simp only [pair_prod]
  ring

/-- Comparison of the exponents on √p for Sym² of GL₃. -/
theorem symSq_three_exponents :
    2 * (3 - 1 : ℕ) = 4 ∧ (3 + 2 - 1).choose 2 - 1 = 5 := by decide

/-- For T₃ = 1 the required product of arithmetic roots is p¹², whereas
a target with T₆ = 1 has product p¹⁵. -/
theorem symSq_three_mismatch {p : ℕ} (hp : 1 < p) :
    (p ^ (Nat.choose 3 2)) ^ 4 < p ^ (Nat.choose 6 2) := by
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right hp (by decide)


/-- For any Hecke eigenvalues with T₀ = 1 the last Hecke eigenvalue
determines the product of the arithmetic roots. -/
theorem satakeParameters_prod (p : ℕ) (a : Fin (m + 1) → ℂ) (ha : a 0 = 1) :
    (satakeParameters p a).prod = (p : ℂ) ^ m.choose 2 * a (Fin.last m) := by
  have hc (j : Fin (m + 1)) :
      (heckePolynomial p a).coeff (m - j.val) =
        (-1) ^ j.val * (p : ℂ) ^ j.val.choose 2 * a j := by
    rw [heckePolynomial, finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro i _ hij
      have h : m - i.val ≠ m - j.val := by omega
      rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm h)]
  have htop : (heckePolynomial p a).coeff m = 1 := by simpa [ha] using hc 0
  have hdeg : (heckePolynomial p a).natDegree = m := by
    apply le_antisymm
    · exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
        (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (Nat.sub_le _ _))
    · exact le_natDegree_of_ne_zero (htop ▸ one_ne_zero)
  have hmon : (heckePolynomial p a).Monic := by
    rw [Monic, leadingCoeff, hdeg, htop]
  have h := (IsAlgClosed.splits (heckePolynomial p a)).coeff_zero_eq_prod_roots_of_monic hmon
  have hbot := hc (Fin.last m)
  rw [Fin.val_last, Nat.sub_self, h, hdeg, mul_assoc] at hbot
  exact mul_left_cancel₀ (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) hbot


/-- The arithmetic Sym² rule from rank 3 to 6 forces this central scalar
identity whenever the input scalar is 1. This is a local polynomial calculation. -/
theorem symSq_three_last (p : ℕ) (a : Fin (3 + 1) → ℂ) (b : Fin (6 + 1) → ℂ)
    (ha : a 0 = 1) (hb : b 0 = 1) (hlast : a (Fin.last 3) = 1)
    (α : Fin 3 → ℂ) (hin : satakeParameters p a = Finset.univ.val.map α)
    (hout : satakeParameters p b = symPowTransferFamily 2 α) :
    (p : ℂ) ^ 15 * b (Fin.last 6) = (p : ℂ) ^ 12 := by
  have hi := satakeParameters_prod p a ha
  rw [hin, hlast, mul_one, Finset.prod_map_val] at hi
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    Fin.succ_zero_eq_one, ← mul_assoc] at hi
  have ho := satakeParameters_prod p b hb
  rw [hout, symSq_three_prod] at ho
  change α 0 * α 1 * α 2 = (p : ℂ) ^ 3 at hi
  rw [hi, ← pow_mul] at ho
  exact ho.symm

end GlnChallenge.Draft
#print axioms GlnChallenge.Draft.symPowTransferFamily_scale
#print axioms GlnChallenge.Draft.satakeParameters_normalized
#print axioms GlnChallenge.Draft.satakeParameters_prod
#print axioms GlnChallenge.Draft.symSq_three_prod
#print axioms GlnChallenge.Draft.symSq_three_mismatch
#print axioms GlnChallenge.Draft.symSq_three_last
