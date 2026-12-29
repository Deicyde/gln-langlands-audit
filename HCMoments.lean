/- Recovering a multiset of shifted highest weights from the traces of powers
of the matrix of generators. All series below are formal. -/
module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
variable {m : ℕ}

/-- Diagonal entries of successive powers on the highest weight line. -/
def moment (x : Fin m → ℂ) : ℕ → Fin m → ℂ
  | 0 => fun _ => 1
  | k+1 => fun i => x i * moment x k i - ∑ j ∈ Finset.Ioi i, moment x k j

section Series
open PowerSeries

def D (x : Fin m → ℂ) (i : Fin m) : PowerSeries ℂ := mk fun k => moment x k i
def factor (a : ℂ) : PowerSeries ℂ := 1 - C a * X

lemma recSeries (x : Fin m → ℂ) (i : Fin m) :
    factor (x i) * D x i = 1 - X * ∑ j ∈ Finset.Ioi i, D x j := by
  rw [factor, sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp only [map_sub, coeff_C_mul, coeff_zero_X_mul, coeff_zero_one, D, coeff_mk,
      moment, mul_zero, sub_zero]
  | succ n =>
    simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero,
      ite_false, map_sum, D, coeff_mk, moment]
    ring

/-- Cancel one factor at a time, starting with the least remaining index. -/
lemma productSeries (x : Fin m → ℂ) (s : Finset (Fin m))
    (hs : ∀ i ∈ s, ∀ j, i < j → j ∈ s) :
    (1 - X * ∑ i ∈ s, D x i) * (∏ i ∈ s, factor (x i)) =
      ∏ i ∈ s, factor (x i + 1) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s hi ih =>
    have hnot : i ∉ s := fun h => lt_irrefl i (hi i h)
    have he : Finset.Ioi i = s := by
      ext j
      rw [Finset.mem_Ioi]
      exact ⟨fun h => (Finset.mem_insert.mp (hs i (Finset.mem_insert_self _ _) j h)).resolve_left
        h.ne', hi j⟩
    have hrec := recSeries x i
    rw [he] at hrec
    have hstep : (1 - X * (D x i + ∑ j ∈ s, D x j)) * factor (x i) =
        factor (x i + 1) * (1 - X * ∑ j ∈ s, D x j) := by
      have hf : factor (x i + 1) = factor (x i) - X := by
        rw [factor, factor, map_add, map_one]
        ring
      rw [hf, mul_add, add_comm (X * D x i), ← sub_sub, sub_mul, mul_assoc,
        mul_comm (D x i), hrec, sub_mul]
      ring
    have him := ih (by
      intro a ha b hab
      rw [← he, Finset.mem_Ioi]
      exact (hi a ha).trans hab)
    rw [Finset.sum_insert hnot, Finset.prod_insert hnot, Finset.prod_insert hnot,
      ← mul_assoc, hstep, mul_assoc, him]

lemma productEq {x y : Fin m → ℂ}
    (h : ∀ k, (∑ i, moment x k i) = ∑ i, moment y k i) :
    (∏ i, factor (x i + 1)) * (∏ i, factor (y i)) =
      (∏ i, factor (x i)) * ∏ i, factor (y i + 1) := by
  have hsum : (∑ i, D x i) = ∑ i, D y i := by
    ext k
    simpa only [map_sum, D, coeff_mk] using h k
  rw [← productSeries x _ (by simp), ← productSeries y _ (by simp), hsum]
  ring

end Series

section Polynomial
open Polynomial

/-- Reciprocal product polynomials of a prescribed length determine the
multiset even if some of the entries vanish. -/
theorem factor_injective {s t : Multiset ℂ} (hc : s.card = t.card)
    (h : (s.map factor).prod = (t.map factor).prod) : s = t := by
  let F := fun a : ℂ => (1 - C a * X : ℂ[X])
  have hp : (s.map F).prod = (t.map F).prod := by
    apply Polynomial.coe_injective ℂ
    change Polynomial.coeToPowerSeries.ringHom (s.map F).prod =
      Polynomial.coeToPowerSeries.ringHom (t.map F).prod
    simp only [map_multiset_prod, Multiset.map_map, Function.comp_def, F,
      coeToPowerSeries.ringHom_apply, coe_sub, coe_one, coe_mul, coe_C, coe_X]
    exact h
  let L := fun a : ℂ => (X - C a : ℂ[X])
  have he (z : ℂ) (hz : z ≠ 0) (r : Multiset ℂ) :
      eval z (r.map L).prod = z ^ r.card * eval z⁻¹ (r.map F).prod := by
    induction r using Multiset.induction_on with
    | empty => simp
    | cons a r ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, ih, Multiset.card_cons,
        pow_succ, L, F, eval_sub, eval_C, eval_X, eval_one]
      have e : z - a = z * (1 - a * z⁻¹) := by
        rw [mul_sub, mul_one, mul_comm a, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      rw [e]
      ring
  have hL : (s.map L).prod = (t.map L).prod := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_
    rintro z ⟨_, hz⟩
    change z ≠ 0 at hz
    change eval z _ = eval z _
    rw [he z hz, he z hz, hc, hp]
  exact (roots_multiset_prod_X_sub_C s).symm.trans
    ((congrArg Polynomial.roots hL).trans (roots_multiset_prod_X_sub_C t))

end Polynomial

/-- A nonzero multiplicity discrepancy would persist on an infinite arithmetic
progression, impossible for finite multisets. -/
theorem cancel_shift {s t : Multiset ℂ}
    (h : s.map (· + 1) + t = s + t.map (· + 1)) : s = t := by
  ext z
  by_contra hne
  have hall (n : ℕ) : s.count (z + n) ≠ t.count (z + n) := by
    induction n with
    | zero => simpa using hne
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have he := congrArg (Multiset.count (z + n + 1)) h
      simp only [Multiset.count_add, Multiset.count_map_eq_count' (· + (1 : ℂ)) _
        (fun a b h => add_right_cancel h)] at he
      omega
  have hinj : Function.Injective (fun n : ℕ => z + n) :=
    fun _ _ hn => Nat.cast_injective (add_left_cancel hn : (_ : ℂ) = _)
  apply Set.infinite_range_of_injective hinj
  refine (s + t).toFinset.finite_toSet.subset ?_
  rintro _ ⟨n, rfl⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_add]
  by_contra! hbad
  exact hall n ((Multiset.count_eq_zero_of_notMem hbad.1).trans
    (Multiset.count_eq_zero_of_notMem hbad.2).symm)

theorem recover {x y : Fin m → ℂ}
    (h : ∀ k, (∑ i, moment x k i) = ∑ i, moment y k i) :
    Finset.univ.val.map x = Finset.univ.val.map y := by
  apply cancel_shift
  apply factor_injective (by simp)
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Function.comp_def,
    Finset.prod_map_val]
  exact productEq h

end GlnChallenge.Draft.HC
end
end
#print axioms GlnChallenge.Draft.HC.recover
