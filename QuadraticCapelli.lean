module
public import Capelli
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The quadratic Casimir from the gln Capelli operators

Reverse the shifted column determinant in a scalar variable, after
applying an arbitrary linear functional on the enveloping algebra. Only
the identity and transpositions contribute through degree two. Keeping
the order of the two off-diagonal factors gives the shift correction.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC.Capelli
open Matrix Matrix.GeneralLinearGroup Equiv Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "U" => universalEnveloping (Fin n)
local notation "D" => U →ₗ[ℂ] ℂ

private def B (σ : Perm (Fin n)) (i : Fin n) : U := op (shift 0 i) (σ i) i

private def rev (σ : Perm (Fin n)) : List (Fin n) → D → ℂ[X]
  | [], L => C (L 1)
  | i :: l, L => rev σ l (L.comp (LinearMap.mulLeft ℂ (B σ i))) * X +
      if σ i = i then rev σ l L else 0

private lemma reversed (σ : Perm (Fin n)) (l : List (Fin n)) (L : D)
    (x : ℂ) (hx : x ≠ 0) :
    (rev σ l L).eval x = x ^ l.length * L (word x⁻¹ σ id l) := by
  induction l generalizing L with
  | nil => simp [rev,word]
  | cons i l ih =>
    have hw : word x⁻¹ σ id (i :: l) = op (shift x⁻¹ i) (σ i) i * word x⁻¹ σ id l := rfl
    rw [rev,eval_add,eval_mul,eval_X,ih,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      hw,List.length_cons,pow_succ]
    by_cases h : σ i = i
    · have he : op (shift x⁻¹ i) (σ i) i = B σ i + algebraMap ℂ U x⁻¹ := by
        simp only [B,op,h,ite_true,shift,map_sub,map_add,map_zero]
        abel
      rw [ite_eq_left h,ih,he,add_mul, ← Algebra.smul_def,map_add,map_smul, smul_eq_mul]
      field_simp
    · simp only [B,op,ite_eq_right h,add_zero,eval_zero]
      ring

private def fixed (σ : Perm (Fin n)) (l : List (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ k ∈ l, k ∉ s → σ k = k

private lemma constant (σ : Perm (Fin n)) (l : List (Fin n)) (L : D) :
    (rev σ l L).coeff 0 = if fixed σ l ∅ then L 1 else 0 := by
  induction l with
  | nil => simp [rev,fixed]
  | cons i l ih =>
    by_cases h : σ i = i <;> simp [rev,h, ih, fixed]

private lemma first (σ : Perm (Fin n)) (l : List (Fin n)) (L : D)
    (hs : l.Pairwise (· < ·)) :
    (rev σ l L).coeff 1 =
      ∑ i ∈ l.toFinset, if fixed σ l {i} then L (B σ i) else 0 := by
  induction l with
  | nil => simp [rev]
  | cons a l ih =>
    obtain ⟨hlt,hs⟩ := List.pairwise_cons.mp hs
    have hn : a ∉ l.toFinset := fun h => (hlt a (List.mem_toFinset.mp h)).false
    have he : fixed σ (a::l) {a} ↔ fixed σ l ∅ := by
      simp only [fixed,List.forall_mem_cons, Finset.mem_singleton, Finset.notMem_empty,
        not_true_eq_false, false_implies, true_and]
      exact ⟨fun h k hk _ => h k hk (hlt k hk).ne',fun h k hk _ => h k hk (not_false)⟩
    rw [rev, coeff_add, coeff_mul_X, constant, LinearMap.comp_apply,LinearMap.mulLeft_apply,
      mul_one, List.toFinset_cons, Finset.sum_insert hn, if_congr he rfl rfl]
    congr 1
    by_cases h : σ a = a
    · rw [ite_eq_left h,ih hs]
      apply Finset.sum_congr rfl
      intro i _
      simp [fixed,h]
    · rw [ite_eq_right h,coeff_zero]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      simp [fixed,h,(hlt i (List.mem_toFinset.mp hi)).ne]

private lemma second (σ : Perm (Fin n)) (l : List (Fin n)) (L : D)
    (hs : l.Pairwise (· < ·)) :
    (rev σ l L).coeff 2 =
      ∑ i ∈ l.toFinset, ∑ j ∈ l.toFinset,
        if i < j ∧ fixed σ l {i,j} then L (B σ i * B σ j) else 0 := by
  induction l with
  | nil => simp [rev]
  | cons a l ih =>
    obtain ⟨hlt,hs⟩ := List.pairwise_cons.mp hs
    have hn : a ∉ l.toFinset := fun h => (hlt a (List.mem_toFinset.mp h)).false
    rw [rev,coeff_add,coeff_mul_X,first _ _ _ hs,List.toFinset_cons,Finset.sum_insert hn]
    congr 1
    · rw [Finset.sum_insert hn, ite_eq_right (fun h => (lt_irrefl _) h.1), zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      have h := hlt j (List.mem_toFinset.mp hj)
      have e : fixed σ l {j} ↔ fixed σ (a::l) {a,j} := by
        constructor
        · intro f k hk hne
          rcases List.mem_cons.mp hk with rfl|hk
          · exact (hne (Finset.mem_insert_self _ _)).elim
          exact f k hk (fun h => hne (Finset.mem_insert_of_mem h))
        · intro f k hk hne
          exact f k (List.mem_cons_of_mem _ hk)
            (by rw [Finset.mem_insert]; exact not_or.mpr ⟨(hlt k hk).ne',hne⟩)
      simp only [h,true_and,e,LinearMap.comp_apply,LinearMap.mulLeft_apply]
    · by_cases h : σ a = a
      · rw [ite_eq_left h,ih hs]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_insert hn]
        simp only [(hlt i (List.mem_toFinset.mp hi)).not_gt,false_and,ite_false,zero_add]
        apply Finset.sum_congr rfl
        intro j _
        simp [fixed,h]
      rw [ite_eq_right h,coeff_zero]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.sum_insert hn]
      simp only [(hlt i (List.mem_toFinset.mp hi)).not_gt,false_and,ite_false,zero_add]
      apply Finset.sum_eq_zero
      intro j hj
      simp [fixed,h,(hlt i (List.mem_toFinset.mp hi)).ne,(hlt j (List.mem_toFinset.mp hj)).ne]

private lemma one_or_swap {σ : Perm (Fin n)} {i j : Fin n} (hij : i ≠ j)
    (h : fixed σ (List.finRange n) {i,j}) : σ = 1 ∨ σ = swap i j := by
  have hh (k : Fin n) (hi : k ≠ i) (hj : k ≠ j) : σ k = k :=
    h k (List.mem_finRange _) (by simp [hi,hj])
  have hi : σ i = i ∨ σ i = j := by
    by_contra! hn
    exact hn.1 (σ.injective (hh _ hn.1 hn.2))
  have hj : σ j = i ∨ σ j = j := by
    by_contra! hn
    exact hn.2 (σ.injective (hh _ hn.1 hn.2))
  rcases hi with hi|hi
  · left
    have he := hj.resolve_left (fun e => hij (σ.injective (hi.trans e.symm)))
    ext k : 1
    by_cases h : k = i
    · exact h ▸ hi
    by_cases h' : k = j
    · exact h' ▸ he
    exact hh k h h'
  · right
    have he := hj.resolve_right (fun e => hij (σ.injective (hi.trans e.symm)))
    ext k : 1
    by_cases h : k = i
    · subst k; rw [hi,swap_apply_left]
    by_cases h' : k = j
    · subst k; rw [he,swap_apply_right]
    exact (hh k h h').trans (swap_apply_of_ne_of_ne h h').symm

private def linearTerm (n : ℕ) : universalEnveloping (Fin n) := ∑ i, B 1 i

private def pairTerm (i j : Fin n) : U := B 1 i * B 1 j - E j i * E i j

private def quadraticTerm (n : ℕ) : universalEnveloping (Fin n) :=
  ∑ i, ∑ j, if i < j then pairTerm i j else 0

private def polynomial (L : D) : ℂ[X] :=
  ∑ σ : Perm (Fin n), C ((σ.sign : ℤ) : ℂ) * rev σ (List.finRange n) L

private lemma vanish (L : D) (h : ∀ v, L (det n v) = 0) : polynomial L = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.finite_singleton (0 : ℂ)).infinite_compl).mono
  intro x hx
  change (polynomial L).eval x = eval x 0
  rw [polynomial, eval_finsetSum, eval_zero, ← mul_zero (x ^ n), ← h x⁻¹,det,
    map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [eval_mul,eval_C,reversed _ _ _ _ hx,List.length_finRange,map_smul,smul_eq_mul,mul_left_comm]

private lemma coeff_one (L : D) : (polynomial L).coeff 1 = L (linearTerm n) := by
  rw [polynomial, finsetSum_coeff,linearTerm,map_sum]
  simp_rw [coeff_C_mul, first _ _ _ (List.pairwise_lt_finRange n), List.toFinset_finRange,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single 1]
  · simp [fixed]
  intro σ h
  have hf : ¬fixed σ (List.finRange n) {i} := by
    intro he
    have he' (k) (hk : k ≠ i) : σ k = k := he k (List.mem_finRange _) (by simpa using hk)
    apply h
    ext k : 1
    by_cases hk : k = i
    · subst k
      by_contra e
      exact e (σ.injective (he' _ e))
    exact he' k hk
  rw [ite_eq_right hf,mul_zero]

private lemma coeff_two (L : D) : (polynomial L).coeff 2 = L (quadraticTerm n) := by
  rw [polynomial, finsetSum_coeff,quadraticTerm,map_sum]
  simp_rw [coeff_C_mul, second _ _ _ (List.pairwise_lt_finRange n), List.toFinset_finRange,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j
  · have hs : swap i j ≠ (1 : Perm (Fin n)) := by
      intro he
      exact h.ne (by simpa using (DFunLike.congr_fun he i).symm)
    have hf : fixed (swap i j) (List.finRange n) {i,j} := by
      intro k _ hk
      simp only [Finset.mem_insert,Finset.mem_singleton, not_or] at hk
      exact swap_apply_of_ne_of_ne hk.1 hk.2
    rw [← Finset.sum_subset (Finset.subset_univ ({swap i j,1} : Finset (Perm (Fin n))))]
    · rw [Finset.sum_insert (by simpa using hs),Finset.sum_singleton]
      have h1 : fixed (1 : Perm (Fin n)) (List.finRange n) {i,j} := by simp [fixed]
      have h2 : B (swap i j) i = E j i := by simp [B,op,h.ne']
      have h3 : B (swap i j) j = E i j := by simp [B,op,h.ne]
      simp [h,hf,h1,h2,h3,pairTerm,Perm.sign_swap h.ne,sub_eq_neg_add]
    intro σ _ hσ
    have he : ¬fixed σ (List.finRange n) {i,j} := by
      intro ha
      apply hσ
      rcases one_or_swap h.ne ha with rfl|rfl <;> simp
    simp [he]
  · simp [h]

private lemma split_pairs (F : Fin n → Fin n → U) :
    ∑ i, ∑ j, F i j = (∑ i, F i i) +
      ∑ i, ∑ j, if i < j then F i j + F j i else 0 := by
  have he (i j : Fin n) :
      (if i < j then F i j + F j i else 0) =
        (if i < j then F i j else 0) + (if i < j then F j i else 0) := by split <;> simp
  simp_rw [he,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then F j i else 0),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  have h : F i i = ∑ j, if i = j then F i j else 0 := by simp
  rw [h]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with a|rfl|a
  · simp [a,a.ne,a.not_gt]
  · simp
  · simp [a,a.ne',a.not_gt]

private def F (i j : Fin n) : U := B 1 i * B 1 j - E i j * E j i

private lemma off (i j : Fin n) :
    F i j + F j i = (pairTerm i j + pairTerm i j) - (E i i - E j j) := by
  have h : B 1 i * B 1 j = B 1 j * B 1 i := by
    by_cases h : i = j
    · rw [h]
    have he := comm_unit i i j j
    simp [h] at he
    simp only [B,op,Perm.one_apply,ite_true,add_mul,mul_add]
    rw [sub_eq_zero.mp he,Algebra.commutes (shift 0 i) (E j j),
      Algebra.commutes (shift 0 j) (E i i),Algebra.commutes (shift 0 j) (algebraMap ℂ U (shift 0 i))]
    abel
  have hh : E i j * E j i - E j i * E i j = E i i - E j j := by
    simpa using comm_unit i j j i
  unfold F pairTerm
  rw [h,sub_eq_iff_eq_add.mp hh]
  abel

private lemma diag (i : Fin n) :
    F i i = (2 * shift 0 i) • E i i + algebraMap ℂ U (shift 0 i ^ 2) := by
  simp only [F,B,op,Perm.one_apply,ite_true,add_mul,mul_add,Algebra.smul_def,map_mul,
    map_ofNat,sq]
  rw [two_mul,add_mul,Algebra.commutes (shift 0 i) (E i i)]
  abel

private lemma imbalance (n : ℕ) :
    (∑ i : Fin n, ∑ j, if i < j then E i i - E j j else 0) =
      ∑ i : Fin n, (2 * shift 0 i) • E i i := by
  have he (i j : Fin n) : (if i < j then E i i - E j j else 0) =
      (if i < j then E i i else 0) - (if i < j then E j j else 0) := by split <;> simp
  simp_rw [he,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then E j j else 0),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hu : Finset.univ.filter (fun j => i < j) = Finset.Ioi i := by ext; simp
  have hl : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
  rw [← Finset.sum_filter,← Finset.sum_filter,hu,hl,Finset.sum_const,Finset.sum_const,
    Fin.card_Ioi,Fin.card_Iio,← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ, ← sub_smul]
  congr 1
  have hi := i.isLt
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,shift]
  ring

private lemma relation (n : ℕ) :
    traceElement n 2 = linearTerm n * linearTerm n -
      (quadraticTerm n + quadraticTerm n) -
      algebraMap ℂ (universalEnveloping (Fin n)) (∑ i : Fin n, shift 0 i ^ 2) := by
  have h : linearTerm n * linearTerm n - traceElement n 2 =
      ∑ i : Fin n, ∑ j, F i j := by
    have h1 (i j : Fin n) : entry 1 i j = E i j := by simp [entry,mul_ite]
    have h2 (i : Fin n) : entry 2 i i = ∑ j, E i j * entry 1 j i := rfl
    simp only [linearTerm,traceElement,h2,h1,Finset.sum_mul,Finset.mul_sum,F,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => B 1 j * B 1 i)]
  have e (i j : Fin n) : (if i < j then F i j + F j i else 0) =
      ((if i < j then pairTerm i j else 0) + (if i < j then pairTerm i j else 0)) -
        (if i < j then E i i - E j j else 0) := by
    split
    · exact off i j
    · simp
  rw [split_pairs] at h
  simp only [diag,e,Finset.sum_add_distrib,Finset.sum_sub_distrib,imbalance,← map_sum] at h
  rw [← sub_sub_cancel (linearTerm n * linearTerm n) (traceElement n 2),h]
  unfold quadraticTerm
  abel

private lemma get (z : universalEnveloping (Fin n)) (k : ℕ)
      (hc : ∀ L : (universalEnveloping (Fin n) →ₗ[ℂ] ℂ), (polynomial L).coeff k = L z) :
      z ∈ Algebra.adjoin ℂ (Set.range (det n)) := by
    let A := Algebra.adjoin ℂ (Set.range (det n))
    change z ∈ A.toSubmodule
    by_contra hn
    obtain ⟨L,hl,hk⟩ := Submodule.exists_le_ker_of_notMem hn
    have h : ∀ v, L (det n v) = 0 := fun v =>
      hk (show det n v ∈ A from Algebra.subset_adjoin ⟨v,rfl⟩)
    apply hl
    rw [← hc,vanish L h, coeff_zero]

theorem diagonal_mem (n : ℕ) :
    (∑ i : Fin n, E i i) ∈ Algebra.adjoin ℂ (Set.range (det n)) := by
  let A := Algebra.adjoin ℂ (Set.range (det n))
  have h := get (linearTerm n) 1 coeff_one
  simp only [linearTerm,B,op,Perm.one_apply,ite_true,Finset.sum_add_distrib,← map_sum] at h
  simpa only [add_sub_cancel_right] using A.sub_mem h (A.algebraMap_mem (∑ i : Fin n, shift 0 i))

/-- The quadratic trace belongs to the subalgebra generated by the
shifted determinants. This holds for every rank, including zero and one. -/
theorem trace_two_mem (n : ℕ) :
    traceElement n 2 ∈ Algebra.adjoin ℂ (Set.range (det n)) := by
  let A := Algebra.adjoin ℂ (Set.range (det n))
  have h1 := get (linearTerm n) 1 coeff_one
  have h2 := get (quadraticTerm n) 2 coeff_two
  rw [relation]
  exact A.sub_mem (A.sub_mem (A.mul_mem h1 h1) (A.add_mem h2 h2)) (A.algebraMap_mem _)

end GlnChallenge.Draft.HC.Capelli
end
end -- section

#print axioms GlnChallenge.Draft.HC.Capelli.trace_two_mem
