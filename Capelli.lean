module
public import HCTrace
public import Mathlib.Data.List.Sort
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Centrality of the shifted column determinant

The commutator with an elementary matrix splits into row and column
replacements. Antisymmetry kills repeated rows. For adjacent equal columns
the commutator of two matrix entries is cancelled by the difference of the
consecutive diagonal shifts. This proves commutation with simple generators,
which generate all the matrix units under brackets.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC.Capelli
open Matrix Matrix.GeneralLinearGroup Equiv
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "𝔤" => Matrix (Fin n) (Fin n) ℂ
local notation "𝒰" => universalEnveloping (Fin n)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)

def shift (v : ℂ) (i : Fin n) := v + ((n : ℂ) - 1) / 2 - i.val

def op (x : ℂ) (i j : Fin n) : 𝒰 :=
  E i j + if i = j then algebraMap ℂ 𝒰 x else 0

def word (v : ℂ) (r c : Fin n → Fin n) (l : List (Fin n)) : 𝒰 :=
  l.foldr (fun i t => op (shift v i) (r i) (c i) * t) 1

def det (n : ℕ) (v : ℂ) : universalEnveloping (Fin n) :=
  ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) • word v σ id (List.finRange n)

private lemma word_cons (v : ℂ) (r c : Fin n → Fin n) (i : Fin n) (l : List (Fin n)) :
    word v r c (i :: l) = op (shift v i) (r i) (c i) * word v r c l := rfl

private lemma word_congr (v : ℂ) (r c r' c' : Fin n → Fin n) (l : List (Fin n))
    (hr : ∀ i ∈ l, r i = r' i) (hc : ∀ i ∈ l, c i = c' i) :
    word v r c l = word v r' c' l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.forall_mem_cons] at hr hc
    rw [word_cons, word_cons, hr.1, hc.1, ih hr.2 hc.2]

private lemma comm_op (a b i j : Fin n) (x : ℂ) :
    E a b * op x i j - op x i j * E a b =
      (if b = i then op x a j else 0) - (if a = j then op x i b else 0) := by
  have he : E a b * op x i j - op x i j * E a b =
      E a b * E i j - E i j * E a b := by
    by_cases h : i = j <;> simp [op, h, mul_add, add_mul, Algebra.commutes x (E a b)]
  rw [he, comm_unit]
  by_cases h : b = i <;> by_cases h' : a = j <;> simp [op, h, h', Ne.symm]

private def repl (a b x : Fin n) := if b = x then a else x

private lemma comm_word (a b : Fin n) (v : ℂ) (σ : Equiv.Perm (Fin n))
    (l : List (Fin n)) (hl : l.Nodup) :
    E a b * word v σ id l - word v σ id l * E a b =
      (if σ.symm b ∈ l then word v (repl a b ∘ σ) id l else 0) -
      (if a ∈ l then word v σ (repl b a) l else 0) := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hl
    rw [word_cons, show id i = i from rfl]
    have hbut : σ.symm b = i ↔ b = σ i := σ.symm_apply_eq
    have hr (h : b = σ i) : word v (repl a b ∘ σ) id l = word v σ id l := by
      apply word_congr _ _ _ _ _ _ _ (fun _ _ => rfl)
      intro j hj
      have e : b ≠ σ j := fun e => hi (σ.injective (e.symm.trans h) ▸ hj)
      simp [repl, e]
    have hc (h : a = i) : word v σ (repl b a) l = word v σ id l := by
      apply word_congr _ _ _ _ _ _ (fun _ _ => rfl)
      intro j hj
      have e : a ≠ j := fun e => hi (e.symm.trans h ▸ hj)
      simp [repl, e]
    let X := E a b
    let P := op (shift v i) (σ i) i
    let W := word v σ id l
    rw [show X * (P * W) - P * W * X =
      (X * P - P * X) * W + P * (X * W - W * X) by noncomm_ring]
    unfold X P W
    rw [comm_op, ih hn, word_cons, word_cons]
    simp only [List.mem_cons, hbut, Function.comp_apply, id_eq]
    by_cases h : b = σ i <;> by_cases h' : a = i
    · have hx : σ.symm b ∉ l := (hbut.mpr h).symm ▸ hi
      have hy : a ∉ l := h'.symm ▸ hi
      rw [hr h, hc h', ite_eq_right hx, ite_eq_right hy]
      simp [repl, h, h', sub_mul]
    · have hx : σ.symm b ∉ l := (hbut.mpr h).symm ▸ hi
      rw [hr h, ite_eq_right hx]
      simp [repl, h, h', mul_ite, sub_eq_add_neg]
    · have hy : a ∉ l := h'.symm ▸ hi
      rw [hc h', ite_eq_right hy]
      simp [repl, h, h', mul_ite, sub_eq_add_neg, add_comm]
    · simp [repl, h, h', mul_sub, mul_ite]

private lemma adj_factor (x : ℂ) (i j c : Fin n) :
    op (x+1) i c * op x j c = op (x+1) j c * op x i c := by
  have h (i j : Fin n) (hi : i = c) (hj : j ≠ c) :
      op (x+1) i c * op x j c = op (x+1) j c * op x i c := by
    subst i
    have he := comm_unit c c j c
    simp [Ne.symm hj] at he
    simp only [op, hj, ↓reduceIte, add_zero, map_add, map_one, add_mul, mul_add, one_mul,
      Algebra.commutes x (E j c)]
    rw [sub_eq_iff_eq_add.mp he]
    abel
  by_cases hi : i = c
  · by_cases hj : j = c
    · rw [hi, hj]
    exact h _ _ hi hj
  by_cases hj : j = c
  · exact (h _ _ hj hi).symm
  have he := comm_unit i c j c
  simp [Ne.symm hj, hi] at he
  simp [op, hi, hj, sub_eq_zero.mp he]

private lemma adj_swap (v : ℂ) (a b : Fin n) (hab : a.val + 1 = b.val)
    (σ : Equiv.Perm (Fin n)) (c : Fin n → Fin n) (hc : c a = c b)
    (l : List (Fin n)) (hl : l.Pairwise (· < ·)) (ha : a ∈ l) (hb : b ∈ l) :
    word v (σ * Equiv.swap a b) c l = word v σ c l := by
  induction l with
  | nil => simp at ha
  | cons i t ih =>
    obtain ⟨hi, ht⟩ := List.pairwise_cons.mp hl
    by_cases h : i = a
    · subst i
      have hne : b ≠ a := by omega
      have hmem := (List.mem_cons.mp hb).resolve_left hne
      cases t with
      | nil => simp at hmem
      | cons j r =>
        have haj := hi j List.mem_cons_self
        obtain ⟨hj, hr⟩ := List.pairwise_cons.mp ht
        have hjb : j = b := by
          rcases List.mem_cons.mp hmem with he | he
          · exact he.symm
          have ht' := hj b he
          omega
        subst j
        have he : word v (σ * Equiv.swap a b) c r = word v σ c r := by
          apply word_congr _ _ _ _ _ _ _ (fun _ _ => rfl)
          intro k hk
          have hka : k ≠ a := (hi k (List.mem_cons_of_mem _ hk)).ne'
          have hkb : k ≠ b := (hj k hk).ne'
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hka hkb]
        have hv : shift v a = shift v b + 1 := by
          unfold shift
          rw [← hab, Nat.cast_add, Nat.cast_one]
          ring
        rw [word_cons, word_cons, word_cons v σ, word_cons v σ, he,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, hc, hv, ← mul_assoc, ← mul_assoc, adj_factor]
    have hat := (List.mem_cons.mp ha).resolve_left (Ne.symm h)
    have hia := hi a hat
    have h' : i ≠ b := by omega
    rw [word_cons, word_cons, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h h',
      ih ht hat ((List.mem_cons.mp hb).resolve_left (Ne.symm h'))]

private def alt (F : Equiv.Perm (Fin n) → 𝒰) : 𝒰 :=
  ∑ σ, ((σ.sign : ℤ) : ℂ) • F σ

private lemma alt_zero (F : Equiv.Perm (Fin n) → 𝒰) (e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n))
    (he : ∀ σ, (e σ).sign = -σ.sign) (h : ∀ σ, F (e σ) = F σ) : alt F = 0 := by
  have hneg : alt F = -alt F := by
    unfold alt
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv e
    intro σ
    simp [h, he]
  have h2 : (2 : ℂ) • alt F = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma alt_rows (v : ℂ) (a b : Fin n) (h : a ≠ b) :
    alt (fun σ => word v (repl a b ∘ σ) id (List.finRange n)) = 0 := by
  apply alt_zero _ (Equiv.mulLeft (Equiv.swap a b))
  · intro σ
    change ((Equiv.swap a b) * σ).sign = _
    rw [map_mul, Equiv.Perm.sign_swap h, neg_mul, one_mul]
  intro σ
  apply word_congr _ _ _ _ _ _ _ (fun _ _ => rfl)
  intro i _
  change repl a b (Equiv.swap a b (σ i)) = repl a b (σ i)
  by_cases hi : σ i = a
  · rw [hi, Equiv.swap_apply_left]; simp [repl, h.symm]
  by_cases hj : σ i = b
  · rw [hj, Equiv.swap_apply_right]; simp [repl, h.symm]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

private lemma alt_cols (v : ℂ) (a b : Fin n) (hab : a.val + 1 = b.val)
    (c : Fin n → Fin n) (hc : c a = c b) :
    alt (fun σ => word v σ c (List.finRange n)) = 0 := by
  apply alt_zero _ (Equiv.mulRight (Equiv.swap a b))
  · intro σ
    change (σ * Equiv.swap a b).sign = _
    rw [map_mul, Equiv.Perm.sign_swap (show a ≠ b by omega), mul_neg, mul_one]
  intro σ
  exact adj_swap v a b hab σ c hc _ (List.sortedLT_finRange n).pairwise
    (List.mem_finRange _) (List.mem_finRange _)

private lemma comm_split (v : ℂ) (a b : Fin n) :
    E a b * det n v - det n v * E a b =
      alt (fun σ => word v (repl a b ∘ σ) id (List.finRange n)) -
        alt (fun σ => word v σ (repl b a) (List.finRange n)) := by
  unfold det alt
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, comm_word _ _ _ _ _ (List.nodup_finRange _),
    ite_eq_left (List.mem_finRange _), ite_eq_left (List.mem_finRange _), smul_sub]

private lemma comm_adjacent (v : ℂ) (a b : Fin n)
    (h : a.val + 1 = b.val ∨ b.val + 1 = a.val) : Commute (E a b) (det n v) := by
  have hn : a ≠ b := by omega
  have hc : repl b a a = repl b a b := by simp [repl, hn]
  apply sub_eq_zero.mp
  rw [comm_split, alt_rows v a b hn]
  rcases h with h | h
  · rw [alt_cols v a b h _ hc, sub_zero]
  · rw [alt_cols v b a h _ hc.symm, sub_zero]

private lemma comm_unit_det (v : ℂ) (d : ℕ) (a b : Fin n)
    (hd : a.val - b.val + (b.val - a.val) ≤ d) : Commute (E a b) (det n v) := by
  by_cases he : a = b
  · subst b
    have hi : repl a a = id := by funext x; simp [repl]
    apply sub_eq_zero.mp
    simp only [comm_split, hi, Function.id_comp, sub_self]
  by_cases h : a.val + 1 = b.val ∨ b.val + 1 = a.val
  · exact comm_adjacent _ _ _ h
  induction d generalizing a b with
  | zero => omega
  | succ d ih =>
    obtain ⟨c, h1, h2⟩ : ∃ c : Fin n, (a.val + 1 = c.val ∨ c.val + 1 = a.val) ∧
        c.val - b.val + (b.val - c.val) ≤ d := by
      by_cases hlt : a < b
      · exact ⟨⟨a.val + 1, by omega⟩, Or.inl rfl, by simp; omega⟩
      · exact ⟨⟨a.val - 1, by omega⟩, Or.inr (by simp; omega), by simp; omega⟩
    have hx := comm_adjacent v a c h1
    have hy : Commute (E c b) (det n v) := by
      by_cases h' : c.val + 1 = b.val ∨ b.val + 1 = c.val
      · exact comm_adjacent _ _ _ h'
      exact ih c b h2 (by omega) h'
    have hb := comm_unit a c c b
    rw [ite_eq_left rfl, ite_eq_right he, sub_zero] at hb
    rw [← hb]
    exact (hx.mul_left hy).sub_left (hy.mul_left hx)

private lemma comm_matrix (v : ℂ) (X : 𝔤) :
    ι X * det n v = det n v * ι X := by
  rw [matrix_eq_sum_single X]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : ι (single i j (X i j)) = X i j • E i j := by
    rw [E, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, smul_mul_assoc, mul_smul_comm, (comm_unit_det v n i j (by omega)).eq]

theorem central (n : ℕ) (v : ℂ) : det n v ∈ centerUniversalEnveloping (Fin n) := by
  apply Subalgebra.mem_center_iff.mpr
  intro x
  obtain ⟨t, rfl⟩ := (show Function.Surjective
    (UniversalEnvelopingAlgebra.mkAlgHom ℂ (Matrix (Fin n) (Fin n) ℂ))
    from RingCon.mkₐ_surjective _) x
  induction t using TensorAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes]; exact Algebra.commutes _ _
  | «ι» X => exact comm_matrix v X
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, ha, hb, mul_add]

end GlnChallenge.Draft.HC.Capelli
end
end
#print axioms GlnChallenge.Draft.HC.Capelli.central
