module
public import SiegelShortest
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Integral row reduction in the sup norm

In each dimension take a shortest possible last row among the unimodular
translates of the input, and move a coordinate of greatest absolute value
to the last position. Divide this row by its length d and keep the result
in the bounded right factor. Its final entry is now either 1 or −1.

Eliminating the last column leaves a smaller invertible matrix. After
reducing that matrix by induction, round the last column modulo d. The
last row still has minimal length. Comparing it with the penultimate row
then gives d ≤ twice the previous pivot. This proves a uniform bound for
the ratios of later to earlier pivots. Undo the coordinate permutation in
the right factor, which still has absolute determinant 1 and entries
of absolute value at most 1.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Rough
variable {n : ℕ}
local notation "Q" => RingHom.mapMatrix (Int.castRingHom ℝ)

section Blocks
variable {R : Type} [CommRing R]

/-- Upper triangular block extension with a one-dimensional last block. -/
private def up (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (d : R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of (Fin.snoc (α := fun _ => Fin (n+1) → R)
    (fun i => Fin.snoc (α := fun _ => R) (A i) (v i)) (Fin.snoc (α := fun _ => R) 0 d))

/-- Extend a square matrix by a prescribed last row and a zero last
column above the diagonal. -/
private def down (A : Matrix (Fin n) (Fin n) R) (r : Fin (n+1) → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of (Fin.snoc (α := fun _ => Fin (n+1) → R)
    (fun i => Fin.snoc (α := fun _ => R) (A i) 0) r)

variable (A B : Matrix (Fin n) (Fin n) R) (v w : Fin n → R) (d : R) (r : Fin (n+1) → R)

private lemma detUp : (up A v d).det = d * A.det := by
  have he : (up A v d).submatrix Fin.castSucc Fin.castSucc = A := by
    ext i j
    simp [up]
  rw [Matrix.det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc]
  have e : (-1 : R) ^ (n+n) = 1 := by rw [← two_mul,pow_mul]; simp
  simp [up, Fin.succAbove_last, e] at he ⊢
  rw [he]

private lemma detDown : (down A r).det = r (Fin.last n) * A.det := by
  have he : (down A r).submatrix Fin.castSucc Fin.castSucc = A := by
    ext i j
    simp [down]
  rw [Matrix.det_succ_column _ (Fin.last n), Fin.sum_univ_castSucc]
  have e : (-1 : R) ^ (n+n) = 1 := by rw [← two_mul,pow_mul]; simp
  simp [down, Fin.succAbove_last, e] at he ⊢
  rw [he]

private lemma upMul :
    up A v 1 * up B w d = up (A * B) (fun i => (A *ᵥ w) i + v i * d) d := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [up,Matrix.mul_apply,mulVec,dotProduct]

private lemma prodTop (i j : Fin n) :
    (up A v d * down B r) i.castSucc j.castSucc = (A * B) i j + v i * r j.castSucc := by
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
  simp [up,down,Matrix.mul_apply]

private lemma prodRight (i : Fin n) :
    (up A v d * down B r) i.castSucc (Fin.last n) = v i * r (Fin.last n) := by
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
  simp [up,down]

private lemma prodLast (j : Fin (n+1)) :
    (up A v d * down B r) (Fin.last n) j = d * r j := by
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
  simp [up,down]

private lemma combine :
    up (A * B) v d * down 1 r = up A v d * down B r := by
  apply Matrix.ext
  intro i j
  cases i using Fin.lastCases
  · rw [prodLast,prodLast]
  cases j using Fin.lastCases
  · rw [prodRight,prodRight]
  · rw [prodTop,prodTop,Matrix.mul_one]

end Blocks

/-- Split off the last row after the largest coordinate has been
permuted to its last position. -/
private lemma factor (y : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hy : y.det ≠ 0) {d : ℝ}
    (hd : 0 < d) (he : |y (Fin.last n) (Fin.last n)| = d) (hb : ∀ j, |y (Fin.last n) j| ≤ d) :
    ∃ (W : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (r : Fin (n+1) → ℝ),
      y = up W v d * down 1 r ∧ W.det ≠ 0 ∧ |r (Fin.last n)| = 1 ∧ ∀ j, |r j| ≤ 1 := by
  let r := fun j => y (Fin.last n) j / d
  have h1 : |r (Fin.last n)| = 1 := by
    unfold r
    rw [abs_div,he,abs_of_pos hd,div_self hd.ne']
  have h0 : r (Fin.last n) ≠ 0 := abs_pos.mp (zero_lt_one.trans_eq h1.symm)
  let v := fun i : Fin n => y i.castSucc (Fin.last n) / r (Fin.last n)
  let W := Matrix.of fun i j : Fin n => y i.castSucc j.castSucc - v i * r j.castSucc
  have e : y = up W v d * down 1 r := by
    apply Matrix.ext
    intro i j
    cases i using Fin.lastCases
    · rw [prodLast]
      exact (mul_div_cancel₀ _ hd.ne').symm
    cases j using Fin.lastCases
    · rw [prodRight]
      exact (div_mul_cancel₀ _ h0).symm
    · rw [prodTop,Matrix.mul_one]
      simp [W]
  refine ⟨W,v,r,e,?_,h1,fun j => ?_⟩
  · rw [e,Matrix.det_mul,detUp] at hy
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hy)
  · unfold r
    rw [abs_div,abs_of_pos hd]
    exact (div_le_one₀ hd).mpr (hb j)

private lemma roundVec (v : Fin n → ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ a : Fin n → ℤ, ∀ i, |v i + a i * d| ≤ d / 2 := by
  refine ⟨fun i => -round (v i / d), fun i => ?_⟩
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (v i/d)) (abs_nonneg d)
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hd.ne',abs_of_pos hd] at h
  simp only [Int.cast_neg,neg_mul,← sub_eq_add_neg]
  exact h.trans_eq (by ring)

private lemma castUp (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    Q (up A v 1) = up (Q A) (fun i => (v i : ℝ)) 1 := by
  apply Matrix.ext
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [up,RingHom.mapMatrix_apply]

/-- Lift a smaller unimodular operation, then round away the last column
by adding integral multiples of the final row. -/
private lemma extend (W T H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (r : Fin (n+1) → ℝ)
    {d : ℝ} (hd : 0 < d) (γ : GL (Fin n) ℤ) (he : Q γ.val * W = T * H) :
    ∃ (β : GL (Fin (n+1)) ℤ) (z : Fin n → ℝ),
      Q β.val * (up W v d * down 1 r) = up T z d * down H r ∧ ∀ i, |z i| ≤ d/2 := by
  let b := (Q γ.val) *ᵥ v
  obtain ⟨a,ha⟩ := roundVec b hd
  have hu : IsUnit (up γ.val a 1) := by
    rw [Matrix.isUnit_iff_isUnit_det,detUp,one_mul]
    exact (Matrix.isUnit_iff_isUnit_det _).mp γ.isUnit
  refine ⟨hu.unit, fun i => b i + (a i : ℝ) * d,?_,ha⟩
  rw [hu.unit_spec,castUp,← Matrix.mul_assoc,upMul,he,combine]

private lemma bounded (H : Matrix (Fin n) (Fin n) ℝ) (r : Fin (n+1) → ℝ)
    (hH : |H.det| = 1) (hH' : ∀ i j, |H i j| ≤ 1) (hr : |r (Fin.last n)| = 1)
    (hr' : ∀ j, |r j| ≤ 1) :
    |(down H r).det| = 1 ∧ ∀ i j, |down H r i j| ≤ 1 := by
  refine ⟨by rw [detDown,abs_mul,hr,hH,one_mul],fun i j => ?_⟩
  cases i using Fin.lastCases
  · simpa only [down,Matrix.of_apply,Fin.snoc_last] using hr' j
  cases j using Fin.lastCases <;> simp [down,hH']

/-- On the previous last row, triangularity leaves only the last
diagonal pivot. -/
private lemma rowBound (T H : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (hk : ∀ i, i ≤ k)
    (ht : T.BlockTriangular id) (hp : 0 < T k k) (hh : ∀ i j, |H i j| ≤ 1)
    (j : Fin n) : |(T * H) k j| ≤ T k k := by
  rw [Matrix.mul_apply,Finset.sum_eq_single k,abs_mul,abs_of_pos hp]
  · exact mul_le_of_le_one_right hp.le (hh k j)
  · intro i _ hi
    rw [ht (show id i < id k from lt_of_le_of_ne (hk i) hi),zero_mul]
  · simp

private def shape (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  T.BlockTriangular id ∧ (∀ i, 0 < T i i) ∧
  (∀ i j, i < j → |T i j| ≤ T j j / 2) ∧
  ∀ i j, i ≤ j → T j j ≤ (2 : ℝ)^n * T i i

private def reduced (x : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (γ : GL (Fin n) ℤ) (T H : Matrix (Fin n) (Fin n) ℝ), Q γ.val * x = T * H ∧
    shape T ∧ |H.det| = 1 ∧ ∀ i j, |H i j| ≤ 1

/-- By minimality, the previous row has sup norm at least d.
The rounded coefficient contributes at most d/2, leaving a lower bound
d/2 on the previous pivot. -/
private lemma nextBound (T H : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) (r : Fin (n+1) → ℝ)
    {d : ℝ} (hd : 0 < d) (hs : shape T) (hh : ∀ i j, |H i j| ≤ 1)
    (hz : ∀ i, |z i| ≤ d/2) (hr : ∀ j, |r j| ≤ 1)
    (hmin : ∀ i, ∃ j, d ≤ |(up T z d * down H r) i j|) (i : Fin n) :
    d ≤ (2 : ℝ)^(n+1) * T i i := by
  let k : Fin n := ⟨n-1,by have := i.isLt; omega⟩
  have hk (j : Fin n) : j ≤ k := by change j.val ≤ n-1; omega
  obtain ⟨j,hj⟩ := hmin k.castSucc
  have hv (j) : |z k * r j| ≤ d/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hr j)).trans (hz k)
  have h : d ≤ 2 * T k k := by
    cases j using Fin.lastCases with
    | last =>
      rw [prodRight] at hj
      linarith [hv (Fin.last n)]
    | cast j =>
      rw [prodTop] at hj
      have hle := rowBound T H k hk hs.1 (hs.2.1 k) hh j
      have hx := hj.trans ((abs_add_le _ _).trans (add_le_add hle (hv j.castSucc)))
      linarith
  rw [pow_succ',mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (hs.2.2.2 i k (hk i)) (by norm_num))

private lemma shapeUp (T : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) {d : ℝ} (hd : 0 < d)
    (hs : shape T) (hz : ∀ i, |z i| ≤ d/2)
    (hb : ∀ i, d ≤ (2 : ℝ)^(n+1) * T i i) : shape (up T z d) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    change j < i at hij
    cases j using Fin.lastCases
    · exact ((Fin.le_last _).not_gt hij).elim
    cases i using Fin.lastCases
    · simp [up]
    · simpa only [up,Matrix.of_apply,Fin.snoc_castSucc] using
        hs.1 (Fin.castSucc_lt_castSucc_iff.mp hij)
  · intro i
    cases i using Fin.lastCases <;> simp [up,hd,hs.2.1]
  · intro i j hij
    cases i using Fin.lastCases
    · exact ((Fin.le_last _).not_gt hij).elim
    cases j using Fin.lastCases
    · simp [up,hz]
    · simpa only [up,Matrix.of_apply,Fin.snoc_castSucc] using
        hs.2.2.1 _ _ (Fin.castSucc_lt_castSucc_iff.mp hij)
  · intro i j hij
    cases j using Fin.lastCases with
    | last =>
      cases i using Fin.lastCases with
      | last =>
        simp only [up,Matrix.of_apply,Fin.snoc_last]
        exact le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num))
      | cast i => simpa only [up,Matrix.of_apply,Fin.snoc_castSucc,Fin.snoc_last] using hb i
    | cast j =>
      cases i using Fin.lastCases with
      | last => exact ((Fin.castSucc_lt_last j).not_ge hij).elim
      | cast i =>
        simp only [up,Matrix.of_apply,Fin.snoc_castSucc]
        exact (hs.2.2.2 _ _ (Fin.castSucc_le_castSucc_iff.mp hij)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
            (hs.2.1 i).le)

private lemma step (ih : ∀ x : Matrix (Fin n) (Fin n) ℝ, x.det ≠ 0 → reduced x)
    (y : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hy : y.det ≠ 0) (hd : 0 < |y (Fin.last n) (Fin.last n)|)
    (hb : ∀ j, |y (Fin.last n) j| ≤ |y (Fin.last n) (Fin.last n)|)
    (hmin : ∀ β : GL (Fin (n+1)) ℤ, ∀ i, ∃ j, |y (Fin.last n) (Fin.last n)| ≤ |(Q β.val * y) i j|) :
    reduced y := by
  let d := |y (Fin.last n) (Fin.last n)|
  obtain ⟨W,v,r,he,hw,h1,hr⟩ := factor y hy hd rfl hb
  obtain ⟨γ,T,H,hγ,hs,hh,hh'⟩ := ih W hw
  obtain ⟨β,z,hβ,hz⟩ := extend W T H v r hd γ hγ
  have e : Q β.val * y = up T z d * down H r := by rw [he,hβ]
  have h := hmin β
  rw [e] at h
  exact ⟨β,_,_,e,shapeUp T z hd hs hz (nextBound T H z r hd hs hh' hz hr h),
    bounded H r hh hh' h1 hr⟩

private lemma absCols (A : Matrix (Fin n) (Fin n) ℝ) (τ : Equiv.Perm (Fin n)) :
    |(A.submatrix id τ).det| = |A.det| := by
  rw [Matrix.det_permute',abs_mul,abs_unit_intCast,one_mul]

private lemma nonzero (x : Matrix (Fin n) (Fin n) ℝ) (hx : x.det ≠ 0) (γ : GL (Fin n) ℤ)
    (τ : Equiv.Perm (Fin n)) : ((Q γ.val * x).submatrix id τ).det ≠ 0 := by
  apply abs_pos.mp
  rw [absCols,Matrix.det_mul]
  exact abs_pos.mpr (mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp
    (γ.isUnit.map Q)).ne_zero hx)

private lemma cols (A B : Matrix (Fin n) (Fin n) ℝ) (τ : Equiv.Perm (Fin n)) :
    (A * B).submatrix id τ = A * B.submatrix id τ := by
  rw [Matrix.submatrix_mul A B id id τ Function.bijective_id, Matrix.submatrix_id_id]

private lemma undo (x : Matrix (Fin n) (Fin n) ℝ) (γ : GL (Fin n) ℤ) (τ : Equiv.Perm (Fin n))
    (h : reduced ((Q γ.val * x).submatrix id τ)) : reduced x := by
  obtain ⟨β,T,H,e,hs,hh,hb⟩ := h
  refine ⟨β * γ,T,H.submatrix id τ.symm,?_,hs,(absCols _ _).trans hh,
    fun i j => hb i (τ.symm j)⟩
  rw [Units.val_mul,map_mul,Matrix.mul_assoc,← cols,← e,cols,Matrix.submatrix_submatrix]
  simp

private theorem solve (x : Matrix (Fin n) (Fin n) ℝ) (hx : x.det ≠ 0) : reduced x := by
  induction n with
  | zero =>
    refine ⟨1,1,1,Subsingleton.elim _ _,⟨?_,?_,?_,?_⟩,?_,?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · simp
    · intro i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨γ,τ,hd,hb,hmin⟩ := shortest x hx
    exact undo x γ τ (step ih _ (nonzero x hx γ τ) hd hb hmin)

end Rough

/-- Unimodular reduction with a bounded right factor. The upper
triangular matrix has positive diagonal, size-reduced columns and
a uniform comparison of all later pivots with any earlier one. -/
theorem rough {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) (hx : x.det ≠ 0) :
    ∃ (γ : GL (Fin n) ℤ) (T H : Matrix (Fin n) (Fin n) ℝ),
      (Int.castRingHom ℝ).mapMatrix γ.val * x = T * H ∧
      T.BlockTriangular id ∧ (∀ i, 0 < T i i) ∧
      (∀ i j, i < j → |T i j| ≤ T j j / 2) ∧
      (∀ i j, i ≤ j → T j j ≤ (2 : ℝ)^n * T i i) ∧
      |H.det| = 1 ∧ ∀ i j, |H i j| ≤ 1 := by
  obtain ⟨γ,T,H,e,⟨ht,hp,hs,hb⟩,hh,h⟩ := Rough.solve x hx
  exact ⟨γ,T,H,e,ht,hp,hs,hb,hh,h⟩

end GlnChallenge.Draft.JointCenter.System
end
end
#print axioms GlnChallenge.Draft.JointCenter.System.rough
