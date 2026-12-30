import Proof.LocalLattice
import Proof.ResidueCells

/-!
# Triangular representatives for residue graphs

Lift the free entries in a reduced basis arbitrarily to the valuation
ring. The resulting off-diagonal matrix squares to zero, so adding the
identity gives an invertible upper triangular matrix over that ring.
-/

noncomputable section
namespace GlnChallenge.Draft.Lattice

open Matrix
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem lift {n : ℕ} {F k : Type} [Field F] [Field k] {R : Subring F} {r : R →+* k}
    (hr : Function.Surjective r) (J : Finset (Fin n)) (a : Residue.Slots J → k) (z : Fˣ) :
    ∃ g : GL (Fin n) R, plane J (GeneralLinearGroup.map r g) = Residue.graph a ∧
      (inc R g * d J z).val.BlockTriangular id ∧
      ∀ j, (inc R g * d J z).val j j = if j ∈ J then z.val else 1 := by
  choose b hb using fun s => hr (a s)
  let X : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
    if h : i ∈ J ∧ j ∉ J ∧ i < j then b ⟨(i,j),h⟩ else 0
  have vanish (i j : Fin n) (hf : ¬ (i ∈ J ∧ j ∉ J ∧ i < j)) : X i j = 0 := by
    simp [X,hf]
  have sq : X * X = 0 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t ∈ J
    · rw [vanish i t (fun h => h.2.1 ht), zero_mul]
    · rw [vanish t j (fun h => ht h.1), mul_zero]
  let g : GL (Fin n) R :=
    ⟨1+X,1-X,
      by rw [mul_sub, mul_one, add_mul, one_mul, sq, add_zero, add_sub_cancel_right],
      by rw [sub_mul, one_mul, mul_add, mul_one, sq, add_zero, add_sub_cancel_right]⟩
  have diagonalForm (i j : Fin n) :
      (inc R g * d J z).val i j = (↑((1 + X) i j) : F) * (if j ∈ J then z.val else 1) := by
    rw [Units.val_mul]
    exact Matrix.mul_diagonal (fun j => if j ∈ J then z.val else 1) (inc R g).val i j
  refine ⟨g,?_,?_,?_⟩
  · ext x
    rw [mem, Residue.mem_graph, ← map_inv]
    have hX (i j : Fin n) : r (X i j) = Residue.entry a i j := by
      simp only [X, Matrix.of_apply, Residue.entry]
      split <;> simp [hb]
    let Y : Matrix (Fin n) (Fin n) k := Matrix.of (Residue.entry a)
    have hY : (GeneralLinearGroup.map r g⁻¹).val = 1 - Y := by
      apply Matrix.ext
      intro i j
      change r ((1-X) i j) = _
      rw [Matrix.sub_apply, map_sub, hX]
      simp [Y, Matrix.one_apply]
    rw [hY, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, sub_eq_zero]
    rfl
  · intro i j h
    change j < i at h
    rw [diagonalForm, Matrix.add_apply, vanish i j (fun he => (not_lt_of_gt h) he.2.2)]
    simp [ne_of_gt h]
  · intro j
    rw [diagonalForm, Matrix.add_apply, vanish j j (fun he => (lt_irrefl _) he.2.2)]
    simp

end GlnChallenge.Draft.Lattice
