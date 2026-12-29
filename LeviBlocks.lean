module
public import RealParabolic
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Block coordinates for the real Levi subgroup

The two blocks use the original order on the first r and last s
coordinates. The embedding commutes with extension of scalars, including
the integral lattice embedding into the real group.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System

open Matrix Matrix.GeneralLinearGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {r s : ℕ} {R S : Type} [CommRing R] [CommRing S]

def blocksOver (a : GL (Fin r) R) (b : GL (Fin s) R) : GL (Fin (r+s)) R :=
  GeneralLinearGroup.mk'' (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks a.val 0 0 b.val)) (by
      rw [Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁]
      exact a.det.isUnit.mul b.det.isUnit)

theorem blocksOver_val (a : GL (Fin r) R) (b : GL (Fin s) R) :
    (blocksOver a b).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks a.val 0 0 b.val) := rfl

theorem blocksOver_mul (a a' : GL (Fin r) R) (b b' : GL (Fin s) R) :
    blocksOver (a * a') (b * b') = blocksOver a b * blocksOver a' b' := by
  apply Units.ext
  let e : Fin r ⊕ Fin s ≃ Fin (r+s) := finSumFinEquiv
  let E := Matrix.reindexRingEquiv R e
  change E (Matrix.fromBlocks (a.val * a'.val) 0 0 (b.val * b'.val)) =
    E (Matrix.fromBlocks a.val 0 0 b.val) * E (Matrix.fromBlocks a'.val 0 0 b'.val)
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]

theorem blocksOver_one (r s : ℕ) :
    blocksOver (1 : GL (Fin r) R) (1 : GL (Fin s) R) = 1 := by
  apply Units.ext
  let e : Fin r ⊕ Fin s ≃ Fin (r+s) := finSumFinEquiv
  change Matrix.reindexRingEquiv R e (Matrix.fromBlocks 1 0 0 1) = 1
  rw [Matrix.fromBlocks_one,map_one]

theorem blocksOver_inv (a : GL (Fin r) R) (b : GL (Fin s) R) :
    blocksOver a⁻¹ b⁻¹ = (blocksOver a b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← blocksOver_mul,inv_mul_cancel,inv_mul_cancel,blocksOver_one]

theorem map_blocksOver (f : R →+* S) (a : GL (Fin r) R) (b : GL (Fin s) R) :
    GeneralLinearGroup.map f (blocksOver a b) =
      blocksOver (GeneralLinearGroup.map f a) (GeneralLinearGroup.map f b) := by
  apply Units.ext
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
    ((Matrix.fromBlocks a.val 0 0 b.val).map f) =
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (a.val.map f) 0 0 (b.val.map f))
  rw [Matrix.fromBlocks_map]
  simp

theorem blocksOver_inj {a a' : GL (Fin r) R} {b b' : GL (Fin s) R} :
    blocksOver a b = blocksOver a' b' ↔ a = a' ∧ b = b' := by
  rw [Units.ext_iff,blocksOver_val,blocksOver_val,Equiv.apply_eq_iff_eq,Matrix.fromBlocks_inj]
  simp only [true_and,Units.ext_iff]

theorem blocksOver_exists {m : GL (Fin (r+s)) R}
    (hm : ∀ i j : Fin (r+s), ¬(i.val < r ↔ j.val < r) → m.val i j = 0) :
    ∃ a : GL (Fin r) R, ∃ b : GL (Fin s) R, m = blocksOver a b := by
  let A := m.val.submatrix (Fin.castAdd s) (Fin.castAdd s)
  let B := m.val.submatrix (Fin.natAdd r) (Fin.natAdd r)
  have e : m.val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A 0 0 B) := by
    ext i j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    rw [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    cases i <;> cases j
    · rfl
    · apply hm; simp
    · apply hm; simp
    · rfl
  have h : IsUnit (A.det * B.det) := by
    rw [← Matrix.det_fromBlocks_zero₂₁ A 0 B, ← Matrix.det_reindex_self finSumFinEquiv, ← e]
    exact m.det.isUnit
  obtain ⟨ha,hb⟩ := IsUnit.mul_iff.mp h
  exact ⟨GeneralLinearGroup.mk'' A ha,GeneralLinearGroup.mk'' B hb,Units.ext e⟩

def blocks (a : GL (Fin r) ℝ) (b : GL (Fin s) ℝ) : GL (Fin (r+s)) ℝ := blocksOver a b

theorem blocks_val (a : GL (Fin r) ℝ) (b : GL (Fin s) ℝ) :
    (blocks a b).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks a.val 0 0 b.val) := rfl

theorem blocks_levi (a : GL (Fin r) ℝ) (b : GL (Fin s) ℝ) : Levi r (blocks a b) := by
  intro i j hij
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rw [blocks_val,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases i <;> cases j
  · simp at hij
  · rfl
  · rfl
  · simp at hij

theorem levi_blocks {m : GL (Fin (r+s)) ℝ} (hm : Levi r m) :
    ∃ (a : GL (Fin r) ℝ) (b : GL (Fin s) ℝ), m = blocks a b :=
  blocksOver_exists hm

theorem blocks_mul (a a' : GL (Fin r) ℝ) (b b' : GL (Fin s) ℝ) :
    blocks (a * a') (b * b') = blocks a b * blocks a' b' := blocksOver_mul ..

theorem blocks_one (r s : ℕ) :
    blocks (1 : GL (Fin r) ℝ) (1 : GL (Fin s) ℝ) = 1 := blocksOver_one ..

theorem blocks_inv (a : GL (Fin r) ℝ) (b : GL (Fin s) ℝ) :
    blocks a⁻¹ b⁻¹ = (blocks a b)⁻¹ := blocksOver_inv ..

theorem blocks_inj {a a' : GL (Fin r) ℝ} {b b' : GL (Fin s) ℝ} :
    blocks a b = blocks a' b' ↔ a = a' ∧ b = b' := blocksOver_inj

theorem blocks_det (a : GL (Fin r) ℝ) (b : GL (Fin s) ℝ) :
    (blocks a b).val.det = a.val.det * b.val.det := by
  rw [blocks_val,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁]

theorem map_blocks_int (a : GL (Fin r) ℤ) (b : GL (Fin s) ℤ) :
    GeneralLinearGroup.map (Int.castRingHom ℝ) (blocksOver a b) =
      blocks (GeneralLinearGroup.map (Int.castRingHom ℝ) a)
        (GeneralLinearGroup.map (Int.castRingHom ℝ) b) :=
  map_blocksOver _ a b

theorem levi_blocks_int {m : GL (Fin (r+s)) ℤ}
    (hm : Levi r (GeneralLinearGroup.map (Int.castRingHom ℝ) m)) :
    ∃ (a : GL (Fin r) ℤ) (b : GL (Fin s) ℤ), m = blocksOver a b := by
  apply blocksOver_exists
  intro i j h
  exact Int.cast_eq_zero.mp (show (m.val i j : ℝ) = 0 from hm i j h)

end GlnChallenge.Draft.JointCenter.System
end
end

#print axioms GlnChallenge.Draft.JointCenter.System.levi_blocks
#print axioms GlnChallenge.Draft.JointCenter.System.levi_blocks_int
