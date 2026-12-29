module
public import SiegelData
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Parabolic decomposition on real GL

Apply Gram–Schmidt in reverse row order, then split the upper
triangular factor into a rectangular unipotent and a block diagonal.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup InnerProductSpace Sampling
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "G" => GL (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ

/-- The diagonal blocks are unrestricted and both off-diagonal blocks vanish. -/
def Levi (r : ℕ) (g : G) : Prop :=
  ∀ i j : Fin n, ¬(i.val < r ↔ j.val < r) → g.val i j = 0

theorem upper_compact (g : G) :
    ∃ u : G, u.val.BlockTriangular id ∧ ∃ k ∈ orthogonalSubgroup (Fin n), g = u * k := by
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (g.val i.rev)
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  let b := gramSchmidtOrthonormalBasis h f
  let Q := Matrix.of fun (i : Fin n) j => b i.rev j
  have hQ : Q * Qᵀ = 1 := by
    ext i j
    have he := b.inner_eq_ite j.rev i.rev
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Fin.rev_inj] at he
    rw [Matrix.one_apply]
    refine he.trans ?_
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  let k : G := ⟨Q,Qᵀ,hQ,mul_eq_one_comm.mp hQ⟩
  refine ⟨g * k⁻¹,?_,k,mem_orthogonalSubgroup_iff_mul_transpose.mpr hQ,
    (inv_mul_cancel_right g k).symm⟩
  intro i j hij
  change j < i at hij
  have he := gramSchmidtOrthonormalBasis_inv_triangular h f (Fin.rev_lt_rev.mpr hij)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at he
  have hr : (f i.rev).ofLp = g.val i := by simp [f]
  rw [hr] at he
  exact he

theorem split_upper (r : ℕ) (u : G) (h : u.val.BlockTriangular id) :
    ∃ v : G, Radical r v ∧ ∃ m : G, Levi r m ∧ u = v * m := by
  let W := Matrix.of fun i j : Fin n => if i.val < r ∧ r ≤ j.val then u.val i j else 0
  let X := W * u⁻¹.val
  have hi : u⁻¹.val.BlockTriangular id := by
    let := Units.invertible u
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular h
  have hx (i j : Fin n) (hij : ¬(i.val < r ∧ r ≤ j.val)) : X i j = 0 := by
    rw [show X = W * u⁻¹.val from rfl, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp only [W,Matrix.of_apply]
    split
    · rw [hi (show id j < id k from show j.val < k.val by omega),mul_zero]
    · rw [zero_mul]
  have hs : X * X = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val < r
    · rw [hx i k (by omega),zero_mul]
    · rw [hx k j (by omega),mul_zero]
  let v : G := ⟨1+X,1-X,by rw [add_mul,one_mul,mul_sub,mul_one,hs,sub_zero,sub_add_cancel],
    by rw [sub_mul,one_mul,mul_add,mul_one,hs,add_zero,add_sub_cancel_right]⟩
  refine ⟨v,?_,v⁻¹ * u,?_,(mul_inv_cancel_left _ _).symm⟩
  · intro i j hij
    change (1 + X) i j = _
    rw [Matrix.add_apply,hx i j hij,add_zero]
  intro i j hij
  change ((1-X)*u.val) i j = 0
  have he : X * u.val = W := by rw [show X = W * u⁻¹.val from rfl, mul_assoc, Units.inv_mul, mul_one]
  rw [sub_mul,one_mul,he,Matrix.sub_apply]
  simp only [W, Matrix.of_apply]
  split
  · exact sub_self _
  · rw [sub_zero]
    exact h (show j.val < i.val by omega)

theorem parabolic (r : ℕ) (g : G) :
    ∃ v : G, Radical r v ∧ ∃ m : G, Levi r m ∧
      ∃ k ∈ orthogonalSubgroup (Fin n), g = v * (m * k) := by
  obtain ⟨u,hu,k,hk,rfl⟩ := upper_compact g
  obtain ⟨v,hv,m,hm,rfl⟩ := split_upper r u hu
  exact ⟨v,hv,m,hm,k,hk,mul_assoc ..⟩

end GlnChallenge.Draft.JointCenter.System
end
end -- section

#print axioms GlnChallenge.Draft.JointCenter.System.parabolic
