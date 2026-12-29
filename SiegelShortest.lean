module
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.Instances.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FunProp

/-! # A shortest row for unimodular reduction

The possible bottom rows of an integral change of basis form a closed
subset of the integral lattice. After applying any invertible real
matrix, the image is still closed and hence admits a nearest point to
zero in the sup norm. Permutation matrices give the same lower bound
for every other row.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System.Rough
open Matrix Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "R" => Matrix I I ℝ
local notation "Z" => GL I ℤ
local notation "castₘ" => RingHom.mapMatrix (Int.castRingHom ℝ)

/-- Multiplying possible integral bottom rows by x gives a closed subset:
the inverse linear map takes it back to a subset of the integral lattice. -/
private lemma closed_rows (x : R) (hx : x.det ≠ 0) :
    IsClosed (Set.range (fun γ : Z => (castₘ γ.val * x) (Fin.last n))) := by
  let c := Pi.map (fun _ : I => ((↑) : ℤ → ℝ))
  have hc : IsClosedEmbedding c := IsClosedEmbedding.piMap (fun _ : I => Real.isClosedEmbedding_intCast)
  let S := Set.range (fun γ : Z => γ.val (Fin.last n))
  have hS := hc.isClosedMap S (isClosed_discrete _)
  have hu := isUnit_iff_ne_zero.mpr hx
  have he : Set.range (fun γ : Z => (castₘ γ.val * x) (Fin.last n)) =
      (fun v : I → ℝ => v ᵥ* x⁻¹) ⁻¹' (c '' S) := by
    ext v
    constructor
    · rintro ⟨γ,rfl⟩
      refine ⟨_,⟨γ,rfl⟩,?_⟩
      change c (γ.val (Fin.last n)) = c (γ.val (Fin.last n)) ᵥ* x ᵥ* x⁻¹
      rw [vecMul_vecMul, mul_nonsing_inv _ hu, vecMul_one]
    · rintro ⟨_,⟨γ,rfl⟩,h⟩
      refine ⟨γ,?_⟩
      change c (γ.val (Fin.last n)) = v ᵥ* x⁻¹ at h
      change c (γ.val (Fin.last n)) ᵥ* x = v
      rw [h,vecMul_vecMul,nonsing_inv_mul _ hu,vecMul_one]
  rw [he]
  exact hS.preimage (continuous_id.matrix_vecMul continuous_const)

private lemma min_row (x : R) (hx : x.det ≠ 0) :
    ∃ γ : Z, ∀ δ : Z, ∀ i, ‖(castₘ γ.val * x) (Fin.last n)‖ ≤ ‖(castₘ δ.val * x) i‖ := by
  obtain ⟨_,⟨γ,rfl⟩,hg⟩ := (closed_rows x hx).exists_infDist_eq_dist
    (Set.range_nonempty _) 0
  refine ⟨γ,fun δ i => ?_⟩
  let σ := Equiv.swap (Fin.last n) i
  have hσ : IsUnit (δ.val.submatrix σ id).det := by
    rw [det_permute,Int.cast_id]
    exact (Equiv.Perm.sign σ).isUnit.mul ((isUnit_iff_isUnit_det _).mp δ.isUnit)
  let θ := GeneralLinearGroup.mk'' _ hσ
  have hrow : (castₘ θ.val * x) (Fin.last n) = (castₘ δ.val * x) i := by
    change ((castₘ δ.val).submatrix σ id * x) (Fin.last n) = _
    have he := submatrix_mul (castₘ δ.val) x σ id id Function.bijective_id
    rw [submatrix_id_id] at he
    rw [← he]
    change (castₘ δ.val * x) (σ (Fin.last n)) = _
    rw [show σ (Fin.last n) = i from Equiv.swap_apply_left _ _]
  rw [← dist_zero_left,← dist_zero_left ((castₘ δ.val * x) i),← hg]
  exact Metric.infDist_le_dist_of_mem ⟨θ,hrow⟩

private lemma attain (v : I → ℝ) : ∃ j, ‖v‖ = |v j| := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun t => |v t|) Finset.univ_nonempty
  refine ⟨j, le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_) ?_⟩
  · rw [Real.norm_eq_abs]
    exact hj i (Finset.mem_univ _)
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _

/-- Place a shortest primitive row last, with its largest coordinate
last. This gives a lower bound on the size of every integral basis row
after any subsequent unimodular row operations. -/
theorem shortest {n : ℕ} (x : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hx : x.det ≠ 0) :
    ∃ (γ : GL (Fin (n+1)) ℤ) (τ : Equiv.Perm (Fin (n+1))),
      let y := ((Int.castRingHom ℝ).mapMatrix γ.val * x).submatrix id τ
      0 < |y (Fin.last n) (Fin.last n)| ∧
      (∀ j, |y (Fin.last n) j| ≤ |y (Fin.last n) (Fin.last n)|) ∧
      ∀ β : GL (Fin (n+1)) ℤ, ∀ i, ∃ j,
        |y (Fin.last n) (Fin.last n)| ≤ |((Int.castRingHom ℝ).mapMatrix β.val * y) i j| := by
  obtain ⟨γ,hmin⟩ := min_row x hx
  let z := castₘ γ.val * x
  obtain ⟨j,hj⟩ := attain (z (Fin.last n))
  let τ := Equiv.swap (Fin.last n) j
  have ht : τ (Fin.last n) = j := Equiv.swap_apply_left _ _
  refine ⟨γ,τ,?_⟩
  change 0 < |z (Fin.last n) (τ (Fin.last n))| ∧ _
  rw [ht,← hj]
  constructor
  · have hz : z.det ≠ 0 := by
      unfold z
      rw [det_mul]
      exact mul_ne_zero (GeneralLinearGroup.map (Int.castRingHom ℝ) γ).det_ne_zero hx
    exact norm_pos_iff.mpr ((linearIndependent_rows_of_det_ne_zero hz).ne_zero _)
  constructor
  · intro i
    change |z (Fin.last n) (τ i)| ≤ |z (Fin.last n) (τ (Fin.last n))|
    rw [ht,← hj,← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  · intro β i
    obtain ⟨k,hk⟩ := attain ((castₘ (β*γ).val * x) i)
    refine ⟨τ.symm k,?_⟩
    change |z (Fin.last n) (τ (Fin.last n))| ≤ |(castₘ β.val * z.submatrix id τ) i (τ.symm k)|
    have he := submatrix_mul (castₘ β.val) z id id τ Function.bijective_id
    rw [submatrix_id_id] at he
    rw [ht,← hj,← he,submatrix_apply,id_eq,Equiv.apply_symm_apply]
    refine (hmin (β*γ) i).trans ?_
    rw [hk,Units.val_mul,map_mul,mul_assoc]

end GlnChallenge.Draft.JointCenter.System.Rough
end
end

#print axioms GlnChallenge.Draft.JointCenter.System.Rough.shortest
