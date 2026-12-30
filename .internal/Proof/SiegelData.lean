module
public import Proof.CuspSampling
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Siegel sets and the rectangular unipotent radicals -/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.Sampling
open Matrix Matrix.GeneralLinearGroup Filter
open scoped Classical Matrix.Norms.Frobenius Topology Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E]
local notation "G" => GL (Fin n) ℝ
local notation "V" => smoothGL (Fin n)

/-- Diagonal subgroup in logarithmic coordinates. -/
def diagExp (a : Fin n → ℝ) : G :=
  ⟨Matrix.diagonal (fun i => Real.exp (a i)), Matrix.diagonal (fun i => Real.exp (-(a i))),
   by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext i; simp [← Real.exp_add],
   by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext i; simp [← Real.exp_add]⟩

/-- The unipotent radical for the split after the first r coordinates. -/
def Radical (r : ℕ) (v : G) := ∀ i j : Fin n, ¬ (i.val < r ∧ r ≤ j.val) →
  v.val i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j

/-- Reduction to finitely or compactly many Siegel sets, allowing a common
scalar transformation law to account for a noncompact centre. -/
def SiegelCover (F : E →ₗ[ℂ] (ι → V)) (w : G → ℝ) (P : Set G) : Prop :=
  ∃ (B H : Set G) (b : ℝ), IsCompact B ∧ IsCompact H ∧
    ∀ y : G, ∃ p ∈ P, ∃ u ∈ B, ∃ k ∈ H, ∃ a : Fin n → ℝ,
      u.val.BlockTriangular id ∧ (∑ i, a i) = 0 ∧ (∀ i j, i < j → a j ≤ a i + b) ∧
      ∃ c : ℂ, 0 < ‖c‖ ∧ w (p * (u * diagExp a * k)) ≤ ‖c‖ * w y ∧
        ∀ e i h, (F e i).val (p * (u * diagExp a * k) * h) = c * (F e i).val (y * h)

/-- Control by oscillation on a bounded part of each translated radical.
Averages vanishing over a bounded fundamental domain imply this condition. -/
def RadicalCancellation (F : E →ₗ[ℂ] (ι → V)) (P : Set G) : Prop :=
  ∃ N : Set G, IsCompact N ∧ ∀ p ∈ P, ∀ r : ℕ, 0 < r → r < n →
    ∀ e i y D, 0 ≤ D →
    (∀ v ∈ N, Radical r v → ‖(F e i).val (p * (v*y)) - (F e i).val (p*y)‖ ≤ D) →
    ‖(F e i).val (p*y)‖ ≤ D

end GlnChallenge.Draft.JointCenter.Sampling
end
end
