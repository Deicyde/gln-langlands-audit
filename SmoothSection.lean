module
public import MixedReal

/-! # Restricting a mixed-space smooth function to the real place -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational
open Matrix Matrix.GeneralLinearGroup NumberField
open scoped Classical Matrix.Norms.Frobenius ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "A" => mixedEmbedding.mixedSpace ℚ
local notation "G" => GL (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "H" => GL (Fin n) A

def liftReal : G →* H := GeneralLinearGroup.map (algebraMap ℝ A)

lemma mixed_lift (g : G) : mixedGL (liftReal g) = g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change evalMixed (algebraMap ℝ A (g.val i j)) = g.val i j
  rfl

private def liftM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → Fin n → A) where
  toFun X := (algebraMap ℝ A).mapMatrix X
  map_add' _ _ := by rw [map_add]
  map_smul' c X := by
    funext i j
    change algebraMap ℝ A (c * X i j) = c • algebraMap ℝ A (X i j)
    rw [map_mul, Algebra.smul_def]

theorem smooth_section (f : G → ℂ) (Φ : (Fin n → Fin n → A) → ℂ)
    (h : ContDiffOn ℝ ∞ Φ {x | IsUnit (Matrix.of x).det})
    (he : ∀ g, Φ (liftReal g).val = f g) : IsSmoothOnGL f := by
  refine ⟨fun X => Φ (liftM n X), ?_, he⟩
  have hc : ContDiff ℝ ∞ (liftM n) := (liftM n).toContinuousLinearMap.contDiff
  apply h.comp hc.contDiffOn
  intro X hX
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    ((show IsUnit X from hX).map (algebraMap ℝ A).mapMatrix)

end GlnChallenge.Draft.Rational
end
end
#print axioms GlnChallenge.Draft.Rational.smooth_section
