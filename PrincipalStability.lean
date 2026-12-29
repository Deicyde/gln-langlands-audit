import Challenge
import PrincipalDerivative

/-!
# Stability of the real archimedean test space in gln

Right Lie differentiation preserves both the normalized principal
series and every rotation condition in `IsRealParameterOf`.
-/

noncomputable section
namespace GlnChallenge.Draft.Principal
open Matrix Matrix.GeneralLinearGroup
open ArchimedeanLanglandsParameter (principalSeries DiscreteSeriesBlockCondition realQuasiCharacter)
open RamanujanSelberg (lie)
open scoped Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "G" => GL (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ

theorem principal_smooth {χ : Fin n → ℝ → ℂ} {f : G → ℂ}
    (hf : f ∈ principalSeries χ) : IsSmoothOnGL f :=
  smooth_iff.mp hf.1

theorem principal_stable {χ : Fin n → ℝ → ℂ} {f : G → ℂ}
    (hf : f ∈ principalSeries χ) (X : M) : lie (.id _) X f ∈ principalSeries χ := by
  have h := principal_smooth hf
  change lieDerivFun X f ∈ principalSeries χ
  exact ⟨smooth_iff.mpr (h.lieDerivFun X), compact_deriv h hf.2.1 X,
    fun b g hb => covariant h X b _ (fun y => hf.2.2 b y hb) g⟩

theorem discrete_stable {f : G → ℂ} (hf : IsSmoothOnGL f)
    {a b : Fin n} {k : ℤ} (h : DiscreteSeriesBlockCondition a b k f) (X : M) :
    DiscreteSeriesBlockCondition a b k (lie (.id _) X f) := by
  intro r hr m g hm
  have hc : Continuous fun t => (r t).val := by
    rw [funext hr]
    exact (continuous_const.add
      ((Real.continuous_cos.sub continuous_const).smul continuous_const)).add
      (Real.continuous_sin.smul continuous_const)
  have hw : Continuous fun t : ℝ => Complex.exp (-(m * t * Complex.I)) := by fun_prop
  exact rotation hf X r hc _ hw 0 (2 * Real.pi) (fun y => h r hr m y hm) g

/-- The exact space of functions used in the gln real parameter clause. -/
def realModule (e : Fin n → ℕ) (u : Fin n → ℂ) (l : Fin n → ℤ) : Set (G → ℂ) :=
  {f | f ∈ principalSeries (fun a => realQuasiCharacter (e a) (u a + l a / 2)) ∧
    ∀ a a', a'.val = a.val + 1 → 0 < l a → DiscreteSeriesBlockCondition a a' (l a) f}

theorem real_stable (e : Fin n → ℕ) (u : Fin n → ℂ) (l : Fin n → ℤ) :
    ∀ f ∈ realModule e u l, ∀ X : M, lie (.id _) X f ∈ realModule e u l := by
  intro f hf X
  exact ⟨principal_stable hf.1 X, fun a b hab ha =>
    discrete_stable (principal_smooth hf.1) (hf.2 a b hab ha) X⟩

/-- The same statement on the FC space of smooth functions. -/
theorem real_stable_smooth (e : Fin n → ℕ) (u : Fin n → ℂ) (l : Fin n → ℤ) :
    ∀ f : smoothGL (Fin n), f.val ∈ realModule e u l →
      ∀ X : M, (lieDeriv X f).val ∈ realModule e u l :=
  fun f hf X => real_stable e u l f.val hf X

end GlnChallenge.Draft.Principal
end
#print axioms GlnChallenge.Draft.Principal.principal_stable
#print axioms GlnChallenge.Draft.Principal.discrete_stable
#print axioms GlnChallenge.Draft.Principal.real_stable
#print axioms GlnChallenge.Draft.Principal.real_stable_smooth
