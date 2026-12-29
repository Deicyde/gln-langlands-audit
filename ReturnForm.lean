import Regularity
import ReturnLevel
import ReturnGrowth

/-!
# Transport a gln automorphic function to the FC model

Given smooth slices finite under the full centre, the gln conditions imply
all remaining FC conditions. The rank must be positive for the comparison
of the two growth bounds.
-/

noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Matrix Matrix.GeneralLinearGroup AutomorphicForm
open AutomorphicRepresentation (AdelicFunction IsAut jArch finiteAdelicInclusion)
open RamanujanSelberg (Ad)
open JointCenter Transport
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open scoped Classical

theorem toFC_of_Z {n : ℕ} [NeZero n] {φ : AdelicFunction ℚ n} (ha : IsAut φ)
    (Y : Slices n) (he : realize (groupEquiv n) Y = φ) (hz : IsZFinite ℂ (Center n) Y) :
    ∃ x : automorphicForms (Fin n), evalForm (groupEquiv n) x = φ := by
  subst φ
  apply return_form (groupEquiv n) Y hz
  · exact return_inv (groupEquiv n) (GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))) diagonal_map Y ha.inv
  · exact pullback_level (flatten n Y) (return_open (groupEquiv n) finiteAdelicInclusion finite_group_map Y ha.level)
  · exact return_K (groupEquiv n) jArch mixed_map Y ha.compactFinite
  · exact return_growth (groupEquiv n) jArch mixed_map Y ha.growth

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.toFC_of_Z
