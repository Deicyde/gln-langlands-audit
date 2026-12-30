import SliceRank
import ExactOperators

/-!
# The two Capelli operators on an adelic block restriction

On each finite slice, embed the first operator into the full enveloping
algebra before restricting to the second variable. This gives a smooth
family for the outer operator. The product equation then follows from
the real radial part formula.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents
open NumberField Matrix Matrix.GeneralLinearGroup IsDedekindDomain AutomorphicForm
open RamanujanSelberg (G Ad uni)
open JointCenter JointCenter.System JointCenter.Sampling Transport
open KTypes (Space)
open Smooth (ev)
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false
variable {n r s : ℕ}
local notation "D" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))

namespace SliceEquation

private theorem value (t : ℂ) (Y : Slices n) (x : G ℚ n) :
    Operators.central n t (ev (groupEquiv n) Y) x =
      (envelopingAction (HC.Capelli.det n t) (Y (groupEquiv n x).1)).val (groupEquiv n x).2 := by
  rw [Operators.action,← capelli_eq_det]
  rfl

private theorem row (Y : Slices (r+s)) (x : G ℚ r) (t : ℂ) :
    (fun b => Operators.central r t
      (fun a => ev (groupEquiv (r+s)) Y (blocksOver a b)) x) =
    ev (groupEquiv s) (fun B => sliceSecond (groupEquiv r x).2
      (envelopingAction (HC.Capelli.blockMap (Fin.castAddEmb s) (HC.Capelli.det r t))
        (Y (blocksOver (groupEquiv r x).1 B)))) := by
  funext b
  have h : (fun a => ev (groupEquiv (r+s)) Y (blocksOver a b)) =
      ev (groupEquiv r) (fun A => sliceFirst (groupEquiv s b).2
        (Y (blocksOver A (groupEquiv s b).1))) := by
    funext a
    change flatten (r+s) Y (groupEquiv (r+s) (blocksOver a b)) = _
    rw [SliceRank.equiv_blocks]
    rfl
  rw [h,value,← sliceFirst_action]
  rfl

private theorem invariant (Y : Slices (r+s))
    (hu : ∀ (x : Domain (r+s) r) y,
      ev (groupEquiv (r+s)) Y (uni x * y) = ev (groupEquiv (r+s)) Y y)
    (A : GL (Fin (r+s)) 𝔸ᶠ[ℤ, ℚ]) (u : GL (Fin (r+s)) ℝ) (hu' : Radical r u)
    (z : GL (Fin (r+s)) ℝ) : (Y A).val (u*z) = (Y A).val z := by
  obtain ⟨x,hx⟩ := SliceRank.arch_radical hu'
  let E := groupEquiv (r+s)
  have h := hu x (E.symm (A,z))
  change flatten (r+s) Y (E (uni x * E.symm (A,z))) =
    flatten (r+s) Y (E (E.symm (A,z))) at h
  rw [← hx,map_mul,E.apply_symm_apply,show E (arch _ u) = _ from arch_map u,
    Prod.mk_mul_mk,one_mul] at h
  exact h

end SliceEquation

theorem capelli_blocks [NeZero r] [NeZero s] {c : ℂ → ℂ} {g : Space (r+s)}
    (hg : TermRegular c g)
    (_hq : ∀ (γ : GL (Fin r) ℚ) (δ : GL (Fin s) ℚ) y,
      g (blocksOver (D γ) (D δ) * y) = g y)
    (hu : ∀ (x : Domain (r+s) r) y, g (uni x * y) = g y)
    (t : ℂ) (x : G ℚ r) (y : G ℚ s) :
    Operators.central s (t + (r:ℂ)/2) (fun b => Operators.central r (t - (s:ℂ)/2)
      (fun a => g (blocksOver a b)) x) y = c t * g (blocksOver x y) := by
  obtain ⟨Y,rfl⟩ := hg.slices
  let A := blocksOver (groupEquiv r x).1 (groupEquiv s y).1
  have he : CentralOrbit.gen (r+s) t • Y = c t • Y := by
    apply Smooth.ev_inj (groupEquiv (r+s))
    rw [map_smul _ (c t)]
    exact (CentralOrbit.action t Y).symm.trans (hg.eigen t)
  have he' : envelopingAction (HC.Capelli.det (r+s) t) (Y A) = c t • Y A := by
    rw [← capelli_eq_det]
    exact congrFun he A
  have e := blocks_eigen (Y A) (SliceEquation.invariant Y hu A) t (c t) he'
    (groupEquiv r x).2 (groupEquiv s y).2
  rw [map_mul,Module.End.mul_apply] at e
  rw [SliceEquation.row,SliceEquation.value,← sliceSecond_action,sliceSecond_val]
  change _ = c t * flatten (r+s) Y (groupEquiv (r+s) (blocksOver x y))
  rw [SliceRank.equiv_blocks]
  exact e

end GlnChallenge.Draft.Rational.Constituents
end

#print axioms GlnChallenge.Draft.Rational.Constituents.capelli_blocks
