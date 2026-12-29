module
public import FiniteSlices
public import LeviBlocks
public import LeviMean

/-!
# Reducing real multiplicity to regularity of constant terms on the two blocks

The induction is over all ranks, including one. In rank one there is
no proper split. In higher ranks both factors are strictly smaller.
Separate finite-dimensionality suffices, even for a nonsplit action
of the differential operators on either factor.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup Sampling AutomorphicForm
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {n r s : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι]
local notation "ιℤ" => GeneralLinearGroup.map (Int.castRingHom ℝ)
local notation "G" => GL (Fin n) ℝ

structure Along (r : ℕ) (H : E →ₗ[ℂ] (ι → smoothGL (Fin n))) : Prop where
  invariant : ∀ v : G, Radical r v → ∀ e i g, (H e i).val (v*g) = (H e i).val g
  growth : ∀ e i, IsSlowlyIncreasing (H e i).val
  compact : ∀ k ∈ orthogonalSubgroup (Fin n), ∃ A : Matrix ι ι ℂ, ∀ e i x,
    (H e i).val (x*k) = ∑ j, A i j * (H e j).val x
  eigen : ∀ t, ∃ c : ℂ, ∀ e i,
    envelopingAction (HC.Capelli.det n t) (H e i) = c • H e i
  arithmetic : (Set.range fun δ : {δ : GL (Fin n) ℤ // Levi r (ιℤ δ)} =>
    shift H δ.val).Finite

def Both (r s : ℕ) (H : E →ₗ[ℂ] (ι → smoothGL (Fin (r+s)))) : Prop :=
  (∃ X : Submodule ℂ (ι → smoothGL (Fin r)), Regular X ∧
    ∀ e b, ∃ f ∈ X, ∀ i a, (f i).val a = (H e i).val (blocks a b)) ∧
  (∃ Y : Submodule ℂ (ι → smoothGL (Fin s)), Regular Y ∧
    ∀ e a, ∃ f ∈ Y, ∀ i b, (f i).val b = (H e i).val (blocks a b))

/-- Uniform central relations on the two restricted families suffice.
No finite-dimensionality of either space of functions is assumed. -/
def BlockRegularity : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s →
    ∀ {ι E : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι],
    ∀ H : E →ₗ[ℂ] (ι → smoothGL (Fin (r+s))), Along r H → Both r s H

theorem step (hreg : BlockRegularity) (hr : 0 < r) (hs : 0 < s)
    (br : BoundaryEstimate r) (bs : BoundaryEstimate s)
    (F : E →ₗ[ℂ] (ι → smoothGL (Fin (r+s)))) (hd : Data F)
    (γ : GL (Fin (r+s)) ℤ) :
    ∃ N : Set (GL (Fin (r+s)) ℝ), IsCompact N ∧
      ∃ T : E →ₗ[ℂ] (ι → GL (Fin (r+s)) ℝ → ℂ),
        FiniteDimensional ℂ T.range ∧ Mean F (ιℤ γ) r N T := by
  have : NeZero r := ⟨hr.ne'⟩
  have : NeZero s := ⟨hs.ne'⟩
  obtain ⟨N,hN,H,hm,hv,hg,hc,ha⟩ := leviMean F hd γ r
  have h : Along r H := ⟨hv,hg,mean_compact hd hm,hc,ha⟩
  obtain ⟨⟨X,hX,hx⟩,⟨Y,hY,hy⟩⟩ := hreg r s hr hs H h
  have := regular_finite X br hX
  have := regular_finite Y bs hY
  refine ⟨N,hN,values H,separate (values H) blocks ?_ X Y hx hy,hm⟩
  intro e he
  apply mean_detected hd hm hv e
  intro m hM i
  obtain ⟨a,b,rfl⟩ := levi_blocks hM
  exact he i a b

theorem boundary (hreg : BlockRegularity) (n : ℕ) : BoundaryEstimate n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι E _ _ _ F hd γ r hr hrn
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hrn.le
    subst n
    exact step hreg hr (by omega : 0 < s) (ih r hrn) (ih s (by omega)) F hd γ

end GlnChallenge.Draft.JointCenter.System
end
end -- section

#print axioms GlnChallenge.Draft.JointCenter.System.boundary
