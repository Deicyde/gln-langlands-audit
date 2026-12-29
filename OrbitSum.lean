module
public import KFiniteLie
public import HeckeCoordinates
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Comparison with the orbit sum used by gln

Transport the local group, its maximal compact and the diagonal coset.
The quotient representative chosen by gln drops out by invariance.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix Matrix.GeneralLinearGroup Representation JointCenter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {L M V : Type} [Group L] [Group M] [AddCommGroup V] [Module ℂ V]

theorem hecke_orbit (K : Subgroup L) (U : Subgroup M) (e : L ≃* M)
    (he : ∀ x, x ∈ K ↔ e x ∈ U) (hu : U.IsHeckePair)
    (t : L) (d : M) (hd : (QuotientGroup.mk (e t) : M ⧸ U) = QuotientGroup.mk d)
    (ρ : Representation ℂ M V) (x : ρ.subgroupInvariants U) (ev : V →ₗ[ℂ] ℂ) :
    (∑ᶠ c ∈ MulAction.orbit K (QuotientGroup.mk t : L ⧸ K),
      ev (ρ (e c.out) x.val)) = ev (ρ.heckeOperator U hu d x).val := by
  let b : L ⧸ K ≃ M ⧸ U := Quotient.congr e.toEquiv (by
    intro g h
    change QuotientGroup.leftRel K g h ↔ QuotientGroup.leftRel U (e g) (e h)
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, he, map_mul, map_inv])
  have hb (g : L) : b (QuotientGroup.mk g) = QuotientGroup.mk (e g) := rfl
  let s := MulAction.orbit K (QuotientGroup.mk t : L ⧸ K)
  let r := MulAction.orbit U (QuotientGroup.mk d : M ⧸ U)
  have hr : ∀ c, c ∈ s ↔ b c ∈ r := by
    intro c
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨e k, (he k).mp k.property⟩, ?_⟩
      rw [← hd]
      change QuotientGroup.mk (e k * e t) = b (QuotientGroup.mk (k.val * t))
      rw [hb, map_mul]
    · rintro ⟨u, hu'⟩
      obtain ⟨k, hk⟩ := e.surjective u.val
      have hku := (he k).mpr (hk.symm ▸ u.property)
      refine ⟨⟨k, hku⟩, b.injective ?_⟩
      rw [← hu', ← hd]
      change b (QuotientGroup.mk (k * t)) = QuotientGroup.mk (u.val * e t)
      rw [hb, map_mul, hk]
  have hf := hu.finite_image_mk d
  rw [Subgroup.IsHeckePair.image_mk_eq_orbit] at hf
  have hs : s.Finite := (hf.preimage b.injective.injOn).subset (fun c h => (hr c).mp h)
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  simp only [heckeOperator, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_mk, map_sum]
  refine Finset.sum_bij' (fun c _ => b c) (fun y _ => b.symm y) ?_ ?_
    (fun _ _ => b.symm_apply_apply _) (fun _ _ => b.apply_symm_apply _) ?_
  · intro c hc
    rw [Set.Finite.mem_toFinset, Subgroup.IsHeckePair.image_mk_eq_orbit]
    exact (hr c).mp (hs.mem_toFinset.mp hc)
  · intro y hy
    rw [Set.Finite.mem_toFinset, Subgroup.IsHeckePair.image_mk_eq_orbit] at hy
    rw [Set.Finite.mem_toFinset, hr, b.apply_symm_apply]
    exact hy
  · intro c _
    have H : b c = QuotientGroup.mk (e c.out) := by
      rw [← hb, show (QuotientGroup.mk c.out : L ⧸ K) = c from Quotient.out_eq c]
    rw [H, translateOn_mk]

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.hecke_orbit
