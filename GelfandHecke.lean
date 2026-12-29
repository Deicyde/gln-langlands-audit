module
public import FormalConjecturesForMathlib.NumberTheory.Hecke.HeckePair
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Group

/-!
# Gelfand's trick for the finite coset sums of Formal Conjectures

A path of two cosets contributes the translate at its endpoint. A double-coset
preserving anti-involution reverses these paths, with an adjustment at each
endpoint to keep the endpoint itself fixed.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Gelfand
open Representation QuotientGroup
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {G V R : Type*} [Group G] [CommRing R] [AddCommGroup V] [Module R V]
    {K : Subgroup G}

private def target (p : (G ⧸ K) × (G ⧸ K)) : G ⧸ K := p.1.out • p.2

private theorem paths (ρ : Representation R G V) (h : K.IsHeckePair)
    (a b : G) (x : ρ.subgroupInvariants K) :
    (ρ.heckeOperator K h a (ρ.heckeOperator K h b x)).val =
      ∑ p ∈ (h.finite_image_mk a).toFinset ×ˢ (h.finite_image_mk b).toFinset,
        translateOn x (target p) := by
  rw [Finset.sum_product]
  change (∑ c ∈ (h.finite_image_mk a).toFinset, translateOn (ρ.heckeOperator K h b x) c) = _
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← out_eq' c, translateOn_mk, out_eq']
  simp only [heckeOperator, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  induction d using QuotientGroup.induction_on with
  | _ y =>
    change ρ c.out (ρ y x.val) = ρ (c.out * y) x.val
    rw [map_mul, Module.End.mul_apply]

private theorem flip_exists (τ : G → G) (inv : Function.Involutive τ)
    (mul : ∀ a b, τ (a * b) = τ b * τ a) (rev : ∀ a, τ a⁻¹ = (τ a)⁻¹)
    (dc : ∀ a : G, ∃ l r : K, τ a = l.val * a * r.val) :
    ∃ F : (G ⧸ K) × (G ⧸ K) → (G ⧸ K) × (G ⧸ K), Function.Injective F ∧
      (∀ p, target (F p) = target p) ∧
      ∀ (a b : G) (p : (G ⧸ K) × (G ⧸ K)), p.1 ∈ MulAction.orbit K (mk a : G ⧸ K) →
        p.2 ∈ MulAction.orbit K (mk b : G ⧸ K) →
        (F p).1 ∈ MulAction.orbit K (mk b : G ⧸ K) ∧
        (F p).2 ∈ MulAction.orbit K (mk a : G ⧸ K) := by
  choose l r e using dc
  let step (p : (G ⧸ K) × (G ⧸ K)) :=
    (target p).out * (r (target p).out).val * (τ p.1.out)⁻¹
  let F (p : (G ⧸ K) × (G ⧸ K)) : (G ⧸ K) × (G ⧸ K) :=
    (mk (step p), (mk (step p) : G ⧸ K).out⁻¹ • target p)
  have endpt (p) : target (F p) = target p := smul_inv_smul _ _
  refine ⟨F, ?_, endpt, ?_⟩
  · intro p q h
    have hc : target p = target q := (endpt p).symm.trans ((congrArg target h).trans (endpt q))
    have hu : p.1 = q.1 := by
      have hs : (mk (step p) : G ⧸ K) = mk (step q) := congrArg Prod.fst h
      rw [QuotientGroup.eq] at hs
      have hx : τ (p.1.out⁻¹ * q.1.out)⁻¹ ∈ K := by
        unfold step at hs
        rw [hc, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at hs
        rwa [mul_inv_rev, inv_inv, mul, rev]
      have preserve {u : G} (hu : u ∈ K) : τ u ∈ K := by
        rw [e]
        exact K.mul_mem (K.mul_mem (l u).property hu) (r u).property
      have ht := preserve hx
      rw [inv] at ht
      exact (out_eq' p.1).symm.trans ((QuotientGroup.eq.mpr (K.inv_mem_iff.mp ht)).trans
        (out_eq' q.1))
    refine Prod.ext hu ?_
    unfold target at hc
    rw [hu] at hc
    exact (MulAction.injective _ hc)
  · intro a b p ha hb
    have flip {g d : G} (hg : (mk g : G ⧸ K) ∈ MulAction.orbit K (mk d : G ⧸ K)) :
        (mk (τ g) : G ⧸ K) ∈ MulAction.orbit K (mk d : G ⧸ K) := by
      rw [e, mk_mul_of_mem _ (r g).property]
      exact smul_mem_orbit_of_mem hg (l g)
    have hy : (mk (p.1.out⁻¹ * (target p).out) : G ⧸ K) = p.2 := by
      change p.1.out⁻¹ • (mk (target p).out : G ⧸ K) = _
      rw [out_eq']
      exact inv_smul_smul _ _
    have hx : (mk p.1.out : G ⧸ K) = p.1 := out_eq' _
    constructor
    · have hs : step p = ((l (target p).out).val)⁻¹ * τ (p.1.out⁻¹ * (target p).out) := by
        rw [mul, rev, e (target p).out]
        unfold step
        group
      change (mk (step p) : G ⧸ K) ∈ _
      rw [hs]
      exact smul_mem_orbit_of_mem (flip (by rwa [hy])) (l (target p).out)⁻¹
    · obtain ⟨k,hk⟩ := mk_out_eq_mul K (step p)
      change ((mk (step p) : G ⧸ K).out⁻¹ • target p) ∈ _
      rw [hk]
      have eq : (step p * k.val)⁻¹ * (target p).out =
          k.val⁻¹ * τ p.1.out * (r (target p).out).val⁻¹ := by unfold step; group
      have hmk : ((step p * k.val)⁻¹ • target p) =
          (mk ((step p * k.val)⁻¹ * (target p).out) : G ⧸ K) :=
        congrArg (fun d => (step p * k.val)⁻¹ • d) (out_eq' _).symm
      rw [hmk, eq, mk_mul_of_mem _ (K.inv_mem (r _).property)]
      exact smul_mem_orbit_of_mem (flip (by rwa [hx])) k⁻¹

/-- Commutativity for arbitrary coefficients and any representation, provided
an anti-involution preserves each double coset. -/
theorem hecke_comm (ρ : Representation R G V) (h : K.IsHeckePair)
    (τ : G → G) (inv : Function.Involutive τ) (mul : ∀ a b, τ (a * b) = τ b * τ a)
    (rev : ∀ a, τ a⁻¹ = (τ a)⁻¹)
    (dc : ∀ a : G, ∃ l r : K, τ a = l.val * a * r.val)
    (a b : G) (x : ρ.subgroupInvariants K) :
    ρ.heckeOperator K h a (ρ.heckeOperator K h b x) =
    ρ.heckeOperator K h b (ρ.heckeOperator K h a x) := by
  obtain ⟨F, hi, ht, he⟩ := flip_exists τ inv mul rev dc
  let s (g : G) := (h.finite_image_mk g).toFinset
  have hm : Set.MapsTo F (↑(s a ×ˢ s b)) (↑(s b ×ˢ s a)) := by
    intro p hp
    simp only [s, Finset.mem_coe, Finset.mem_product, Set.Finite.mem_toFinset,
      Subgroup.IsHeckePair.image_mk_eq_orbit] at hp ⊢
    exact he a b p hp.1 hp.2
  apply Subtype.ext
  rw [paths, paths]
  exact Finset.sum_nbij F (fun _ hp => hm hp) hi.injOn
    (Finset.surjOn_of_injOn_of_card_le _ hm hi.injOn (by simp [mul_comm]))
    (fun p _ => congrArg (translateOn x) (ht p).symm)

end GlnChallenge.Draft.Gelfand
end
end
#print axioms GlnChallenge.Draft.Gelfand.hecke_comm
