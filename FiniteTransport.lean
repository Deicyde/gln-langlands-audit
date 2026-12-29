module
public import OrbitSum

/-! # Local comparison from group coordinates alone -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Transport
open Matrix Matrix.GeneralLinearGroup JointCenter Representation
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
variable {G L : Type} [Group G] [Group L] {n : ℕ} {p : Nat.Primes}

/-- A change of coordinates at one place. All fields are statements
about groups, independent of automorphic forms. -/
structure LocalChart (e : G ≃* Points n) (p : Nat.Primes)
    (j : L →* G) (K : Subgroup L) where
  iso : L ≃* GL (Fin n) ℚ_[p]
  compact : ∀ g, g ∈ K ↔ iso g ∈ integralSubgroup (Fin n) ℤ_[p] ℚ_[p]
  shift : ∀ g, e (j g) = (padicToFiniteAdeles p (iso g), 1)

variable {e : G ≃* Points n} {j : L →* G} {K : Subgroup L}
    (c : LocalChart e p j K) {Y : Slices n} {a : Fin (n+1) → ℂ}

private theorem translateAt (c : LocalChart e p j K) (g : G) (t : L) (Y : Slices n) :
    flatten n Y (e (g * j t)) = flatten n (sliceRep n p (c.iso t) Y) (e g) := by
  rw [map_mul, c.shift]
  change (Y _).val ((e g).2 * 1) = _
  rw [mul_one]
  rfl

include c
theorem invariant (h : LocalSystem p (sliceRep n p) Y a) (t : L) (ht : t ∈ K) (g : G) :
    flatten n Y (e (g * j t)) = flatten n Y (e g) := by
  obtain ⟨hu, _⟩ := h
  rw [translateAt c, mem_subgroupInvariants.mp hu _ ((c.compact t).mp ht)]

theorem eigen (h : LocalSystem p (sliceRep n p) Y a) (t : L) (i : Fin (n+1))
    (hd : (QuotientGroup.mk (c.iso t) :
      GL (Fin n) ℚ_[p] ⧸ integralSubgroup (Fin n) ℤ_[p] ℚ_[p]) =
      QuotientGroup.mk (diagOn (padicUnit p) (initSeg n i.val))) (g : G) :
    (∑ᶠ b ∈ MulAction.orbit K (QuotientGroup.mk t : L ⧸ K),
      flatten n Y (e (g * j b.out))) = a i * flatten n Y (e g) := by
  obtain ⟨hu, he⟩ := h
  let ev := (LinearMap.proj (R := ℂ) (φ := fun _ : Points n => ℂ) (e g)).comp (flatten n)
  simp_rw [translateAt c]
  change (∑ᶠ b ∈ MulAction.orbit K (QuotientGroup.mk t : L ⧸ K),
    ev (sliceRep n p (c.iso b.out) Y)) = _
  have H := congrArg Subtype.val (he.eigen i)
  unfold T sphericalHeckeOperator at H
  rw [hecke_orbit K _ c.iso c.compact isHeckePair_integralSubgroup_padic t _ hd
    (sliceRep n p) ⟨Y, hu⟩ ev, H, SetLike.val_smul, map_smul]
  rfl

end GlnChallenge.Draft.Transport
end
end
#print axioms GlnChallenge.Draft.Transport.eigen
