module
public import PacketLift
public import TraceTransport
public import FiniteTransport

/-! # A local orbit sum on any stable space of FC forms -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix Matrix.GeneralLinearGroup JointCenter Representation Transport
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

variable {G L : Type} [Group G] [Group L] {n : ℕ} {p : Nat.Primes}

def Window.evaluate (P : Window n) (e : G ≃* Points n) : P.E →ₗ[ℂ] (G → ℂ) where
  toFun x := realize e (archSlices x.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The equation holds before passing to any quotient and without a
simultaneous eigenvector assumption. -/
theorem Window.orbit (P : Window n) {e : G ≃* Points n} {j : L →* G} {K : Subgroup L}
    (c : LocalChart e p j K) (hp : p ∉ P.S) (t : L) (i : Fin (n+1))
    (hd : (QuotientGroup.mk (c.iso t) :
      GL (Fin n) ℚ_[p] ⧸ integralSubgroup (Fin n) ℤ_[p] ℚ_[p]) =
      QuotientGroup.mk (diagOn (padicUnit p) (initSeg n i.val))) (x : P.E) (g : G) :
    (∑ᶠ b ∈ MulAction.orbit K (QuotientGroup.mk t : L ⧸ K),
      P.evaluate e x (g * j b.out)) =
      P.evaluate e (P.T (⟨p,hp⟩, i) x) g := by
  let ev : automorphicForms (Fin n) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : Points n => ℂ) (e g)).comp
      ((flatten n).comp (archMap n))
  have he (b : L ⧸ K) : P.evaluate e x (g * j b.out) =
      ev (localRepresentation p (c.iso b.out) x.val) := by
    change x.val.val (e (g * j b.out)) = _
    rw [map_mul, c.shift]
    change x.val.val ((e g).1 * padicToFiniteAdeles p (c.iso b.out), (e g).2 * 1) = _
    rw [mul_one]
    rfl
  simp_rw [he]
  change _ = ev (P.T (⟨p,hp⟩, i) x).val
  rw [P.hecke]
  exact hecke_orbit K _ c.iso c.compact isHeckePair_integralSubgroup_padic t _ hd
    (localRepresentation p) ⟨x.val, P.unramified _ hp x⟩ ev

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.Window.orbit
