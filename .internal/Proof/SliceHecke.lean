/- Simultaneous infinitesimal and finite Hecke eigenvectors on FC slices. -/
module
public import Proof.JointCenter
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter
open Matrix Matrix.GeneralLinearGroup AutomorphicForm Representation
open scoped IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

section General
variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {K : Subgroup G}

/-- A linear intertwiner respects the FC Hecke sum whenever both vectors
are invariant. This includes maps defined only on the archimedean variable. -/
theorem map_hecke (T : V →ₗ[ℂ] W) (hT : ∀ g v, T (ρ g v) = σ g (T v))
    (hK : K.IsHeckePair) (g : G) (v : ρ.subgroupInvariants K) (w : σ.subgroupInvariants K)
    (hw : T v.val = w.val) :
    T (ρ.heckeOperator K hK g v).val = (σ.heckeOperator K hK g w).val := by
  simp only [heckeOperator, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_mk, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  induction x using QuotientGroup.induction_on with
  | _ x => rw [translateOn_mk, translateOn_mk, hT, hw]

end General

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
variable {m : ℕ} {p : Nat.Primes} {a : Fin (m+1) → ℂ}

section Local
variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

def LocalSystem (p : Nat.Primes) (ρ : Representation ℂ (GL (Fin m) ℚ_[p]) V)
    (v : V) (a : Fin (m+1) → ℂ) : Prop :=
  ∃ hv : v ∈ ρ.subgroupInvariants (integralSubgroup (Fin m) ℤ_[p] ℚ_[p]),
    IsSphericalEigenvector ρ (fun _ h => PadicInt.finite_quotient_span_singleton h)
      (padicUnit p) ⟨v, hv⟩ a

variable {ρ : Representation ℂ (GL (Fin m) ℚ_[p]) V}
    {σ : Representation ℂ (GL (Fin m) ℚ_[p]) W}

theorem system_map (L : V →ₗ[ℂ] W) (hL : ∀ g v, L (ρ g v) = σ g (L v))
    {v : V} (h : LocalSystem p ρ v a) (hn : L v ≠ 0) : LocalSystem p σ (L v) a := by
  obtain ⟨hv, he⟩ := h
  have hw : L v ∈ σ.subgroupInvariants (integralSubgroup (Fin m) ℤ_[p] ℚ_[p]) := by
    rw [mem_subgroupInvariants]
    intro g hg
    rw [← hL, mem_subgroupInvariants.mp hv g hg]
  refine ⟨hw, fun e => hn (congrArg Subtype.val e), fun i => Subtype.ext ?_⟩
  have h := congrArg Subtype.val (he.eigen i)
  unfold T sphericalHeckeOperator at h ⊢
  rw [← map_hecke L hL _ _ ⟨v, hv⟩ _ rfl, h, SetLike.val_smul, map_smul]
  rfl

theorem system_of_map (L : V →ₗ[ℂ] W) (inj : Function.Injective L)
    (hL : ∀ g v, L (ρ g v) = σ g (L v)) {v : V} (h : LocalSystem p σ (L v) a) :
    LocalSystem p ρ v a := by
  obtain ⟨hw, he⟩ := h
  have hv : v ∈ ρ.subgroupInvariants (integralSubgroup (Fin m) ℤ_[p] ℚ_[p]) := by
    rw [mem_subgroupInvariants]
    intro g hg
    apply inj
    rw [hL, mem_subgroupInvariants.mp hw g hg]
  refine ⟨hv, ?_, fun i => Subtype.ext (inj ?_)⟩
  · intro h0
    apply he.ne_zero
    apply Subtype.ext
    change L v = 0
    rw [show v = 0 from congrArg Subtype.val h0, map_zero]
  have h := congrArg Subtype.val (he.eigen i)
  unfold T sphericalHeckeOperator at h ⊢
  rw [map_hecke L hL _ _ _ ⟨L v, hw⟩ rfl, h, SetLike.val_smul, SetLike.val_smul, map_smul]
end Local

/-- Finite-adelic families of smooth archimedean functions. -/
abbrev Slices (m : ℕ) := GL (Fin m) 𝔸ᶠ[ℤ, ℚ] → smoothGL (Fin m)

def archMap (m : ℕ) : automorphicForms (Fin m) →ₗ[ℂ] Slices m where
  toFun := archSlices
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem arch_injective : Function.Injective (archMap m) := by
  intro f g e
  apply Subtype.ext
  funext x
  exact congrArg (fun w : smoothGL (Fin m) => w.val x.2) (congrFun e x.1)

def sliceRep (m : ℕ) (p : Nat.Primes) :
    Representation ℂ (GL (Fin m) ℚ_[p]) (Slices m) where
  toFun g :=
    { toFun := fun F x => F (x * padicToFiniteAdeles p g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun F => funext fun x => by simp
  map_mul' g h := LinearMap.ext fun F => funext fun x => by simp [mul_assoc]

variable {f : automorphicForms (Fin m)}

theorem system_iff : HasHeckeEigensystemAt p f a ↔
    LocalSystem p (sliceRep m p) (archSlices f) a := by
  change LocalSystem p (localRepresentation p) f a ↔
    LocalSystem p (sliceRep m p) (archMap m f) a
  refine ⟨fun h => system_map (archMap m) (fun _ _ => rfl) h ?_,
    system_of_map _ arch_injective (fun _ _ => rfl)⟩
  intro hz
  exact HasHeckeEigensystemAt.ne_zero h (arch_injective (hz.trans (map_zero _).symm))

theorem system_shift (c : ↥(centerUniversalEnveloping (Fin m)))
    (hn : c • archSlices f ≠ 0) (h : HasHeckeEigensystemAt p f a) :
    LocalSystem p (sliceRep m p) (c • archSlices f) a :=
  system_map (Algebra.lsmul ℂ ℂ (Slices m) c) (fun _ _ => rfl) (system_iff.mp h) hn

end GlnChallenge.Draft.JointCenter
end
end
