module
public import HeckeCoordinates
public import JointExtraction
public import QuotientEigenline

/-!
# Realization on the draft's space of automorphic forms

A common eigencharacter in a finite-dimensional subquotient suffices.
The actual FC operators and central derivatives are used on the ambient space.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm JointCenter
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

abbrev FiniteTest (n : ℕ) (S : Finset Nat.Primes) :=
  {p : Nat.Primes // p ∉ S} × Fin (n + 1)

/-- A finite-dimensional stable space of forms with a distinguished
nonzero class. We need commutation only between finite Hecke operators. -/
structure Window (n : ℕ) where
  S : Finset Nat.Primes
  E : Submodule ℂ (automorphicForms (Fin n))
  finite : FiniteDimensional ℂ E
  unramified : ∀ p ∉ S, ∀ x : E, IsUnramifiedAt p x.val
  T : FiniteTest n S → Module.End ℂ E
  Z : Center n → Module.End ℂ E
  hecke : ∀ (t : FiniteTest n S) (x : E), (T t x).val =
    (adelicHeckeT t.1.val t.2.val ⟨x.val, unramified _ t.1.property x⟩).val
  center : ∀ z (x : E), archSlices (Z z x).val = z • archSlices x.val
  commute : ∀ i j x, T i (T j x) = T j (T i x)
  W : Submodule ℂ E
  stableT : ∀ i x, x ∈ W → T i x ∈ W
  stableZ : ∀ z x, x ∈ W → Z z x ∈ W
  v : E
  survives : v ∉ W

/-- Only the distinguished class has prescribed scalar actions. -/
structure Packet {n : ℕ} (s : Nat.Primes → Multiset ℂ) (χ : Center n →ₐ[ℂ] ℂ)
    extends Window n where
  finiteAction : ∀ t, T t v - eigenvalues n t.1.val.val (s t.1.val) t.2 • v ∈ W
  centralAction : ∀ z, Z z v - χ z • v ∈ W

namespace Packet
variable {n : ℕ} {s : Nat.Primes → Multiset ℂ} {χ : Center n →ₐ[ℂ] ℂ}
    (P : Packet s χ)

private theorem mixed (i : FiniteTest n P.S) (z : Center n) (x : P.E) :
    P.Z z (P.T i x) = P.T i (P.Z z x) := by
  let p := i.1.val
  let L := (Algebra.lsmul ℂ ℂ (Slices n) z).comp (archMap n)
  have hL : ∀ g v, L (localRepresentation p g v) = sliceRep n p g (L v) := fun _ _ => rfl
  have ha : ∀ g v, archMap n (localRepresentation p g v) =
      sliceRep n p g (archMap n v) := fun _ _ => rfl
  apply Subtype.ext
  apply arch_injective
  change archSlices _ = _
  rw [P.center, P.hecke, P.hecke]
  let v := (⟨x.val, P.unramified p i.1.property x⟩ :
    (localRepresentation p).subgroupInvariants (integralSubgroup (Fin n) ℤ_[p] ℚ_[p]))
  let w := (⟨(P.Z z x).val, P.unramified p i.1.property (P.Z z x)⟩ :
    (localRepresentation p).subgroupInvariants (integralSubgroup (Fin n) ℤ_[p] ℚ_[p]))
  have hw : archMap n w.val ∈ (sliceRep n p).subgroupInvariants
      (integralSubgroup (Fin n) ℤ_[p] ℚ_[p]) := by
    rw [Representation.mem_subgroupInvariants]
    intro g hg
    rw [← ha, Representation.mem_subgroupInvariants.mp w.property g hg]
  change L (adelicHeckeT p i.2.val v).val = archMap n (adelicHeckeT p i.2.val w).val
  unfold adelicHeckeT GeneralLinearGroup.T sphericalHeckeOperator
  rw [map_hecke L hL _ _ v ⟨_, hw⟩ (P.center z x).symm,
    map_hecke (archMap n) ha _ _ w ⟨_, hw⟩ rfl]

/-- The same form works at all good primes and for the entire center. -/
theorem lift (P : Packet s χ) :
    ∃ g : automorphicForms (Fin n), IsAutomorphicEigenform g ∧
      (∀ᶠ p in cofinite, HasHeckeEigensystemAt p g (eigenvalues n p.val (s p))) ∧
      HasInfinitesimalCharacter g χ := by
  let _ := P.finite
  let ι := FiniteTest n P.S ⊕ Center n
  let M : ι → Module.End ℂ P.E := Sum.elim P.T P.Z
  let a : ι → ℂ := Sum.elim (fun t => eigenvalues n t.1.val.val (s t.1.val) t.2) χ
  have comm : ∀ i j x, M i (M j x) = M j (M i x) := by
    rintro (i|z) (j|w) x
    · exact P.commute i j x
    · exact (P.mixed i w x).symm
    · exact P.mixed j z x
    · apply Subtype.ext
      apply arch_injective
      change archSlices (P.Z z (P.Z w x)).val = archSlices (P.Z w (P.Z z x)).val
      rw [P.center, P.center, P.center, P.center, smul_comm]
  have closed : ∀ i x, x ∈ P.W → M i x ∈ P.W := by
    rintro (i|z)
    · exact P.stableT i
    · exact P.stableZ z
  have modW : ∀ i, M i P.v - a i • P.v ∈ P.W := by
    rintro (i|z)
    · exact P.finiteAction i
    · exact P.centralAction z
  obtain ⟨x, hx, he⟩ := simultaneousClass (V := ↥P.E) (ι := ι) M a comm P.W closed
    P.survives modW
  have hs (p : Nat.Primes) (hp : p ∉ P.S) :
      HasHeckeEigensystemAt p x.val (eigenvalues n p.val (s p)) := by
    refine ⟨P.unramified p hp x, fun h => ?_,
      fun i => Subtype.ext ?_⟩
    · have h0 := congrArg Subtype.val h
      exact hx (Subtype.ext h0)
    exact (P.hecke (⟨p, hp⟩, i) x).symm.trans
      (congrArg Subtype.val (he (.inl (⟨p, hp⟩, i))))
  refine ⟨x.val, ⟨P.S, fun p hp => ⟨_, hs p hp⟩⟩, ?_, fun z => ?_⟩
  · exact eventually_cofinite.mpr (P.S.finite_toSet.subset fun p h =>
      Classical.byContradiction fun hp => h (hs p hp))
  · exact (P.center z x).symm.trans
      (congrArg (fun u : P.E => archSlices u.val) (he (.inr z)))

end Packet
end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.Packet.lift
