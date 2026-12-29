module
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import StableWindow

/-!
# From a finite Hecke orbit to a simultaneous window

Enlarging a finite-dimensional Hecke-stable space by the infinitesimal
center preserves finite dimensionality. This uses the FC annihilator
condition on each element of a basis. No finiteness assumption on the
center orbit of the entire ambient space is needed.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix Matrix.GeneralLinearGroup AutomorphicForm JointCenter Transport Representation
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

variable {n : ℕ} {G : Type} [Group G]

private theorem finite_preimage {M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (L : M →ₗ[ℂ] N) (hi : Function.Injective L)
    (A : Submodule ℂ M) (B : Submodule ℂ N) (hf : FiniteDimensional ℂ B)
    (h : ∀ x : A, L x.val ∈ B) : FiniteDimensional ℂ A :=
  FiniteDimensional.of_injective ((L.comp A.subtype).codRestrict B h)
    (fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e)))

private def sliceSum (n : ℕ) (p : Nat.Primes) (i : ℕ) : Module.End ℂ (Slices n) :=
  ∑ c ∈ heckeCosets n p i, sliceRep n p c.out

private theorem sliceSum_eq (x : automorphicForms (Fin n)) (p : Nat.Primes) (i : ℕ) :
    archMap n (heckeSum p i x) = sliceSum n p i (archMap n x) := by
  rw [heckeSum, sliceSum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem sliceSum_smul (z : Center n) (Y : Slices n) (p : Nat.Primes) (i : ℕ) :
    sliceSum n p i (z • Y) = z • sliceSum n p i Y := by
  rw [sliceSum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem shift_unramified {p : Nat.Primes} {f g : automorphicForms (Fin n)}
    (z : Center n) (he : archMap n g = z • archMap n f) (h : IsUnramifiedAt p f) :
    IsUnramifiedAt p g := by
  apply mem_subgroupInvariants.mpr
  intro k hk
  apply arch_injective
  change sliceRep n p k (archMap n g) = _
  rw [he]
  exact congrArg (fun x => z • archMap n x) (mem_subgroupInvariants.mp h k hk)

private theorem enlarge (S : Finset Nat.Primes) (B D : Submodule ℂ (automorphicForms (Fin n)))
    (hDB : D ≤ B) (hD : FiniteDimensional ℂ D)
    (hB : ∀ p ∉ S, ∀ (i : Fin (n+1)) (x : B), heckeSum p i.val x.val ∈ B)
    (hT : ∀ p ∉ S, ∀ (i : Fin (n+1)) (x : D), heckeSum p i.val x.val ∈ D)
    (hZ : ∀ (z : Center n) (x : B), ∃ y : B, archMap n y.val = z • archMap n x.val) :
    ∃ E : Submodule ℂ (automorphicForms (Fin n)), D ≤ E ∧ E ≤ B ∧ FiniteDimensional ℂ E ∧
      (∀ p ∉ S, ∀ (i : Fin (n+1)) (x : E), heckeSum p i.val x.val ∈ E) ∧
      ∀ (z : Center n) (x : E), ∃ y : E, archSlices y.val = z • archSlices x.val := by
  have : Module.Free ℂ D := Module.Free.of_divisionRing ℂ D
  let b := Module.finBasis ℂ D
  let R := fun i => orbit (Center n) (archMap n (b i).val)
  let L := ⨆ i, R i
  have hf (i) : FiniteDimensional ℂ (R i) := orbit_finite (b i).val.property.zFinite
  have hfL : FiniteDimensional ℂ L := by unfold L; infer_instance
  have closed (z : Center n) (Y : Slices n) (hY : Y ∈ L) : z • Y ∈ L := by
    suffices h : L ≤ L.comap (Algebra.lsmul ℂ ℂ (Slices n) z) from h hY
    refine iSup_le fun i y hy => ?_
    exact (le_iSup R i : R i ≤ L) ((orbit_le (Z := Center n) hy) (mem_orbit.mpr ⟨z,rfl⟩))
  have base (x : D) : archMap n x.val ∈ L := by
    let A := (archMap n).comp D.subtype
    change A x ∈ L
    rw [← b.sum_repr x, map_sum]
    refine L.sum_mem fun i _ => ?_
    rw [map_smul]
    exact L.smul_mem _ ((le_iSup R i : R i ≤ L) (self_mem_orbit _))
  let E := B ⊓ L.comap (archMap n)
  refine ⟨E, fun x hx => ⟨hDB hx, base ⟨x,hx⟩⟩, inf_le_left,
    finite_preimage _ arch_injective E L hfL (fun x => x.property.2), ?_, ?_⟩
  · intro p hp i x
    refine ⟨hB p hp i ⟨_,x.property.1⟩, ?_⟩
    change archMap n (heckeSum p i.val x.val) ∈ L
    rw [sliceSum_eq]
    suffices h : L ≤ L.comap (sliceSum n p i.val) from h x.property.2
    refine iSup_le fun k y hy => ?_
    obtain ⟨z, rfl⟩ := mem_orbit.mp hy
    change sliceSum n p i.val (z • archMap n (b k).val) ∈ L
    rw [sliceSum_smul, ← sliceSum_eq]
    exact closed z _ (base ⟨_,hT p hp i (b k)⟩)
  · intro z x
    obtain ⟨y,hy⟩ := hZ z ⟨x.val,x.property.1⟩
    have h : archMap n y.val ∈ L := hy.symm ▸ closed z (archMap n x.val) x.property.2
    exact ⟨⟨y.val,y.property,h⟩,hy⟩

theorem evalForm_injective (e : G ≃* Points n) : Function.Injective (evalForm e) := by
  intro x y h
  apply Subtype.ext
  funext p
  obtain ⟨g,rfl⟩ := e.surjective p
  exact congrFun h g

def FiniteStable (e : G ≃* Points n) (V : Submodule ℂ (G → ℂ)) : Prop :=
  ∀ f ∈ V, ∀ (p : Nat.Primes) (g : GL (Fin n) ℚ_[p]),
    (fun x => f (x * e.symm (padicToFiniteAdeles p g, 1))) ∈ V

/-- Only the finite Hecke operators occur in the finite-dimensionality
hypothesis. The upper space supplies realizability of the central orbit. -/
theorem window_of_finite_hecke (e : G ≃* Points n) (j : GL (Fin n) ℝ →* G)
    (he : ∀ g, e (j g) = (1,g)) (V W U : Submodule ℂ (G → ℂ))
    (hv : FiniteStable e V) (hw : FiniteStable e W)
    (hdv : ∀ f ∈ V, ∀ X, rightDerivative j X f ∈ V)
    (hdw : ∀ f ∈ W, ∀ X, rightDerivative j X f ∈ W)
    (hl : ∀ f ∈ V, ∃ x, evalForm e x = f)
    (S : Finset Nat.Primes) (hU : FiniteDimensional ℂ U)
    (ht : ∀ p ∉ S, ∀ (i : Fin (n+1)) (x : automorphicForms (Fin n)),
      IsUnramifiedAt p x → evalForm e x ∈ U → evalForm e (heckeSum p i.val x) ∈ U)
    (x : automorphicForms (Fin n)) (hu : ∀ p ∉ S, IsUnramifiedAt p x)
    (hx : evalForm e x ∈ V) (hy : evalForm e x ∈ U) (hz : evalForm e x ∉ W) :
    ∃ P : Window n, P.S = S ∧ P.evaluate e P.v = evalForm e x ∧
      ∀ y, y ∈ P.W ↔ P.evaluate e y ∈ W := by
  let good (p : Nat.Primes) := (localRepresentation (n := Fin n) p).subgroupInvariants
    (integralSubgroup (Fin n) ℤ_[p] ℚ_[p])
  let B := V.comap (evalForm e) ⊓ ⨅ p : {p // p ∉ S}, good p.val
  let D := B ⊓ U.comap (evalForm e)
  have fixed (y : B) (p : Nat.Primes) (hp : p ∉ S) : IsUnramifiedAt p y.val :=
    ((Submodule.mem_iInf _).mp y.property.2) ⟨p,hp⟩
  have hB (p) (hp : p ∉ S) (i : Fin (n+1)) (y : B) : heckeSum p i.val y.val ∈ B :=
    ⟨evalForm_hecke_mem e V hv y.property.1 p i.val,
      (Submodule.mem_iInf _).mpr fun q => heckeSum_unramified i.val (fixed y p hp)
        (fixed y q.val q.property)⟩
  have hD (p) (hp : p ∉ S) (i : Fin (n+1)) (y : D) : heckeSum p i.val y.val ∈ D :=
    ⟨hB p hp i ⟨_, y.property.1⟩, ht p hp i y.val (fixed ⟨_,y.property.1⟩ p hp) y.property.2⟩
  have hZ (z : Center n) (y : B) : ∃ w : B, archMap n w.val = z • archMap n y.val := by
    have hm : realize e (z • archSlices y.val) ∈ V :=
      realize_act_mem e V j he hdv z.val _ y.property.1
    obtain ⟨w,hw⟩ := hl _ hm
    have hw' : archMap n w = z • archMap n y.val := by
      apply flatten_inj
      funext p
      obtain ⟨g,rfl⟩ := e.surjective p
      exact congrFun hw g
    refine ⟨⟨w, (show evalForm e w ∈ V by rw [hw]; exact hm), (Submodule.mem_iInf _).mpr fun p => ?_⟩, hw'⟩
    exact shift_unramified z hw' (fixed y p.val p.property)
  obtain ⟨E,hDE,hEB,hf,htE,hzE⟩ := enlarge S B D inf_le_left
    (finite_preimage _ (evalForm_injective e) D U hU (fun y => y.property.2)) hB hD hZ
  have huE (p) (hp : p ∉ S) (y : E) := fixed ⟨_,hEB y.property⟩ p hp
  have hxD : x ∈ D := ⟨⟨hx, (Submodule.mem_iInf _).mpr fun p => hu p.val p.property⟩,hy⟩
  refine window_of_stable e W j he hdw S E ⟨x,hDE hxD⟩ hf huE ?_ hzE hw hz
  intro p hp i y
  rw [← heckeSum_eq]
  exact htE p hp i y


namespace Transport
variable {L : Type} [Group L] {e : G ≃* Points n} {p : Nat.Primes}
    {j : L →* G} {K : Subgroup L} (c : LocalChart e p j K)

include c in
theorem local_evalForm (x : automorphicForms (Fin n)) (t : L) (g : G) :
    evalForm e x (g * j t) = evalForm e (localRepresentation p (c.iso t) x) g := by
  change x.val (e (g * j t)) = _
  rw [map_mul, c.shift]
  change x.val ((e g).1 * padicToFiniteAdeles p (c.iso t), (e g).2 * 1) = _
  rw [mul_one]
  rfl

include c in
theorem unramified_evalForm (x : automorphicForms (Fin n)) :
    IsUnramifiedAt p x ↔ ∀ k ∈ K, (fun g => evalForm e x (g * j k)) = evalForm e x := by
  constructor
  · intro hx k hk
    funext g
    rw [local_evalForm c, mem_subgroupInvariants.mp hx _ ((c.compact _).mp hk)]
  · intro hx
    apply mem_subgroupInvariants.mpr
    intro k hk
    obtain ⟨t, rfl⟩ := c.iso.surjective k
    apply evalForm_injective e
    funext g
    rw [← local_evalForm c]
    exact congrFun (hx t ((c.compact _).mpr hk)) g

include c in
theorem evalForm_heckeSum (t : L) (i : Fin (n+1))
    (hd : (QuotientGroup.mk (c.iso t) :
      GL (Fin n) ℚ_[p] ⧸ integralSubgroup (Fin n) ℤ_[p] ℚ_[p]) =
      QuotientGroup.mk (diagOn (padicUnit p) (initSeg n i.val)))
    (x : automorphicForms (Fin n)) (hx : IsUnramifiedAt p x) (g : G) :
    (∑ᶠ b ∈ MulAction.orbit K (QuotientGroup.mk t : L ⧸ K),
      evalForm e x (g * j b.out)) = evalForm e (heckeSum p i.val x) g := by
  let ev : automorphicForms (Fin n) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) g).comp (evalForm e)
  rw [heckeSum_eq _ hx]
  simp_rw [local_evalForm c]
  exact hecke_orbit K _ c.iso c.compact isHeckePair_integralSubgroup_padic t _ hd
    (localRepresentation p) ⟨x,hx⟩ ev
end Transport

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.window_of_finite_hecke
