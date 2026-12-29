module
public import IntegralTranspose
public import FormalConjecturesForMathlib.NumberTheory.Hecke.AdelicAction

/-!
# Commutativity of the actual FC Hecke operators

At a fixed prime this follows from the integral transpose calculation.
At distinct primes the embeddings have disjoint support. We use finite sums
of translations on all forms, identifying them with the FC operators on
the unramified subspace only.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix Matrix.GeneralLinearGroup Representation IsDedekindDomain
open scoped IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
variable {n : ℕ} {p q : Nat.Primes}

private theorem off (g : GL (Fin n) ℚ_[p]) (v : HeightOneSpectrum ℤ)
    (h : v ≠ placeOfPrime p) :
    (FiniteAdeleRing.evalRingHom ℤ ℚ v).mapMatrix (padicToFiniteAdeles p g).val = 1 := by
  apply Matrix.ext
  intro i j
  exact FiniteAdeleRing.localMatrix_apply_of_ne h
    (GeneralLinearGroup.map (Padic.adicCompletionEquiv ℤ p).toAlgEquiv.toRingEquiv.toRingHom
      g).val i j

theorem padic_commute (hpq : p ≠ q) (g : GL (Fin n) ℚ_[p]) (k : GL (Fin n) ℚ_[q]) :
    Commute (padicToFiniteAdeles p g) (padicToFiniteAdeles q k) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply DFunLike.ext
  intro v
  let f := (FiniteAdeleRing.evalRingHom ℤ ℚ v).mapMatrix (m := Fin n)
  suffices h : f ((padicToFiniteAdeles p g).val * (padicToFiniteAdeles q k).val) =
      f ((padicToFiniteAdeles q k).val * (padicToFiniteAdeles p g).val) from
    congrArg (fun M => M i j) h
  rw [map_mul, map_mul]
  by_cases h : v = placeOfPrime p
  · have hv : v ≠ placeOfPrime q := h ▸
      (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm.injective.ne hpq
    rw [show f _ = _ from off k v hv, mul_one, one_mul]
  · rw [show f _ = _ from off g v h, mul_one, one_mul]

theorem local_commute (hpq : p ≠ q) (g : GL (Fin n) ℚ_[p]) (k : GL (Fin n) ℚ_[q]) :
    Commute (localRepresentation p g) (localRepresentation q k) :=
  (padic_commute hpq g k).map (rightTranslation (Fin n))

def heckeCosets (n : ℕ) (p : Nat.Primes) (i : ℕ) :
    Finset (GL (Fin n) ℚ_[p] ⧸ integralSubgroup (Fin n) ℤ_[p] ℚ_[p]) :=
  (isHeckePair_integralSubgroup_padic.finite_image_mk
    (diagOn (padicUnit p) (initSeg n i))).toFinset

/-- A representative sum extending the operator to the ambient space. -/
def heckeSum (p : Nat.Primes) (i : ℕ) : Module.End ℂ (automorphicForms (Fin n)) :=
  ∑ c ∈ heckeCosets n p i, localRepresentation p c.out

variable {x : automorphicForms (Fin n)}

theorem heckeSum_eq (i : ℕ) (hp : IsUnramifiedAt p x) :
    heckeSum p i x = (adelicHeckeT p i ⟨x, hp⟩).val := by
  rw [heckeSum, LinearMap.sum_apply]
  let v : (localRepresentation p).subgroupInvariants (integralSubgroup (Fin n) ℤ_[p] ℚ_[p]) :=
    ⟨x,hp⟩
  change _ = ∑ c ∈ heckeCosets n p i, translateOn v c
  apply Finset.sum_congr rfl
  intro c _
  exact congrArg (translateOn v) (QuotientGroup.out_eq' c)

theorem local_hecke_commute (hpq : p ≠ q) (g : GL (Fin n) ℚ_[p]) (j : ℕ)
    (f : automorphicForms (Fin n)) :
    localRepresentation p g (heckeSum q j f) = heckeSum q j (localRepresentation p g f) := by
  rw [heckeSum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun c _ =>
    DFunLike.congr_fun (local_commute hpq g c.out).eq f

/-- Applying one operator preserves unramifiedness at every good prime. -/
theorem heckeSum_unramified (i : ℕ) (hp : IsUnramifiedAt p x) (hq : IsUnramifiedAt q x) :
    IsUnramifiedAt q (heckeSum p i x) := by
  by_cases h : q = p
  · subst q
    rw [heckeSum_eq i hp]
    exact (adelicHeckeT p i ⟨x, hp⟩).property
  · apply mem_subgroupInvariants.mpr
    intro k hk
    rw [local_hecke_commute h, mem_subgroupInvariants.mp hq k hk]

/-- Commutativity on forms unramified at both primes, including equal primes. -/
theorem hecke_commute (i j : ℕ) (hp : IsUnramifiedAt p x) (hq : IsUnramifiedAt q x) :
    heckeSum p i (heckeSum q j x) = heckeSum q j (heckeSum p i x) := by
  by_cases h : p = q
  · subst q
    rw [heckeSum_eq i hp, heckeSum_eq j hp,
      heckeSum_eq (p := p) i (adelicHeckeT p j ⟨x,hp⟩).property,
      heckeSum_eq (p := p) j (adelicHeckeT p i ⟨x,hp⟩).property]
    exact congrArg Subtype.val (Gelfand.integral_hecke_comm (localRepresentation p)
      isHeckePair_integralSubgroup_padic (diagOn (padicUnit p) (initSeg n i))
      (diagOn (padicUnit p) (initSeg n j)) ⟨x,hp⟩)
  · have hs (f : automorphicForms (Fin n)) : heckeSum p i f =
        ∑ c ∈ heckeCosets n p i, localRepresentation p c.out f := by
      rw [heckeSum, LinearMap.sum_apply]
    rw [hs, hs, map_sum]
    exact Finset.sum_congr rfl fun c _ => local_hecke_commute h c.out j x

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.heckeSum_unramified
#print axioms GlnChallenge.Draft.hecke_commute
