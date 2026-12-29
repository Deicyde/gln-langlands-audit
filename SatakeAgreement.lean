import LocalProjection
import RationalInput
import ProductHecke

/-!
# From spherical vectors in adelic subquotients to the local Satake problem

We transport any specified eigenrelations in the global subquotient to one
vector of its irreducible local factor. The remaining identity concerns only
a local representation, its Weil–Deligne parameter, and its spherical line.
-/
noncomputable section
namespace GlnChallenge.Draft
open NumberField Filter Matrix
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (AdelicFunction Rep Fam rt)
open AutomorphicTensorProduct (Isob satI SphI)
open AutomorphicRepresentationsGL (plE)
open MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.FlathDecomposition (Components restricted)
open RamanujanSelberg (Pl KO hecke finitePlaceEmbedding blockScalarDiagonal)
open LocalCorrespondence (lf Irr WD)
open WeilDeligneDictionary (Spherical FinPar ptOf)
open WeilDeligneTheory (ptV locOf)
open LocalLanglandsTheory (finiteParameter)
open PiTensorProduct (tprod)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

private theorem finiteOrbitVia {L M : Type} [Group L] [Group M] (K : Subgroup L) (U : Subgroup M)
    (e : L ≃* M) (he : ∀ x, x ∈ K ↔ e x ∈ U) (hu : U.IsHeckePair)
    (t : L) : (MulAction.orbit K (QuotientGroup.mk t : L ⧸ K)).Finite := by
  let b : L ⧸ K ≃ M ⧸ U := Quotient.congr e.toEquiv (by
    intro g h
    change QuotientGroup.leftRel K g h ↔ QuotientGroup.leftRel U (e g) (e h)
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, he, map_mul, map_inv])
  have hb (g : L) : b (QuotientGroup.mk g) = QuotientGroup.mk (e g) := rfl
  have hf := hu.finite_image_mk (e t)
  rw [Subgroup.IsHeckePair.image_mk_eq_orbit] at hf
  apply (hf.preimage b.injective.injOn).subset
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨e k, (he k).mp k.property⟩, ?_⟩
  change QuotientGroup.mk (e k * e t) = b (QuotientGroup.mk (k.val * t))
  rw [hb, map_mul]

variable {n : ℕ} {π : Rep ℚ n} {c : Components ℚ n}

private def translate (v : Pl ℚ) (g : GL (Fin n) (v.adicCompletion ℚ)) :
    Module.End ℂ (AdelicFunction ℚ n) where
  toFun := rt (finitePlaceEmbedding v g)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- A local slot of a restricted tensor can be varied freely. Keeping every
other slot fixed gives a local intertwining map modulo the lower space. -/
private theorem slot {e T} (ht : c.IsProduct π e T) (v : Pl ℚ)
    (y : ∀ p, c.V p) (hy : ∀ᶠ p in cofinite, y p = e p) :
    ∃ L : (c.fin v).V →ₗ[ℂ] AdelicFunction ℚ n,
      (∀ g z, L ((c.fin v).π g z) - translate v g (L z) ∈ π.W) ∧
      L (y (.inl v)) = T (tprod ℂ y) := by
  let L := T.comp ((PiTensorProduct.tprod ℂ).toLinearMap y (.inl v))
  refine ⟨L, ?_, ?_⟩
  · intro g z
    let y' := Function.update y (.inl v) z
    have hyv : ∀ᶠ p in cofinite, y' p = e p := by
      filter_upwards [hy, eventually_cofinite_ne (.inl v)] with p hp hne
      rw [show y' p = y p from Function.update_of_ne hne _ _, hp]
    change T (tprod ℂ (Function.update y (.inl v) ((c.fin v).π g z))) -
      rt (finitePlaceEmbedding v g) (T (tprod ℂ y')) ∈ π.W
    rw [← singleEmb v g]
    refine ht.finite _ _ y' (Function.update y (.inl v) ((c.fin v).π g z))
      hyv (singleCoord v g) ?_ ?_
    · intro w
      unfold y'
      by_cases eq : w = v
      · subst w
        rw [Function.update_self, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (mt Sum.inl.inj eq), Function.update_of_ne eq,
          Function.update_of_ne (mt Sum.inl.inj eq), map_one, Module.End.one_apply]
    · intro w
      unfold y'
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
  · change T (tprod ℂ (Function.update y (.inl v) (y (.inl v)))) = _
    rw [Function.update_eq_self]

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- Every spherical system on an arbitrary representative in the quotient
is detected by a nonzero spherical vector in the chosen local factor. -/
theorem sphericalFactor (C : Coordinates n) {e T} (ht : c.IsProduct π e T)
    (p : Nat.Primes) (s : Multiset ℂ) (hs : π.HasSatakeParameters (rationalPlace p) s) :
    Spherical (c.fin (rationalPlace p)) s := by
  let v := rationalPlace p
  obtain ⟨hcard, φ, hv, hw, hk, he⟩ := hs
  have hstable : ∀ g, ∀ x ∈ π.W, translate v g x ∈ π.W := by
    intro g x hx
    change rt (finitePlaceEmbedding v g) x ∈ π.W
    rw [← singleEmb v g]
    exact (π.irr.1 _ hx).2.2 _
  have proj := localProjection (c.fin v).π (c.fin v).irr (translate v) π.W hstable φ hw
  obtain ⟨u, hu, act⟩ := proj (by
    intro B hB hL
    have hl : (restricted e).map T ≤ B := by
      rw [Submodule.map_le_iff_le_comap, restricted, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨L, hl, eq⟩ := slot ht v y hy
      change T (tprod ℂ y) ∈ B
      rw [← eq]
      exact hL L hl _
    exact (show π.V ≤ B by rw [← ht.onto]; exact sup_le hl hB) hv)
  refine ⟨hcard, u, hu, ?_, ?_⟩
  · intro g hg
    have hh := act Unit {()} (fun _ => g) 1 (by
      rw [Finset.sum_singleton, one_smul]
      change rt (finitePlaceEmbedding v g) φ - φ ∈ π.W
      rw [hk g hg, sub_self]
      exact π.W.zero_mem)
    simpa only [Finset.sum_singleton, one_smul] using hh
  · intro ϖ hϖ i hi
    let t : GL (Fin n) (v.adicCompletion ℚ) := blockScalarDiagonal i ϖ
    have hf := finiteOrbitVia (KO v n) _ (C.chart p).iso (C.chart p).compact
      Matrix.GeneralLinearGroup.isHeckePair_integralSubgroup_padic t
    have eq : hecke v t φ = ∑ h ∈ hf.toFinset, translate v h.out φ := by
      funext x
      rw [Finset.sum_apply, hecke, finsum_mem_eq_finite_toFinset_sum _ hf]
      rfl
    have hh := he ϖ hϖ i hi
    rw [eq] at hh
    rw [finsum_mem_eq_finite_toFinset_sum _ hf]
    exact act _ hf.toFinset (fun h => h.out) _ hh

variable {k : Fld} [NumberField k]

/-- On unramified isobaric sums the character parameter already has the
right Satake multiset, by the component clauses of the challenge. -/
theorem parameterSatake (h : type_of% Results.words) (A : Isob k)
    (v : AutomorphicTensorProduct.Pl k) (hv : SphI A v) :
    SymmetricPowerDeduction.Loc.Unr (l := locOf (ptV k v)) (finiteParameter (ptV k v) A) ∧
    SymmetricPowerDeduction.Loc.sat (l := locOf (ptV k v)) (finiteParameter (ptV k v) A) =
      satI A v := by
  have hc : Words.Components := h.1.2.2.2.2.1
  constructor
  · intro z hz
    obtain ⟨π, hπ, hz⟩ := Multiset.mem_bind.mp hz
    have hpar := (hc.parameters π.rk (ptV k v) π.f).2.2.2.2.2.1
    exact hpar.mp (hv π hπ) z hz
  · rw [SymmetricPowerDeduction.Loc.sat, finiteParameter, Multiset.map_bind, satI]
    apply Multiset.bind_congr
    intro π hπ
    obtain ⟨α, hα⟩ := (hc.satake k π v).1.mp (hv π hπ)
    have hsat := (hc.satake k π v).2 α hα
    exact hsat.2.trans hsat.1.symm

/-- Purely local compatibility of the spherical Hecke character and the
unramified Weil–Deligne parameter in the two conventions used by gln.
There are no global automorphic objects or symmetric powers in this test. -/
def LocalSatake (σ : k ≃+* ℚ) : Prop :=
  ∀ n, 0 < n → ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
    ∀ (v : Pl ℚ) (τ : Irr (lf v) n) (V : WD (lf v) n)
      (P : WeilDeligneTheory.Par (ptOf σ v)),
      (rec _ _ τ).Iso V → FinPar σ v V P →
      SymmetricPowerDeduction.Loc.Unr (l := locOf (ptOf σ v)) P →
      ∀ s, Spherical τ s → s = SymmetricPowerDeduction.Loc.sat (l := locOf (ptOf σ v)) P

/-- Reduce the finite part of `LocalAgreement` to local compatibility. -/
theorem finiteAgreement (σ : k ≃+* ℚ) (h : type_of% Results.words)
    (C : ∀ n, Coordinates n) (loc : LocalSatake σ)
    {n : ℕ} (hn : 0 < n) (A : Isob k) (a ε rec)
    (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (ψ : Fam ℚ n) (π : Rep ℚ n) (hm : Model.Has σ ψ A) (hπ : π.Rec rec ψ) :
    ∀ᶠ p in cofinite, ∀ s, π.HasSatakeParameters (rationalPlace p) s →
      s = satI A (indexing σ p) := by
  have fl := h.2.2.2.2.2.2.1.2 ℚ
  obtain ⟨_, ⟨c, hc⟩, hf⟩ := fl.1 n π
  have hrec := (((fl.2 a ε rec hr n π).2 ψ hπ).2.1 c).mp hc
  obtain ⟨⟨e, he⟩, ht, _⟩ := (hf c).2 hc
  obtain ⟨T, hT⟩ := ht e he
  filter_upwards [(indexing σ).injective.tendsto_cofinite.eventually (finiteWitness h A)]
    with p hp
  intro s hs
  let v := rationalPlace p
  obtain ⟨hu, heq⟩ := parameterSatake h A (indexing σ p) hp.1
  refine Eq.trans ?_ heq
  exact loc n hn a ε rec hr v (c.fin v) (ψ.fin v) _ (hrec.1 v)
    (hm.1 v) hu s (sphericalFactor (C n) hT p s hs)

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.sphericalFactor
#print axioms GlnChallenge.Draft.parameterSatake
#print axioms GlnChallenge.Draft.finiteAgreement
