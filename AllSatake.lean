import ProductHecke

/-!
# Good Hecke operators on all vectors of a subquotient

The reference vector at an unramified place fixes a common scalar for
all restricted pure tensors that agree there. For a finite sum, the
union of the exceptional sets is finite. Adding a vector in the lower
space also preserves the equations, by stability under right translation.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open scoped Classical

noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Matrix Filter IsDedekindDomain
open MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.FlathDecomposition (Components restricted)
open AutomorphicRepresentation (Rep AdelicFunction)
open PiTensorProduct (tprod)
variable {F : Type} [Field F] [NumberField F]
open RamanujanSelberg (Pl KO hecke emb finitePlaceEmbedding Unif blockScalarDiagonal q)
open AutomorphicRepresentation (rt finiteAdelicInclusion FiniteAdeleRingOf)
variable {n : ℕ}

local instance (v : Pl ℚ) : CompactSpace (v.adicCompletionIntegers ℚ) := by
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let _ : Algebra ℤ ↥(v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toHomeomorph.symm.compactSpace

/-- The orbit is the image of the compact group of integral matrices in
the discrete space of cosets. -/
theorem finiteOrbit (v : Pl F) [CompactSpace (v.adicCompletionIntegers F)]
    (g : GL (Fin n) (v.adicCompletion F)) :
    (MulAction.orbit (KO v n) (g : _ ⧸ KO v n)).Finite := by
  let U := (v.adicCompletionIntegers F).toSubring
  let φ : GL (Fin n) U →* GL (Fin n) (v.adicCompletion F) := GeneralLinearGroup.map U.subtype
  have hU : CompactSpace U := inferInstanceAs (CompactSpace (v.adicCompletionIntegers F))
  have hR : IsTopologicalRing U := by unfold U; infer_instance
  have hm : CompactSpace (Matrix (Fin n) (Fin n) U) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → U))
  have ht : T1Space (Matrix (Fin n) (Fin n) U) :=
    inferInstanceAs (T1Space (Fin n → Fin n → U))
  have hcont : Continuous φ := by
    apply Continuous.of_coeHom_comp
    exact continuous_matrix fun i j => continuous_subtype_val.comp (Units.continuous_val.matrix_elem i j)
  have ho : IsOpen (U : Set (v.adicCompletion F)) := Valued.isOpen_valuationSubring _
  let W : Set (Matrix (Fin n) (Fin n) (v.adicCompletion F)) := {M | ∀ i j, M i j ∈ U}
  have hW : IsOpen W := by
    simp only [W, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      ho.preimage (continuous_id.matrix_elem i j)
  have hK : IsOpen (KO v n : Set (GL (Fin n) (v.adicCompletion F))) := by
    have h : (KO v n : Set (GL (Fin n) (v.adicCompletion F))) =
        Units.val ⁻¹' W ∩ (fun g => (g⁻¹).val) ⁻¹' W := by
      ext g
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨fun i j => (h.val i j).2, fun i j => (h.inv i j).2⟩
      · rintro ⟨h, h'⟩
        let x := Matrix.of fun i j => (⟨g.val i j, h i j⟩ : U)
        let y := Matrix.of fun i j => (⟨g.inv i j, h' i j⟩ : U)
        have inj : Function.Injective (U.subtype.mapMatrix (m := Fin n)) := by
          intro a b h
          apply Matrix.ext
          intro i j
          exact Subtype.ext (congrArg (fun m => m i j) h)
        have hx : U.subtype.mapMatrix x = g.val := rfl
        have hy : U.subtype.mapMatrix y = g⁻¹.val := rfl
        exact ⟨⟨x, y, inj (by rw [map_mul, hx, hy, g.mul_inv, map_one]),
          inj (by rw [map_mul, hx, hy, g.inv_mul, map_one])⟩, Units.ext rfl⟩
    rw [h]
    exact (hW.preimage Units.continuous_val).inter (hW.preimage Units.continuous_coe_inv)
  let : DiscreteTopology (_ ⧸ KO v n) := QuotientGroup.discreteTopology hK
  let f := fun x : GL (Fin n) U => (QuotientGroup.mk (φ x * g) : _ ⧸ KO v n)
  have hf : Continuous f := continuous_quot_mk.comp (hcont.mul continuous_const)
  have eq : MulAction.orbit (KO v n) (g : _ ⧸ KO v n) = Set.range f := by
    ext x
    constructor
    · rintro ⟨⟨_, ⟨k, rfl⟩⟩, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨_, ⟨k, rfl⟩⟩, rfl⟩
  rw [eq]
  exact (isCompact_range hf).finite_of_discrete

/-- The group permutes the cosets being summed, so the sum of translates
of a fixed vector is fixed. -/
theorem sphericalSum_fixed {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (K : Subgroup G) (ρ : Representation ℂ G V) (x : V)
    (fixed : ∀ k ∈ K, ρ k x = x)
    (g : G) (hf : (MulAction.orbit K (g : G ⧸ K)).Finite) :
    ∀ k ∈ K, ρ k (∑ h ∈ hf.toFinset, ρ h.out x) = ∑ h ∈ hf.toFinset, ρ h.out x := by
  intro k hk
  rw [map_sum]
  let u : K := ⟨k, hk⟩
  refine Finset.sum_bij' (fun h _ => u • h) (fun h _ => u⁻¹ • h) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    rw [Set.Finite.mem_toFinset] at hh ⊢
    obtain ⟨w, rfl⟩ := hh
    exact ⟨u * w, mul_smul u w _⟩
  · intro h hh
    rw [Set.Finite.mem_toFinset] at hh ⊢
    obtain ⟨w, rfl⟩ := hh
    exact ⟨u⁻¹ * w, mul_smul u⁻¹ w _⟩
  · exact fun _ _ => inv_smul_smul _ _
  · exact fun _ _ => smul_inv_smul _ _
  · intro h _
    rw [← Module.End.mul_apply, ← map_mul]
    have eq : (QuotientGroup.mk (k * h.out) : G ⧸ K) =
        QuotientGroup.mk ((u • h).out) := by
      change u • (QuotientGroup.mk h.out : G ⧸ K) = _
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
    have hK := QuotientGroup.eq.mp eq
    have hm := congrArg (ρ (k * h.out)) (fixed _ hK)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at hm
    exact hm.symm

private theorem sphericalSum {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (K : Subgroup G) (ρ : Representation ℂ G V) (x : V)
    (hx : ∀ y : V, (∀ k ∈ K, ρ k y = y) ↔ ∃ a : ℂ, y = a • x)
    (g : G) (hf : (MulAction.orbit K (g : G ⧸ K)).Finite) :
    ∃ a : ℂ, (∑ h ∈ hf.toFinset, ρ h.out x) = a • x := by
  have fixed := (hx x).mpr ⟨1, (one_smul _ x).symm⟩
  exact (hx _).mp (sphericalSum_fixed K ρ x fixed g hf)

theorem hecke_sum (v : Pl ℚ) (g : GL (Fin n) (v.adicCompletion ℚ))
    (φ : AdelicFunction ℚ n) :
    hecke v g φ = ∑ h ∈ (finiteOrbit v g).toFinset, rt (finitePlaceEmbedding v h.out) φ := by
  funext z
  rw [Finset.sum_apply, hecke, finsum_mem_eq_finite_toFinset_sum _ (finiteOrbit v g)]
  rfl

def heckeLinear (v : Pl ℚ) (g : GL (Fin n) (v.adicCompletion ℚ)) :
    Module.End ℂ (AdelicFunction ℚ n) where
  toFun := hecke v g
  map_add' φ ψ := by
    rw [hecke_sum, hecke_sum, hecke_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => rfl
  map_smul' a φ := by
    rw [RingHom.id_apply, hecke_sum, hecke_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl

theorem hecke_mem (π : Rep ℚ n) {φ : AdelicFunction ℚ n} (hφ : φ ∈ π.W)
    (v : Pl ℚ) (g : GL (Fin n) (v.adicCompletion ℚ)) :
    hecke v g φ ∈ π.W := by
  rw [hecke_sum]
  apply π.W.sum_mem
  intro h _
  rw [← singleEmb]
  exact (π.irr.1 φ hφ).2.2 _

private def scalar (c : Components ℚ n) (e : ∀ p, c.V p)
    (v : Pl ℚ) (g : GL (Fin n) (v.adicCompletion ℚ)) : ℂ :=
  Classical.epsilon fun a : ℂ =>
    (∑ h ∈ (finiteOrbit v g).toFinset, (c.fin v).π h.out (e (.inl v))) = a • e (.inl v)

private theorem tensorScalar {π : Rep ℚ n} {c : Components ℚ n} {e T}
    (he : c.Spherical e) (ht : c.IsProduct π e T) {y : ∀ p, c.V p}
    (hy : ∀ᶠ p in cofinite, y p = e p) :
    ∀ᶠ v : Pl ℚ in cofinite, ∀ g : GL (Fin n) (v.adicCompletion ℚ),
      hecke v g (T (tprod ℂ y)) - scalar c e v g • T (tprod ℂ y) ∈ π.W := by
  have hinj : Function.Injective (Sum.inl : Pl ℚ → FlathDecomposition.Place ℚ) :=
    fun _ _ h => Sum.inl.inj h
  filter_upwards [he, hinj.tendsto_cofinite.eventually hy] with v hv hey
  let L := T.comp ((PiTensorProduct.tprod ℂ).toLinearMap y (.inl v))
  have hL : L (y (.inl v)) = T (tprod ℂ y) := by
    change T (tprod ℂ (Function.update y (.inl v) (y (.inl v)))) = _
    rw [Function.update_eq_self]
  have act : ∀ g, L ((c.fin v).π g (y (.inl v))) -
      rt (finitePlaceEmbedding v g) (L (y (.inl v))) ∈ π.W := by
    intro g
    rw [hL, ← singleEmb v g]
    refine ht.finite _ _ y (Function.update y (.inl v) ((c.fin v).π g (y (.inl v))))
      hy (singleCoord v g) ?_ ?_
    · intro w
      by_cases eq : w = v
      · subst w
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (mt Sum.inl.inj eq), Function.update_of_ne eq,
          map_one, Module.End.one_apply]
    · intro w
      rw [Function.update_of_ne (by simp)]
  rw [← hL]

  intro g
  have ha : (∑ h ∈ (finiteOrbit v g).toFinset, (c.fin v).π h.out (y (.inl v))) =
      scalar c e v g • y (.inl v) := by
    rw [hey]
    exact Classical.epsilon_spec (sphericalSum _ (c.fin v).π (e (.inl v)) hv.2 g (finiteOrbit v g))
  rw [hecke_sum, ← map_smul, ← ha, map_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ (fun h _ => (Submodule.neg_mem_iff _).mp (by
    rw [neg_sub]
    exact act h.out))

private def good (π : Rep ℚ n) (c : Components ℚ n) (e : ∀ p, c.V p) :
    Submodule ℂ (AdelicFunction ℚ n) where
  carrier := {φ | ∀ᶠ v : Pl ℚ in cofinite, ∀ g, heckeLinear v g φ - scalar c e v g • φ ∈ π.W}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    refine Eventually.of_forall ?_
    intro v g
    rw [map_zero, smul_zero, sub_zero]
    exact π.W.zero_mem
  add_mem' := fun {φ ψ} hφ hψ => by
    simp only [Set.mem_ofPred_eq] at hφ hψ ⊢
    refine (Eventually.and hφ hψ).mono ?_
    rintro v ⟨hv, hw⟩ g
    rw [map_add, smul_add, add_sub_add_comm]
    exact π.W.add_mem (hv g) (hw g)
  smul_mem' := fun a φ hφ => by
    simp only [Set.mem_ofPred_eq] at hφ ⊢
    refine Eventually.mono hφ ?_
    intro v hv g
    rw [map_smul, smul_comm (scalar _ _ _ _) a, ← smul_sub]
    exact π.W.smul_mem _ (hv g)

/-- At almost all places every vector has the spherical eigenrelations
modulo the lower space. The exceptional set may depend on the vector. -/
theorem allSatakeWithParameters (h : type_of% Results.words) (π : Rep ℚ n)
    (φ : AdelicFunction ℚ n) (hv : φ ∈ π.V) :
    ∀ᶠ v in cofinite, ∃ s : Multiset ℂ, π.HasSatakeParameters v s ∧
      (∀ k ∈ KO v n, rt (finitePlaceEmbedding v k) φ = φ) ∧
      ∀ u, Unif v u → ∀ i ≤ n,
        hecke v (blockScalarDiagonal i u) φ -
          ((√(q v) : ℂ) ^ (i * (n-i)) * s.esymm i) • φ ∈ π.W := by
  by_cases hn : φ ∈ π.W
  · obtain ⟨_, _, _, _, _, hp⟩ := repSatake h π
    filter_upwards [sphericalEventually (π.aut φ hv).level, hp] with v hk hs
    obtain ⟨s, hs, _⟩ := hs
    exact ⟨s, hs, hk, fun _ _ _ _ => π.W.sub_mem (hecke_mem π hn _ _) (π.W.smul_mem _ hn)⟩
  obtain ⟨_, ⟨c, hc⟩, hf⟩ := (h.2.2.2.2.2.2.1.2 ℚ).1 n π
  obtain ⟨⟨e, he⟩, ht, _⟩ := (hf c).2 hc
  obtain ⟨T, hT⟩ := ht e he
  have hincl : π.V ≤ good π c e := by
    rw [← hT.onto]
    apply sup_le
    · rw [Submodule.map_le_iff_le_comap, restricted, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact tensorScalar he hT hy
    · intro ψ hψ
      change ∀ᶠ v : Pl ℚ in cofinite, ∀ g, hecke v g ψ - scalar c e v g • ψ ∈ π.W
      refine Eventually.of_forall ?_
      intro v g
      exact π.W.sub_mem (hecke_mem π hψ v g) (π.W.smul_mem _ hψ)
  have hv' : ∀ᶠ v : Pl ℚ in cofinite, ∀ g, hecke v g φ - scalar c e v g • φ ∈ π.W :=
    hincl hv
  filter_upwards [sphericalEventually (π.aut φ hv).level, hv'] with v hk hφ
  have heig (g : GL (Fin n) (v.adicCompletion ℚ)) :
      ∃! a : ℂ, hecke v g φ - a • φ ∈ π.W := by
    let a := scalar c e v g
    have ha := hφ g
    refine ⟨a, ha, fun b hb => ?_⟩
    by_contra hne
    have hsub : (b - a) • φ ∈ π.W := by
      rw [sub_smul]
      change hecke v g φ - a • φ ∈ π.W at ha
      convert π.W.sub_mem ha hb using 1
      abel
    exact hn ((π.W.smul_mem_iff (sub_ne_zero.mpr hne)).mp hsub)
  obtain ⟨s, hs, hw⟩ := satakeCoefficients v φ π.W hk heig
  exact ⟨s, ⟨hs, φ, hv, hn, hk, hw⟩, hk, hw⟩

theorem allSatake (h : type_of% Results.words) (π : Rep ℚ n)
    (φ : AdelicFunction ℚ n) (hv : φ ∈ π.V) :
    ∀ᶠ v in cofinite, ∃ s : Multiset ℂ, s.card = n ∧
      (∀ k ∈ KO v n, rt (finitePlaceEmbedding v k) φ = φ) ∧
      ∀ u, Unif v u → ∀ i ≤ n,
        hecke v (blockScalarDiagonal i u) φ -
          ((√(q v) : ℂ) ^ (i * (n-i)) * s.esymm i) • φ ∈ π.W := by
  filter_upwards [allSatakeWithParameters h π φ hv] with v hs
  obtain ⟨s, hs, hk, hw⟩ := hs
  exact ⟨s, hs.1, hk, hw⟩

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.allSatake
#print axioms GlnChallenge.Draft.Rational.allSatakeWithParameters
#print axioms GlnChallenge.Draft.Rational.sphericalSum_fixed
#print axioms GlnChallenge.Draft.Rational.hecke_sum
