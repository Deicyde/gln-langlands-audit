import IsobaricWitnesses
import HeckeCoordinates

/-!
# A single adelic vector for all spherical Hecke operators

Fix the nonzero pure tensor supplied by the isobaric dictionary. At almost
every place its local factor spans the spherical line. Summing the translates
over a double coset preserves that line. Factorisation transports this identity
to the automorphic subquotient. Openness of the level gives literal invariance
of the chosen representative under almost every integral subgroup.

The last section builds a full set of Satake parameters and identifies the
scalars in the cuspidal case. For a general isobaric sum, comparison with
the given parameters and lifting to an eigenfunction are further steps.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open scoped Classical

noncomputable section
namespace GlnChallenge.Draft
open NumberField Matrix Filter IsDedekindDomain
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob)
open MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.FlathDecomposition (Components)
open AutomorphicRepresentation (Rep Fam IsAut)
open PiTensorProduct (tprod)
variable {F : Type} [Field F] [NumberField F]
open RamanujanSelberg (Pl KO hecke emb finitePlaceEmbedding)
open AutomorphicRepresentation (rt finiteAdelicInclusion FiniteAdeleRingOf)
variable {n : ℕ}

local instance (v : Pl ℚ) : CompactSpace (v.adicCompletionIntegers ℚ) := by
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let _ : Algebra ℤ ↥(v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toHomeomorph.symm.compactSpace

/-- The orbit is the image of the compact group of integral matrices in
the discrete space of cosets. -/
private theorem finiteOrbit (v : Pl F) [CompactSpace (v.adicCompletionIntegers F)]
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
private theorem sphericalSum {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (K : Subgroup G) (ρ : Representation ℂ G V) (x : V)
    (hx : ∀ y : V, (∀ k ∈ K, ρ k y = y) ↔ ∃ a : ℂ, y = a • x)
    (g : G) (hf : (MulAction.orbit K (g : G ⧸ K)).Finite) :
    ∃ a : ℂ, (∑ h ∈ hf.toFinset, ρ h.out x) = a • x := by
  have fixed := (hx x).mpr ⟨1, (one_smul _ x).symm⟩
  refine (hx _).mp ?_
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

def singleEntry (v : Pl F) : v.adicCompletion F →ₙ+* FiniteAdeleRingOf F :=
  { toFun := RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v
    map_zero' := RestrictedProduct.single_zero ..
    map_add' := fun _ _ => RestrictedProduct.single_add ..
    map_mul' := fun _ _ => by
      refine Eq.trans ?_ (RestrictedProduct.single_mul ..)
      rw [RestrictedProduct.single_eq_same] }

theorem singleEmb (v : Pl F) (g : GL (Fin n) (v.adicCompletion F)) :
    finiteAdelicInclusion (emb (singleEntry v) g) = finitePlaceEmbedding v g := by
  apply Units.ext
  change 1 + (1 + (g.val - 1).map (singleEntry v) - 1).map
    (fun x => ((0 : InfiniteAdeleRing F), x)) =
    1 + (g.val - 1).map (fun x => ((0 : InfiniteAdeleRing F), singleEntry v x))
  rw [add_sub_cancel_left]
  rfl

theorem singleCoord (v : Pl F) (g : GL (Fin n) (v.adicCompletion F))
    (w : Pl F) (i j : Fin n) :
    (Function.update (fun w : Pl F => (1 : GL (Fin n) (w.adicCompletion F))) v g w).val i j =
      (emb (singleEntry v) g).val i j w := by
  change _ = (1 + (g.val - 1).map (singleEntry v)) i j w
  rw [Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply]
  have h : (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRingOf F)) i j w =
      (1 : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hadd (x y : FiniteAdeleRingOf F) : (x + y) w = x w + y w := rfl
  rw [hadd, h]
  by_cases eq : w = v
  · subst w
    rw [Function.update_self]
    change _ = _ + RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v _ v
    rw [RestrictedProduct.single_eq_same, add_sub_cancel]
  · rw [Function.update_of_ne eq]
    change _ = _ + RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v _ w
    rw [RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm eq), add_zero]
    rfl

private theorem localEigen (v : Pl F) [CompactSpace (v.adicCompletionIntegers F)]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) (v.adicCompletion F)) V) (x : V)
    (hx : ∀ y : V, (∀ k ∈ KO v n, ρ k y = y) ↔ ∃ a : ℂ, y = a • x)
    (W : Submodule ℂ (AutomorphicRepresentation.AdelicFunction F n))
    (L : V →ₗ[ℂ] AutomorphicRepresentation.AdelicFunction F n)
    (hL : ∀ g, L (ρ g x) - rt (finitePlaceEmbedding v g) (L x) ∈ W)
    (g : GL (Fin n) (v.adicCompletion F)) :
    ∃ a : ℂ, hecke v g (L x) - a • L x ∈ W := by
  have hf := finiteOrbit v g
  obtain ⟨a, ha⟩ := sphericalSum _ ρ x hx g hf
  have eq : hecke v g (L x) =
      ∑ h ∈ hf.toFinset, rt (finitePlaceEmbedding v h.out) (L x) := by
    funext z
    rw [Finset.sum_apply, hecke, finsum_mem_eq_finite_toFinset_sum _ hf]
    rfl
  refine ⟨a, ?_⟩
  rw [eq, ← map_smul, ← ha, map_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ (fun h _ => (Submodule.neg_mem_iff _).mp (by
    rw [neg_sub]
    exact hL h.out))

/-- A restricted pure tensor is a simultaneous spherical Hecke eigenvector
in the subquotient at almost all places. This identifies the eigenline,
without computing the scalars through local reciprocity. -/
theorem tensorHecke [∀ v : Pl F, CompactSpace (v.adicCompletionIntegers F)]
    {π : Rep F n} {c : Components F n} {e T}
    (he : c.Spherical e) (ht : c.IsProduct π e T) {y : ∀ p, c.V p}
    (hy : ∀ᶠ p in cofinite, y p = e p) :
    ∀ᶠ v : Pl F in cofinite,
      (∀ g ∈ KO v n, rt (finitePlaceEmbedding v g) (T (tprod ℂ y)) - T (tprod ℂ y) ∈ π.W) ∧
      ∀ g : GL (Fin n) (v.adicCompletion F),
        ∃ a : ℂ, hecke v g (T (tprod ℂ y)) - a • T (tprod ℂ y) ∈ π.W := by
  have hinj : Function.Injective (Sum.inl : Pl F → FlathDecomposition.Place F) :=
    fun _ _ h => Sum.inl.inj h
  filter_upwards [he, hinj.tendsto_cofinite.eventually hy] with v hv hey
  let L := T.comp ((PiTensorProduct.tprod ℂ).toLinearMap y (.inl v))
  have hL : L (y (.inl v)) = T (tprod ℂ y) := by
    change T (tprod ℂ (Function.update y (.inl v) (y (.inl v)))) = _
    rw [Function.update_eq_self]
  have fixed : ∀ z : c.V (.inl v), (∀ g ∈ KO v n, (c.fin v).π g z = z) ↔
      ∃ a : ℂ, z = a • y (.inl v) := by rw [hey]; exact hv.2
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
  refine ⟨?_, localEigen v (c.fin v).π (y (.inl v)) fixed π.W L act⟩
  intro g hg
  have hx := act g
  rw [(fixed _).mpr ⟨1, (one_smul _ _).symm⟩ g hg] at hx
  simpa only [neg_sub] using π.W.neg_mem hx

open scoped Topology

/-- A family supported at a single varying place tends to zero in the
finite adeles when its entries are integral. -/
private theorem vanishingEntry (x : ∀ v : Pl F, v.adicCompletionIntegers F) :
    Tendsto (fun v => singleEntry v (x v)) cofinite (𝓝 0) := by
  let a := fun v : Pl F => Function.update (0 : ∀ w : Pl F, w.adicCompletionIntegers F) v (x v)
  have ha : Tendsto a cofinite (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun w => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cofinite_ne w] with v hv
    exact (Function.update_of_ne (Ne.symm hv) _ _).symm
  let b := RestrictedProduct.structureMap (fun w : Pl F => w.adicCompletion F)
    (fun w => w.adicCompletionIntegers F) cofinite
  have hb : Continuous b := RestrictedProduct.isEmbedding_structureMap.continuous
  have hh := (hb.tendsto _).comp ha
  have eq : b ∘ a = fun v => singleEntry v (x v) := by
    funext v
    apply FiniteAdeleRing.ext
    intro w
    change (a v w).val = RestrictedProduct.single
      (fun w : Pl F => w.adicCompletionIntegers F) v (x v).val w
    by_cases hw : w = v
    · subst w
      rw [RestrictedProduct.single_eq_same]
      simp [a]
    · rw [RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm hw)]
      simp [a, hw]
  rw [eq] at hh
  exact hh

private theorem vanishingMatrix (g : ∀ v : Pl F, GL (Fin n) (v.adicCompletionIntegers F)) :
    Tendsto (fun v => (emb (singleEntry v)
      (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype (g v))).val)
      cofinite (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have h := vanishingEntry (F := F) (fun v => ((g v).val - 1) i j)
  have h' := (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRingOf F)) i j)).add h
  rw [add_zero] at h'
  refine h'.congr' (.of_forall fun v => ?_)
  change _ = (1 + ((v.adicCompletionIntegers F).subtype.mapMatrix (g v).val - 1).map
    (singleEntry v)) i j
  rw [Matrix.add_apply, Matrix.map_apply, ← map_one (v.adicCompletionIntegers F).subtype.mapMatrix,
    ← map_sub]
  rfl

private theorem vanishingGL (g : ∀ v : Pl F, GL (Fin n) (v.adicCompletionIntegers F)) :
    Tendsto (fun v => emb (singleEntry v)
      (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype (g v)))
      cofinite (𝓝 1) := by
  apply Units.isEmbedding_embedProduct.tendsto_nhds_iff.mpr
  refine (vanishingMatrix g).prodMk_nhds ?_
  have hi := vanishingMatrix (fun v => (g v)⁻¹)
  simp only [map_inv] at hi
  exact (MulOpposite.continuous_op.tendsto _).comp hi

/-- An open stabilizer contains every local integral subgroup except
possibly those at finitely many places. -/
theorem sphericalEventually {φ : AutomorphicRepresentation.AdelicFunction F n}
    (ho : IsOpen {k | rt (finiteAdelicInclusion k) φ = φ}) :
    ∀ᶠ v : Pl F in cofinite, ∀ k ∈ KO v n, rt (finitePlaceEmbedding v k) φ = φ := by
  let P := fun v : Pl F => fun g : GL (Fin n) (v.adicCompletionIntegers F) =>
    rt (finitePlaceEmbedding v (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype g)) φ = φ
  have choose (v : Pl F) : ∃ g, P v g → ∀ x, P v x := by
    by_cases h : ∀ x, P v x
    · exact ⟨1, fun _ => h⟩
    · push Not at h
      obtain ⟨g, hg⟩ := h
      exact ⟨g, fun h => (hg h).elim⟩
  choose g hg using choose
  have op := ho.mem_nhds (x := 1) (by
    change rt (finiteAdelicInclusion 1) φ = φ
    rw [map_one]
    funext x
    simp [rt])
  filter_upwards [(vanishingGL g).eventually op] with v hv
  rintro _ ⟨k, rfl⟩
  apply hg v _ k
  unfold P
  rw [← singleEmb]
  exact hv

/-- Over the rationals, the same vector is literally invariant under almost
all the integral subgroups and satisfies every spherical Hecke equation in
the subquotient. Each scalar is unique because the vector survives there. -/
theorem sphericalModel (h : type_of% Results.words) {k : Fld} [NumberField k]
    (σ : k ≃+* ℚ) (A : Isob k) :
    ∃ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec ∧
      ∃ (ψ : Fam ℚ (AutomorphicTensorProduct.rank A))
        (π : Rep ℚ (AutomorphicTensorProduct.rank A))
        (φ : AutomorphicRepresentation.AdelicFunction ℚ (AutomorphicTensorProduct.rank A)),
        Model.Has σ ψ A ∧ π.Rec rec ψ ∧ π.Admissible ∧
        φ ∈ π.V ∧ φ ∉ π.W ∧ φ ≠ 0 ∧ IsAut φ ∧
        ∀ᶠ v : Pl ℚ in cofinite,
          (∀ g ∈ KO v (AutomorphicTensorProduct.rank A), rt (finitePlaceEmbedding v g) φ = φ) ∧
          ∀ g, ∃! a : ℂ, hecke v g φ - a • φ ∈ π.W := by
  obtain ⟨a, ε, rec, hrec, ψ, π, c, hψ, hπ, hadm, _, _, e, T, he, ht, y, hy,
    hv, hw, hz, haut⟩ := productModel h σ A
  refine ⟨a, ε, rec, hrec, ψ, π, T (tprod ℂ y), hψ, hπ, hadm, hv, hw, hz, haut, ?_⟩
  filter_upwards [sphericalEventually haut.level, tensorHecke he ht hy] with v hk hφ
  refine ⟨hk, fun g => ?_⟩
  obtain ⟨a, ha⟩ := hφ.2 g
  refine ⟨a, ha, ?_⟩
  intro b hb
  by_contra hn
  have hsub : (b - a) • T (tprod ℂ y) ∈ π.W := by
    rw [sub_smul]
    convert π.W.sub_mem ha hb using 1
    abel
  exact hw ((π.W.smul_mem_iff (sub_ne_zero.mpr hn)).mp hsub)

#print axioms tensorHecke
#print axioms sphericalModel

/-! ## Satake parameters and the cuspidal case -/

open RamanujanSelberg (Unif blockScalarDiagonal q Sat)
open AutomorphicRepresentation (AdelicFunction)

theorem uniformizerExists (v : Pl F) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp (-1 : ℤ))
  have hn : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact WithZero.exp_ne_zero hx.symm
  exact ⟨Units.mk0 x hn, hx⟩

theorem sameCoset (v : Pl F) (i : ℕ) {x y : (v.adicCompletion F)ˣ}
    (hx : Unif v x) (hy : Unif v y) :
    (QuotientGroup.mk (blockScalarDiagonal i x) : _ ⧸ KO v n) =
      QuotientGroup.mk (blockScalarDiagonal i y) := by
  have integral (t s : (v.adicCompletion F)ˣ) (ht : Unif v t) (hs : Unif v s) :
      (t⁻¹ * s).val ∈ v.adicCompletionIntegers F := by
    change Valued.v (t⁻¹.val * s.val) ≤ 1
    rw [map_mul, show Valued.v t⁻¹.val = (Valued.v t.val)⁻¹ by
      rw [Units.val_inv_eq_inv_val, map_inv₀], ht, hs,
      inv_mul_cancel₀ WithZero.exp_ne_zero]
  let u : (v.adicCompletionIntegers F)ˣ :=
    ⟨⟨_, integral x y hx hy⟩, ⟨_, integral y x hy hx⟩,
      Subtype.ext (by change (x⁻¹ * y : (v.adicCompletion F)ˣ).val * (y⁻¹ * x).val = 1
                      rw [← Units.val_mul]; group; rfl),
      Subtype.ext (by change (y⁻¹ * x : (v.adicCompletion F)ˣ).val * (x⁻¹ * y).val = 1
                      rw [← Units.val_mul]; group; rfl)⟩
  apply QuotientGroup.eq.mpr
  refine ⟨blockScalarDiagonal i u, Units.ext ?_⟩
  change (v.adicCompletionIntegers F).subtype.mapMatrix
      (diagonal fun a : Fin n => if a.val < i then u.val else 1) =
    (diagonal fun a : Fin n => if a.val < i then x⁻¹.val else 1) *
    (diagonal fun a : Fin n => if a.val < i then y.val else 1)
  rw [diagonal_mul_diagonal]
  apply Matrix.ext
  intro j l
  by_cases e : j = l
  · subst l
    by_cases hj : j.val < i <;> simp [hj, u]
  · simp [e]

private theorem heckeOne (v : Pl F) (φ : AdelicFunction F n)
    (hk : ∀ k ∈ KO v n, rt (finitePlaceEmbedding v k) φ = φ) :
    hecke v (1 : GL (Fin n) (v.adicCompletion F)) φ = φ := by
  let a := (QuotientGroup.mk 1 : _ ⧸ KO v n)
  have hs : MulAction.orbit (KO v n) a = {a} := by
    ext b
    constructor
    · rintro ⟨k, rfl⟩
      change (QuotientGroup.mk (k.val * 1) : _ ⧸ KO v n) = QuotientGroup.mk 1
      rw [mul_one, QuotientGroup.eq, mul_one]
      exact (KO v n).inv_mem k.2
    · rintro (rfl : b = a)
      exact MulAction.mem_orbit_self _
  have hm : a.out ∈ KO v n := by
    have he : (QuotientGroup.mk 1 : _ ⧸ KO v n) = QuotientGroup.mk a.out :=
      (QuotientGroup.out_eq' a).symm
    simpa using QuotientGroup.eq.mp he
  funext z
  rw [hecke, hs, finsum_mem_singleton]
  exact congrFun (hk _ hm) z

/-- The Hecke equations determine one multiset working for every choice
of uniformizer. This uses the FC analytic normalization. -/
theorem satakeCoefficients (v : Pl F) (φ : AdelicFunction F n)
    (W : Submodule ℂ (AdelicFunction F n))
    (hk : ∀ g ∈ KO v n, rt (finitePlaceEmbedding v g) φ = φ)
    (he : ∀ g, ∃! a : ℂ, hecke v g φ - a • φ ∈ W) :
    ∃ s : Multiset ℂ, s.card = n ∧ ∀ ϖ, Unif v ϖ → ∀ i ≤ n,
      hecke v (blockScalarDiagonal i ϖ) φ -
        ((√(q v) : ℂ) ^ (i * (n-i)) * s.esymm i) • φ ∈ W := by
  obtain ⟨ϖ, hϖ⟩ := uniformizerExists v
  have ex (j : Fin (n+1)) := he (blockScalarDiagonal j.val ϖ)
  let a := fun j => (ex j).choose
  have ha : a 0 = 1 := by
    apply (ex 0).unique (ex 0).choose_spec.1
    have e : blockScalarDiagonal (n := n) (0 : Fin (n+1)).val ϖ = 1 := by
      apply Units.ext
      simp [blockScalarDiagonal]
    rw [e, heckeOne v φ hk, one_smul, sub_self]
    exact W.zero_mem
  have hp : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (by
    simpa only [ne_eq, Ideal.absNorm_eq_zero_iff] using v.ne_bot)
  obtain ⟨hc, heq⟩ := (analyticRoots_eq_iff hp ha _).mp rfl
  refine ⟨_, hc, ?_⟩
  intro x hx i hi
  let j : Fin (n+1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have hj : hecke v (blockScalarDiagonal i ϖ) φ - a j • φ ∈ W :=
    (ex j).choose_spec.1
  rw [heq] at hj
  have e : hecke v (blockScalarDiagonal i x) φ = hecke v (blockScalarDiagonal i ϖ) φ := by
    funext z
    rw [hecke, hecke, sameCoset (n := n) v i hx hϖ]
  rw [e]
  exact hj

open AutomorphicRepresentationsGL (Cusp plE)
open MainClauses.ArithmeticGeometry.FlathDecomposition (restricted)

/-- A single vector realizes the Hecke equations in an arbitrary irreducible
adelic subquotient over ℚ at all but finitely many places. The scalars come
from a full rank Satake multiset for every uniformizer at that place. -/
theorem repSatake (h : type_of% Results.words) (π : Rep ℚ n) :
    ∃ φ ∈ π.V, φ ∉ π.W ∧ φ ≠ 0 ∧ IsAut φ ∧
      ∀ᶠ v in cofinite, ∃ s : Multiset ℂ, π.HasSatakeParameters v s ∧
        (∀ k ∈ KO v n, rt (finitePlaceEmbedding v k) φ = φ) ∧
        ∀ ϖ, Unif v ϖ → ∀ i ≤ n,
          hecke v (blockScalarDiagonal i ϖ) φ -
            ((√(q v) : ℂ) ^ (i * (n-i)) * s.esymm i) • φ ∈ π.W := by
  obtain ⟨_, ⟨c, hc⟩, hf⟩ := (h.2.2.2.2.2.2.1.2 ℚ).1 n π
  obtain ⟨⟨e, he⟩, ht, _⟩ := (hf c).2 hc
  obtain ⟨T, hT⟩ := ht e he
  have hgen : ∃ y, (∀ᶠ p in cofinite, y p = e p) ∧ T (tprod ℂ y) ∉ π.W := by
    by_contra! hall
    have hl : (restricted e).map T ≤ π.W := by
      rw [Submodule.map_le_iff_le_comap, restricted, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact hall y hy
    exact π.irr.2.2.1.ne ((sup_eq_right.mpr hl).symm.trans hT.onto)
  obtain ⟨y, hy, hn⟩ := hgen
  let φ := T (tprod ℂ y)
  have hv : φ ∈ π.V := by
    rw [← hT.onto]
    apply Submodule.mem_sup_left
    exact ⟨_, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩
  change φ ∉ π.W at hn
  have haut := π.aut φ hv
  refine ⟨φ, hv, hn, fun hz => hn (hz.symm ▸ π.W.zero_mem), haut, ?_⟩
  filter_upwards [sphericalEventually haut.level, tensorHecke he hT hy] with v hk hφ
  have heig (g : GL (Fin n) (v.adicCompletion ℚ)) :
      ∃! a : ℂ, hecke v g φ - a • φ ∈ π.W := by
    obtain ⟨a, ha⟩ := hφ.2 g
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

/-- In the cuspidal case, the dictionary identifies the previously unknown
multiset, and the lower space is zero. No unitarity hypothesis is needed. -/
theorem cuspSatake (h : type_of% Results.words) {k : Fld} [NumberField k]
    (σ : k ≃+* ℚ) (hn : 0 < n) (π : Cusp k (Fin n)) :
    ∃ ρ : Rep ℚ n, Model.Carries σ π ρ ∧ ρ.Cuspidal ∧
      ∃ φ ∈ ρ.V, φ ≠ 0 ∧ IsAut φ ∧
        ∀ᶠ v : Pl ℚ in cofinite, (π.loc (plE σ v)).Sph ∧
          Sat v φ (AutomorphicTensorProduct.sat (π.loc (plE σ v))) := by
  obtain ⟨a, ε, rec, hrec⟩ := h.2.1.2.2.1
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hrec k ℚ σ).1
  obtain ⟨ρ, hρ, _⟩ := (forms.bijection n).1 hn π
  have hc := forms.cuspidal n hn π ρ hρ
  obtain ⟨φ, hv, _, hne, haut, hf⟩ := repSatake h ρ
  refine ⟨ρ, hρ, hc.cuspidal, φ, hv, hne, haut, ?_⟩
  filter_upwards [hf] with v hφ
  obtain ⟨s, hs, hk, he⟩ := hφ
  obtain ⟨hsph, hparam⟩ := (hc.satake v s).mp hs
  rw [hparam]
  refine ⟨hsph, hs.1, fun g hg x => congrFun (hk g hg) x, ?_⟩
  intro ϖ hϖ i hi x
  have hh := he ϖ hϖ i hi
  rw [hc.cuspidal.2.1, Submodule.mem_bot, sub_eq_zero] at hh
  simpa only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_pow] using congrFun hh x

#print axioms satakeCoefficients
#print axioms repSatake
#print axioms cuspSatake

end GlnChallenge.Draft
end
