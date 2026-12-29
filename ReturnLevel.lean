module
public import FiniteTopology
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Compact open levels in the reverse comparison

Transport the open stabilizer through the inverse finite adelic coordinates.
Intersecting it with the subgroup of integral matrices with integral inverses
supplies a compact open level.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational
open Matrix NumberField IsDedekindDomain Filter Rat.HeightOneSpectrum JointCenter
open scoped IsDedekindDomain.FiniteAdeleRing Topology
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

private abbrev Tuples (R : Type) [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsFractionRing R ℚ] :=
  ∀ v : HeightOneSpectrum R, v.adicCompletionIntegers ℚ

private def inc (R : Type) [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsFractionRing R ℚ] : Tuples R → 𝔸ᶠ[R, ℚ] :=
  RestrictedProduct.structureMap (fun v : HeightOneSpectrum R => v.adicCompletion ℚ)
    (fun v => v.adicCompletionIntegers ℚ) cofinite

theorem finEquiv_symm_apply (x : 𝔸ᶠ[ℤ, ℚ]) (p : Nat.Primes) :
    finEquiv.symm x (place p) = Padic.adicCompletionEquiv (𝓞 ℚ) p (project ℤ p x) := by
  apply (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm_apply_eq.mp
  change project (𝓞 ℚ) p (finEquiv.symm x) = project ℤ p x
  rw [← toInt_spec]
  exact congrArg (project ℤ p) (finEquiv.apply_symm_apply x)

private theorem invCoord (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ f : Tuples ℤ → v.adicCompletionIntegers ℚ,
      Continuous f ∧ ∀ x, (f x).val = finEquiv.symm (inc ℤ x) v := by
  obtain ⟨p, rfl⟩ := (primesEquiv (R := 𝓞 ℚ)).symm.surjective v
  let e := PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p
  let w := (primesEquiv (R := ℤ)).symm p
  let _ : Algebra ℤ ↥(w.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  let d := (PadicInt.adicCompletionIntegersEquiv ℤ p).symm
  have h (x : Tuples ℤ) :
      (e (d (x w))).val = finEquiv.symm (inc ℤ x) (place p) := by
    unfold e d
    rw [finEquiv_symm_apply, PadicInt.coe_adicCompletionIntegersEquiv_apply,
      PadicInt.coe_adicCompletionIntegersEquiv_symm_apply]
    rfl
  refine ⟨fun x => e (d (x w)), ?_, h⟩
  apply continuous_induced_rng.mpr
  change Continuous (fun x : Tuples ℤ => (e (d (x w))).val)
  rw [show (fun x : Tuples ℤ => (e (d (x w))).val) =
      (fun x : Tuples ℤ => Padic.adicCompletionEquiv (𝓞 ℚ) p (project ℤ p (inc ℤ x))) from
    funext fun x => (h x).trans (finEquiv_symm_apply _ _)]
  exact (Padic.adicCompletionEquiv (𝓞 ℚ) p).continuous.comp
    ((Padic.adicCompletionEquiv ℤ p).symm.continuous.comp
      (continuous_subtype_val.comp (continuous_apply w)))

theorem finEquiv_symm_continuous : Continuous finEquiv.symm := by
  have hi : (𝓝 (0 : 𝔸ᶠ[ℤ, ℚ])) = Filter.map (inc ℤ) (𝓝 0) :=
    RestrictedProduct.nhds_zero_eq_map_structureMap
      (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
      (B := fun v => v.adicCompletionIntegers ℚ) (fun _ => Valued.isOpen_valuationSubring _)
  have hc : Continuous (inc (𝓞 ℚ)) :=
    (RestrictedProduct.isEmbedding_structureMap
      (R := fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ)
      (A := fun v => v.adicCompletionIntegers ℚ) (𝓕 := cofinite)).continuous
  choose f h he using invCoord
  have eq : finEquiv.symm ∘ inc ℤ = inc (𝓞 ℚ) ∘ fun x v => f v x :=
    funext fun x => DFunLike.ext _ _ fun v => (he v x).symm
  apply continuous_of_continuousAt_zero
  change Tendsto finEquiv.symm (𝓝 0) _
  rw [hi, tendsto_map'_iff]
  have ht : Continuous (finEquiv.symm ∘ inc ℤ) := eq.symm ▸ hc.comp (continuous_pi h)
  exact ht.tendsto 0

private theorem compactRing :
    ∃ U : Subring 𝔸ᶠ[ℤ, ℚ], IsOpen (U : Set 𝔸ᶠ[ℤ, ℚ]) ∧ CompactSpace U := by
  have hc (v : HeightOneSpectrum ℤ) : CompactSpace (v.adicCompletionIntegers ℚ) := by
    have : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).2⟩
    let _ : Algebra ℤ ↥(v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
    exact (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toHomeomorph.symm.compactSpace
  let U : Subring 𝔸ᶠ[ℤ, ℚ] :=
    { carrier := {x | ∀ v, x v ∈ v.adicCompletionIntegers ℚ}
      zero_mem' := fun v => (v.adicCompletionIntegers ℚ).zero_mem
      one_mem' := fun v => (v.adicCompletionIntegers ℚ).one_mem
      add_mem' := fun hx hy v => (v.adicCompletionIntegers ℚ).add_mem _ _ (hx v) (hy v)
      neg_mem' := fun hx v => (v.adicCompletionIntegers ℚ).neg_mem _ (hx v)
      mul_mem' := fun hx hy v => (v.adicCompletionIntegers ℚ).mul_mem _ _ (hx v) (hy v) }
  have h : Topology.IsOpenEmbedding (inc ℤ) :=
    RestrictedProduct.isOpenEmbedding_structureMap
      (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
      (A := fun v => v.adicCompletionIntegers ℚ) (fun _ => Valued.isOpen_valuationSubring _)
  have he : Set.range (inc ℤ) = (U : Set 𝔸ᶠ[ℤ, ℚ]) := RestrictedProduct.range_structureMap _ _
  refine ⟨U, he ▸ h.isOpen_range, isCompact_iff_compactSpace.mp ?_⟩
  rw [← he]
  exact isCompact_range h.continuous

private theorem compactGL (n : ℕ) :
    ∃ K : Subgroup (GL (Fin n) 𝔸ᶠ[ℤ, ℚ]), IsOpen (K : Set (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) ∧
      IsCompact (K : Set (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) := by
  obtain ⟨U,ho,hU⟩ := compactRing
  let f : GL (Fin n) U →* GL (Fin n) 𝔸ᶠ[ℤ, ℚ] := GeneralLinearGroup.map U.subtype
  have hm : CompactSpace (Matrix (Fin n) (Fin n) U) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → U))
  have ht : T1Space (Matrix (Fin n) (Fin n) U) :=
    inferInstanceAs (T1Space (Fin n → Fin n → U))
  have hf : Continuous f := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) U)).matrix_map continuous_subtype_val
    · exact (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) U)).matrix_map continuous_subtype_val
  refine ⟨f.range, ?_, isCompact_range hf⟩
  let W : Set (Matrix (Fin n) (Fin n) 𝔸ᶠ[ℤ, ℚ]) := {M | ∀ i j, M i j ∈ U}
  have hW : IsOpen W := by
    simp only [W, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      ho.preimage (continuous_id.matrix_elem i j)
  have h : (f.range : Set (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) =
      Units.val ⁻¹' W ∩ (fun g => (g⁻¹).val) ⁻¹' W := by
    ext g
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨fun i j => (k.val i j).2, fun i j => (k.inv i j).2⟩
    · rintro ⟨hx,hy⟩
      let x := Matrix.of fun i j => (⟨g.val i j, hx i j⟩ : U)
      let y := Matrix.of fun i j => (⟨g.inv i j, hy i j⟩ : U)
      have inj : Function.Injective (U.subtype.mapMatrix (m := Fin n)) := by
        intro a b h
        apply Matrix.ext
        intro i j
        exact Subtype.ext (congrArg (fun m => m i j) h)
      have he : U.subtype.mapMatrix x = g.val := rfl
      have he' : U.subtype.mapMatrix y = g⁻¹.val := rfl
      exact ⟨⟨x,y,inj (by rw [map_mul,he,he',g.mul_inv,map_one]),
        inj (by rw [map_mul,he,he',g.inv_mul,map_one])⟩, Units.ext rfl⟩
  rw [h]
  exact (hW.preimage Units.continuous_val).inter (hW.preimage Units.continuous_coe_inv)

theorem pullback_level {n : ℕ} (φ : Points n → ℂ)
    (h : IsOpen {g | ∀ x : Points n, φ (x.1 * matrixEquiv finEquiv n g, x.2) = φ x}) :
    ∃ U : Subgroup (GL (Fin n) 𝔸ᶠ[ℤ, ℚ]), IsOpen (U : Set (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) ∧
      IsCompact (U : Set (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) ∧ ∀ u ∈ U, ∀ x : Points n,
        φ (x.1 * u, x.2) = φ x := by
  let S : Subgroup (GL (Fin n) 𝔸ᶠ[ℤ, ℚ]) :=
    { carrier := {u | ∀ x : Points n, φ (x.1 * u, x.2) = φ x}
      one_mem' := fun x => by rw [mul_one]
      mul_mem' := fun {u v} hu hv x => by rw [← mul_assoc]; exact (hv (x.1 * u,x.2)).trans (hu x)
      inv_mem' := fun {u} hu x => by simpa using (hu (x.1 * u⁻¹,x.2)).symm }
  have hs : IsOpen (S : Set (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) := by
    have h' := h.preimage (show Continuous (matrixEquiv finEquiv n).symm from
      matrixEquiv_continuous _ finEquiv_symm_continuous n)
    simpa only [Set.preimage_ofPred_eq, MulEquiv.apply_symm_apply] using! h'
  obtain ⟨K,ho,hc⟩ := compactGL n
  exact ⟨K ⊓ S, ho.inter hs, hc.inter_right (S.isClosed_of_isOpen hs), fun _ hu => hu.2⟩

end GlnChallenge.Draft.Rational
end
end
#print axioms GlnChallenge.Draft.Rational.pullback_level
