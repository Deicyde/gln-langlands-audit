module
public import FiniteAdeles

/-! # Continuity of the finite adelic coordinates over ℚ

At zero the restricted product topology is controlled by its open subgroup of
integral tuples. On that subgroup the change of coordinates is the product
of the local continuous equivalences, with the primes reindexed.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational
open Matrix NumberField IsDedekindDomain Filter Rat.HeightOneSpectrum
open scoped IsDedekindDomain.FiniteAdeleRing Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

private abbrev IntegralTuples (R : Type) [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsFractionRing R ℚ] :=
  ∀ v : HeightOneSpectrum R, v.adicCompletionIntegers ℚ

private def incl (R : Type) [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsFractionRing R ℚ] : IntegralTuples R → 𝔸ᶠ[R, ℚ] :=
  RestrictedProduct.structureMap (fun v : HeightOneSpectrum R => v.adicCompletion ℚ)
    (fun v => v.adicCompletionIntegers ℚ) cofinite

private theorem coord (v : HeightOneSpectrum ℤ) :
    ∃ f : IntegralTuples (𝓞 ℚ) → v.adicCompletionIntegers ℚ,
      Continuous f ∧ ∀ x, (f x).val = finEquiv (incl (𝓞 ℚ) x) v := by
  obtain ⟨p, rfl⟩ := (primesEquiv (R := ℤ)).symm.surjective v
  let e := PadicInt.adicCompletionIntegersEquiv ℤ p
  let d := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).symm
  have h (x : IntegralTuples (𝓞 ℚ)) :
      (e (d (x (place p)))).val = finEquiv (incl (𝓞 ℚ) x) (primesEquiv.symm p) := by
    unfold e d
    rw [finEquiv_apply, PadicInt.coe_adicCompletionIntegersEquiv_apply,
      PadicInt.coe_adicCompletionIntegersEquiv_symm_apply]
    rfl
  refine ⟨fun x => e (d (x (place p))), ?_, h⟩
  apply continuous_induced_rng.mpr
  change Continuous (fun x : IntegralTuples (𝓞 ℚ) => (e (d (x (place p)))).val)
  simp_rw [h, finEquiv_apply]
  exact (Padic.adicCompletionEquiv ℤ p).continuous.comp
    ((Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.continuous.comp
      (continuous_subtype_val.comp (continuous_apply (place p))))

theorem finEquiv_continuous : Continuous finEquiv := by
  have hi : (𝓝 (0 : 𝔸ᶠ[𝓞 ℚ, ℚ])) = Filter.map (incl (𝓞 ℚ)) (𝓝 0) :=
    RestrictedProduct.nhds_zero_eq_map_structureMap
      (R := fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ)
      (B := fun v => v.adicCompletionIntegers ℚ) (fun _ => Valued.isOpen_valuationSubring _)
  have hc : Continuous (incl ℤ) :=
    (RestrictedProduct.isEmbedding_structureMap
      (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
      (A := fun v => v.adicCompletionIntegers ℚ) (𝓕 := cofinite)).continuous
  choose f h he using coord
  have eq : finEquiv ∘ incl (𝓞 ℚ) = incl ℤ ∘ fun x v => f v x :=
    funext fun x => DFunLike.ext _ _ fun v => (he v x).symm
  apply continuous_of_continuousAt_zero
  change Tendsto finEquiv (𝓝 0) _
  rw [hi, tendsto_map'_iff]
  have ht : Continuous (finEquiv ∘ incl (𝓞 ℚ)) := eq.symm ▸ hc.comp (continuous_pi h)
  exact ht.tendsto 0

theorem matrixEquiv_continuous {A B : Type} [CommRing A] [CommRing B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃+* B) (he : Continuous e) (n : ℕ) :
    Continuous (matrixEquiv e n) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) A)).matrix_map he
  · exact (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) A)).matrix_map he

end GlnChallenge.Draft.Rational
end
end
#print axioms GlnChallenge.Draft.Rational.finEquiv_continuous
#print axioms GlnChallenge.Draft.Rational.matrixEquiv_continuous
