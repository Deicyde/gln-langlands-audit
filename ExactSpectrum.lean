import ExactCenter
import CuspidalCompletion

/-!
# Recognition by the finite Hecke equations and the real Capelli polynomial

Only these equations will be needed on lower rank blocks. In particular
the recursion asks for no local parameter comparison at ramified places.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm
open AutomorphicRepresentation (Rep IsAut Stable Fam Formal HasVanishingConstantTerms)
open RamanujanSelberg (capelli)
open AutomorphicTensorProduct (Isob satI)
open LocalLanglandsTheory (isobaricInfinityType₂)
open MainClauses.ArithmeticGeometry
open KTypes (Space Part)
open JointCenter Transport Constituents
open Smooth (ev)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

local instance : NumberField (↥base) where
  to_charZero := inferInstance
  to_finiteDimensional :=
    (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm.toLinearEquiv.finiteDimensional

namespace Equations
variable {n : ℕ} {f : Space n} {c : ℂ → ℂ} {s : Nat.Primes → Multiset ℂ}

structure Vector (f : Space n) (c : ℂ → ℂ) (s : Nat.Primes → Multiset ℂ) : Prop where
  nonzero : f ≠ 0
  aut : IsAut f
  real : ∀ t, capelli (arch n) t f = c t • f
  finite : ∀ᶠ p in cofinite, SphericalAt f (rationalPlace p) (s p)

def Matches (n : ℕ) (c : ℂ → ℂ) (s : Nat.Primes → Multiset ℂ) : Prop :=
  ∃ A : Isob base, AutomorphicTensorProduct.rank A = n ∧
    (∀ᶠ p in cofinite, s p = satI A (indexing baseEquiv p)) ∧
    ∀ t, c t = ((isobaricInfinityType₂ A realPlace.embedding).map (t + ·)).prod

def Recognize (n : ℕ) : Prop :=
  ∀ (f : Space n) c s, Vector f c s → Matches n c s

theorem Vector.cyclic [NeZero n] (h : Vector f c s) :
    ∀ x ∈ generated f, IsAut x := by
  obtain ⟨y,rfl⟩ := toFC_of_exact h.aut h.real
  have incl : generated (evalForm (groupEquiv n) y) ≤ (evalForm (groupEquiv n)).range :=
    sInf_le (show (evalForm (groupEquiv n)).range ∈
      {B : Part n | Stable B ∧ evalForm (groupEquiv n) y ∈ B} from
        ⟨stable_fc firstGrowth,y,rfl⟩)
  intro x hx
  obtain ⟨z,rfl⟩ := incl hx
  exact form_isAut z

private lemma diff {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M]
    [Module ℂ M] [Module R M] [IsScalarTower ℂ R M] (z : R) (c : ℂ) (A : M) :
    (z - algebraMap ℂ R c) • A = 0 ↔ z • A = c • A := by
  rw [_root_.sub_smul,algebraMap_smul,sub_eq_zero]

theorem Vector.ordinary (h : Vector f c s) (π : Rep ℚ n) (hπ : π.V ≤ generated f) :
    Ordinary π := by
  obtain ⟨Y,rfl⟩ := slices_of_aut h.aut
  refine ⟨c,?_⟩
  intro x hx t
  obtain ⟨X,rfl⟩ := slices_of_aut (π.aut x hx)
  let z := CentralOrbit.gen n t - algebraMap ℂ (Center n) (c t)
  have eq (A : Slices n) : z • A = 0 ↔
      capelli (arch n) t (ev (groupEquiv n) A) = c t • ev (groupEquiv n) A := by
    rw [CentralOrbit.action, ← map_smul _ (c t), (Smooth.ev_inj _).eq_iff]
    exact diff (CentralOrbit.gen n t) (c t) A
  exact (eq X).mp (CentralOrbit.propagate z Y ((eq Y).mpr (h.real t)) X (hπ hx))

theorem vanishing (π : Rep ℚ n) (he : π.V = generated f) (hf : HasVanishingConstantTerms f) :
    ∀ x ∈ π.V, HasVanishingConstantTerms x := by
  have hm : f ∈ π.V := he.symm ▸ (show f ∈ generated f from Submodule.mem_sInf.mpr fun _ h => h.2)
  intro x hx
  apply (cuspidal_iff _ (π.aut _ hx)).mpr
  intro i hi hin
  have kill : π.V ≤ kernel π i := by
    rw [he]
    exact sInf_le (show kernel π i ∈ {B : Part n | Stable B ∧ f ∈ B} from
      ⟨(invariant_iff (U := kernel π i) (fun _ h => π.aut _ h.1)).mp (kernel_invariant π i),
        hm,(cuspidal_iff _ (π.aut _ hm)).mp hf i hi hin⟩)
  exact (kill hx).2

theorem cyclicModel [NeZero n] (h : Vector f c s) :
    ∃ π : Rep ℚ n, π.V = generated f ∧ f ∈ π.V ∧ f ∉ π.W := by
  obtain ⟨π,hπ,hv,hw⟩ := irreducibleQuotient (generated_stable f) h.cyclic
    (Submodule.mem_sInf.mpr fun _ h => h.2) h.nonzero
  exact ⟨π,le_antisymm hπ (sInf_le (show π.V ∈ {B : Part n | Stable B ∧ f ∈ B}
    from ⟨π.irr.2.1,hv⟩)),hv,hw⟩

theorem cuspidal [NeZero n] (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (foundation : type_of% Results.cusp_forms_equiv_irreducible_representations)
    (vec : Vector f c s) (van : HasVanishingConstantTerms f) : Matches n c s := by
  obtain ⟨π,he,hv,hw⟩ := cyclicModel vec
  have ho := vec.ordinary π he.le
  have hc : ∃ x ∉ π.W, π.V = generated x := ⟨f,hw,he⟩
  have ha := vanishing π he van
  obtain ⟨p⟩ := ordinaryPairing foundation π hc ho ha
  obtain ⟨ρ,hρ,hi⟩ := split_of_pairing (exact_all n) π hc ha (NeZero.pos n) p
  obtain ⟨a, ε, rec, hr⟩ := h.2.1.2.2.1
  have fl := (h.2.2.2.2.2.2.1.2 ℚ).2 a ε rec hr n
  obtain ⟨⟨ψ,hψ⟩,hu⟩ := fl ρ
  have hπ := ((hu ψ hψ).2.2 π).mpr hi
  have forms : Model.Forms rec baseEquiv := (h.2.2.2.2.1 a ε rec hr base ℚ baseEquiv).1
  have hformal := formal_of_cuspidal baseEquiv h a ε rec hr hψ hρ
  obtain ⟨A,hm⟩ := (forms.isobaric n ψ).2.1.mp (((forms.isobaric n ψ).1 .univ).1.mpr hformal)
  refine ⟨A,(forms.unique n ψ A hm).1,?_,?_⟩
  · filter_upwards [vec.finite, finiteAgreementViaInterior baseEquiv h transfer coordinates
      (intermediateSatake h) (NeZero.pos n) A a ε rec hr ψ π hm hπ] with p hp hag
    exact hag _ (hp.descend hv hw)
  obtain ⟨b,l,u,hb,_⟩ := orderedCentral π ψ hπ (algebraMap ℚ ℂ)
  have hs : Exponents ψ (isobaricInfinityType₂ A realPlace.embedding) :=
    ⟨b,l,u,hb,(orderedWeights baseEquiv realPlace A ψ hm _ b l u hb).symm⟩
  intro t
  exact smul_left_injective ℂ vec.nonzero
    ((vec.real t).symm.trans (capelli_exact π hπ hs ho t f hv))

open Polynomial in
theorem recover {x y : Multiset ℂ}
    (h : ∀ t : ℂ, (x.map (t + ·)).prod = (y.map (t + ·)).prod) : x = y := by
  let P (u : Multiset ℂ) := (u.map fun z => X - C (-z)).prod
  have hp (u : Multiset ℂ) (t : ℂ) : (P u).eval t = (u.map (t + ·)).prod := by
    simp [P,eval_multiset_prod,Multiset.map_map,sub_neg_eq_add]
  have he : P x = P y := Polynomial.funext fun t => by rw [hp,hp,h]
  have hr (u : Multiset ℂ) : (P u).roots = u.map (- ·) := by
    simpa only [Multiset.map_map,Function.comp_def,P] using
      roots_multiset_prod_X_sub_C (u.map (- ·))
  exact Multiset.map_injective neg_injective ((hr x).symm.trans (he ▸ hr y))

theorem recognizes (words : type_of% Results.words) (input : ∀ n, 0 < n → Recognize n) :
    (glnSpectrum (indexing baseEquiv) realPlace).Recognizes := by
  intro n hn f hf
  obtain ⟨Y,χ,s,hp,hfin,hi⟩ := probeOfForm hf
  obtain ⟨g,z,hz⟩ := hp.origin
  obtain ⟨B,hB,haut,hY⟩ := regular firstGrowth n g z
  have hy : ev (groupEquiv n) Y ∈ B := by rw [hz]; exact hY
  let c := fun t => χ (CentralOrbit.gen n t)
  have vec : Vector (ev (groupEquiv n) Y) c s := by
    refine ⟨Transport.nonzero _ hp.nonzero,haut _ hy,?_,(coordinates n).spherical hp⟩
    intro t
    rw [CentralOrbit.action]
    change ev _ (CentralOrbit.gen n t • Y) = _
    rw [hp.central,map_smul]
  obtain ⟨A,hrank,hgood,hpoly⟩ := input n (NeZero.pos n) _ _ _ vec
  refine ⟨A,hrank,?_,?_⟩
  · filter_upwards [hfin,hgood] with p ha hb
    exact fun a e => (ha a e).trans hb
  obtain ⟨π,_,hv,hw,_,_,a,ε,rec,hr,ψ,hψ,_,_⟩ :=
    classifiedQuotient words hB haut hy vec.nonzero
  obtain ⟨b,l,u,hb,he⟩ := orderedCentral π ψ hψ (algebraMap ℚ ℂ)
  let μ := fun i => u i + (l i : ℂ) / 2
  have e : χ = HC.Character.character (μ - rho n) := by
    ext z
    have hZ := Smooth.locus_mem (groupEquiv n) π.W _ Y (he hv) z
    rw [hp.central z, map_smul (ev (groupEquiv n)) (χ z), ← sub_smul] at hZ
    by_contra hne
    exact hw ((π.W.smul_mem_iff (sub_ne_zero.mpr hne)).mp hZ)
  have hμ : ArchMatch A realPlace μ := by
    apply archMatch_iff.mpr
    apply recover
    intro t
    rw [← hpoly,Multiset.map_map]
    unfold c CentralOrbit.gen
    rw [e,capelli_character,Finset.prod_eq_multiset_prod]
    rfl
  intro ξ ν hξ hν
  rw [hi ξ hξ,e] at hν
  exact (parameterComparison hμ ν).mp hν

theorem corrected (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (input : ∀ n, 0 < n → Recognize n) : Corrected :=
  correctedFromOriginal (indexing baseEquiv) realPlace transfer
    (recognizes words input) (allOutputs words transfer)

end Equations
end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.Equations.cuspidal
#print axioms GlnChallenge.Draft.Rational.Equations.corrected
