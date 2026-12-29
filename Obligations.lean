import RealAgreement
import ReturnForm
import AllSatake
import SatakeFrobenius
import SliceEstimate
import CapelliWeight

/-!
# The four comparisons for the corrected symmetric-power statement

* `supportFamily`, `weakSupport` and `localAgreement` separate global support
  from the remaining local spherical calculation.
* `windows` isolates a finiteness problem in the kernel of a subquotient.
* `cuspRealizes` and `cuspTransfer` require only the indicated gln statements.
* `correctedAlgebraic` uses the geometric compatibility in the integral case.
* `correctedOfBounds` and `correctedOfLocalEstimate` give the general implications.
-/

/-!
## Weak support and the local comparison

For a general subquotient we ask for a formal sum with the same
unramified data and multiset of real exponents. Bad primes, the
ordering, and the signs at the real place are unrestricted.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (AdelicFunction Rep Fam Formal)
open AutomorphicTensorProduct (Isob satI)
open MainClauses.ArithmeticGeometry
open ArchimedeanLanglandsParameter (IsOrderedWeightBasis)
open JointCenter (Center Slices)
open Transport
open Smooth (ev locus)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {k : Fld} [NumberField k] (σ : k ≃+* ℚ) (w : InfinitePlace k)

/-- Only parameter families occur in the conclusion. The finite
representatives may be chosen identically at almost all places. -/
def NearSupport : Prop :=
  ∀ (n : ℕ) [NeZero n] (π : Rep ℚ n), π.Admissible → ¬π.Cuspidal →
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
    ∀ ψ : Fam ℚ n, π.Rec rec ψ → ¬ Formal rec ψ .univ →
    (∃ c : FlathDecomposition.Components ℚ n, c.HasLocalComponents π ∧ c.Rec rec ψ) →
    ∀ b (l : Fin n → ℤ) u, IsOrderedWeightBasis (ψ.inf (algebraMap ℚ ℂ)) b l u →
      ∃ ψ' : Fam ℚ n, Formal rec ψ' .univ ∧ (∀ᶠ v in cofinite, ψ.fin v = ψ'.fin v) ∧
        ∃ (b' : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (l' : Fin n → ℤ) (u' : Fin n → ℂ), IsOrderedWeightBasis (ψ'.inf (algebraMap ℚ ℂ)) b' l' u' ∧
          (Finset.univ.val.map fun i => u i + (l i : ℂ) / 2) =
          (Finset.univ.val.map fun i => u' i + (l' i : ℂ) / 2)

/-- Scalar actions on a nonzero class determine all the real trace moments. -/
theorem traceMoments {π : Rep ℚ n} {φ : AdelicFunction ℚ n}
    (hv : φ ∈ π.V) (hn : φ ∉ π.W) {μ : Fin n → ℂ}
    (he : π.V ≤ locus (groupEquiv n) π.W (HC.Character.character (μ - rho n)))
    {t : ℕ → ℂ} (ht : ∀ i, powerTrace (arch n) i φ - t i • φ ∈ π.W) (i : ℕ) :
    t i = ∑ b, HC.moment (HC.shift (μ - rho n)) i b := by
  let χ := HC.Character.character (μ - rho n)
  have hχ : HasHarishChandraParameter χ μ := HC.Character.character_weight _
  rw [← HC.trace_value hχ i]
  obtain ⟨Y,rfl⟩ := slices_of_aut (π.aut _ hv)
  have hZ := Smooth.locus_mem (groupEquiv n) π.W χ Y (he hv) (HC.traceCentral n i)
  have e := ht i
  change powerTrace (arch n) i (realize (groupEquiv n) Y) - t i • ev (groupEquiv n) Y ∈ π.W at e
  rw [trace_apply _ _ arch_map] at e
  change ev (groupEquiv n) ((HC.traceCentral n i) • Y) - _ ∈ π.W at e
  have hc := π.W.sub_mem hZ e
  rw [sub_sub_sub_cancel_left, ← sub_smul] at hc
  by_contra h
  exact hn ((π.W.smul_mem_iff (sub_ne_zero.mpr h)).mp hc)

include σ in
theorem formal_of_cuspidal (h : type_of% Results.words)
    (a ε rec) (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {π : Rep ℚ n} {ψ : Fam ℚ n} (hπ : π.Rec rec ψ) (hc : π.Cuspidal) :
    Formal rec ψ .univ := by
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  obtain ⟨f,hf,_⟩ := (forms.bijection n).2 π hc
  have hm := ((forms.cuspidal n hc.1 f π hf).parameters ψ).mp hπ
  exact ((forms.isobaric n ψ).1 .univ).1.mp ((forms.isobaric n ψ).2.1.mpr ⟨_,hm⟩)

/-- Match the real central character and the family at almost all
places before comparing spherical scalars. -/
theorem supportFamily (h : type_of% Results.words) (near : NearSupport) [NeZero n]
    (π : Rep ℚ n) (ha : π.Admissible) (a ε rec)
    (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (ψ : Fam ℚ n) (hπ : π.Rec rec ψ)
    (hc : ∃ c : FlathDecomposition.Components ℚ n, c.HasLocalComponents π ∧ c.Rec rec ψ) :
    ∃ (A : Isob k) (ψ' : Fam ℚ n), AutomorphicTensorProduct.rank A = n ∧
      Model.Has σ ψ' A ∧ (∀ᶠ v in cofinite, ψ.fin v = ψ'.fin v) ∧
      ∃ μ : Fin n → ℂ, Finset.univ.val.map μ =
        LocalLanglandsTheory.isobaricInfinityType₂ A w.embedding ∧
        π.V ≤ locus (groupEquiv n) π.W (HC.Character.character (μ - rho n)) := by
  let τ := algebraMap ℚ ℂ
  obtain ⟨b,l,u,hb,he⟩ := orderedCentral π ψ hπ τ
  have H : ∃ ψ' : Fam ℚ n, Formal rec ψ' .univ ∧ (∀ᶠ v in cofinite, ψ.fin v = ψ'.fin v) ∧
      ∃ (b' : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (l' : Fin n → ℤ) (u' : Fin n → ℂ), IsOrderedWeightBasis (ψ'.inf τ) b' l' u' ∧
        (Finset.univ.val.map fun i => u i + (l i : ℂ) / 2) =
        (Finset.univ.val.map fun i => u' i + (l' i : ℂ) / 2) := by
    by_cases hf : Formal rec ψ .univ
    · exact ⟨ψ, hf, .of_forall fun _ => rfl, b, l, u, hb, rfl⟩
    exact near n π ha (fun hcus => hf (formal_of_cuspidal σ h a ε rec hr hπ hcus))
      a ε rec hr ψ hπ hf hc b l u hb
  obtain ⟨ψ',hf,hfin,b',l',u',hb',heq⟩ := H
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  obtain ⟨A,hm⟩ := (forms.isobaric n ψ').2.1.mp (((forms.isobaric n ψ').1 .univ).1.mpr hf)
  have hμ := heq.trans (orderedWeights σ w A ψ' hm τ b' l' u' hb')
  exact ⟨A,ψ',(forms.unique n ψ' A hm).1,hm,hfin,_,hμ,he⟩

theorem weakSupport (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (near : NearSupport) (middle : IntermediateSatake) : WeakSupport σ w arch := by
  intro n _ π ha a ε rec hr ψ hπ hc φ hv hw s t hs ht
  obtain ⟨A,ψ',hrank,hm,hfin,μ,hμ,he⟩ :=
    supportFamily σ w h near π ha a ε rec hr ψ hπ hc
  refine ⟨A,hrank,?_,μ,hμ,traceMoments hv hw he ht⟩
  filter_upwards [hs, finiteAgreementNearby σ h transfer coordinates middle
    (NeZero.pos n) A a ε rec hr ψ ψ' hfin π hm hπ] with p hp hlocal
  exact hlocal _ hp

/-- Both local comparisons, with just the intermediate finite equations left. -/
theorem localAgreement (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (middle : IntermediateSatake) : LocalAgreement σ w coordinates := by
  intro n hn A μ hμ a ε rec hr ψ π hm hπ _
  exact ⟨finiteAgreementViaInterior σ h transfer coordinates middle hn A a ε rec hr ψ π hm hπ,
    fun f hf => centralAgreement σ w hμ hm hπ (archSlices f) hf⟩

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.traceMoments
#print axioms GlnChallenge.Draft.Rational.formal_of_cuspidal
#print axioms GlnChallenge.Draft.Rational.supportFamily
#print axioms GlnChallenge.Draft.Rational.weakSupport
#print axioms GlnChallenge.Draft.Rational.localAgreement

/-!
## Finiteness is needed only inside the lower space

Keep the representatives before passing to the quotient. The image of
their joint orbit is a line at good primes. It suffices that the part
of the orbit in the kernel be finite-dimensional. This is automatic
for a finite-dimensional lower space, including a zero lower space.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm
open AutomorphicRepresentation (AdelicFunction Rep IsAut Stable rt)
open RamanujanSelberg (KO finitePlaceEmbedding hecke blockScalarDiagonal Unif)
open JointCenter (Center Slices)
open Transport
open Smooth (ev)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (π : Rep ℚ n)

def GoodHecke (U : Submodule ℂ (AdelicFunction ℚ n)) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∃ u, Unif (rationalPlace p) u ∧
    ∀ i ≤ n, ∀ ψ ∈ U,
      (∀ k ∈ KO (rationalPlace p) n, rt (finitePlaceEmbedding (rationalPlace p) k) ψ = ψ) →
      hecke (rationalPlace p) (blockScalarDiagonal i u) ψ ∈ U

/-- No eigenvalues are prescribed on the space of representatives. -/
def KernelBound : Prop :=
  ∀ φ ∈ π.V, ∃ U : Submodule ℂ (AdelicFunction ℚ n),
    φ ∈ U ∧ FiniteDimensional ℂ (U ⊓ π.W : Submodule ℂ (AdelicFunction ℚ n)) ∧
      (∀ Y : Slices n, ev (groupEquiv n) Y ∈ U →
        ∀ z : Center n, ev (groupEquiv n) (z • Y) ∈ U) ∧ GoodHecke U

theorem kernelBound_of_finite (hf : FiniteDimensional ℂ π.W) : KernelBound π := by
  intro φ _
  refine ⟨⊤, Submodule.mem_top, Submodule.finiteDimensional_of_le inf_le_right,
    fun _ _ _ => Submodule.mem_top, .of_forall fun p => ?_⟩
  obtain ⟨u,hu⟩ := uniformizerExists (rationalPlace p)
  exact ⟨u,hu,fun _ _ _ _ _ => Submodule.mem_top⟩

def KernelFinite : Prop :=
  ∀ n, 0 < n → ∀ π : Rep ℚ n, π.Admissible → ¬FiniteDimensional ℂ π.W → KernelBound π

private theorem bound (hk : KernelFinite) (hn : 0 < n) (ha : π.Admissible) : KernelBound π := by
  by_cases hf : FiniteDimensional ℂ π.W
  · exact kernelBound_of_finite π hf
  exact hk n hn π ha hf

private def small (U : Submodule ℂ (AdelicFunction ℚ n)) (φ : AdelicFunction ℚ n) :=
  Submodule.span ℂ {φ} ⊔ (U ⊓ π.W)

private lemma small_finite {U : Submodule ℂ (AdelicFunction ℚ n)}
    (hf : FiniteDimensional ℂ (U ⊓ π.W : Submodule ℂ (AdelicFunction ℚ n)))
    (φ : AdelicFunction ℚ n) : FiniteDimensional ℂ (small π U φ) := by
  unfold small
  infer_instance

private lemma small_mem {U : Submodule ℂ (AdelicFunction ℚ n)} {φ ψ : AdelicFunction ℚ n}
    (hφ : φ ∈ U) (hψ : ψ ∈ U) (c : ℂ) (hc : ψ - c • φ ∈ π.W) :
    ψ ∈ small π U φ :=
  Submodule.mem_sup.mpr ⟨c • φ, Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,
    ψ - c • φ, ⟨U.sub_mem hψ (U.smul_mem c hφ),hc⟩, add_sub_cancel _ _⟩

private lemma small_le {U : Submodule ℂ (AdelicFunction ℚ n)} {φ : AdelicFunction ℚ n}
    (hu : φ ∈ U) (hv : φ ∈ π.V) : small π U φ ≤ U ⊓ π.V :=
  sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hu,hv⟩)) (inf_le_inf_left _ π.irr.2.2.1.le)

private theorem zfinite_of_bound (h : type_of% Results.words)
    (hk : KernelBound π) (Y : Slices n) (hv : ev (groupEquiv n) Y ∈ π.V) :
    IsZFinite ℂ (Center n) Y := by
  obtain ⟨a, ε, rec, hr⟩ := h.2.1.2.2.1
  obtain ⟨⟨ψ,hπ⟩,_⟩ := (h.2.2.2.2.2.2.1.2 ℚ).2 a ε rec hr n π
  obtain ⟨_,_,_,_,he⟩ := orderedCentral π ψ hπ (algebraMap ℚ ℂ)
  let E := groupEquiv n
  obtain ⟨U,hu,hf,hz,_⟩ := hk (ev E Y) hv
  let B := small π U (ev E Y)
  have : FiniteDimensional ℂ B := small_finite π hf _
  have mem (z : Center n) : ev E (z • Y) ∈ B :=
    small_mem π hu (hz Y hu z) _ (Smooth.locus_mem E π.W _ Y (he hv) z)
  let T := LinearMap.toSpanSingleton (Center n) (Slices n) Y
  let I : Ideal (Center n) := T.ker
  let F := I.liftQ T le_rfl
  have him (x : Center n ⧸ I) : ev E (F x) ∈ B := by
    obtain ⟨z,rfl⟩ := I.mkQ_surjective x
    exact mem z
  have hi : Function.Injective F :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  exact ⟨I, FiniteDimensional.of_injective
    (((ev E).comp (F.restrictScalars ℂ)).codRestrict B him)
    (fun _ _ e => hi (Smooth.ev_inj E (congrArg Subtype.val e))), fun _ h => h⟩

theorem lift_of_bound (h : type_of% Results.words) (hk : KernelBound π)
    (hn : 0 < n) (φ : AdelicFunction ℚ n) (hv : φ ∈ π.V) :
    ∃ x : automorphicForms (Fin n), evalForm (groupEquiv n) x = φ := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨Y,he⟩ := slices_of_aut (π.aut _ hv)
  exact toFC_of_Z (π.aut _ hv) Y he
    (zfinite_of_bound π h hk Y (by rw [he]; exact hv))

theorem transport_hecke {p : Nat.Primes} {u} (hu : Unif (rationalPlace p) u)
    {i : ℕ} (hi : i ≤ n) {x : automorphicForms (Fin n)}
    (hk : ∀ k ∈ KO (rationalPlace p) n, rt (finitePlaceEmbedding (rationalPlace p) k)
      (evalForm (groupEquiv n) x) = evalForm (groupEquiv n) x) :
    hecke (rationalPlace p) (blockScalarDiagonal i u) (evalForm (groupEquiv n) x) =
      evalForm (groupEquiv n) (heckeSum p i x) := by
  funext g
  exact evalForm_heckeSum ((coordinates n).chart p) _ ⟨i,Nat.lt_succ_of_le hi⟩
    ((coordinates n).diagonal p u hu i hi) x ((unramified_evalForm ((coordinates n).chart p) x).mpr hk) g

/-- At the good primes only a single line survives. Lifting the scalars
requires a finite-dimensional bound only on the part killed by the quotient. -/
theorem hecke_of_bound (h : type_of% Results.words) (hk : KernelBound π)
    (hn : 0 < n) (φ : AdelicFunction ℚ n) (hv : φ ∈ π.V) :
    ∃ B : Submodule ℂ (AdelicFunction ℚ n), FiniteDimensional ℂ B ∧ φ ∈ B ∧ GoodHecke B := by
  obtain ⟨x,rfl⟩ := lift_of_bound π h hk hn φ hv
  let E := groupEquiv n
  let f := evalForm E x
  obtain ⟨U,hu,hf,_,ht⟩ := hk f hv
  let B := small π U f
  have incl := small_le π hu hv
  refine ⟨B,small_finite π hf _,Submodule.mem_sup_left (Submodule.subset_span (by simp [f,E])),?_⟩
  filter_upwards [ht,rationalPlace.injective.tendsto_cofinite.eventually (allSatake h π f hv)] with p hp hs
  obtain ⟨u,hu',ht'⟩ := hp
  obtain ⟨s,_,hK,he⟩ := hs
  refine ⟨u,hu',fun i hi ψ hψ hK' => ?_⟩
  have huψ := (incl hψ).1
  obtain ⟨y,rfl⟩ := lift_of_bound π h hk hn ψ (incl hψ).2
  obtain ⟨v,hv',w,hw,eq⟩ := Submodule.mem_sup.mp hψ
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv'
  have hw' : evalForm E (y - c • x) ∈ π.W := by
    rw [map_sub, map_smul, ← eq, add_sub_cancel_left]
    exact hw.2
  have hwT := evalForm_hecke_mem E π.W (finiteStable π.irr.1) hw' p i
  rw [map_sub, map_smul, map_sub, map_smul] at hwT
  have e := he u hu' i hi
  rw [transport_hecke hu' hi hK] at e
  let a := (√(RamanujanSelberg.q (rationalPlace p)) : ℂ) ^ (i * (n-i)) * s.esymm i
  apply small_mem π hu (ht' i hi _ huψ hK') (c*a)
  rw [transport_hecke hu' hi hK', mul_smul]
  have m := π.W.add_mem hwT (π.W.smul_mem c e)
  rw [smul_sub,sub_add_sub_cancel] at m
  exact m

theorem windows (h : type_of% Results.words) (hk : KernelFinite) : FiniteWindows coordinates :=
  finiteWindows_of_upper
    (fun _ hn π ha => lift_of_bound π h (bound π hk hn ha) hn)
    (fun _ hn π ha φ hv _ => hecke_of_bound π h (bound π hk hn ha) hn φ hv)

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.kernelBound_of_finite
#print axioms GlnChallenge.Draft.Rational.lift_of_bound
#print axioms GlnChallenge.Draft.Rational.hecke_of_bound
#print axioms GlnChallenge.Draft.Rational.windows

/-!
## The comparison for one cuspidal constituent

The only upstream assumption in the realization theorem is Results.words.
Both the finite and infinite parameters are carried by the same FC form.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (AdelicFunction Rep Fam)
open AutomorphicTensorProduct (Isob satI)
open MainClauses.ArithmeticGeometry
open JointCenter (Center Slices)
open Transport
open Smooth (ev)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {k : Fld} [NumberField k] (σ : k ≃+* ℚ) (w : InfinitePlace k)

/-- Comparison in both directions on any nonzero vector in a cuspidal
upper space. No assumptions about derivative growth or general support. -/
theorem cuspVector (h : type_of% Results.words)
    (a ε rec) (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {A : Isob k} {ψ : Fam ℚ n} {π : Rep ℚ n} (hm : Model.Has σ ψ A)
    (hπ : π.Rec rec ψ) (hc : π.Cuspidal) (f : automorphicForms (Fin n))
    (hf : evalForm (groupEquiv n) f ∈ π.V) (hne : f ≠ 0) :
    IsAutomorphicEigenform f ∧ (glnSpectrum (indexing σ) w).Agrees f A ∧
      ∀ ν : Fin n → ℂ, ArchMatch A w ν ↔
        ∃ χ, HasInfinitesimalCharacter f χ ∧ HasHarishChandraParameter χ ν := by
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  have ha := (forms.unique n ψ A hm).2.2.2.mpr ⟨π,hc,hπ⟩
  let E := groupEquiv n
  have hφ : evalForm E f ∉ π.W := by
    rw [hc.2.1, Submodule.mem_bot]
    exact fun e => hne (evalForm_injective E (e.trans (map_zero _).symm))
  have good : ∀ᶠ p in cofinite, HasHeckeEigensystemAt p f
      (eigenvalues n p.val (satI A (indexing σ p))) := by
    filter_upwards [rationalPlace.injective.tendsto_cofinite.eventually (allSatake h π _ hf),
      finiteAgreementCuspidal σ h coordinates hc.1 A ha a ε rec hr ψ π hm hπ] with p hp he
    obtain ⟨s,hcard,hK,heig⟩ := hp
    have hs := he s ⟨hcard,_,hf,hφ,hK,heig⟩
    subst s
    have hu := (unramified_evalForm ((coordinates n).chart p) f).mpr hK
    refine ⟨hu,fun e => hne (congrArg Subtype.val e),fun i => Subtype.ext ?_⟩
    obtain ⟨u,hu'⟩ := uniformizerExists (rationalPlace p)
    have hi := Nat.le_of_lt_succ i.isLt
    have eq := heig u hu' i.val hi
    rw [hc.2.1, Submodule.mem_bot, sub_eq_zero, transport_hecke hu' hi hK,
      heckeSum_eq _ hu, (coordinates n).size] at eq
    apply evalForm_injective E
    rw [SetLike.val_smul, map_smul]
    exact eq
  have H := eventually_cofinite.mp good
  refine ⟨⟨H.toFinset,fun p hp => ⟨_,of_not_not fun he => hp (H.mem_toFinset.mpr he)⟩⟩,?_,?_⟩
  · filter_upwards [good,(indexing σ).injective.tendsto_cofinite.eventually
      (finiteWitness h A)] with p hp hs
    intro b hb
    rw [hb.unique hp]
    exact roots_eigenvalues p.2.pos (hs.2.1.trans (forms.unique n ψ A hm).1)
  · have hrank := (forms.unique n ψ A hm).1
    have hex : ∃ μ : Fin n → ℂ, ArchMatch A w μ := by
      rw [← hrank]
      obtain ⟨μ,hμ,_⟩ := archWitness h A w
      exact ⟨μ,hμ⟩
    obtain ⟨μ,hμ⟩ := hex
    have hi : HasInfinitesimalCharacter f (HC.Character.character (μ - rho n)) := by
      intro z
      have hx := centralAgreement σ w (archMatch_iff.mp hμ) hm hπ (archSlices f) hf z
      rw [hc.2.1, Submodule.mem_bot, sub_eq_zero] at hx
      apply Smooth.ev_inj E
      rw [map_smul (ev E) (HC.Character.character (μ - rho n) z)]
      exact hx
    intro ν
    constructor
    · exact fun hν => ⟨_,hi,(parameterComparison hμ ν).mpr hν⟩
    · rintro ⟨χ,hχ,hν⟩
      have he : χ = HC.Character.character (μ - rho n) := by
        ext z
        have hn : archSlices f ≠ 0 := by
          intro e
          apply hφ
          change ev E (archSlices f) ∈ π.W
          rw [e,map_zero]
          exact π.W.zero_mem
        exact smul_left_injective ℂ hn ((hχ z).symm.trans (hi z))
      rw [he] at hν
      exact (parameterComparison hμ ν).mp hν

/-- The realization half of the spectrum comparison for every isobaric
object of cardinality one, including its real infinitesimal character. -/
theorem cuspRealizes (h : type_of% Results.words)
    (A : Isob k) (ha : A.card = 1) (hrank : AutomorphicTensorProduct.rank A = n) :
    ∃ f : automorphicForms (Fin n), IsAutomorphicEigenform f ∧
      (glnSpectrum (indexing σ) w).Agrees f A ∧
      ∀ ν : Fin n → ℂ, ArchMatch A w ν ↔
        ∃ χ, HasInfinitesimalCharacter f χ ∧ HasHarishChandraParameter χ ν := by
  subst n
  obtain ⟨a, ε, rec, hr⟩ := h.2.1.2.2.1
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  obtain ⟨ψ,hm⟩ := forms.exist A
  obtain ⟨π,hc,hπ⟩ := (forms.unique _ ψ A hm).2.2.2.mp ha
  obtain ⟨φ,hv,_,hne,_⟩ := repSatake h π
  have hf : FiniteDimensional ℂ π.W := by rw [hc.2.1]; infer_instance
  obtain ⟨f,rfl⟩ := lift_of_bound π h (kernelBound_of_finite π hf) hc.1 φ hv
  exact ⟨f,cuspVector σ w h a ε rec hr hm hπ hc f hv
    (fun e => hne (by rw [e,map_zero]))⟩

/-- From the two challenge statements alone, every nonzero vector in
a cuspidal upper space transfers to one isobaric object at both kinds
of places. Whenever that object is cuspidal the full corrected FC
conclusion follows for this vector. -/
theorem cuspTransfer (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (j : ℕ) (π : Rep ℚ n) (hc : π.Cuspidal)
    (f : automorphicForms (Fin n)) (hv : evalForm (groupEquiv n) f ∈ π.V) (hne : f ≠ 0) :
    IsAutomorphicEigenform f ∧
    ∃ Y : Isob k, AutomorphicTensorProduct.rank Y = (n + j - 1).choose j ∧
      (∀ᶠ p in cofinite, ∀ a, HasHeckeEigensystemAt p f a →
        ∃ α : Fin n → ℂ, analyticRoots p.val a = Finset.univ.val.map α ∧
          satI Y (indexing σ p) = Satake.symPowTransferFamily j α) ∧
      (∀ χ ν, HasInfinitesimalCharacter f χ → HasHarishChandraParameter χ ν →
        ∃ ν' : Fin ((n + j - 1).choose j) → ℂ, ArchMatch Y w ν' ∧
          Finset.univ.val.map ν' = symPowWeightFamily j ν) ∧
      (Y.card = 1 → Conclusion (@analyticRoots) j n ((n + j - 1).choose j) f) := by
  obtain ⟨a, ε, rec, hr⟩ := h.2.1.2.2.1
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  obtain ⟨⟨ψ,hπ⟩,_⟩ := (h.2.2.2.2.2.2.1.2 ℚ).2 a ε rec hr n π
  have hf := formal_of_cuspidal σ h a ε rec hr hπ hc
  obtain ⟨A,hm⟩ := (forms.isobaric n ψ).2.1.mp (((forms.isobaric n ψ).1 .univ).1.mpr hf)
  obtain ⟨he,hfin,hinf⟩ := cuspVector σ w h a ε rec hr hm hπ hc f hv hne
  obtain ⟨Y,hrank,ht,hw⟩ := transferOnSpectrum (indexing σ) w (strongFromOriginal transfer)
    n j A (forms.unique n ψ A hm).1
  have good : ∀ᶠ p in cofinite, ∀ b, HasHeckeEigensystemAt p f b →
      ∃ α : Fin n → ℂ, analyticRoots p.val b = Finset.univ.val.map α ∧
        satI Y (indexing σ p) = Satake.symPowTransferFamily j α := by
    filter_upwards [hfin,ht] with p hp hx
    intro b hb
    obtain ⟨c,α,hc',hα⟩ := diagonalWitness hb
    exact ⟨α,hc'.symm.trans hα,hx c α (hc'.trans (hp b hb)) hα⟩
  have hreal := fun χ ν hχ hν => hw ν ((hinf ν).mpr ⟨χ,hχ,hν⟩)
  refine ⟨he,Y,hrank,good,hreal,fun hy => ?_⟩
  obtain ⟨g,hg,hgf,hgi⟩ := cuspRealizes σ w h Y hy hrank
  have H := eventually_cofinite.mp (good.and hgf)
  refine ⟨g,hg,⟨H.toFinset,?_⟩,?_⟩
  · intro p hp b c hb hcc
    have hgood := of_not_not fun hx => hp (H.mem_toFinset.mpr hx)
    obtain ⟨α,e,r⟩ := hgood.1 b hb
    exact ⟨α,e,(hgood.2 c hcc).trans r⟩
  · intro χ ν hχ hν
    obtain ⟨ν',hν',e⟩ := hreal χ ν hχ hν
    obtain ⟨χ',hχ',hν''⟩ := (hgi ν').mp hν'
    exact ⟨χ',ν',hχ',hν'',e⟩

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.cuspVector
#print axioms GlnChallenge.Draft.Rational.cuspRealizes
#print axioms GlnChallenge.Draft.Rational.cuspTransfer

/-!
## Integral infinity type

The algebraic compatibility clause removes the intermediate Satake
assumption on both sides, even for a reducible output.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (AdelicFunction Rep Fam)
open AutomorphicTensorProduct (Isob satI)
open MainClauses.ArithmeticGeometry
open JointCenter (Center Slices FirstGrowth)
open Transport
open Smooth (ev)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {k : Fld} [NumberField k] (σ : k ≃+* ℚ) (w : InfinitePlace k)
variable (h : type_of% Results.words)
  (transfer : type_of% Results.functoriality_all_representations)
  (galois : type_of% Results.galois_to_automorphic)

include h transfer galois in
theorem algebraicAgreement (A : Isob k) (ha : MainClauses.ArithmeticGeometry.IsLAlgebraic A) :
    AgreementAt σ w coordinates (AutomorphicTensorProduct.rank A) A := by
  intro μ hμ a ε rec hr ψ π hm hπ _
  exact ⟨finiteAgreementAlgebraic σ h transfer galois coordinates A ha a ε rec hr ψ π hm hπ,
    fun f hf => centralAgreement σ w hμ hm hπ (archSlices f) hf⟩

include h transfer galois in
theorem algebraicRealizes (finite : KernelFinite)
    (A : Isob k) (ha : MainClauses.ArithmeticGeometry.IsLAlgebraic A)
    (hn : 0 < n) (hr : AutomorphicTensorProduct.rank A = n) :
    ∃ f : automorphicForms (Fin n), IsAutomorphicEigenform f ∧
      (glnSpectrum (indexing σ) w).Agrees f A ∧
      ∀ ν : Fin n → ℂ, ArchMatch A w ν →
        ∃ χ, HasInfinitesimalCharacter f χ ∧ HasHarishChandraParameter χ ν := by
  subst n
  obtain ⟨μ,hμ,⟨P⟩⟩ := outputPacketAt σ w h coordinates (windows h finite) A
    (algebraicAgreement σ w h transfer galois A ha) hn
  obtain ⟨g,hg,hfin,hinf⟩ := P.lift
  refine ⟨g,hg,?_,fun ν hν => ⟨_,hinf,(parameterComparison hμ ν).mpr hν⟩⟩
  filter_upwards [hfin,(indexing σ).injective.tendsto_cofinite.eventually
    (finiteWitness h A)] with p hp hs
  intro a he
  rw [he.unique hp]
  exact roots_eigenvalues p.2.pos hs.2.1

include h transfer galois in
private theorem algebraicLift [NeZero n] (finite : KernelFinite)
    (j : ℕ) (A : Isob k) (hrank : AutomorphicTensorProduct.rank A = n)
    (f : automorphicForms (Fin n)) (hint : Matrix.GeneralLinearGroup.IsLAlgebraic f)
    (hfin : (glnSpectrum (indexing σ) w).Agrees f A)
    (hinf : ∀ χ ν, HasInfinitesimalCharacter f χ → HasHarishChandraParameter χ ν →
      ArchMatch A w ν) : Conclusion (@analyticRoots) j n ((n + j - 1).choose j) f := by
  obtain ⟨Y,hY,ht,hw⟩ := transferOnSpectrum (indexing σ) w (strongFromOriginal transfer)
    n j A hrank
  obtain ⟨χ,hχ,lam,hlam⟩ := hint
  obtain ⟨μ,hμ,e⟩ := hw _ (hinf χ _ hχ hlam)
  have hy := ArchMatch.algebraic σ (show ArchMatch Y w μ from hμ)
    (integralSymmetricWeights (j := j) (fun i => ⟨lam i,rfl⟩) e)
  have hn : 0 < (n + j - 1).choose j := Nat.choose_pos (by have := NeZero.pos n; omega)
  obtain ⟨g,hg,hgfin,hginf⟩ := algebraicRealizes σ w h transfer galois finite Y hy hn hY
  refine ⟨g,hg,?_,?_⟩
  · have H := eventually_cofinite.mp ((hfin.and hgfin).and ht)
    refine ⟨H.toFinset,?_⟩
    intro p hp a b ha hb
    have ok := of_not_not (fun hm => hp (H.mem_toFinset.mpr hm))
    obtain ⟨c,α,hc,hα⟩ := diagonalWitness ha
    exact ⟨α,hc.symm.trans hα,(ok.1.2 b hb).trans (ok.2 c α (hc.trans (ok.1.1 a ha)) hα)⟩
  · intro ξ ν hξ hν
    obtain ⟨ν',hν',e⟩ := hw ν (hinf ξ ν hξ hν)
    obtain ⟨χ',hχ',hν''⟩ := hginf ν' hν'
    exact ⟨χ',ν',hχ',hν'',e⟩

include σ w h transfer galois in
/-- On cuspidal inputs of integral infinity type only the bound on the
kernel in the output comparison remains. -/
theorem correctedAlgebraicCusp [NeZero n] (finite : KernelFinite) (j : ℕ)
    (π : Rep ℚ n) (hc : π.Cuspidal) (f : automorphicForms (Fin n))
    (hv : evalForm (groupEquiv n) f ∈ π.V) (hne : f ≠ 0)
    (hint : Matrix.GeneralLinearGroup.IsLAlgebraic f) :
    Conclusion (@analyticRoots) j n ((n + j - 1).choose j) f := by
  obtain ⟨a, ε, rec, hr⟩ := h.2.1.2.2.1
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  obtain ⟨⟨ψ,hπ⟩,_⟩ := (h.2.2.2.2.2.2.1.2 ℚ).2 a ε rec hr n π
  have hf := formal_of_cuspidal σ h a ε rec hr hπ hc
  obtain ⟨A,hm⟩ := (forms.isobaric n ψ).2.1.mp (((forms.isobaric n ψ).1 .univ).1.mpr hf)
  obtain ⟨_,hfin,hinf⟩ := cuspVector σ w h a ε rec hr hm hπ hc f hv hne
  exact algebraicLift σ w h transfer galois finite j A (forms.unique n ψ A hm).1 f hint
    hfin (fun χ ν hχ hν => (hinf ν).mpr ⟨χ,hχ,hν⟩)

include σ w h transfer galois in
/-- The integral case for general input eigenforms. -/
theorem correctedAlgebraic [NeZero n] (growth : FirstGrowth) (near : NearSupport)
    (finite : KernelFinite) (j : ℕ) (f : automorphicForms (Fin n))
    (hf : IsAutomorphicEigenform f) (hint : Matrix.GeneralLinearGroup.IsLAlgebraic f) :
    Conclusion (@analyticRoots) j n ((n + j - 1).choose j) f := by
  obtain ⟨Y,χ,s,hp,hfin,hi⟩ := probeOfForm hf
  obtain ⟨g,z,hz⟩ := hp.origin
  obtain ⟨B,hb,haut,hx⟩ := regular growth n g z
  rw [← hz] at hx
  obtain ⟨π,_,hv,hw,hadm,hs,a,ε,rec,hr,ψ,hψ,_,hc⟩ :=
    classifiedQuotient h hb haut hx (Transport.nonzero _ hp.nonzero)
  obtain ⟨A,ψ',hrank,hm,heq,μ,hμ,he⟩ :=
    supportFamily σ w h near π hadm a ε rec hr ψ hψ hc
  have e : χ = HC.Character.character (μ - rho n) := by
    ext z
    have hZ := Smooth.locus_mem (groupEquiv n) π.W _ Y (he hv) z
    rw [hp.central z, map_smul (ev (groupEquiv n)) (χ z), ← sub_smul] at hZ
    by_contra hne
    exact hw ((π.W.smul_mem_iff (sub_ne_zero.mpr hne)).mp hZ)
  have hinf : ∀ ξ ν, HasInfinitesimalCharacter f ξ → HasHarishChandraParameter ξ ν →
      ArchMatch A w ν := by
    intro ξ ν hξ hν
    rw [hi ξ hξ, e] at hν
    exact (parameterComparison (archMatch_iff.mpr hμ) ν).mp hν
  refine algebraicLift σ w h transfer galois finite j A hrank f hint ?_ hinf
  obtain ⟨ξ,hξ,lam,hlam⟩ := hint
  have ha := ArchMatch.algebraic σ (hinf ξ _ hξ hlam) (fun i => ⟨lam i,rfl⟩)
  filter_upwards [hfin, (coordinates n).spherical hp,
    finiteAgreementAlgebraicNearby σ h transfer galois coordinates A ha a ε rec hr
      ψ ψ' heq π hm hψ] with p hvp hsph hlocal
  exact fun b hbb => (hvp b hbb).trans (hlocal _ (hs _ _ hsph))

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.algebraicAgreement
#print axioms GlnChallenge.Draft.Rational.algebraicRealizes
#print axioms GlnChallenge.Draft.Rational.correctedAlgebraicCusp
#print axioms GlnChallenge.Draft.Rational.correctedAlgebraic

/-! ## What remains for the full corrected FC statement -/

noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField
open JointCenter (FirstGrowth LocalEstimate firstGrowth_of_local)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

local instance : NumberField (↥base) where
  to_charZero := inferInstance
  to_finiteDimensional :=
    (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm.toLinearEquiv.finiteDimensional

/-- Each additional hypothesis concerns a single rank at a time. -/
theorem correctedOfBounds
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (growth : FirstGrowth) (support : NearSupport)
    (finite : KernelFinite) (middle : IntermediateSatake) : Corrected :=
  correctedOverRat words transfer (regular growth)
    (weakSupport baseEquiv realPlace words transfer support middle)
    (windows words finite) (localAgreement baseEquiv realPlace words transfer middle)

/-- The analytic estimate can instead be stated on the real group alone. -/
theorem correctedOfLocalEstimate
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (estimate : LocalEstimate) (support : NearSupport)
    (finite : KernelFinite) (middle : IntermediateSatake) : Corrected :=
  correctedOfBounds words transfer (firstGrowth_of_local estimate) support finite middle

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.correctedOfBounds
#print axioms GlnChallenge.Draft.Rational.correctedOfLocalEstimate
