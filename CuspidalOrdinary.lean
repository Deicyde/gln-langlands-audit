import CuspidalPairing

/-!
# Elimination of central extensions in the cuspidal quotient

A cyclic extension can contain generalized central eigenvectors. Choose
a representative outside the lower space minimizing its central orbit
dimension, and take a nonzero joint eigenvector in that orbit. On the
cyclic space of the representative the chosen operator has kernel inside
the lower space. Passing both spaces through it realizes the same simple
quotient on ordinary eigenspaces, where a pairing can be used.
-/

noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents

open Matrix Matrix.GeneralLinearGroup AutomorphicForm
open AutomorphicRepresentation (Rep Stable IsAut rt jArch finiteAdelicInclusion
  HasVanishingConstantTerms)
open RamanujanSelberg (G lie capelli)
open KTypes (Space Part)
open JointCenter (Slices Center orbit)
open CentralOrbit (operators)
open Smooth (ev)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 270000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "E" => ev (groupEquiv n)
local notation "Z" => operators n

/-- All vectors have the same ordinary eigenvalues for the Capelli family. -/
def Ordinary (π : Rep ℚ n) : Prop :=
  ∃ c : ℂ → ℂ, ∀ f ∈ π.V, ∀ t, capelli (arch n) t f = c t • f

namespace Ordinary

section

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M]
    [Module ℂ M] [Module R M] [IsScalarTower ℂ R M] [SMulCommClass R ℂ M]

omit [SMulCommClass R ℂ M] in
private theorem diff (z : R) (c : ℂ) (A : M) :
    (z - algebraMap ℂ R c) • A = 0 ↔ z • A = c • A := by
  rw [_root_.sub_smul,algebraMap_smul,sub_eq_zero]

private theorem joint (Y : M) (hn : Y ≠ 0)
    (hf : FiniteDimensional ℂ (orbit R Y)) :
    ∃ (c : R) (χ : R →ₐ[ℂ] ℂ), c • Y ≠ 0 ∧ ∀ z : R, z • (c • Y) = χ z • (c • Y) := by
  apply JointCenter.exists_joint hn
  let J := LinearMap.ker (LinearMap.toSpanSingleton R M Y)
  let P := (LinearMap.toSpanSingleton R M Y).restrictScalars ℂ
  let Q := (Ideal.Quotient.mkₐ ℂ J).toLinearMap
  obtain ⟨B,hb,h⟩ := Multiplicity.bound_range P Q hf ⊥ (by infer_instance) (by
    intro z hz
    rw [Submodule.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show z ∈ J from hz))
  refine ⟨J,?_,fun _ hz => hz⟩
  apply FiniteDimensional.of_surjective B.subtype
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨⟨Q z,h z⟩,rfl⟩

omit [SMulCommClass R ℂ M] in
/-- In a cyclic subspace, the orbit of every other representative is a
linear quotient of the orbit of the generator. -/
private theorem compare (Y X : M)
    (hyf : FiniteDimensional ℂ (orbit R Y)) (hxf : FiniteDimensional ℂ (orbit R X))
    (hle : Module.finrank ℂ (orbit R Y) ≤ Module.finrank ℂ (orbit R X))
    (hpr : ∀ z : R, z • Y = 0 → z • X = 0) :
    ∀ z : R, z • X = 0 → z • Y = 0 := by
  let P := (LinearMap.toSpanSingleton R M Y).restrictScalars ℂ
  let Q := (LinearMap.toSpanSingleton R M X).restrictScalars ℂ
  obtain ⟨S,hS⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  let F := Q.rangeRestrict.comp S
  have commute (z : R) : F (P.rangeRestrict z) = Q.rangeRestrict z := by
    apply Subtype.ext
    change Q (S (P.rangeRestrict z)) = Q z
    rw [← sub_eq_zero,← map_sub]
    apply hpr (S (P.rangeRestrict z) - z)
    change P (S (P.rangeRestrict z) - z) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hS (P.rangeRestrict z))
  have onto : Function.Surjective F := by
    rintro ⟨_,z,rfl⟩
    exact ⟨_,commute z⟩
  have : FiniteDimensional ℂ (LinearMap.range P) := hyf
  have : FiniteDimensional ℂ (LinearMap.range Q) := hxf
  have eq : Module.finrank ℂ (LinearMap.range P) = Module.finrank ℂ (LinearMap.range Q) :=
    le_antisymm hle (LinearMap.finrank_le_finrank_of_surjective onto)
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr onto
  intro z hz
  have e : P.rangeRestrict z = 0 := inj ((commute z).trans
    ((show Q.rangeRestrict z = 0 from Subtype.ext hz).trans (map_zero F).symm))
  exact congrArg Subtype.val e

end

private def central (z : Z) : Module.End ℂ (Space n) :=
  (E).comp ((Algebra.lsmul ℂ ℂ (Slices n) z.val).comp (E).leftInverse)

private theorem central_ev (z : Z) (Y : Slices n) :
    central z (E Y) = E (z • Y) := by
  simp only [central,LinearMap.comp_apply,
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (Smooth.ev_inj _))]
  rfl

private theorem central_mem (z : Z) {U : Part n} (hs : Stable U) {x : Space n}
    (hx : x ∈ U) (ha : IsAut x) : central z x ∈ U := by
  obtain ⟨Y,rfl⟩ := slices_of_aut ha
  rw [central_ev]
  exact realize_act_mem (groupEquiv n) U (arch n) arch_map (derivativeStable hs) z.val.val Y hx

private theorem central_commute (z : Z) (a : Action n) {x : Space n} (ha : IsAut x) :
    central z (op a x) = op a (central z x) := by
  obtain ⟨Y,rfl⟩ := slices_of_aut ha
  have mov (g : G ℚ n) : central z (rt g (E Y)) = rt g (central z (E Y)) := by
    have move (X : Slices n) : rt g (E X) = E (JointCenter.translate X (groupEquiv n g)) := by
      funext t
      change JointCenter.flatten n X (groupEquiv n (t*g)) = _
      rw [map_mul]
      rfl
    rw [move,central_ev,central_ev,move]
    exact congrArg E (Smooth.translate_central _ z.val _)
  cases a with
  | compact k hk => exact mov _
  | finite g => exact mov _
  | infinitesimal X =>
    have f (S : Slices n) : op (.infinitesimal X) (E S) = E (Smooth.D X S) := by
      simp only [op,LinearMap.comp_apply,
        LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (Smooth.ev_inj _))]
      rfl
    rw [f,central_ev,central_ev,f]
    exact congrArg E (Smooth.central_D z.val X _)

/-- A central image of the upper and lower spaces is an equivalent
subquotient as soon as no surviving class maps to zero. -/
private theorem image (π : Rep ℚ n) (z : Z)
    (hk : ∀ f ∈ π.V, central z f = 0 → f ∈ π.W) :
    ∃ ρ : Rep ℚ n, ρ.V = π.V.map (central z) ∧ ρ.W = π.W.map (central z) ∧
      ρ.IsoTo π.W π.V := by
  let T := central z
  have hv : π.V.map T ≤ π.V := by
    rintro _ ⟨x,hx,rfl⟩
    exact central_mem z π.irr.2.1 hx (π.aut _ hx)
  have hw : π.W.map T ≤ π.V.map T := Submodule.map_mono π.irr.2.2.1.le
  have hs (U : Part n) (hu : U ≤ π.V) (hi : Invariant U) : Stable (U.map T) := by
    apply (invariant_iff (fun _ hf => π.aut _ (hv (Submodule.map_mono hu hf)))).mp
    rintro a _ ⟨x,hx,rfl⟩
    exact ⟨_,hi a x hx,central_commute z a (π.aut _ (hu hx))⟩
  have back (x : Space n) (hx : x ∈ π.V) : T x ∈ π.W.map T ↔ x ∈ π.W := by
    refine ⟨?_,fun h => Submodule.mem_map_of_mem h⟩
    rintro ⟨y,hy,he⟩
    have h := hk _ (π.V.sub_mem hx (π.irr.2.2.1.le hy))
      (show T (x-y) = 0 from by rw [map_sub,he,sub_self])
    simpa using π.W.add_mem h hy
  have irr : AutomorphicRepresentation.IrrSub (π.W.map T) (π.V.map T) := by
    refine ⟨hs _ π.irr.2.2.1.le (lower π),hs _ le_rfl (upper π),lt_of_le_not_ge hw ?_,?_⟩
    · intro he
      exact (not_le_of_gt π.irr.2.2.1) fun x hx =>
        (back _ hx).mp (he (Submodule.mem_map_of_mem hx))
    intro U hU hW hV
    have inv : Invariant U :=
      (invariant_iff (fun _ hx => π.aut _ (hv (hV hx)))).mpr hU
    let D := π.V ⊓ U.comap T
    have hD : Invariant D := by
      intro a x hx
      refine ⟨upper π _ _ hx.1,?_⟩
      change central z (op a x) ∈ U
      rw [central_commute _ _ (π.aut _ hx.1)]
      exact inv _ _ hx.2
    have le : π.W ≤ D := fun x hx => ⟨π.irr.2.2.1.le hx,hW (Submodule.mem_map_of_mem hx)⟩
    have sd : Stable D := (invariant_iff (U := D) (fun _ h => π.aut _ h.1)).mp hD
    rcases π.irr.2.2.2 D sd le inf_le_left with e | e
    · refine .inl (le_antisymm ?_ hW)
      intro x hx
      obtain ⟨y,hy,rfl⟩ := hV hx
      exact Submodule.mem_map_of_mem (e.le ⟨hy,hx⟩)
    · refine .inr (le_antisymm hV ?_)
      rintro _ ⟨x,hx,rfl⟩
      exact (e.ge hx).2
  let ρ : Rep ℚ n := ⟨_,_,fun _ h => π.aut _ (hv h),irr⟩
  refine ⟨ρ,rfl,rfl,T,sup_eq_left.mpr hw,?_⟩
  intro x hx
  have comm (a : Action n) : T (op a x) - op a (T x) ∈ ρ.W := by
    rw [show T (op a x) = op a (T x) from central_commute z a (π.aut _ hx),sub_self]
    exact ρ.W.zero_mem
  refine ⟨back _ hx,infinity_test ?_,fun k h => comm (.compact k h),fun g => comm (.finite g)⟩
  intro X
  have ha : IsAut (T x) := π.aut _ (hv (Submodule.mem_map_of_mem hx))
  rw [← derivative X (π.aut _ hx),← derivative X ha]
  exact comm _

private theorem cyclic_image (π ρ : Rep ℚ n) (z : Z)
    (hV : ρ.V = π.V.map (central z)) {x : Space n} (hx : π.V = generated x) :
    ρ.V = generated (central z x) := by
  have h : x ∈ π.V := hx.symm ▸ (show x ∈ generated x from Submodule.mem_sInf.mpr fun _ h => h.2)
  let U := generated (central z x)
  have hu : U ≤ ρ.V := sInf_le (show ρ.V ∈ {B : Part n | Stable B ∧ central z x ∈ B}
    from ⟨ρ.irr.2.1,by rw [hV]; exact Submodule.mem_map_of_mem h⟩)
  have su : Invariant U := (invariant_iff (fun _ h => ρ.aut _ (hu h))).mpr (generated_stable _)
  let A := π.V ⊓ U.comap (central z)
  have hs : Invariant A := by
    intro a f hf
    refine ⟨upper π _ _ hf.1,?_⟩
    change central z (op a f) ∈ U
    rw [central_commute _ _ (π.aut _ hf.1)]
    exact su _ _ hf.2
  have ha : π.V ≤ A := by
    rw [hx]
    exact sInf_le (show A ∈ {B : Part n | Stable B ∧ x ∈ B} from
      ⟨(invariant_iff (U := A) (fun _ h => π.aut _ h.1)).mp hs,h,
        show central z x ∈ U from Submodule.mem_sInf.mpr fun _ h => h.2⟩)
  refine le_antisymm ?_ hu
  rw [hV]
  rintro _ ⟨y,hy,rfl⟩
  exact (ha hy).2

private theorem ordinary (π : Rep ℚ n) (Y : Slices n) (h : π.V = generated (E Y))
    (χ : Z →ₐ[ℂ] ℂ) (he : ∀ z : Z, z • Y = χ z • Y) : Ordinary π := by
  refine ⟨fun t => χ (CentralOrbit.op n t),fun f hf t => ?_⟩
  obtain ⟨X,rfl⟩ := slices_of_aut (π.aut _ hf)
  let z := CentralOrbit.op n t
  let d := z - algebraMap ℂ Z (χ z)
  have test (A : Slices n) : d.val • A = 0 ↔ z • A = χ z • A := diff z (χ z) A
  have hX := (test X).mp (CentralOrbit.propagate d.val Y ((test Y).mpr (he z)) X (h.le hf))
  rw [CentralOrbit.action]
  exact (congrArg E hX).trans (map_smul E (χ z) X)

/-- Every gln subquotient admits a cyclic realization by ordinary
Capelli eigenvectors in the original space. The lower space changes. -/
theorem model (π : Rep ℚ n) :
    ∃ ρ α : Rep ℚ n, π.IsoTo α.W α.V ∧ ρ.IsoTo α.W α.V ∧
      ρ.V ≤ π.V ∧ (∃ f ∉ ρ.W, ρ.V = generated f) ∧ Ordinary ρ := by
  let P (d : ℕ) := ∃ X : Slices n, E X ∈ π.V ∧ E X ∉ π.W ∧ Module.finrank ℂ (orbit Z X) = d
  have ex : ∃ d, P d := by
    obtain ⟨f,hf,hn⟩ := Set.exists_of_ssubset
      (show (π.W : Set (Space n)) ⊂ π.V from π.irr.2.2.1)
    obtain ⟨X,rfl⟩ := slices_of_aut (π.aut _ hf)
    exact ⟨_,X,hf,hn,rfl⟩
  obtain ⟨Y,hy,hn,hd⟩ := Nat.find_spec ex
  have yn : Y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    exact hn π.W.zero_mem
  have finite := CentralOrbit.orbit_finite Y (π.aut _ hy)
  obtain ⟨z,χ,hz,he⟩ := joint Y yn finite
  have hU : generated (E Y) ≤ π.V :=
    sInf_le (show π.V ∈ {B : Part n | Stable B ∧ E Y ∈ B} from ⟨π.irr.2.1,hy⟩)
  have hY : E Y ∈ generated (E Y) := Submodule.mem_sInf.mpr fun _ h => h.2
  obtain ⟨α,hV,hW,hi⟩ := shrink π hU
    ((invariant_iff (fun _ h => π.aut _ (hU h))).mpr (generated_stable _))
    (fun h => hn (h hY))
  have hk (f : Space n) (hf : f ∈ α.V) (h : central z f = 0) : f ∈ α.W := by
    rw [hW]
    refine ⟨hV.le hf,?_⟩
    by_contra hnf
    obtain ⟨X,rfl⟩ := slices_of_aut (α.aut _ hf)
    have hle : Module.finrank ℂ (orbit Z Y) ≤ Module.finrank ℂ (orbit Z X) := by
      rw [hd]
      exact Nat.find_min' ex ⟨X,hU (hV.le hf),hnf,rfl⟩
    have hx := CentralOrbit.orbit_finite X (α.aut _ hf)
    apply hz
    apply compare Y X finite hx hle
      (fun c hc => CentralOrbit.propagate c.val Y hc X (hV.le hf)) z
    rw [central_ev] at h
    exact Smooth.ev_inj _ (h.trans (map_zero E).symm)
  obtain ⟨ρ,hρ,_,hiso⟩ := image α z hk
  have eg := cyclic_image α ρ z hρ hV
  rw [central_ev] at eg
  have mem : ρ.V ≤ π.V := by
    rw [hρ]
    rintro _ ⟨x,hx,rfl⟩
    exact hU (hV.le (central_mem z α.irr.2.1 hx (α.aut _ hx)))
  refine ⟨ρ,α,hi,hiso,mem,⟨_,?_,eg⟩,ordinary ρ _ eg χ he⟩
  intro h
  exact (not_le_of_gt ρ.irr.2.2.1) (eg.le.trans
    (sInf_le (show ρ.W ∈ {B : Part n | Stable B ∧ E (z • Y) ∈ B} from ⟨ρ.irr.1,h⟩)))

end Ordinary
end GlnChallenge.Draft.Rational.Constituents
end

#print axioms GlnChallenge.Draft.Rational.Constituents.Ordinary.model

noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField
open AutomorphicRepresentation (Rep Fam Formal Stable HasVanishingConstantTerms)
open CharactersWithLocalConditions (Fld)
open MainClauses.ArithmeticGeometry
open Constituents
open KTypes (Space Part)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

namespace Constituents.Ordinary

/-- Minimize the number of proper parabolics at which a representative
has nonzero constant term. Passing to its cyclic span preserves ordinary
eigenvalues and makes every remaining active term detect every nonzero class. -/
theorem locate (π : Rep ℚ n) (ho : Ordinary π) :
    ∃ ρ : Rep ℚ n, π.IsoTo ρ.W ρ.V ∧ (∃ f ∉ ρ.W, ρ.V = generated f) ∧
      Ordinary ρ ∧ Located ρ := by
  let active (f : Space n) := (Finset.Ioo 0 n).filter (fun i => f ∉ kernel π i)
  let P (d : ℕ) := ∃ f ∈ π.V, f ∉ π.W ∧ (active f).card = d
  have ex : ∃ d, P d := by
    obtain ⟨f,hf,hn⟩ := Set.exists_of_ssubset
      (show (π.W : Set (Space n)) ⊂ π.V from π.irr.2.2.1)
    exact ⟨_,f,hf,hn,rfl⟩
  obtain ⟨f,hf,hn,hcard⟩ := Nat.find_spec ex
  have hv : generated f ≤ π.V :=
    sInf_le (show π.V ∈ {B : Part n | Stable B ∧ f ∈ B} from ⟨π.irr.2.1,hf⟩)
  have hm : f ∈ generated f := Submodule.mem_sInf.mpr fun _ h => h.2
  obtain ⟨ρ,hV,hW,he⟩ := shrink π hv
    ((invariant_iff (fun _ h => π.aut _ (hv h))).mpr (generated_stable f))
    (fun e => hn (e hm))
  have hu : ρ.V ≤ π.V := hV.le.trans hv
  have kill (i) (h : f ∈ kernel π i) : ρ.V ≤ kernel π i := by
    rw [hV]
    exact sInf_le (show kernel π i ∈ {B : Part n | Stable B ∧ f ∈ B} from
      ⟨(invariant_iff (U := kernel π i) (fun _ h => π.aut _ h.1)).mp (kernel_invariant π i),h⟩)
  obtain ⟨c,hc⟩ := ho
  refine ⟨ρ,he,⟨f,fun h => ?_,hV⟩,⟨c,fun x hx => hc _ (hu hx)⟩,?_⟩
  · rw [hW] at h
    exact hn h.2
  by_cases ha : (active f).Nonempty
  · obtain ⟨i,hi⟩ := ha
    obtain ⟨hi₀,hi₁⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hi).1
    refine .inr ⟨i,hi₀,hi₁,fun x hx hn' => ?_⟩
    have hnot : x ∉ π.W := by
      intro h
      rw [hW] at hn'
      exact hn' ⟨hV.le hx,h⟩
    have sub : active x ⊆ active f := by
      intro j hj
      obtain ⟨hj,hxj⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj,fun h => hxj (kill _ h hx)⟩
    have eq : active x = active f := Finset.eq_of_subset_of_card_le sub
      (hcard.le.trans (Nat.find_min' ex ⟨x,hu hx,hnot,rfl⟩))
    rw [← eq] at hi
    by_contra! h
    exact (Finset.mem_filter.mp hi).2 ⟨hu hx,h⟩
  · refine .inl fun i hi hin x hx => ?_
    have hk : f ∈ kernel π i := by
      by_contra h
      exact ha ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hi,hin⟩,h⟩⟩
    exact (kill i hk hx).2

end Constituents.Ordinary

def CuspidalPairings : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (π : Rep ℚ n), π.Admissible →
    (∃ f ∉ π.W, π.V = generated f) → Ordinary π → π.W ≠ ⊥ →
    (∀ f ∈ π.V, HasVanishingConstantTerms f) → Nonempty (Pairing π)

def DetectedSupport : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (π : Rep ℚ n), π.Admissible → ¬π.Cuspidal →
    (∃ f ∉ π.W, π.V = generated f) → π.V ⊓ cuspidalSpan n ≤ π.W → Ordinary π →
    (∃ i, 0 < i ∧ i < n ∧ ∀ f ∈ π.V, f ∉ π.W → term (canonical n i) f ≠ 0) →
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
    ∀ ψ : Fam ℚ n, π.Rec rec ψ → ¬ Formal rec ψ .univ →
    (∃ c : FlathDecomposition.Components ℚ n, c.HasLocalComponents π ∧ c.Rec rec ψ) →
    ∀ s, Exponents ψ s → ¬GeometricDatum ψ s → ¬GeometricTwist rec ψ s →
      ¬ProperReduction rec ψ s → Realized rec ψ s

/-- Only the ordinary cuspidal spaces need a pairing. The noncuspidal
input to global support is likewise restricted to ordinary central action. -/
theorem indecomposable_of_pairings {k : Fld} [NumberField k] (σ : k ≃+* ℚ)
    (h : type_of% Results.words) (higher : HigherMultiplicity) (pairings : CuspidalPairings)
    (detected : DetectedSupport) : IndecomposableSupport := by
  intro n hn π _ _ a ε rec hr ψ hπ hnψ _ s hs hg ht hp
  have fl := h.2.2.2.2.2.2.1.2 ℚ
  have f := fl.2 a ε rec hr n
  have down (A B : Rep ℚ n) (hi : A.IsoTo B.W B.V) (ha : A.Rec rec ψ) : B.Rec rec ψ := by
    obtain ⟨⟨χ,hχ⟩,hu⟩ := f B
    have he := ((hu _ hχ).2.2 A).mpr hi
    exact ((hu _ hχ).1 ψ).mpr ((((f A).2 _ he).1 ψ).mp ha)
  obtain ⟨β,α,hπα,hβα,_,_,ho⟩ := Ordinary.model π
  have hα := down π α hπα hπ
  have hβ := (((f α).2 ψ hα).2.2 β).mpr hβα
  obtain ⟨ρ,hi,hc,hrho,hl⟩ := Ordinary.locate β ho
  have hρ := down β ρ hi hβ
  obtain ⟨ha,⟨c,hc'⟩,_⟩ := fl.1 n ρ
  have nc : ¬ρ.Cuspidal := fun h' => hnψ (formal_of_cuspidal σ h a ε rec hr hρ h')
  have hd : ρ.V ⊓ cuspidalSpan n ≤ ρ.W := by
    by_contra hit
    exact hnψ (formal_of_meets_span σ h a ε rec hr ρ ψ hρ hit)
  rcases locate_parabolic ρ (by omega) nc hl with ⟨hw,hvan⟩ | hdet
  · obtain ⟨p⟩ := pairings n hn ρ ha hc hrho hw hvan
    obtain ⟨γ,hγ,hi⟩ := split_of_pairing (higher n hn) ρ hc hvan (by omega) p
    exact (hnψ (formal_of_cuspidal σ h a ε rec hr (down ρ γ hi hρ) hγ)).elim
  exact detected n hn ρ ha nc hc hd hrho hdet a ε rec hr ψ hρ hnψ
    ⟨c,hc',(((f ρ).2 ψ hρ).2.1 c).mp hc'⟩ s hs hg ht hp

theorem parabolic_of_pairings {k : Fld} [NumberField k] (σ : k ≃+* ℚ)
    (h : type_of% Results.words) (higher : HigherMultiplicity) (pairings : CuspidalPairings)
    (detected : DetectedSupport) : ParabolicSupport := by
  intro n hn π ha nc _ _ _
  exact indecomposable_of_pairings σ h higher pairings detected n hn π ha nc

end GlnChallenge.Draft.Rational
end

#print axioms GlnChallenge.Draft.Rational.parabolic_of_pairings
