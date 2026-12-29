import GeometricSupport
import KernelHecke
import ArchCenter

/-!
# Support under sums and twists

The operations of the challenge act on global families. For weak support
we can replace an arbitrary finite set of local components and disregard
the signs at infinity. In particular, to assemble several supported
families we require the direct sum identity only at almost all finite
places and add the exponents with their multiplicities.
-/

/-!
## Rank one

The rational adelic group is abelian in rank one. Every cyclic
representation of finite compact multiplicity is finite dimensional,
since its translations and its Lie action preserve one compact type.
On an irreducible quotient each generator acts by a scalar. The scalar
system is realized by an actual line, which is cuspidal in rank one.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Rep Fam Formal Stable AdelicFunction IsAut rt jArch
  UnitaryMatrices finiteAdelicInclusion FiniteAdeleRingOf InfiniteAdeleSpace)
open RamanujanSelberg (lie G)
open MainClauses.ArithmeticGeometry
open KTypes
open JointCenter (Slices)
open Transport
open Smooth (ev)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace RankOne
local notation "A" => Space 1
local notation "B" => Part 1
local notation "M" => Matrix (Fin 1) (Fin 1) ℝ
local notation "E" => groupEquiv 1

private theorem commuteG (g k : G ℚ 1) : g * k = k * g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [Units.val_mul, Matrix.mul_apply, mul_comm]

private def diff : Module.End ℂ A :=
  (ev E).comp ((Algebra.lsmul ℂ ℂ (Slices 1) (SemanticAudit.scalarLieGenerator 1)).comp
    (ev E).leftInverse)

private theorem diff_apply (Y : Slices 1) :
    diff (ev E Y) = ev E (SemanticAudit.scalarLieGenerator 1 • Y) := by
  unfold diff
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (Smooth.ev_inj E))]
  rfl

private theorem direction (X : M) {f : A} (ha : IsAut f) :
    lie (arch 1) X f = (X 0 0 : ℂ) • diff f := by
  obtain ⟨Y,rfl⟩ := slices_of_aut ha
  change lie _ X (realize E Y) = _ • diff (ev E Y)
  rw [real_lie, diff_apply, ← map_smul]
  have eq : X.map Complex.ofReal = (X 0 0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp
  change ev E (fun x => lieDeriv X (Y x)) = _
  apply congrArg (ev E)
  funext x
  change lieDeriv X (Y x) =
    (X 0 0 : ℂ) • (SemanticAudit.scalarLieGenerator 1 • Y x)
  rw [← JointCenter.complex_direction, eq, lieDerivC_smul, SemanticAudit.scalarLieGenerator_action]
  rfl

private theorem diff_eq {f : A} (ha : IsAut f) : diff f = lie (arch 1) 1 f := by
  rw [direction _ ha]
  simp

private inductive Generator
  | scalar
  | compact (g : GL (Fin 1) (InfiniteAdeleSpace ℚ))
      (hg : g ∈ UnitaryMatrices 1 (InfiniteAdeleSpace ℚ))
  | finite (g : GL (Fin 1) (FiniteAdeleRingOf ℚ))

private def op : Generator → Module.End ℂ A
  | .scalar => diff
  | .compact g _ => right (jArch g)
  | .finite g => right (finiteAdelicInclusion g)

private theorem invariant {V : B} (h : Stable V) (ha : ∀ f ∈ V, IsAut f)
    (i : Generator) (f : A) (hf : f ∈ V) : op i f ∈ V := by
  cases i with
  | scalar =>
    change diff f ∈ V
    rw [diff_eq (ha _ hf)]
    exact derivativeStable h _ hf _
  | compact g hg => exact (h f hf).2.1 g hg
  | finite g => exact (h f hf).2.2 g

private theorem stable {V : B} (ha : ∀ f ∈ V, IsAut f)
    (hi : ∀ i f, f ∈ V → op i f ∈ V) : Stable V := by
  intro f hf
  refine ⟨infinity_test ?_, fun g hg => hi (.compact g hg) f hf, fun g => hi (.finite g) f hf⟩
  intro X
  rw [direction X (ha _ hf)]
  exact V.smul_mem _ (hi .scalar f hf)

private theorem diff_right (g : G ℚ 1) {f : A} (hf : IsAut f) (hg : IsAut (rt g f)) :
    diff (rt g f) = rt g (diff f) := by
  rw [diff_eq hg, diff_eq hf]
  funext x
  unfold lie rt
  simp only [mul_assoc, commuteG _ g]

private theorem right_right (g k : G ℚ 1) (f : A) : rt g (rt k f) = rt k (rt g f) := by
  rw [compose, compose, commuteG g k]

private theorem commuting {V : B} (h : Stable V) (ha : ∀ f ∈ V, IsAut f)
    (i j : Generator) (f : A) (hf : f ∈ V) : op i (op j f) = op j (op i f) := by
  have hi := ha _ (invariant h ha i f hf)
  have hj := ha _ (invariant h ha j f hf)
  cases i <;> cases j
  · rfl
  · exact diff_right _ (ha _ hf) hj
  · exact diff_right _ (ha _ hf) hj
  · exact (diff_right _ (ha _ hf) hi).symm
  · exact right_right _ _ _
  · exact right_right _ _ _
  · exact (diff_right _ (ha _ hf) hi).symm
  · exact right_right _ _ _
  · exact right_right _ _ _

private theorem eval_stable (φ : A) {V : B} (h : Stable V) (ha : ∀ f ∈ V, IsAut f) :
    Stable (LinearMap.range (evaluate φ V)) := by
  have le : LinearMap.range (evaluate φ V) ≤ V := by
    rintro _ ⟨T,rfl⟩
    exact (T.property _).1
  apply stable (fun f hf => ha _ (le hf))
  intro i f hf
  have right_stable (g : G ℚ 1) (hg : ∀ x ∈ V, rt g x ∈ V) :
      rt g f ∈ LinearMap.range (evaluate φ V) := by
    obtain ⟨T,rfl⟩ := hf
    let S := (right g).comp T.val
    have hs : S ∈ maps (act φ) V := by
      intro y
      refine ⟨hg _ (T.property y).1,fun k => ?_⟩
      change rt g (T.val (act φ k y)) = rt k.val (rt g (T.val y))
      rw [(T.property y).2, right_right]
    exact ⟨⟨S,hs⟩,rfl⟩
  cases i with
  | scalar =>
    obtain ⟨Y,hY⟩ := slices_of_aut (ha _ (le hf))
    change ev E Y = f at hY
    subst f
    change diff _ ∈ _
    rw [diff_apply]
    exact center_mem h ha Y hf _
  | compact g hg => exact right_stable _ (fun x hx => (h _ hx).2.1 g hg)
  | finite g => exact right_stable _ (fun x hx => (h _ hx).2.2 g)

def Multiplicity : Prop :=
  ∀ (π : Rep ℚ 1) (φ : Space 1), π.V = generated φ →
    φ ∉ π.W → π.Admissible → FiniteDimensional ℂ (maps (act φ) π.W)

theorem generated_finite (h : type_of% Results.words) (hm : Multiplicity)
    (π : Rep ℚ 1) {φ : A} (hv : φ ∈ π.V) (hz : φ ≠ 0) :
    FiniteDimensional ℂ (generated φ) := by
  have hV : generated φ ≤ π.V := sInf_le (show π.V ∈ {U : Part 1 | Stable U ∧ φ ∈ U} from
    ⟨π.irr.2.1,hv⟩)
  obtain ⟨ρ,hρ,hv',hw'⟩ := irreducibleQuotient (generated_stable φ)
    (fun x hx => π.aut _ (hV hx)) (show φ ∈ generated φ from Submodule.mem_sInf.mpr fun _ h => h.2) hz
  have e : ρ.V = generated φ := le_antisymm hρ
    (sInf_le (show ρ.V ∈ {U : Part 1 | Stable U ∧ φ ∈ U} from ⟨ρ.irr.2.1,hv'⟩))
  have ha := ((h.2.2.2.2.2.2.1.2 ℚ).1 1 ρ).1
  have : FiniteDimensional ℂ (orbit φ) := orbit_finite (π.aut _ hv)
  have : FiniteDimensional ℂ (maps (act φ) ρ.V) := finite_step _ ρ ha (hm ρ φ e hw' ha)
  have hf : FiniteDimensional ℂ (LinearMap.range (evaluate φ ρ.V)) :=
    Module.Finite.of_surjective (evaluate φ ρ.V).rangeRestrict (evaluate φ ρ.V).surjective_rangeRestrict
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (evaluate φ ρ.V))
  exact sInf_le (show _ ∈ {U : Part 1 | Stable U ∧ φ ∈ U} from
    ⟨eval_stable φ ρ.irr.2.1 ρ.aut,contains ρ.irr.2.1 hv'⟩)

private theorem scalar_mod (π : Rep ℚ 1) (U : B) [FiniteDimensional ℂ U]
    (hU : Stable U) (hu : U ≤ π.V) (hn : ¬ U ≤ π.W) (i : Generator) :
    ∃ c : ℂ, ∀ f ∈ π.V, op i f - c • f ∈ π.W := by
  have wa : ∀ f ∈ π.W, IsAut f := fun f hf => π.aut f (π.irr.2.2.1.le hf)
  let W := π.W.comap U.subtype
  have hW : W ≠ ⊤ := by
    intro h
    apply hn
    exact fun x hx => show (⟨x,hx⟩ : U) ∈ W from h.symm ▸ Submodule.mem_top
  have : Nontrivial (U ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hW
  let T := (op i).restrict (invariant hU (fun x hx => π.aut x (hu hx)) i)
  have hT : W ≤ W.comap T := fun x hx => invariant π.irr.1 wa i x.val hx
  let S : Module.End ℂ (U ⧸ W) := W.mapQ W T hT
  obtain ⟨c,hc⟩ := S.exists_eigenvalue
  obtain ⟨y,hy⟩ := hc.exists_hasEigenvector
  obtain ⟨x,rfl⟩ := W.mkQ_surjective y
  have hn' : x.val ∉ π.W := fun h => hy.2 ((Submodule.Quotient.mk_eq_zero W).mpr h)
  have hx : op i x.val - c • x.val ∈ π.W := by
    change T x - c • x ∈ W
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ (T x - c • x) = 0
    rw [map_sub,map_smul,sub_eq_zero]
    exact hy.apply_eq_smul
  let L := π.V ⊓ π.W.comap (op i - c • (LinearMap.id : Module.End ℂ A))
  have hL : Stable L := by
    apply stable (V := L) (fun f hf => π.aut f hf.1)
    intro j f hf
    refine ⟨invariant π.irr.2.1 π.aut j f hf.1, ?_⟩
    have e := invariant π.irr.1 wa j (op i f - c • f) hf.2
    rw [map_sub,map_smul,commuting π.irr.2.1 π.aut j i f hf.1] at e
    exact e
  have hl : π.W ≤ L := fun f hf => ⟨π.irr.2.2.1.le hf,
    π.W.sub_mem (invariant π.irr.1 wa i f hf) (π.W.smul_mem c hf)⟩
  rcases π.irr.2.2.2 L hL hl inf_le_left with h | h
  · exact False.elim (hn' (h ▸ (show x.val ∈ L from ⟨hu x.property,hx⟩)))
  · exact ⟨c, fun f hf => (show f ∈ L from h.symm ▸ hf).2⟩

private theorem line (π : Rep ℚ 1) (U : B) [FiniteDimensional ℂ U]
    (hU : Stable U) (hu : U ≤ π.V) (hn : ¬ U ≤ π.W) :
    ∃ (x : A) (c : Generator → ℂ), x ≠ 0 ∧ x ∈ π.V ∧
      (∀ i, op i x = c i • x) ∧ ∀ i, ∀ f ∈ π.V, op i f - c i • f ∈ π.W := by
  choose c hc using scalar_mod π U hU hu hn
  let W := π.W.comap U.subtype
  have hW : W ≠ ⊤ := by
    intro h
    apply hn
    exact fun x hx => show (⟨x,hx⟩ : U) ∈ W from h.symm ▸ Submodule.mem_top
  let T := fun i => (op i).restrict (invariant hU (fun x hx => π.aut x (hu hx)) i)
  obtain ⟨x,hx,he⟩ := simultaneous T c
    (fun i j x => Subtype.ext (commuting π.irr.2.1 π.aut i j x.val (hu x.property)))
    W hW (fun i x => hc i x.val (hu x.property))
  exact ⟨x.val,c,fun h => hx (Subtype.ext h),hu x.property,
    fun i => congrArg Subtype.val (he i),hc⟩

private theorem cusp_of_line (π : Rep ℚ 1) {x φ : A} (hx : x ≠ 0)
    (hv : x ∈ π.V) (hφ : φ ∈ π.V) (hn : φ ∉ π.W)
    {c : Generator → ℂ} (he : ∀ i, op i x = c i • x)
    (hc : ∀ i, ∀ f ∈ π.V, op i f - c i • f ∈ π.W) :
    ∃ ρ : Rep ℚ 1, ρ.Cuspidal ∧ π.IsoTo ρ.W ρ.V := by
  let L := Submodule.span ℂ {x}
  have hL : L ≤ π.V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  have hl : Stable L := by
    apply stable (V := L) (fun f hf => π.aut _ (hL hf))
    intro i f hf
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [map_smul, he]
    exact L.smul_mem a (L.smul_mem _ (Submodule.subset_span (by simp)))
  have irr : AutomorphicRepresentation.IrrSub ⊥ L := by
    refine ⟨stable (V := ⊥) (fun f hf => π.aut f ((show (⊥ : B) ≤ π.V from bot_le) hf))
      (fun i f hf => by rw [Submodule.mem_bot] at hf ⊢; rw [hf,map_zero]),hl,?_,?_⟩
    · exact bot_lt_iff_ne_bot.mpr (fun h => hx (Submodule.span_singleton_eq_bot.mp h))
    intro U _ _ hu
    by_cases hz : U = ⊥
    · exact Or.inl hz
    obtain ⟨y,hy,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (hu hy)
    have ha : a ≠ 0 := fun h => hn (by rw [h,zero_smul])
    exact Or.inr (le_antisymm hu (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr ((U.smul_mem_iff ha).mp hy))))
  let ρ : Rep ℚ 1 := ⟨L,⊥,fun _ hf => π.aut _ (hL hf),irr⟩
  refine ⟨ρ,⟨one_pos,rfl,fun _ _ i hi hi' => by omega⟩,?_⟩
  obtain ⟨g,hg⟩ : ∃ g, x g ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let T : Module.End ℂ A :=
    { toFun := fun f => (f g / x g) • φ
      map_add' := fun _ _ => by simp only [Pi.add_apply,add_div,add_smul]
      map_smul' := fun a f => by
        simp only [Pi.smul_apply, smul_eq_mul,RingHom.id_apply,smul_smul,mul_div_assoc] }
  have hT : T x = φ := by
    change (x g / x g) • φ = φ
    rw [div_self hg,one_smul]
  have ht : ∀ f ∈ L, T f ∈ π.V := fun f _ => π.V.smul_mem _ hφ
  have commute (i : Generator) (f : A) (hf : f ∈ L) : T (op i f) - op i (T f) ∈ π.W := by
    have eq : op i f = c i • f := by
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hf
      rw [map_smul,he,smul_comm a]
    rw [eq, map_smul, ← neg_sub]
    exact π.W.neg_mem (hc i (T f) (ht f hf))
  have onto : L.map T ⊔ π.W = π.V := by
    let S := L.map T ⊔ π.W
    have hs : S ≤ π.V := sup_le (Submodule.map_le_iff_le_comap.mpr
      (fun f hf => ht _ hf)) π.irr.2.2.1.le
    have hS : Stable S := by
      apply stable (V := S) (fun f hf => π.aut _ (hs hf))
      intro i f hf
      obtain ⟨_,⟨y,hy,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hf
      rw [map_add]
      apply S.add_mem
      · have e := S.sub_mem
          (Submodule.mem_sup_left (Submodule.mem_map_of_mem
            (invariant hl (fun f hf => π.aut _ (hL hf)) i _ hy)))
          (Submodule.mem_sup_right (commute i y hy))
        rwa [sub_sub_cancel] at e
      · exact Submodule.mem_sup_right
          (invariant π.irr.1 (fun _ h => π.aut _ (π.irr.2.2.1.le h)) i z hz)
    rcases π.irr.2.2.2 S hS le_sup_right hs with h | h
    · have hp : φ ∈ S := Submodule.mem_sup_left
        ⟨x, Submodule.subset_span (by simp),hT⟩
      exact False.elim (hn (h ▸ hp))
    · exact h
  refine ⟨T,onto,fun f hf => ⟨?_,infinity_test ?_,fun g hg => commute (.compact g hg) f hf,
    fun g => commute (.finite g) f hf⟩⟩
  · change T f ∈ π.W ↔ f ∈ (⊥ : B)
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (show f ∈ L from hf)
    rw [map_smul,hT]
    by_cases ha : a = 0
    · simp [ha]
    · rw [π.W.smul_mem_iff ha, Submodule.mem_bot]
      exact iff_of_false hn (smul_ne_zero ha hx)
  · intro X
    rw [direction X (ρ.aut _ hf),direction X (π.aut _ (ht _ hf)),map_smul,← smul_sub]
    exact π.W.smul_mem _ (commute .scalar f hf)

theorem cusp (h : type_of% Results.words) (hm : Multiplicity) (π : Rep ℚ 1) :
    ∃ ρ : Rep ℚ 1, ρ.Cuspidal ∧ π.IsoTo ρ.W ρ.V := by
  obtain ⟨φ,hv,hn⟩ := Set.exists_of_ssubset
    (show (π.W : Set A) ⊂ (π.V : Set A) from π.irr.2.2.1)
  have hf := generated_finite h hm π hv (fun hz => hn (hz.symm ▸ π.W.zero_mem))
  have hV : generated φ ≤ π.V := sInf_le (show π.V ∈ {U : Part 1 | Stable U ∧ φ ∈ U} from
    ⟨π.irr.2.1,hv⟩)
  obtain ⟨x,c,hx,hv',he,hc⟩ := line π (generated φ) (generated_stable φ) hV
    (fun e => hn (e (Submodule.mem_sInf.mpr fun _ h => h.2)))
  exact cusp_of_line π hx hv' hv hn he hc

/-- Rank one admits no extra noncuspidal parameter families. A
subquotient can have nonzero lower space, so cuspidality is asserted
for the equivalent line. -/
theorem formal {k : Fld} [NumberField k] (σ : k ≃+* ℚ)
    (h : type_of% Results.words) (hm : Multiplicity)
    (a ε rec) (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (π : Rep ℚ 1) (ψ : Fam ℚ 1) (hπ : π.Rec rec ψ) : Formal rec ψ .univ := by
  obtain ⟨ρ,hρ,he⟩ := cusp h hm π
  have fl := (h.2.2.2.2.2.2.1.2 ℚ).2 a ε rec hr 1
  obtain ⟨⟨χ,hχ⟩, hu⟩ := fl ρ
  have hπ' := ((hu _ hχ).2.2 π).mpr he
  have e := (((fl π).2 _ hπ').1 ψ).mp hπ
  exact formal_of_cuspidal σ h a ε rec hr (((hu _ hχ).1 ψ).mpr e) hρ

end RankOne
end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.RankOne.formal

/-! ## Assembly of support -/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Rep Fam Formal)
open AutomorphicTensorProduct (Isob)
open LocalLanglandsTheory (isobaricInfinityType₂)
open LocalCorrespondence (WD LF lf)
open RamanujanSelberg (Pl)
open MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.Model (Isobaric)
open ArchimedeanLanglandsParameter (IsOrderedWeightBasis complexQuasiCharacter)
open SectionsAndComplements.Close
open scoped Classical Quaternion
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {k : Fld} [NumberField k] (σ : k ≃+* ℚ) (w : InfinitePlace k)
variable {rec : LocalCorrespondence.Rec}

def Exponents (ψ : Fam ℚ n) (s : Multiset ℂ) : Prop :=
  ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (l : Fin n → ℤ) (u : Fin n → ℂ),
    IsOrderedWeightBasis (ψ.inf (algebraMap ℚ ℂ)) b l u ∧
      s = Finset.univ.val.map fun i => u i + (l i : ℂ) / 2

/-- The local family realizes these exponents and finite parameters
away from a finite exceptional set. -/
def Realized (rec : LocalCorrespondence.Rec) (ψ : Fam ℚ n) (s : Multiset ℂ) : Prop :=
  ∃ χ : Fam ℚ n, Formal rec χ .univ ∧ (∀ᶠ v in cofinite, ψ.fin v = χ.fin v) ∧
    Exponents χ s

private theorem reflexiveIso (ψ : Fam ℚ n) : ψ.Iso ψ :=
  ⟨fun _ => ⟨1, by simp, fun _ => by simp⟩, fun _ => ⟨Representation.Equiv.refl _⟩⟩

private theorem orderedIso {χ : Fam ℚ n} (h : Isobaric rec χ .univ) :
    ∃ s, Exponents χ s := by
  obtain ⟨r,m,ρ,x,e,P,_,_,_,_,hP⟩ := h
  subst n
  obtain ⟨b,l,u,hb,_⟩ := orderedCentral P χ hP (algebraMap ℚ ℂ)
  exact ⟨_,b,l,u,hb,rfl⟩

private theorem arch_sum {ι : Type} [Fintype ι] (A : ι → Isob k) :
    isobaricInfinityType₂ (∑ i, A i) w.embedding =
      ∑ i, isobaricInfinityType₂ (A i) w.embedding := by
  let f : Isob k →+ Multiset ℂ :=
    { toFun := fun B => isobaricInfinityType₂ B w.embedding
      map_zero' := by simp [isobaricInfinityType₂]
      map_add' := fun _ _ => Multiset.add_bind _ _ _ }
  exact map_sum f _ _

private theorem Exponents.type_eq (A : Isob k) {ψ : Fam ℚ n} {s : Multiset ℂ}
    (he : Exponents ψ s) (hm : Model.Has σ ψ A) :
    s = isobaricInfinityType₂ A w.embedding := by
  obtain ⟨b,l,u,hb,rfl⟩ := he
  exact orderedWeights σ w A ψ hm _ b l u hb

/-- The finite part of a sum comparison. No condition at the excluded
primes and no ordered choice of real parameters are required. -/
def SumAtGood {ι : Type} [Fintype ι] {d : ι → ℕ}
    (φ : ∀ i, Fam ℚ (d i)) (ψ : Fam ℚ n) : Prop :=
  ∀ᶠ v in cofinite, WD.IsSum (fun i => (φ i).fin v) 0 (ψ.fin v)

variable (h : type_of% Results.words)
  (transfer : type_of% Results.functoriality_all_representations)
  {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
  (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)

include σ w h transfer hr in
theorem Realized.sum {ι : Type} [Fintype ι] {d : ι → ℕ}
    {φ : ∀ i, Fam ℚ (d i)} {s : ι → Multiset ℂ} {ψ : Fam ℚ n}
    (H : ∀ i, Realized rec (φ i) (s i)) (hn : n = ∑ i, d i)
    (hf : SumAtGood φ ψ) : Realized rec ψ (∑ i, s i) := by
  subst n
  choose χ hχ he hex using H
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  have hi (i) : Isobaric rec (χ i) .univ := ((forms.isobaric _ _).1 .univ).1.mpr (hχ i)
  choose A hA using fun i => (forms.isobaric _ _).2.1.mp (hi i)
  have lifts := transfer.2.2.1.1 a ε rec hr ℚ
  obtain ⟨⟨Y,hY⟩, hy⟩ := lifts.1.sum ι d χ .univ hi
  have hsum := (hY Y).mpr (reflexiveIso Y)
  let good := fun v => WD.IsSum (fun i => (χ i).fin v) 0 (ψ.fin v)
  let Z : Fam ℚ (∑ i, d i) := ⟨fun v => if good v then ψ.fin v else Y.fin v, Y.inf⟩
  have hZ : FunctorialLifts.IsSum χ Z := by
    refine ⟨fun v => ?_, hsum.2⟩
    change WD.IsSum _ _ (if good v then ψ.fin v else Y.fin v)
    split
    · assumption
    · exact hsum.1 v
  have hz := (hy _ Z hZ).1
  obtain ⟨B, hB⟩ := (forms.isobaric _ Z).2.1.mp hz
  have models := lifts.2.2.2.2.2.1
  have hBA := (((models k σ _ Z B hB).sum ι d χ A hA).1).mp hZ
  obtain ⟨t, ht⟩ := orderedIso hz
  refine ⟨Z, ((forms.isobaric _ Z).1 .univ).1.mp hz, ?_, ?_⟩
  · filter_upwards [hf, eventually_all.mpr he] with v hv hv'
    have heq : (fun i => (φ i).fin v) = (fun i => (χ i).fin v) := funext hv'
    rw [heq] at hv
    exact (ite_eq_left (show good v from hv)).symm
  · have e : t = ∑ i, s i := by
      rw [Exponents.type_eq σ w B ht hB, hBA, arch_sum]
      exact Finset.sum_congr rfl fun i _ => (Exponents.type_eq σ w (A i) (hex i) (hA i)).symm
    rwa [← e]

private theorem determinant_one_dimensional (A : Module.End ℂ (Fin 1 → ℂ))
    (b : Module.Basis (Fin 1) ℂ (Fin 1 → ℂ)) (c : ℂ) (hc : A (b 0) = c • b 0) :
    LinearMap.det A = c := by
  have hA : A = c • (1 : Module.End ℂ (Fin 1 → ℂ)) := by
    apply b.ext
    intro i
    rw [Subsingleton.elim i 0]
    exact hc
  rw [hA, LinearMap.det_smul]
  simp

private theorem chars_mul {z : ℂ} (hz : z ≠ 0) (i j : ℤ) (u w : ℂ) :
    complexQuasiCharacter (i + j) (u + w) z =
      complexQuasiCharacter i u z * complexQuasiCharacter j w z := by
  have he := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [complexQuasiCharacter, complexQuasiCharacter, complexQuasiCharacter,
    zpow_add₀ (div_ne_zero hz he), mul_add, Complex.cpow_add _ _ he]
  ring

private theorem twist_exponents {η : Fam ℚ 1} {φ ψ : Fam ℚ n}
    {a : ℂ} {s : Multiset ℂ} (he : Exponents η {a}) (hf : Exponents φ s)
    (ht : Gq.IsTwisted (fun _ : Unit => η) 1 φ ψ) :
    Exponents ψ (s.map (a + ·)) := by
  obtain ⟨b,l,u,hb,hs⟩ := hf
  obtain ⟨d,j,y,hd,ha⟩ := he
  have ea : a = y 0 + (j 0 : ℂ) / 2 := by
    rw [show (Finset.univ : Finset (Fin 1)) = {0} by ext; simp [Subsingleton.elim _ (0 : Fin 1)]] at ha
    simpa using ha
  let τ := algebraMap ℚ ℂ
  obtain ⟨X,hX⟩ := ht.inf τ
  let e := (Matrix.GeneralLinearGroup.toLin X).toLinearEquiv
  refine ⟨b.map e, fun i => j 0 + l i, fun i => y 0 + u i, ⟨?_, ?_⟩, ?_⟩
  · intro x z i hx
    have hz : z ≠ 0 := by
      intro h
      exact x.1.ne_zero (by rw [hx,h,Quaternion.coeComplex_zero])
    have hdet : LinearMap.det (η.inf τ x) = complexQuasiCharacter (j 0) (y 0) z :=
      determinant_one_dimensional _ d _ (hd.1 x z 0 hx)
    change ψ.inf τ x (X.val *ᵥ b i) = _ • (X.val *ᵥ b i)
    have hbx : φ.inf τ x (b i) = complexQuasiCharacter (l i) (u i) z • b i := hb.1 x z i hx
    rw [hX, hbx, Matrix.mulVec_smul, chars_mul hz]
    simp only [Finset.univ_unique, Finset.prod_singleton, Pi.one_apply, zpow_one, hdet,
      smul_smul]
  · intro i j hij
    simpa only [Complex.add_re] using add_le_add_right (hb.2 hij) (y 0).re
  · rw [hs, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i _
    simp only [Function.comp_apply, ea, Int.cast_add]
    ring

/-- The finite twist equation allows the conjugating matrix to depend on
the place. The character can be nonalgebraic. -/
def TwistAtGood (η : Fam ℚ 1) (φ ψ : Fam ℚ n) : Prop :=
  ∀ᶠ v in cofinite, ∃ X : GL (Fin n) ℂ,
    (ψ.fin v).N * X.val = X.val * (φ.fin v).N ∧ ∀ g,
      (ψ.fin v).ρ g * X.val = (η.fin v).tr g • (X.val * (φ.fin v).ρ g)

include σ h transfer hr in
theorem Realized.twist {η : Fam ℚ 1} {φ ψ : Fam ℚ n} {t : ℂ} {s : Multiset ℂ}
    (hc : Realized rec η {t}) (hf : Realized rec φ s)
    (hw : TwistAtGood η φ ψ) : Realized rec ψ (s.map (t + ·)) := by
  obtain ⟨E,hE,eE,bE⟩ := hc
  obtain ⟨F,hF,eF,bF⟩ := hf
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  have lifts := (transfer.2.2.1.2.1 a ε rec hr ℚ).1
  obtain ⟨⟨Y,hY⟩, hy⟩ := lifts.exist Unit (fun _ => E) 1 n F
    (fun _ => ((forms.isobaric _ E).1 .univ).1.mpr hE)
    (((forms.isobaric _ F).1 .univ).1.mpr hF)
  have ht := (hY Y).mpr (reflexiveIso Y)
  let good := fun v => ∃ X : GL (Fin n) ℂ,
    (ψ.fin v).N * X.val = X.val * (F.fin v).N ∧ ∀ g,
      (ψ.fin v).ρ g * X.val = (E.fin v).tr g • (X.val * (F.fin v).ρ g)
  let Z : Fam ℚ n := ⟨fun v => if good v then ψ.fin v else Y.fin v, Y.inf⟩
  have hZ : Gq.IsTwisted (fun _ : Unit => E) 1 F Z := by
    refine ⟨fun v => ?_, ht.inf⟩
    by_cases hv : good v
    · rw [show Z.fin v = ψ.fin v from ite_eq_left hv]
      simpa only [Finset.univ_unique, Finset.prod_singleton, Pi.one_apply, zpow_one] using hv
    · rw [show Z.fin v = Y.fin v from ite_eq_right hv]
      exact ht.fin v
  refine ⟨Z, ((forms.isobaric _ Z).1 .univ).1.mp (hy Z hZ), ?_, twist_exponents bE bF hZ⟩
  filter_upwards [hw,eE,eF] with v hv he hf
  rw [he,hf] at hv
  exact (ite_eq_left (show good v from hv)).symm

/-- A proper reduction consists only of smaller automorphic subquotients
with the required finite sums and real exponents. Their isobaric supports
are *not* assumed. -/
def ProperReduction (rec : LocalCorrespondence.Rec) (ψ : Fam ℚ n) (s : Multiset ℂ) : Prop :=
  ∃ (r : ℕ) (d : Fin r → ℕ) (φ : ∀ i, Fam ℚ (d i)) (t : Fin r → Multiset ℂ),
    (∀ i, 0 < d i ∧ d i < n ∧ Exponents (φ i) (t i) ∧
      ∃ π : Rep ℚ (d i), π.Rec rec (φ i)) ∧
      n = ∑ i, d i ∧ SumAtGood φ ψ ∧ s = ∑ i, t i

def GeometricTwist (rec : LocalCorrespondence.Rec) (ψ : Fam ℚ n) (s : Multiset ℂ) : Prop :=
  ∃ (η : Fam ℚ 1) (φ : Fam ℚ n) (t : ℂ) (u : Multiset ℂ),
    Formal rec η .univ ∧ Exponents η {t} ∧ GeometricDatum φ u ∧
      TwistAtGood η φ ψ ∧ s = u.map (t + ·)

/-- This is the remaining global assertion. It excludes rank one, every proper
reduction to smaller ranks and every character twist of a geometric datum. -/
def IndecomposableSupport : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (π : Rep ℚ n), π.Admissible → ¬π.Cuspidal →
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
    ∀ ψ : Fam ℚ n, π.Rec rec ψ → ¬ Formal rec ψ .univ →
    (∃ c : FlathDecomposition.Components ℚ n, c.HasLocalComponents π ∧ c.Rec rec ψ) →
    ∀ s, Exponents ψ s → ¬GeometricDatum ψ s → ¬GeometricTwist rec ψ s →
      ¬ProperReduction rec ψ s → Realized rec ψ s

variable (galois : type_of% Results.galois_to_automorphic)

include σ w h transfer galois hr in
theorem support_induction (hm : RankOne.Multiplicity) (remaining : IndecomposableSupport) (hn : 0 < n)
    (π : Rep ℚ n) (ψ : Fam ℚ n) (hπ : π.Rec rec ψ)
    (s : Multiset ℂ) (hs : Exponents ψ s) : Realized rec ψ s := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hf : Formal rec ψ .univ
    · exact ⟨ψ, hf, .of_forall fun _ => rfl, hs⟩
    have hn' : 2 ≤ n := by
      by_contra hlt
      have h1 : n = 1 := by omega
      subst n
      exact hf (RankOne.formal σ h hm a ε rec hr π ψ hπ)
    by_cases hg : GeometricDatum ψ s
    · exact geometric_near σ h galois a ε rec hr hg
    by_cases ht : GeometricTwist rec ψ s
    · obtain ⟨η,φ,t,u,hη,he,hg',hw,rfl⟩ := ht
      exact Realized.twist σ h transfer hr ⟨η,hη,.of_forall fun _ => rfl,he⟩
        (geometric_near σ h galois a ε rec hr hg') hw
    by_cases hd : ProperReduction rec ψ s
    · obtain ⟨r,d,φ,t,hf',hn,hsum,rfl⟩ := hd
      apply Realized.sum σ w h transfer hr (φ := φ) _ hn hsum
      intro i
      obtain ⟨hi,hl,he,P,hP⟩ := hf' i
      exact ih (d i) hl hi P (φ i) hP (t i) he
    have fl := h.2.2.2.2.2.2.1.2 ℚ
    obtain ⟨ha,⟨c,hc⟩,_⟩ := fl.1 n π
    have hrec := (((fl.2 a ε rec hr n π).2 ψ hπ).2.1 c).mp hc
    exact remaining n hn' π ha (fun hcusp =>
      hf (formal_of_cuspidal σ h a ε rec hr hπ hcusp)) a ε rec hr ψ hπ hf
      ⟨c,hc,hrec⟩ s hs hg ht hd

include σ w h transfer galois in
theorem near_of_indecomposable (hm : RankOne.Multiplicity) (remaining : IndecomposableSupport) : NearSupport := by
  intro n hn π ha hc a ε rec hr ψ hπ hf hv b l u hb
  exact support_induction σ w h transfer hr galois hm remaining (NeZero.pos n) π ψ hπ _
    ⟨b,l,u,hb,rfl⟩

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.Realized.sum
#print axioms GlnChallenge.Draft.Rational.Realized.twist
#print axioms GlnChallenge.Draft.Rational.near_of_indecomposable
