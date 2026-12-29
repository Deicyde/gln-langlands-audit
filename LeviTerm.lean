import UnipotentCell
import CapelliLevi

/-!
# Rational Levi invariance and spectral equations for the adelic constant term

Conjugation by a rational block diagonal matrix preserves the rational
lattice. The volume of one fundamental domain determines the Haar scalar
under this conjugation and gives exact left invariance on the Levi.

The Capelli polynomial descends to the constant-term subquotient, including
when the lower space has nonzero image. When a common scalar acts on the
whole upper module, the eigenvalue equation on its image is exact.
-/

noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents
open NumberField Matrix MeasureTheory
open RamanujanSelberg (Ad G Blk uni blk)
open AutomorphicRepresentation (IsAut Rep)
open KTypes (Space)
open Unipotent (lattice boxes)
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
variable {n i : ℕ}

namespace Conjugate

abbrev L (n i : ℕ) := lattice (Blk n i)
local instance : BorelSpace (Domain n i) := ⟨rfl⟩
private lemma lattice_param (u : lattice (Blk n i)) :
    ∃ y : Blk n i → ℚ, u.val = fun b => algebraMap ℚ (Ad ℚ) (y b) := by
  choose y hy using fun b => (show ∃ q : ℚ, algebraMap ℚ (Ad ℚ) q = u.val b from
    u.property b (Set.mem_univ b))
  exact ⟨y,funext fun b => (hy b).symm⟩

private instance : Countable (lattice (Blk n i)) := by
  let P : (Blk n i → ℚ) → lattice (Blk n i) := fun y =>
    ⟨fun b => algebraMap ℚ (Ad ℚ) (y b),fun b _ => ⟨y b,rfl⟩⟩
  apply Function.Surjective.countable (f := P)
  intro u
  obtain ⟨y,hy⟩ := lattice_param u
  exact ⟨y,Subtype.ext hy.symm⟩

open IsDedekindDomain Rat.HeightOneSpectrum
open scoped IsDedekindDomain.FiniteAdeleRing
private instance lcf : LocallyCompactSpace 𝔸ᶠ[𝓞 ℚ, ℚ] := by
  let I := HeightOneSpectrum (𝓞 ℚ)
  have hc (v : I) : CompactSpace (v.adicCompletionIntegers ℚ) := by
    have : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).2⟩
    let _ : Algebra ℤ ↥(v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
    exact (adicCompletionIntegers.padicIntEquiv v).toHomeomorph.symm.compactSpace
  have ho : Fact (∀ v : I, IsOpen (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) :=
    ⟨fun _ => Valued.isOpen_valuationSubring _⟩
  unfold FiniteAdeleRing
  infer_instance

private instance lci : LocallyCompactSpace (InfiniteAdeleRing ℚ) := by
  unfold InfiniteAdeleRing
  infer_instance

private instance lca : LocallyCompactSpace (Ad ℚ) := by
  change LocallyCompactSpace (AdeleRing (𝓞 ℚ) ℚ)
  unfold AdeleRing
  infer_instance


local notation "Q" => GL (Fin n) ℚ
local notation "j" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))

def Split {R : Type} [CommRing R] (i : ℕ) (g : GL (Fin n) R) : Prop :=
  ∀ a b : Fin n, ¬ (a.val < i ↔ b.val < i) → g.val a b = 0

private theorem inv {γ : Q} (hg : Split i γ) : Split i γ⁻¹ := by
  let := Units.invertible γ
  have hu (e : Fin n → ℕ) (h : ∀ a b, e b < e a → ¬ (a.val < i ↔ b.val < i)) :
      γ⁻¹.val.BlockTriangular e := by
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular fun a b he => hg _ _ (h a b he)
  intro a b h
  by_cases ha : a.val < i
  · apply hu (fun k => if k.val < i then 1 else 0)
    · intro a b; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega
  · apply hu (fun k => if k.val < i then 0 else 1)
    · intro a b; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega

private theorem embed {γ : Q} (hg : Split i γ) : Split i (j γ) := by
  intro a b h
  change algebraMap ℚ (Ad ℚ) (γ.val a b) = _
  rw [hg a b h,map_zero]

def act {R : Type} [CommRing R] (γ : GL (Fin n) R) (x : Blk n i → R) :
    Blk n i → R := fun b => (γ⁻¹.val * blk x * γ.val) b.1.1 b.1.2

private theorem blk_act {R : Type} [CommRing R] (γ : GL (Fin n) R)
    (hg : Split i γ) (hg' : Split i γ⁻¹) (x : Blk n i → R) :
    blk (act γ x) = γ⁻¹.val * blk x * γ.val := by
  ext a b
  rw [blk,Matrix.of_apply]
  split
  · rfl
  · symm
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h : i ≤ y.val
    · by_cases hb : b.val < i
      · rw [hg y b (by omega),mul_zero]
      rw [Matrix.mul_apply]
      apply mul_eq_zero_of_left
      apply Finset.sum_eq_zero
      intro z _
      simp only [blk,Matrix.of_apply]
      split
      · rw [hg' a z (by omega),zero_mul]
      · rw [mul_zero]
    · rw [Matrix.mul_apply]
      apply mul_eq_zero_of_left
      apply Finset.sum_eq_zero
      intro z _
      simp only [blk,Matrix.of_apply]
      split
      · omega
      · rw [mul_zero]

private lemma inj {R : Type} [CommRing R] : Function.Injective (blk (n := n) (i := i) (A := R)) := by
  intro x y h
  funext b
  obtain ⟨⟨a,b⟩,h'⟩ := b
  simpa [blk,h'] using congrArg (fun M : Matrix (Fin n) (Fin n) R => M a b) h

private lemma invert {γ : Q} (hg : Split i γ) (x : Domain n i) :
    act (j γ⁻¹) (act (j γ) x) = x := by
  apply inj
  rw [map_inv,blk_act _ (by rw [← map_inv]; exact embed (inv hg))
    (by rw [inv_inv]; exact embed hg),blk_act _ (embed hg) (by rw [← map_inv]; exact embed (inv hg)),
    inv_inv,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul,mul_assoc,Units.mul_inv,mul_one]

private lemma cont (γ : Q) : Continuous (act (i := i) (j γ)) := by
  have h : Continuous (blk : Domain n i → Matrix (Fin n) (Fin n) (Ad ℚ)) := by
    apply continuous_matrix
    intro a b
    simp only [blk,Matrix.of_apply]
    split
    · exact continuous_apply _
    · exact continuous_const
  apply continuous_pi
  intro b
  exact ((continuous_const.mul h).mul continuous_const).matrix_elem _ _

def changeOfVariables (γ : Q) (hg : Split i γ) : Domain n i ≃ₜ+ Domain n i where
  toFun := act (j γ)
  invFun := act (j γ⁻¹)
  left_inv := invert hg
  right_inv x := by simpa using invert (inv hg) x
  map_add' x y := by
    have e : blk (x+y) = blk x + blk y := by
      ext a b
      simp only [blk,Matrix.of_apply,Matrix.add_apply]
      split <;> simp
    funext b
    simp [act,e,mul_add,add_mul]
  continuous_toFun := cont γ
  continuous_invFun := cont γ⁻¹

private lemma preserves (γ : Q) (u : L n i) : act (j γ) u.val ∈ L n i := by
  obtain ⟨y,hy⟩ := lattice_param u
  have e : blk u.val = (algebraMap ℚ (Ad ℚ)).mapMatrix (blk y) := by
    ext a b
    simp only [blk,hy,Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
    split <;> simp
  intro b _
  refine ⟨act γ y b,?_⟩
  simp only [act,e,← map_inv]
  change ((algebraMap ℚ (Ad ℚ)).mapMatrix (γ⁻¹.val * blk y * γ.val)) _ _ =
    ((algebraMap ℚ (Ad ℚ)).mapMatrix γ⁻¹.val * (algebraMap ℚ (Ad ℚ)).mapMatrix (blk y) *
      (algebraMap ℚ (Ad ℚ)).mapMatrix γ.val) _ _
  rw [map_mul,map_mul]

def latticeChange (γ : Q) (hg : Split i γ) : L n i ≃ L n i where
  toFun u := ⟨act (j γ⁻¹) u.val,preserves _ _⟩
  invFun u := ⟨act (j γ) u.val,preserves _ _⟩
  left_inv u := Subtype.ext ((changeOfVariables γ hg).apply_symm_apply u.val)
  right_inv u := Subtype.ext ((changeOfVariables γ hg).symm_apply_apply u.val)

private theorem cell (γ : Q) (hg : Split i γ) (μ : Measure (Domain n i)) :
    IsAddFundamentalDomain (L n i) (changeOfVariables γ hg ⁻¹' boxes (Blk n i)) μ := by
  let T := changeOfVariables γ hg
  have hp : MeasurePreserving T μ (μ.map T) := ⟨T.continuous.measurable,rfl⟩
  refine (Unipotent.fundamental (μ.map T)).preimage_of_equiv hp.quasiMeasurePreserving
    (latticeChange γ hg).bijective ?_
  intro u x
  change T (T.symm u.val + x) = u.val + T x
  rw [map_add,T.apply_symm_apply]

private theorem on_boxes (γ : Q) (hg : Split i γ) (μ : Measure (Domain n i))
    [μ.IsAddHaarMeasure] :
    (μ.map (changeOfVariables γ hg)).restrict (boxes (Blk n i)) =
      μ.restrict (boxes (Blk n i)) := by
  let T := changeOfVariables γ hg
  let ν := μ.map T
  let D := boxes (Blk n i)
  have hD : IsCompact (closure D) := Unipotent.compact _
  have hu := Unipotent.fundamental μ
  have he : ν D = μ D := by
    rw [show ν = μ.map T from rfl,(show MeasurableEmbedding T from T.toHomeomorph.isClosedEmbedding.measurableEmbedding).map_apply]
    exact (cell γ hg μ).measure_eq hu
  have hz : μ D ≠ 0 := hu.measure_ne_zero (NeZero.ne μ)
  have ht : μ D ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono subset_closure) hD.measure_lt_top)
  have hs : Measure.addHaarScalarFactor ν μ = 1 := by
    have e := Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure ν μ hD
    rw [he,ENNReal.smul_def,smul_eq_mul] at e
    apply ENNReal.coe_injective
    rw [ENNReal.coe_one]
    apply (ENNReal.mul_left_inj hz ht).mp
    rw [one_mul,e.symm]
  ext s hs'
  rw [Measure.restrict_apply hs',Measure.restrict_apply hs']
  have e := Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure ν μ
    (hD.closure_of_subset ((show s ∩ D ⊆ D from Set.inter_subset_right).trans subset_closure))
  rwa [hs,one_smul] at e

theorem conjugate (γ : Q) (hg : Split i γ) (x : Domain n i) :
    uni x * j γ = j γ * uni (changeOfVariables γ hg x) := by
  apply Units.ext
  change (1 + blk x) * (j γ).val = (j γ).val * (1 + blk (act (j γ) x))
  rw [blk_act _ (embed hg) (by rw [← map_inv]; exact embed (inv hg)),mul_add,add_mul,
    one_mul,mul_one,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]

theorem invariant (c : Cell n i) (f : Space n) (hf : IsAut f) (γ : Q)
    (hg : Split i γ) (g : G ℚ n) :
    term c f (j γ * g) = term c f g := by
  let _ := c.haar
  let T := changeOfVariables γ hg
  let D := boxes (Blk n i)
  have hm : MeasurableEmbedding T := T.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have e (x : Domain n i) : f (uni x * (j γ * g)) = f (uni (T x) * g) := by
    rw [← mul_assoc,conjugate γ hg,mul_assoc,hf.inv]
  calc
    term c f (j γ * g) =
        ∫ x in T ⁻¹' D, f (uni x * (j γ * g)) ∂c.μ :=
      c.domain.setIntegral_eq (cell γ hg c.μ) (term_periodic f hf _)
    _ = ∫ x in D, f (uni x * g) ∂(c.μ.map T) := by
      simp_rw [e]
      exact (hm.setIntegral_map (fun x => f (uni x * g)) D).symm
    _ = ∫ x in D, f (uni x * g) ∂c.μ := by
      rw [show (c.μ.map T).restrict D = c.μ.restrict D from on_boxes _ _ _]
    _ = term c f g :=
      (Unipotent.fundamental c.μ).setIntegral_eq c.domain (term_periodic f hf g)
end Conjugate

/-- Rational Levi invariance of the adelic constant term. -/
theorem term_levi (c : Cell n i) (f : Space n) (hf : IsAut f)
    (γ : GL (Fin n) ℚ) (hg : ∀ a b : Fin n, ¬(a.val < i ↔ b.val < i) → γ.val a b = 0)
    (g : G ℚ n) :
    term c f (GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ)) γ * g) = term c f g :=
  Conjugate.invariant c f hf γ hg g

section Operators
open RamanujanSelberg (lie capelli elementaryLieDerivative)

variable (π : Rep ℚ n) (c : Cell n i)

private def Pair (f g : Space n) := f ∈ π.V ∧ term c f = g

private lemma Pair.add {f g x y : Space n} (h : Pair π c f g) (h' : Pair π c x y) :
    Pair π c (f+x) (g+y) := by
  refine ⟨π.V.add_mem h.1 h'.1,?_⟩
  rw [term_add c f x (π.aut _ h.1) (π.aut _ h'.1),h.2,h'.2]

private lemma Pair.smul {f g : Space n} (h : Pair π c f g) (a : ℂ) :
    Pair π c (a • f) (a • g) :=
  ⟨π.V.smul_mem a h.1,by rw [term_smul,h.2]⟩

private lemma Pair.d {f g : Space n} (h : Pair π c f g) (X : Matrix (Fin n) (Fin n) ℝ) :
    Pair π c (lie (arch n) X f) (lie (arch n) X g) := by
  have hx := derivativeStable π.irr.2.1 f h.1 X
  exact ⟨hx,by rw [term_lie c f (π.aut _ h.1) X (π.aut _ hx),h.2]⟩

private lemma Pair.e {f g : Space n} (h : Pair π c f g) (a b : Fin n) :
    Pair π c (elementaryLieDerivative (arch n) a b f) (elementaryLieDerivative (arch n) a b g) := by
  have he (u : Space n) : elementaryLieDerivative (arch n) a b u =
      lie (arch n) (single a b 1) u + (-Complex.I) • lie (arch n) (single a b RCLike.I) u := by
    funext x
    simp [elementaryLieDerivative,sub_eq_add_neg]
  rw [he,he]
  exact Pair.add π c (Pair.d π c h _) (Pair.smul π c (Pair.d π c h _) _)

private lemma Pair.word {f g : Space n} (h : Pair π c f g) (v : ℂ)
    (σ : Equiv.Perm (Fin n)) (bs : List (Fin n)) :
    Pair π c (bs.foldr (fun b φ x => elementaryLieDerivative (arch n) (σ b) b φ x +
      if σ b = b then (v + ((n : ℂ)-1)/2 - b.val) * φ x else 0) f)
      (bs.foldr (fun b φ x => elementaryLieDerivative (arch n) (σ b) b φ x +
      if σ b = b then (v + ((n : ℂ)-1)/2 - b.val) * φ x else 0) g) := by
  induction bs with
  | nil => exact h
  | cons b bs ih =>
    rw [List.foldr_cons,List.foldr_cons]
    by_cases he : σ b = b
    · simp only [ite_eq_left he]
      exact Pair.add π c (Pair.e π c ih _ _) (Pair.smul π c ih (v + ((n : ℂ)-1)/2 - b.val))
    · simp only [ite_eq_right he,add_zero]
      exact Pair.e π c ih _ _

private lemma Pair.sum {J : Type} (F T : J → Space n) (S : Finset J)
    (h : ∀ j, Pair π c (F j) (T j)) :
    Pair π c (∑ j ∈ S, F j) (∑ j ∈ S, T j) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨π.V.zero_mem,by ext; simp [term]⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact Pair.add π c (h j) ih

/-- The full Capelli equation descends to the adelic constant term. -/
theorem term_capelli (v : ℂ) (f : Space n) (hf : f ∈ π.V) :
    capelli (arch n) v f ∈ π.V ∧
      term c (capelli (arch n) v f) = capelli (arch n) v (term c f) := by
  have e (u : Space n) : capelli (arch n) v u =
      ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) •
      (List.finRange n).foldr (fun b φ x => elementaryLieDerivative (arch n) (σ b) b φ x +
        if σ b = b then (v + ((n : ℂ)-1)/2 - b.val) * φ x else 0) u := by
    funext x
    simp only [capelli,Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
  rw [e,e]
  exact Pair.sum π c _ _ _ (fun σ =>
    Pair.smul π c (Pair.word π c (f := f) ⟨hf,rfl⟩ v σ _) _)
end Operators

section Character
open Matrix.GeneralLinearGroup AutomorphicForm
open RamanujanSelberg (capelli)
open AutomorphicRepresentation (Fam)

private lemma highest_word (μ : Fin n → ℂ) (v : ℂ) (σ : Equiv.Perm (Fin n))
    (bs : List (Fin n)) (h : ∀ i ∈ bs, ∀ j, i < j → j ∈ bs)
    (hs : bs.Pairwise (· < ·)) :
    HC.highest (μ - rho n) (capelliWord v σ bs) =
      if ∀ j ∈ bs, σ j = j then ((bs.map (fun j => v + μ j)).prod) • (1 : VermaModel.P n)
      else 0 := by
  induction bs with
  | nil => simp [capelliWord,HC.highest_one]
  | cons i bs ih =>
    have ho := List.pairwise_cons.mp hs
    have h' (j : Fin n) (hj : j ∈ bs) (k : Fin n) (hk : j < k) : k ∈ bs := by
      exact (List.mem_cons.mp (h j (List.mem_cons_of_mem _ hj) k hk)).resolve_left
        (ne_of_gt (lt_trans (ho.1 _ hj) hk))
    have eq : capelliWord v σ (i::bs) = HC.E (σ i) i * capelliWord v σ bs +
        if σ i = i then (v + ((n:ℂ)-1)/2 - i.val) • capelliWord v σ bs else 0 := rfl
    rw [eq,map_add,HC.highest_mul,ih h' ho.2]
    by_cases hb : ∀ j ∈ bs, σ j = j
    · rw [ite_eq_left hb,map_smul]
      by_cases hi : σ i = i
      · rw [ite_eq_left hi,map_smul,ih h' ho.2,ite_eq_left hb,hi]
        have e := HC.highest_diag (μ-rho n) i
        change HC.action (μ-rho n) (HC.E i i) 1 = _ at e
        rw [e,smul_smul,smul_smul,← add_smul]
        rw [ite_eq_left (show ∀ j ∈ i :: bs, σ j = j from List.forall_mem_cons.mpr ⟨hi,hb⟩),List.map_cons,List.prod_cons]
        congr 1
        simp only [Pi.sub_apply,rho]
        ring
      · have hlt : σ i < i := by
          by_contra! he
          have e := (List.mem_cons.mp (h i (List.mem_cons_self) _ (lt_of_le_of_ne he (Ne.symm hi)))).resolve_left hi
          exact hi (σ.injective (hb _ e))
        have e := HC.highest_upper (μ-rho n) hlt
        change HC.action (μ-rho n) (HC.E (σ i) i) 1 = 0 at e
        simp only [e,map_zero,smul_zero,add_zero,List.forall_mem_cons,hi,
          false_and,ite_false]
    · rw [ite_eq_right hb,map_zero,zero_add]
      simp only [List.forall_mem_cons,hb,and_false,ite_false]
      split
      · rw [map_smul,ih h' ho.2,ite_eq_right hb,smul_zero]
      · exact map_zero _

theorem capelli_character (μ : Fin n → ℂ) (v : ℂ) :
    HC.Character.character (μ - rho n) ⟨capelliElement n v,capelli_central n v⟩ =
      ∏ i, (v + μ i) := by
  let z : JointCenter.Center n := ⟨capelliElement n v,capelli_central n v⟩
  have hz := HC.highest_ideal _ (HC.Character.character_weight (μ - rho n) z)
  change HC.highest (μ - rho n) (capelliElement n v - algebraMap ℂ _
    (HC.Character.character (μ - rho n) z)) = 0 at hz
  rw [map_sub,sub_eq_zero,Algebra.algebraMap_eq_smul_one,map_smul,HC.highest_one,
    capelliElement,map_sum,Finset.sum_eq_single 1] at hz
  · rw [map_smul,highest_word μ v 1 _ (fun _ _ _ _ => List.mem_finRange _) (List.pairwise_lt_finRange n)] at hz
    have e : (List.finRange n).map (fun j => v + μ j) = List.ofFn (fun j => v + μ j) := by
      simp [List.finRange,Function.comp_def]
    simp only [e,List.prod_ofFn,Equiv.Perm.one_apply,implies_true,ite_true,map_one,
      Units.val_one,Int.cast_one,one_smul] at hz
    exact smul_left_injective ℂ (one_ne_zero : (1 : VermaModel.P n) ≠ 0) hz.symm
  · intro σ _ hσ
    have h : ¬∀ j ∈ List.finRange n, σ j = j := fun he =>
      hσ (Equiv.ext fun i => he _ (List.mem_finRange i))
    rw [map_smul,highest_word μ v σ _ (fun _ _ _ _ => List.mem_finRange _) (List.pairwise_lt_finRange n),
      ite_eq_right h,smul_zero]
  · simp

open scoped Quaternion
open ArchimedeanLanglandsParameter (W IsOrderedWeightBasis)

private theorem complexElement (τ : ℚ →+* ℂ) (z : ℂˣ) :
    ∃ x : W τ, x.1.val = (z.val : ℍ) := by
  let x : ℍˣ := Units.map Quaternion.ofComplex.toMonoidHom z
  have hx : x.val = (z.val : ℍ) := rfl
  have hc : x ∈ Subgroup.centralizer {y : ℍˣ | ∃ t : ℂ, y.val = t} := by
    rw [Subgroup.mem_centralizer_iff]
    rintro y ⟨t, ht⟩
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, ht, hx, ← Quaternion.coeComplex_mul,
      ← Quaternion.coeComplex_mul, mul_comm]
  refine ⟨⟨x, Subgroup.centralizer_le_normalizer _ hc, ?_⟩, hx⟩
  change x ∈ Subgroup.centralizer {y : ℍˣ | ∃ a : ℚ, y.val = τ a}
  rw [Subgroup.mem_centralizer_iff]
  rintro y ⟨a, ha⟩
  exact Subgroup.mem_centralizer_iff.mp hc y ⟨τ a, ha⟩

private theorem basisTrace (T : Module.End ℂ (Fin n → ℂ))
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (d : Fin n → ℂ)
    (h : ∀ i, T (b i) = d i • b i) :
    LinearMap.trace ℂ _ T = (Finset.univ.val.map d).sum := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  change (∑ i, LinearMap.toMatrix b b T i i) = ∑ i, d i
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply, h, map_smul, b.repr_self]
  simp

theorem exponents_unique {ψ : Fam ℚ n} {s t : Multiset ℂ} (hs : Exponents ψ s)
    (ht : Exponents ψ t) : s = t := by
  obtain ⟨b,l,u,h,rfl⟩ := hs
  obtain ⟨b',l',u',h',rfl⟩ := ht
  let τ := algebraMap ℚ ℂ
  have e :
      (Finset.univ.val.map fun i => (u i + (l i : ℂ) / 2, u i - (l i : ℂ) / 2)) =
      (Finset.univ.val.map fun i => (u' i + (l' i : ℂ) / 2, u' i - (l' i : ℂ) / 2)) := by
    apply archPairs_unique
    intro z
    obtain ⟨x, hx⟩ := complexElement τ (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))
    change x.1.val = (Complex.exp z : ℍ) at hx
    rw [Multiset.map_map,Multiset.map_map]
    exact (basisTrace (ψ.inf τ x) b
      (fun i => Complex.exp ((u i + (l i : ℂ) / 2) * z + (u i - (l i : ℂ) / 2) * star z))
      (fun i => by rw [← ch_exp]; exact h.1 x _ i hx)).symm.trans
      (basisTrace (ψ.inf τ x) b'
      (fun i => Complex.exp ((u' i + (l' i : ℂ) / 2) * z + (u' i - (l' i : ℂ) / 2) * star z))
      (fun i => by rw [← ch_exp]; exact h'.1 x _ i hx))
  have he := congrArg (Multiset.map Prod.fst) e
  rw [Multiset.map_map,Multiset.map_map] at he
  exact he

/-- Every representative has the same Capelli polynomial modulo the
lower space, with roots determined by the real parameter. -/
theorem capelli_modulo {rec : LocalCorrespondence.Rec} (π : Rep ℚ n)
    {ψ : Fam ℚ n} (hπ : π.Rec rec ψ) {s : Multiset ℂ} (hs : Exponents ψ s)
    (v : ℂ) (f : Space n) (hf : f ∈ π.V) :
    capelli (arch n) v f - (s.map (v + ·)).prod • f ∈ π.W := by
  obtain ⟨b,l,u,hb,h⟩ := orderedCentral π ψ hπ (algebraMap ℚ ℂ)
  let μ := fun j => u j + (l j : ℂ)/2
  have e : s = Finset.univ.val.map μ := exponents_unique hs ⟨b,l,u,hb,rfl⟩
  obtain ⟨Y,rfl⟩ := slices_of_aut (π.aut _ hf)
  have hz := Smooth.locus_mem _ _ _ Y (h hf) ⟨capelliElement n v,capelli_central n v⟩
  rw [e,Multiset.map_map]
  change capelli (arch n) v (Transport.realize (groupEquiv n) Y) -
    (∏ i, (v + μ i)) • Transport.realize (groupEquiv n) Y ∈ π.W
  rw [capelli_action,← capelli_character]
  exact hz

/-- The same polynomial holds on the constant-term subquotient.
This works even when the lower space has a nonzero constant term. -/
theorem term_capelli_modulo {rec : LocalCorrespondence.Rec} (π : Rep ℚ n)
    {ψ : Fam ℚ n} (hπ : π.Rec rec ψ) {s : Multiset ℂ} (hs : Exponents ψ s)
    (c : Cell n i) (v : ℂ) (g : Space n) (hg : g ∈ termImage π c π.V le_rfl) :
    capelli (arch n) v g - (s.map (v + ·)).prod • g ∈ termImage π c π.W π.irr.2.2.1.le := by
  obtain ⟨f,hf,rfl⟩ := hg
  obtain ⟨hv,e⟩ := term_capelli π c v f hf
  refine ⟨_,capelli_modulo π hπ hs v f hf,?_⟩
  let a := (s.map (v + ·)).prod
  rw [sub_eq_add_neg,← neg_smul,term_add _ _ _ (π.aut _ hv) (π.aut _ (π.V.smul_mem (-a) hf)),
    term_smul,e,neg_smul,sub_eq_add_neg]

end Character

section OrdinaryCharacter
open RamanujanSelberg (capelli)
open AutomorphicRepresentation (Fam)

/-- If the upper module already has ordinary action then the Capelli
eigenvalues are determined on that whole module. -/
theorem capelli_exact {rec : LocalCorrespondence.Rec} (π : Rep ℚ n)
    {ψ : Fam ℚ n} (hπ : π.Rec rec ψ) {s : Multiset ℂ} (hs : Exponents ψ s)
    (ho : ∃ χ : ℂ → ℂ, ∀ f ∈ π.V, ∀ t, capelli (arch n) t f = χ t • f)
    (v : ℂ) (f : Space n) (hf : f ∈ π.V) :
    capelli (arch n) v f = (s.map (v + ·)).prod • f := by
  obtain ⟨χ,hχ⟩ := ho
  obtain ⟨g,hg,hw⟩ := SetLike.exists_of_lt π.irr.2.2.1
  have e := capelli_modulo π hπ hs v g hg
  rw [hχ g hg,← sub_smul] at e
  suffices he : χ v = (s.map (v + ·)).prod by rw [hχ f hf,he]
  by_contra hn
  exact hw ((π.W.smul_mem_iff (sub_ne_zero.mpr hn)).mp e)

/-- The constant terms of an ordinary module retain the exact eigenvalues. -/
theorem term_capelli_exact {rec : LocalCorrespondence.Rec} (π : Rep ℚ n)
    {ψ : Fam ℚ n} (hπ : π.Rec rec ψ) {s : Multiset ℂ} (hs : Exponents ψ s)
    (ho : ∃ χ : ℂ → ℂ, ∀ f ∈ π.V, ∀ t, capelli (arch n) t f = χ t • f)
    (c : Cell n i) (v : ℂ) (g : Space n) (hg : g ∈ termImage π c π.V le_rfl) :
    capelli (arch n) v g = (s.map (v + ·)).prod • g := by
  obtain ⟨f,hf,rfl⟩ := hg
  rw [← (term_capelli π c v f hf).2,capelli_exact π hπ hs ho v f hf,term_smul]

end OrdinaryCharacter

section FinitePlace
open AutomorphicRepresentation (rt)
open RamanujanSelberg (Pl hecke finitePlaceEmbedding KO blockScalarDiagonal q Unif)

theorem term_hecke (π : Rep ℚ n) (c : Cell n i) (v : Pl ℚ)
    (u : GL (Fin n) (v.adicCompletion ℚ)) (f : Space n) (hf : f ∈ π.V) :
    hecke v u f ∈ π.V ∧ term c (hecke v u f) = hecke v u (term c f) := by
  rw [hecke_sum,hecke_sum]
  refine Pair.sum π c _ _ _ fun g => ⟨?_,term_right _ _ _⟩
  rw [← singleEmb]
  exact (π.irr.2.1 f hf).2.2 _

theorem term_hecke_modulo (π : Rep ℚ n) (c : Cell n i) (v : Pl ℚ)
    (u : GL (Fin n) (v.adicCompletion ℚ)) (f : Space n) (hf : f ∈ π.V) (z : ℂ)
    (he : hecke v u f - z • f ∈ π.W) :
    hecke v u (term c f) - z • term c f ∈ termImage π c π.W π.irr.2.2.1.le := by
  obtain ⟨hv,e⟩ := term_hecke π c v u f hf
  refine ⟨_,he,?_⟩
  rw [sub_eq_add_neg,← neg_smul,term_add _ _ _ (π.aut _ hv) (π.aut _ (π.V.smul_mem (-z) hf)),
    term_smul,e,neg_smul,sub_eq_add_neg]

theorem term_nonzero_modulo (π : Rep ℚ n) (c : Cell n i)
    (hd : ∀ f ∈ π.V, f ∉ π.W → term c f ≠ 0)
    {f : Space n} (hf : f ∈ π.V) (hw : f ∉ π.W) :
    term c f ∉ termImage π c π.W π.irr.2.2.1.le := by
  rintro ⟨g,hg,he⟩
  have hv := π.irr.2.2.1.le hg
  apply hd _ (π.V.sub_mem hf hv) (fun h => hw (by simpa using π.W.add_mem h hg))
  rw [sub_eq_add_neg,term_add c f _ (π.aut _ hf) (π.aut _ (π.V.neg_mem hv)),
    ← neg_one_smul ℂ g,term_smul,neg_one_smul,he,add_neg_cancel]

/-- At every place where the representation has Satake parameters, a
detecting constant term has a spherical vector with the same Hecke
eigenvalues modulo the lower term image. -/
theorem term_satake (π : Rep ℚ n) (c : Cell n i)
    (hd : ∀ f ∈ π.V, f ∉ π.W → term c f ≠ 0)
    {v : Pl ℚ} {α : Multiset ℂ} (hα : π.HasSatakeParameters v α) :
    α.card = n ∧ ∃ g ∈ termImage π c π.V le_rfl, g ∉ termImage π c π.W π.irr.2.2.1.le ∧
      (∀ k ∈ KO v n, rt (finitePlaceEmbedding v k) g = g) ∧
      ∀ ϖ, Unif v ϖ → ∀ j ≤ n, hecke v (blockScalarDiagonal j ϖ) g -
        ((√(q v) : ℂ) ^ (j * (n - j)) * α.esymm j) • g ∈ termImage π c π.W π.irr.2.2.1.le := by
  obtain ⟨ha,f,hf,hw,hk,h⟩ := hα
  exact ⟨ha,term c f,⟨f,hf,rfl⟩,term_nonzero_modulo π c hd hf hw,
    fun k h' => by rw [← term_right,hk _ h'],
    fun w h' j hj => term_hecke_modulo π c v _ f hf _ (h w h' j hj)⟩

end FinitePlace

end GlnChallenge.Draft.Rational.Constituents
end

#print axioms GlnChallenge.Draft.Rational.Constituents.term_levi
#print axioms GlnChallenge.Draft.Rational.Constituents.capelli_character
#print axioms GlnChallenge.Draft.Rational.Constituents.term_capelli_modulo
#print axioms GlnChallenge.Draft.Rational.Constituents.term_capelli_exact
#print axioms GlnChallenge.Draft.Rational.Constituents.term_satake
