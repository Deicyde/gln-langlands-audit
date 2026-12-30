import CuspBound
import SmoothMean

/-!
# Regularity of adelic constant terms

Rational Levi invariance permits us to dilate the integration cell by
a positive integer adapted to the finite level. On this new cell the
integral is a compact average of real left translates. This preserves
smoothness and moderate growth in each real slice. The intertwining
identities for the constant term take care of compact finiteness,
finite level and the Capelli equations.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents
open NumberField Matrix Matrix.GeneralLinearGroup MeasureTheory IsDedekindDomain AutomorphicForm
open AutomorphicRepresentation (Rep IsAut SmFin rt finiteAdelicInclusion jArch height
  InfiniteAdeleSpace UnitaryMatrices)
open RamanujanSelberg (G Ad Blk blk uni blockScalarDiagonal capelli lie elementaryLieDerivative)
open KTypes (Space)
open JointCenter.System.Integration
open scoped Classical IsDedekindDomain.FiniteAdeleRing ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {n i : ℕ}
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "Greal" => GL (Fin n) ℝ
local notation "Gfin" => GL (Fin n) AF
local notation "dQ" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))

structure TermRegular (c : ℂ → ℂ) (g : Space n) : Prop extends SmFin g where
  growth : ∀ x, ∃ (C : ℝ) (N : ℕ), ∀ h, ‖g (x * jArch h)‖ ≤ C * height h ^ N
  eigen : ∀ t, capelli (arch n) t g = c t • g

namespace TermRegular
open CuspBound (unip period integral_uni split_uni comm_finite)
variable {c : ℂ → ℂ} {f : Space n}

private theorem scaled {M : ℕ} (hM : 0 < M) (hf : IsAut f)
    (hp : ∀ a ∈ KTypes.integerGL n, rt (finiteAdelicInclusion (a ^ M)) f = f)
    (i : ℕ) (y : Greal) :
    term (canonical n i) f (arch n y) =
      ∫ x in (canonical n i).D, f (arch n (unip M x * y)) ∂(canonical n i).μ := by
  let u : ℚˣ := Units.mk0 (M : ℚ) (Nat.cast_ne_zero.mpr hM.ne')
  let γ : GL (Fin n) ℚ := blockScalarDiagonal i u⁻¹
  have hg : Conjugate.Split i γ := by
    intro a b h
    change Matrix.diagonal (fun a : Fin n => if a.val < i then ↑u⁻¹ else (1 : ℚ)) a b = _
    exact Matrix.diagonal_apply_ne _ (by rintro rfl; exact h Iff.rfl)
  have hd (v : ℚˣ) : (dQ (blockScalarDiagonal (n := n) i v)).val =
      Matrix.diagonal (fun a => if a.val < i then algebraMap ℚ (Ad ℚ) v.val else 1) := by
    ext a b
    change algebraMap ℚ (Ad ℚ) (Matrix.diagonal (fun j : Fin n => if j.val < i then v.val else 1) a b)
      = _
    simp only [Matrix.diagonal_apply]
    split_ifs <;> simp
  have hs (x : Domain n i) : Conjugate.changeOfVariables γ hg x = M • x := by
    funext b
    change ((dQ γ)⁻¹.val * blk x * (dQ γ).val) b.val.1 b.val.2 = M • x b
    rw [← map_inv,show γ⁻¹ = blockScalarDiagonal i u by rfl,hd,show γ = _ from
      (rfl : γ = blockScalarDiagonal i u⁻¹),hd,Matrix.mul_diagonal,Matrix.diagonal_mul]
    simp only [ite_eq_left b.property.1, ite_eq_right (not_lt.mpr b.property.2),blk,Matrix.of_apply,
      dite_eq_left b.property, mul_one]
    change algebraMap ℚ (Ad ℚ) (M : ℚ) * x b = _
    rw [map_natCast,nsmul_eq_mul]
  rw [← term_levi _ _ hf γ hg]
  apply setIntegral_congr_ae₀ (canonical n i).domain.nullMeasurableSet
  filter_upwards with x hx
  have he := congrFun (hp _ (integral_uni x hx)) (arch n (unip M x * y))
  rw [← mul_assoc,Conjugate.conjugate γ hg,hs,mul_assoc,hf.inv,
    split_uni,mul_assoc,comm_finite,← mul_assoc,← map_mul]
  exact he

local instance : BorelSpace (Domain n i) := ⟨rfl⟩
local instance : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) := borel _
local instance : BorelSpace (Matrix (Fin n) (Fin n) ℝ) := ⟨rfl⟩

private def realAverage (D : Cell n i) (M : ℕ) : Family n (Domain n i) where
  a x := if x ∈ closure D.D then unip M x else 1
  measurable := by
    have h := (Units.continuous_val.comp (CuspBound.cont (n := n) (r := i) M)).measurable
    simp only [apply_ite Units.val]
    exact h.ite isClosed_closure.measurableSet measurable_const
  K := insert 1 (unip M '' closure D.D)
  compact := (D.compact.image (CuspBound.cont M)).insert _
  mem x := by
    split
    · exact Set.mem_insert_of_mem _ ⟨_,by assumption,rfl⟩
    · exact Set.mem_insert _ _

private theorem slice [NeZero n] (hf : IsAut f)
    (hc : ∀ t, capelli (arch n) t f = c t • f) (i : ℕ) :
    ∃ v : smoothGL (Fin n), (∀ y, term (canonical n i) f (arch n y) = v.val y) ∧
      IsSlowlyIncreasing v.val := by
  obtain ⟨M,hM,hp⟩ := period hf
  have hp' := fun a h => hp a h ⟨f,KTypes.orbit_mem f⟩
  obtain ⟨v,he,hg,_⟩ := Restriction.translate_real hf hc 1
  let D := canonical n i
  let _ := D.haar
  have ht : D.μ D.D < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) D.compact.measure_lt_top
  let μ := D.μ.restrict D.D
  have : IsFiniteMeasure μ := ⟨by unfold μ; rwa [Measure.restrict_apply_univ]⟩
  let a := realAverage D M
  refine ⟨a.avg μ v,?_,a.growth μ hg⟩
  intro y
  rw [scaled hM hf hp',Family.avg_apply]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem₀ D.domain.nullMeasurableSet] with x hx
  have h : a.a x = unip M x := ite_eq_left (subset_closure hx)
  rw [h,he,rt,mul_one]

theorem capelli_finite (h : Gfin) (t : ℂ) (f : Space n) :
    capelli (arch n) t (rt (finiteAdelicInclusion h) f) =
      rt (finiteAdelicInclusion h) (capelli (arch n) t f) := by
  let g := finiteAdelicInclusion h
  have hd (X : Matrix (Fin n) (Fin n) ℝ) (u : Space n) (x : G ℚ n) :
      lie (arch n) X (rt g u) x = lie (arch n) X u (x * g) := by
    unfold lie rt g
    simp only [mul_assoc,comm_finite]
  have he (a b : Fin n) (u : Space n) (x : G ℚ n) :
      elementaryLieDerivative (arch n) a b (rt g u) x =
        elementaryLieDerivative (arch n) a b u (x * g) := by
    rw [elementaryLieDerivative,elementaryLieDerivative,hd,hd]
  let T (σ : Equiv.Perm (Fin n)) (b : Fin n) (u : Space n) (x : G ℚ n) :=
    elementaryLieDerivative (arch n) (σ b) b u x +
      if σ b = b then (t + ((n : ℂ)-1)/2 - b.val) * u x else 0
  have hw (σ : Equiv.Perm (Fin n)) (l : List (Fin n)) :
      l.foldr (T σ) (rt g f) = rt g (l.foldr (T σ) f) := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.foldr_cons,List.foldr_cons,ih]
      funext x
      unfold T
      rw [he]
      rfl
  funext x
  exact Finset.sum_congr rfl fun σ _ =>
    congrArg (fun z => ((σ.sign : ℤ) : ℂ) * z) (congrFun (hw σ (List.finRange n)) x)

private theorem level_term (D : Cell n i) (hf : IsAut f) :
    IsOpen {k | rt (finiteAdelicInclusion k) (term D f) = term D f} := by
  rw [isOpen_iff_mem_nhds]
  intro k hk
  have h1 : rt (finiteAdelicInclusion (1 : Gfin)) f = f := by
    funext g
    rw [rt,map_one,mul_one]
  filter_upwards [(hf.level.preimage (continuous_const.mul continuous_id :
    Continuous (fun l => k⁻¹ * l))).mem_nhds (x := k)
      (show rt (finiteAdelicInclusion (k⁻¹ * k)) f = f by simpa using h1)] with l hl
  change rt (finiteAdelicInclusion k) (term D f) = _ at hk
  change rt (finiteAdelicInclusion (k⁻¹ * l)) f = f at hl
  calc
    _ = rt (finiteAdelicInclusion k)
        (rt (finiteAdelicInclusion (k⁻¹ * l)) (term D f)) := by
      rw [KTypes.compose,← map_mul,mul_inv_cancel_left]
    _ = _ := by rw [← term_right,hl,hk]

private theorem compact_term (π : Rep ℚ n) (D : Cell n i) (hf : f ∈ π.V) :
    FiniteDimensional ℂ (Submodule.span ℂ {ψ |
      ∃ k ∈ UnitaryMatrices n (InfiniteAdeleSpace ℚ), ψ = rt (jArch k) (term D f)}) := by
  let U := Submodule.span ℂ {ψ |
    ∃ k ∈ UnitaryMatrices n (InfiniteAdeleSpace ℚ), ψ = rt (jArch k) f}
  have h : U ≤ π.V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    exact (π.irr.2.1 _ hf).2.1 k hk
  have : FiniteDimensional ℂ U := (π.aut _ hf).compactFinite
  let L := (termLinear π D).comp (Submodule.inclusion h)
  apply Submodule.finiteDimensional_of_le (S₂ := L.range)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  exact ⟨⟨_,Submodule.subset_span ⟨k,hk,rfl⟩⟩,term_right D f (jArch k)⟩

private theorem translated [NeZero n] (π : Rep ℚ n) (i : ℕ) (hf : f ∈ π.V)
    (hc : ∀ t, capelli (arch n) t f = c t • f) (g : G ℚ n) :
    ∃ v : smoothGL (Fin n), IsSlowlyIncreasing v.val ∧
      ∀ h, term (canonical n i) f (g * jArch h) =
        v.val ((groupEquiv n g).2 * mixedGL h) := by
  let p := groupEquiv n g
  let a := (matrixEquiv finEquiv n).symm p.1
  let f' := rt (finiteAdelicInclusion a) f
  have h' : f' ∈ π.V := (π.irr.2.1 _ hf).2.2 _
  have e' (t : ℂ) : capelli (arch n) t f' = c t • f' := by
    rw [show f' = _ from (rfl : f' = rt (finiteAdelicInclusion a) f),capelli_finite,hc]
    rfl
  obtain ⟨v,hv,hg⟩ := slice (π.aut _ h') e' i
  refine ⟨v,hg,fun h => ?_⟩
  have eq : g * jArch h = arch n (p.2 * mixedGL h) * finiteAdelicInclusion a := by
    apply (groupEquiv n).injective
    rw [map_mul,map_mul,mixed_map,arch_map,finite_group_map]
    apply Prod.ext <;> simp [a,p]
  rw [eq,← hv]
  exact (congrFun (term_right _ _ _) _).symm

end TermRegular

theorem termRegular [NeZero n] (π : Rep ℚ n) (i : ℕ) {f : Space n} (hf : f ∈ π.V)
    {c : ℂ → ℂ} (hc : ∀ t, capelli (arch n) t f = c t • f) :
    TermRegular c (term (canonical n i) f) where
  level := TermRegular.level_term _ (π.aut _ hf)
  smooth g := by
    obtain ⟨v,_,hv⟩ := TermRegular.translated π i hf hc g
    obtain ⟨Φ,hΦ,he⟩ := smooth_mixed v (groupEquiv n g).2
    exact ⟨Φ,hΦ,fun h => (hv h).trans (he h)⟩
  compactFinite := TermRegular.compact_term π _ hf
  growth g := by
    obtain ⟨v,hg,hv⟩ := TermRegular.translated π i hf hc g
    obtain ⟨C,N,he⟩ := growth_mixed hg (groupEquiv n g).2
    exact ⟨C,N,fun h => by rw [hv]; exact he h⟩
  eigen t := by
    rw [← (term_capelli π _ t f hf).2,hc,term_smul]

theorem termRegular_rt [NeZero n] (π : Rep ℚ n) (i : ℕ) {f : Space n} (hf : f ∈ π.V)
    {c : ℂ → ℂ} (hc : ∀ t, capelli (arch n) t f = c t • f) (h : Gfin) :
    TermRegular c (rt (finiteAdelicInclusion h) (term (canonical n i) f)) := by
  rw [← term_right]
  apply termRegular π i ((π.irr.2.1 _ hf).2.2 h)
  intro t
  rw [TermRegular.capelli_finite,hc]
  rfl

end GlnChallenge.Draft.Rational.Constituents
end

#print axioms GlnChallenge.Draft.Rational.Constituents.termRegular
#print axioms GlnChallenge.Draft.Rational.Constituents.termRegular_rt

/-!
## The compact orbit without rational invariance

The arguments for compact types require only the level and compact
finiteness of the vector. In particular they apply after integrating
over a radical, when only the rational Levi acts on the left.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents.TermRegular
open NumberField Matrix Matrix.GeneralLinearGroup AutomorphicForm IsDedekindDomain Filter
open AutomorphicRepresentation (rt finiteAdelicInclusion jArch InfiniteAdeleSpace UnitaryMatrices)
open RamanujanSelberg (G Pl capelli)
open KTypes (Space Part K orbit orbit_induction act finK integralRing integerGL compose commute
  right decompose)
open JointCenter Transport
open Smooth (ev)
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {c : ℂ → ℂ} {φ : Space n}
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "AH" => InfiniteAdeleSpace ℚ
local notation "FinGL" => GL (Fin n) AF

theorem slices (h : TermRegular c φ) :
    ∃ Y : Slices n, ev (groupEquiv n) Y = φ := by
  let E := groupEquiv n
  let f (a : GL (Fin n) 𝔸ᶠ[ℤ, ℚ]) (g : GL (Fin n) ℝ) := φ (E.symm (a,g))
  have hs (a) : IsSmoothOnGL (f a) := by
    obtain ⟨Φ,hΦ,he⟩ := h.smooth (E.symm (a,1))
    refine smooth_section _ Φ hΦ fun g => ?_
    rw [← he]
    apply congrArg φ
    apply E.injective
    rw [map_mul, E.apply_symm_apply, E.apply_symm_apply]
    change (a,1) * groupEquiv n (jArch (liftReal g)) = _
    rw [mixed_map, mixed_lift, Prod.mk_mul_mk, mul_one, one_mul]
  refine ⟨fun a => ⟨f a,hs a⟩, ?_⟩
  funext g
  change φ (E.symm (E g)) = _
  rw [E.symm_apply_apply]

theorem realPart [NeZero n] (ha : TermRegular c φ) (g : G ℚ n) :
    Restriction.realPart c (rt g φ) := by
  obtain ⟨Y,rfl⟩ := ha.slices
  let p := groupEquiv n g
  refine ⟨JointCenter.translate Y p 1,?_,?_,?_⟩
  · intro x
    change _ = flatten n Y (groupEquiv n (arch n x * g))
    rw [map_mul, arch_map]
    rfl
  · exact growth_translate (return_growth (groupEquiv n) jArch mixed_map Y ha.growth _) _
  intro t
  have he : CentralOrbit.gen n t • Y = c t • Y := by
    apply Smooth.ev_inj (groupEquiv n)
    rw [map_smul _ (c t)]
    exact (CentralOrbit.action t Y).symm.trans (ha.eigen t)
  rw [← capelli_eq_det]
  change (CentralOrbit.gen n t • JointCenter.translate Y p) 1 = _
  rw [Smooth.translate_central, he]
  rfl

private theorem integral_compact : CompactSpace integralRing := by
  have hc (v : Pl ℚ) : CompactSpace (v.adicCompletionIntegers ℚ) := by
    have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    let _ : Algebra ℤ ↥(v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
    exact (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toHomeomorph.symm.compactSpace
  let inc := RestrictedProduct.structureMap (fun v : Pl ℚ => v.adicCompletion ℚ)
    (fun v => v.adicCompletionIntegers ℚ) cofinite
  have h : Topology.IsOpenEmbedding inc :=
    RestrictedProduct.isOpenEmbedding_structureMap
      (R := fun v : Pl ℚ => v.adicCompletion ℚ)
      (A := fun v => v.adicCompletionIntegers ℚ) (fun _ => Valued.isOpen_valuationSubring _)
  have he : Set.range inc = (integralRing : Set AF) := RestrictedProduct.range_structureMap _ _
  apply isCompact_iff_compactSpace.mp
  rw [← he]
  exact isCompact_range h.continuous

theorem finite_right (hφ : TermRegular c φ) :
    {ψ | ∃ a ∈ integerGL n, ψ = rt (finiteAdelicInclusion a) φ}.Finite := by
  have : CompactSpace integralRing := integral_compact
  have hm : CompactSpace (Matrix (Fin n) (Fin n) integralRing) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → integralRing))
  have : T1Space AF := t1Space_of_injective_of_continuous finEquiv.injective finEquiv_continuous
  have ht : T1Space (Matrix (Fin n) (Fin n) integralRing) :=
    inferInstanceAs (T1Space (Fin n → Fin n → integralRing))
  let f : GL (Fin n) integralRing →* FinGL := GeneralLinearGroup.map integralRing.subtype
  have hf : Continuous f := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) integralRing)).matrix_map continuous_subtype_val
    · exact (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) integralRing)).matrix_map continuous_subtype_val
  let F := fun a => rt (finiteAdelicInclusion (f a)) φ
  have loc : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_eventually_eq F).mpr fun a => ?_
    have hh := hφ.level.preimage ((continuous_const (y := (f a)⁻¹)).mul hf)
    have ha : a ∈ (fun b => (f a)⁻¹ * f b) ⁻¹' {k | rt (finiteAdelicInclusion k) φ = φ} := by
      change rt (finiteAdelicInclusion ((f a)⁻¹ * f a)) φ = φ
      rw [inv_mul_cancel,map_one]
      funext x
      simp [rt]
    filter_upwards [hh.mem_nhds ha] with b hb
    change rt (finiteAdelicInclusion ((f a)⁻¹ * f b)) φ = φ at hb
    have e := congrArg (rt (finiteAdelicInclusion (f a))) hb
    rw [compose,← map_mul,mul_inv_cancel_left] at e
    exact e
  apply loc.range_finite.subset
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  exact ⟨a,rfl⟩

theorem orbit_finite (hφ : TermRegular c φ) : FiniteDimensional ℂ (orbit φ) := by
  let S := {ψ | ∃ a ∈ integerGL n, ψ = rt (finiteAdelicInclusion a) φ}
  have : Finite S := (finite_right hφ).to_subtype
  choose a _ha he using fun s : S => s.property
  let A := Submodule.span ℂ {ψ | ∃ k ∈ UnitaryMatrices n AH, ψ = rt (jArch k) φ}
  have : FiniteDimensional ℂ A := hφ.compactFinite
  let D (s : S) := A.map (right (finiteAdelicInclusion (a s)))
  have : FiniteDimensional ℂ (⨆ s, D s : Part n) := by unfold D; infer_instance
  apply Submodule.finiteDimensional_of_le (S₂ := ⨆ s, D s)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨k,hk,f,hf,e⟩ := decompose x
  let s : S := ⟨_,f,hf,rfl⟩
  apply (le_iSup D s)
  refine ⟨rt (jArch k) φ,Submodule.subset_span ⟨k,hk,rfl⟩,?_⟩
  change rt _ (rt _ _) = rt x.val φ
  rw [e, compose,← commute,← compose,← compose,← he]

/-- On every vector in the compact orbit, the purely finite integral
translations have finite image. -/
private lemma finite_at (hφ : TermRegular c φ) (y : orbit φ) :
    (Set.range fun a : integerGL n => (act φ (finK a) y).val).Finite := by
  induction y using orbit_induction with
  | hk k =>
    obtain ⟨r,_,b,hb,he⟩ := decompose k
    refine ((finite_right hφ).image (rt (jArch r))).subset ?_
    rintro _ ⟨a,rfl⟩
    refine ⟨_,⟨a.val*b,(integerGL n).mul_mem a.property hb,rfl⟩,?_⟩
    change rt (jArch r) (rt (finiteAdelicInclusion (a.val*b)) φ) =
      rt (finiteAdelicInclusion a.val) (rt k.val φ)
    rw [compose,compose,map_mul,he,← mul_assoc,commute,mul_assoc]
  | hz =>
    simp only [map_zero,ZeroMemClass.coe_zero]
    exact Set.finite_range_const
  | ha x y hx hy =>
    refine (Set.Finite.image2 (· + ·) hx hy).subset ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,_,⟨a,rfl⟩,congrArg Subtype.val (map_add (act φ (finK a)) x y).symm⟩
  | hs c x hx =>
    refine (hx.image (c • ·)).subset ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,congrArg Subtype.val (map_smul (act φ (finK a)) c x).symm⟩

theorem finite_actions (hφ : TermRegular c φ) :
    (Set.range fun a : integerGL n => act φ (finK a)).Finite := by
  have : FiniteDimensional ℂ (orbit φ) := orbit_finite hφ
  let b := Module.finBasis ℂ (orbit φ)
  let T := fun f : Module.End ℂ (orbit φ) => fun i => (f (b i)).val
  have hi : Function.Injective T := by
    intro f g e
    exact b.ext fun i => Subtype.ext (congrFun e i)
  refine Set.Finite.of_injOn (f := T) ?_ hi.injOn
    (Set.Finite.pi' fun i => finite_at hφ (b i))
  rintro _ ⟨a,rfl⟩ i
  exact ⟨a,rfl⟩


private theorem level_K (hf : TermRegular c φ) (k : K n) :
    IsOpen {h | rt (finiteAdelicInclusion h) (rt k.val φ) = rt k.val φ} := by
  obtain ⟨r,_,a,_,e⟩ := decompose k
  let f := fun h : FinGL => a⁻¹ * h * a
  have h (y : FinGL) :
      rt (finiteAdelicInclusion y) (rt k.val φ) =
        rt k.val (rt (finiteAdelicInclusion (f y)) φ) := by
    rw [compose,compose,e,← mul_assoc,← commute,mul_assoc,mul_assoc,← map_mul,← map_mul]
    simp [f,← mul_assoc]
  have hi : Function.Injective (rt k.val) := by
    intro x y hx
    have he := congrArg (rt k.val⁻¹) hx
    rw [compose,compose,inv_mul_cancel] at he
    funext z
    simpa only [rt,mul_one] using congrFun he z
  simp_rw [h,hi.eq_iff]
  exact hf.level.preimage ((continuous_const.mul continuous_id).mul continuous_const)

private theorem cap_K (hf : TermRegular c φ) (k : K n) (t : ℂ) :
    capelli (arch n) t (rt k.val φ) = c t • rt k.val φ := by
  obtain ⟨Y,rfl⟩ := hf.slices
  have he : CentralOrbit.gen n t • Y = c t • Y := by
    apply Smooth.ev_inj (groupEquiv n)
    rw [map_smul _ (c t)]
    exact (CentralOrbit.action t Y).symm.trans (hf.eigen t)
  have eq : ev (groupEquiv n) (JointCenter.translate Y (groupEquiv n k.val)) =
      rt k.val (ev (groupEquiv n) Y) := by
    funext x
    change _ = JointCenter.flatten n Y (groupEquiv n (x*k.val))
    rw [map_mul]
    rfl
  rw [← eq,CentralOrbit.action]
  change ev (groupEquiv n) (CentralOrbit.gen n t • JointCenter.translate Y (groupEquiv n k.val)) = _
  rw [Smooth.translate_central,he]
  rfl

private theorem translatedPart [NeZero n] (hf : TermRegular c φ) (k : K n) (g : G ℚ n) :
    ∃ v : smoothGL (Fin n), IsSlowlyIncreasing v.val ∧
      ∀ h, rt k.val φ (g * jArch h) = v.val ((groupEquiv n g).2 * mixedGL h) := by
  let p := groupEquiv n g
  let a := (matrixEquiv finEquiv n).symm p.1
  obtain ⟨v,he,hg,_⟩ := hf.realPart (finiteAdelicInclusion a * k.val)
  refine ⟨v,hg,fun h => ?_⟩
  have eq : g * jArch h = arch n (p.2 * mixedGL h) * finiteAdelicInclusion a := by
    apply (groupEquiv n).injective
    rw [map_mul,map_mul,mixed_map,arch_map,finite_group_map]
    apply Prod.ext <;> simp [a,p]
  rw [eq,he,rt,rt,mul_assoc]

theorem rt_K [NeZero n] (hf : TermRegular c φ) (k : K n) : TermRegular c (rt k.val φ) where
  level := hf.level_K k
  smooth g := by
    obtain ⟨v,_,hv⟩ := hf.translatedPart k g
    obtain ⟨Φ,hΦ,he⟩ := smooth_mixed v (groupEquiv n g).2
    exact ⟨Φ,hΦ,fun h => (hv h).trans (he h)⟩
  compactFinite := by
    let := hf.orbit_finite
    apply Submodule.finiteDimensional_of_le (S₂ := orbit φ)
    apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    have h : jArch r ∈ K n :=
      Subgroup.subset_closure ⟨r,hr,1,by simp,(KTypes.atFinite _).mp (integerGL n).one_mem⟩
    exact KTypes.stable_right φ ⟨_,h⟩ _ (KTypes.stable_right φ k _ (KTypes.orbit_mem _))
  growth g := by
    obtain ⟨v,hg,hv⟩ := hf.translatedPart k g
    obtain ⟨C,N,he⟩ := growth_mixed hg (groupEquiv n g).2
    exact ⟨C,N,fun h => by rw [hv]; exact he h⟩
  eigen := hf.cap_K k

theorem orbitPart [NeZero n] (hf : TermRegular c φ) (y : orbit φ) :
    Restriction.realPart c y.val := by
  induction y using orbit_induction with
  | hk k => exact hf.realPart k.val
  | hz =>
    exact ⟨0,fun _ => rfl,isSlowlyIncreasing_const _,fun _ => by rw [map_zero,smul_zero]⟩
  | ha x y ix iy =>
    obtain ⟨u,hu,gu,eu⟩ := ix
    obtain ⟨v,hv,gv,ev⟩ := iy
    exact ⟨u+v, fun t => congrArg₂ (· + ·) (hu t) (hv t),gu.add gv,
      fun _ => by rw [map_add,eu,ev,smul_add]⟩
  | hs a x ix =>
    obtain ⟨u,hu,gu,eu⟩ := ix
    exact ⟨a • u,fun t => congrArg (a • ·) (hu t),gu.const_mul a,
      fun _ => by rw [map_smul,eu,smul_comm]⟩

end GlnChallenge.Draft.Rational.Constituents.TermRegular
end

#print axioms GlnChallenge.Draft.Rational.Constituents.TermRegular.rt_K
#print axioms GlnChallenge.Draft.Rational.Constituents.TermRegular.finite_actions
