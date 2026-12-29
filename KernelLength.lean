import Obligations

/-!
# Finite length and the kernel of the automorphic quotient

We use gln admissibility on successive factors. The maps in the proof
intertwine the compact group exactly, even when the assumption on a
factor only gives a congruence modulo its lower space.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm IsDedekindDomain
open AutomorphicRepresentation (AdelicFunction Rep IsAut Stable rt jArch finiteAdelicInclusion
  AdelicMaximalCompact UnitaryMatrices FiniteAdeleRingOf InfiniteAdeleSpace)
open RamanujanSelberg (G KO Pl emb finitePlaceEmbedding hecke blockScalarDiagonal Unif)
open JointCenter (Center Slices)
open Transport
open Smooth (ev)
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

/-- A finite filtration with gln irreducible factors. There is no
dimension restriction on any of the factor representations. -/
inductive HasSeries : Submodule ℂ (AdelicFunction ℚ n) → Prop
  | zero : HasSeries ⊥
  | step (π : Rep ℚ n) (prev : HasSeries π.W) : HasSeries π.V

namespace KTypes
abbrev K (n : ℕ) := Subgroup.closure (AdelicMaximalCompact : Set (G ℚ n))
abbrev Space (n : ℕ) := AdelicFunction ℚ n
abbrev Part (n : ℕ) := Submodule ℂ (Space n)

section
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ (K n) Y)

def maps (B : Part n) : Submodule ℂ (Y →ₗ[ℂ] Space n) where
  carrier := {T | ∀ y, T y ∈ B ∧ ∀ k : K n, T (τ k y) = rt k.val (T y)}
  zero_mem' := fun _ => ⟨B.zero_mem,fun _ => rfl⟩
  add_mem' := by
    intro T S hT hS y
    refine ⟨B.add_mem (hT y).1 (hS y).1,fun k => ?_⟩
    rw [LinearMap.add_apply, (hT y).2, (hS y).2]
    rfl
  smul_mem' := by
    intro a T hT y
    refine ⟨B.smul_mem _ (hT y).1,fun k => ?_⟩
    rw [LinearMap.smul_apply, (hT y).2]
    rfl

private lemma finite_extension {A D : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (f : A →ₗ[ℂ] D) [FiniteDimensional ℂ (LinearMap.ker f)] : FiniteDimensional ℂ A := by
  obtain ⟨Q,hQ⟩ := (LinearMap.ker f).exists_isCompl
  have hi : Function.Injective (f.domRestrict Q) := by
    intro a b hab
    exact Subtype.ext (sub_eq_zero.mp ((Submodule.disjoint_def.mp hQ.disjoint) (a.val - b.val)
      (LinearMap.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr hab))
      (Q.sub_mem a.property b.property)))
  have : FiniteDimensional ℂ Q := FiniteDimensional.of_injective _ hi
  let e := (LinearMap.ker f).prodEquivOfIsCompl Q hQ
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

variable [FiniteDimensional ℂ Y]

/-- A finite number of copies of a fixed compact type in the lower space
suffices for the same conclusion in the upper space. -/
theorem finite_step (π : Rep ℚ n) (ha : π.Admissible)
    (hl : FiniteDimensional ℂ (maps τ π.W)) : FiniteDimensional ℂ (maps τ π.V) := by
  obtain ⟨U,hU,h⟩ := ha Y τ
  let D := U.map π.W.mkQ
  have hD (T : maps τ π.V) (y : Y) : π.W.mkQ (T.val y) ∈ D := by
    obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp (h T.val
      (fun t => ⟨(T.property t).1,fun k => by rw [(T.property t).2, sub_self]; exact π.W.zero_mem⟩) y)
    refine ⟨u,hu,?_⟩
    rw [← e, map_add, show π.W.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hw, add_zero]
  let f : maps τ π.V →ₗ[ℂ] (Y →ₗ[ℂ] D) :=
    { toFun := fun T => (π.W.mkQ.comp T.val).codRestrict D (hD T)
      map_add' := fun a b => LinearMap.ext fun y => Subtype.ext (map_add π.W.mkQ (a.val y) (b.val y))
      map_smul' := fun a b => LinearMap.ext fun y => Subtype.ext (map_smul π.W.mkQ a (b.val y)) }
  have low (T : LinearMap.ker f) : T.val.val ∈ maps τ π.W := by
    intro y
    refine ⟨(Submodule.Quotient.mk_eq_zero _).mp ?_,(T.val.property y).2⟩
    exact congrArg Subtype.val (LinearMap.congr_fun (LinearMap.mem_ker.mp T.property) y)
  let j : LinearMap.ker f →ₗ[ℂ] maps τ π.W :=
    { toFun := fun T => ⟨T.val.val,low T⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Module.Finite ℂ (LinearMap.ker f) := by
    have : IsNoetherian ℂ (maps τ π.W) := isNoetherian_of_fg_of_noetherian _ (Module.Finite.iff_fg.mp hl)
    apply Module.Finite.of_injective j
    intro a b hab
    exact Subtype.ext (Subtype.ext (show (j a).val = (j b).val from congrArg Subtype.val hab))
  have hD' : FiniteDimensional ℂ D := by unfold D; infer_instance
  exact finite_extension (A := maps τ π.V) (D := Y →ₗ[ℂ] D) f

theorem finite_maps (h : type_of% Results.words) {B : Part n} (hs : HasSeries B) :
    FiniteDimensional ℂ (maps τ B) := by
  induction hs with
  | zero =>
    have e : maps τ (⊥ : Part n) = ⊥ := by
      apply eq_bot_iff.mpr
      intro T hT
      exact LinearMap.ext fun y => (hT y).1
    rw [e]
    infer_instance
  | step π _ ih => exact finite_step τ π (((h.2.2.2.2.2.2.1.2 ℚ).1 n π).1) ih

end

/-! ## The actual compact representation generated by a vector -/
local notation "AF" => FiniteAdeleRingOf ℚ
local notation "AH" => InfiniteAdeleSpace ℚ
local notation "FinGL" => GL (Fin n) AF
local notation "InfGL" => GL (Fin n) AH

def integralRing : Subring AF where
  carrier := {x | ∀ v, x v ∈ v.adicCompletionIntegers ℚ}
  zero_mem' := fun v => (v.adicCompletionIntegers ℚ).zero_mem
  one_mem' := fun v => (v.adicCompletionIntegers ℚ).one_mem
  add_mem' := fun hx hy v => (v.adicCompletionIntegers ℚ).add_mem _ _ (hx v) (hy v)
  neg_mem' := fun hx v => (v.adicCompletionIntegers ℚ).neg_mem _ (hx v)
  mul_mem' := fun hx hy v => (v.adicCompletionIntegers ℚ).mul_mem _ _ (hx v) (hy v)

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

theorem integral_iff {R : Type} [CommRing R] (U : Subring R) (g : GL (Fin n) R) :
    g ∈ (GeneralLinearGroup.map U.subtype).range ↔
      ∀ i j, g.val i j ∈ U ∧ g⁻¹.val i j ∈ U := by
  constructor
  · rintro ⟨k,rfl⟩ i j
    exact ⟨(k.val i j).2,(k.inv i j).2⟩
  · intro h
    let x := Matrix.of fun i j => (⟨g.val i j, (h i j).1⟩ : U)
    let y := Matrix.of fun i j => (⟨g.inv i j, (h i j).2⟩ : U)
    have inj : Function.Injective (U.subtype.mapMatrix (m := Fin n)) := by
      intro a b h
      apply Matrix.ext
      intro i j
      exact Subtype.ext (congrArg (fun m => m i j) h)
    have he : U.subtype.mapMatrix x = g.val := rfl
    have he' : U.subtype.mapMatrix y = g⁻¹.val := rfl
    exact ⟨⟨x,y,inj (by rw [map_mul,he,he',g.mul_inv,map_one]),
      inj (by rw [map_mul,he,he',g.inv_mul,map_one])⟩, Units.ext rfl⟩

def integerGL (n : ℕ) : Subgroup (GL (Fin n) AF) :=
  (GeneralLinearGroup.map integralRing.subtype).range

theorem atFinite (g : FinGL) :
    g ∈ integerGL n ↔ ∀ a b v, g.val a b v ∈ v.adicCompletionIntegers ℚ ∧
      g⁻¹.val a b v ∈ v.adicCompletionIntegers ℚ := by
  rw [integerGL,integral_iff]
  exact ⟨fun h i j v => ⟨(h i j).1 v, (h i j).2 v⟩,
    fun h i j => ⟨fun v => (h i j v).1,fun v => (h i j v).2⟩⟩

theorem commute (k : InfGL) (a : FinGL) :
    jArch k * finiteAdelicInclusion a = finiteAdelicInclusion a * jArch k := by
  apply (groupEquiv n).injective
  rw [map_mul,map_mul,mixed_map,finite_group_map]
  simp

theorem decompose (x : K n) :
    ∃ k ∈ UnitaryMatrices n AH, ∃ a ∈ integerGL n,
      x.val = jArch k * finiteAdelicInclusion a := by
  obtain ⟨x,hx⟩ := x
  change ∃ k ∈ UnitaryMatrices n AH, ∃ a ∈ integerGL n, x = jArch k * finiteAdelicInclusion a
  induction hx using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨k,hk,a,e,ha⟩ := hg
    exact ⟨k,hk,a,(atFinite _).mpr ha,e⟩
  | one =>
    refine ⟨1,(unitaryGroup (Fin n) AH).one_mem,1, (integerGL n).one_mem,by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨k,hk,f,hf,e⟩ := ha
    obtain ⟨l,hl,g,hg,d⟩ := hb
    refine ⟨k*l,(unitaryGroup (Fin n) AH).mul_mem hk hl,f*g,(integerGL n).mul_mem hf hg,?_⟩
    rw [e,d,map_mul,map_mul,← mul_assoc, mul_assoc (jArch k) (finiteAdelicInclusion f),
      ← commute,← mul_assoc,mul_assoc]
  | inv a _ ha =>
    obtain ⟨k,hk,f,hf,e⟩ := ha
    have h : k⁻¹.val = star k.val := by
      exact left_inv_eq_right_inv k.inv_mul (Matrix.mem_unitaryGroup_iff.mp hk)
    refine ⟨k⁻¹,?_,f⁻¹,(integerGL n).inv_mem hf,?_⟩
    · change k⁻¹.val ∈ unitaryGroup (Fin n) AH
      rw [h]
      exact Unitary.star_mem hk
    rw [e,_root_.mul_inv_rev,← map_inv,← map_inv,commute]

def right (g : G ℚ n) : Module.End ℂ (Space n) where
  toFun := rt g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compose (g h : G ℚ n) (φ : Space n) : rt g (rt h φ) = rt (g*h) φ := by
  funext x
  simp [rt,mul_assoc]

theorem finite_right {φ : Space n} (hφ : IsAut φ) :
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

def orbit (φ : Space n) : Part n := Submodule.span ℂ (Set.range fun k : K n => rt k.val φ)

theorem orbit_finite {φ : Space n} (hφ : IsAut φ) : FiniteDimensional ℂ (orbit φ) := by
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

theorem orbit_le {φ : Space n} {B : Part n} (hb : Stable B) (hv : φ ∈ B) :
    orbit φ ≤ B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨k,hk,f,_,e⟩ := decompose x
  change rt x.val φ ∈ B
  rw [e,← compose]
  exact (hb _ ((hb _ hv).2.2 f)).2.1 k hk

theorem orbit_mem (φ : Space n) : φ ∈ orbit φ := by
  refine Submodule.subset_span ⟨1,?_⟩
  funext x
  simp [rt]

theorem stable_right (φ : Space n) (k : K n) (ψ : Space n) (hψ : ψ ∈ orbit φ) :
    rt k.val ψ ∈ orbit φ := by
  suffices orbit φ ≤ (orbit φ).comap (right k.val) from this hψ
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact Submodule.subset_span ⟨k*l, (compose _ _ φ).symm⟩

def act (φ : Space n) : Representation ℂ (K n) (orbit φ) where
  toFun k := (right k.val).restrict (stable_right φ k)
  map_one' := LinearMap.ext fun y => Subtype.ext (funext fun g => by
    change y.val (g * 1) = y.val g
    rw [mul_one])
  map_mul' k l := LinearMap.ext fun y => Subtype.ext (compose k.val l.val y.val).symm

/-! ## Evaluation of the compact intertwiners -/
def evaluate (φ : Space n) (B : Part n) : maps (act φ) B →ₗ[ℂ] Space n where
  toFun T := T.val ⟨φ,orbit_mem φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem contains {φ : Space n} {B : Part n} (hb : Stable B) (hv : φ ∈ B) :
    φ ∈ LinearMap.range (evaluate φ B) :=
  ⟨⟨(orbit φ).subtype,fun y => ⟨orbit_le hb hv y.property,fun _ => rfl⟩⟩,rfl⟩

private theorem ev_translate (g : G ℚ n) (Y : Slices n) :
    ev (groupEquiv n) (JointCenter.translate Y (groupEquiv n g)) = rt g (ev (groupEquiv n) Y) := by
  funext x
  change _ = JointCenter.flatten n Y (groupEquiv n (x*g))
  rw [map_mul]
  rfl

theorem center_mem {φ : Space n} {B : Part n} (hb : Stable B) (ha : ∀ ψ ∈ B, IsAut ψ)
    (Y : Slices n) (hy : ev (groupEquiv n) Y ∈ LinearMap.range (evaluate φ B))
    (z : Center n) : ev (groupEquiv n) (z • Y) ∈ LinearMap.range (evaluate φ B) := by
  obtain ⟨T,he⟩ := hy
  let E := groupEquiv n
  choose F hf using fun y => slices_of_aut (ha _ (T.property y).1)
  let L : orbit φ →ₗ[ℂ] Slices n :=
    { toFun := F
      map_add' := fun x y => Smooth.ev_inj E (by
        rw [map_add]; simp only [E,hf,map_add])
      map_smul' := fun a y => Smooth.ev_inj E (by
        rw [RingHom.id_apply,map_smul]; simp only [E,hf,map_smul]) }
  let S := (ev E).comp ((Algebra.lsmul ℂ ℂ (Slices n) z).comp L)
  have hs : S ∈ maps (act φ) B := by
    intro y
    change ev E (z • F y) ∈ B ∧ ∀ k : K n, ev E (z • F (act φ k y)) = rt k.val (ev E (z • F y))
    refine ⟨realize_act_mem E B (arch n) arch_map (derivativeStable hb) z.val (F y)
      (by change ev (groupEquiv n) (F y) ∈ B; rw [hf]; exact (T.property y).1),?_⟩
    intro k
    have e : F (act φ k y) = JointCenter.translate (F y) (E k.val) := by
      apply Smooth.ev_inj (groupEquiv n)
      rw [hf, (T.property y).2, ev_translate, hf]
    rw [e, Smooth.translate_central]
    exact ev_translate _ _
  refine ⟨⟨S,hs⟩,?_⟩
  have ef : F ⟨φ,orbit_mem φ⟩ = Y := Smooth.ev_inj E ((hf _).trans he)
  change ev E (z • F ⟨φ,orbit_mem φ⟩) = _
  rw [ef]

end KTypes
end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.KTypes.finite_step
#print axioms GlnChallenge.Draft.Rational.KTypes.finite_maps
#print axioms GlnChallenge.Draft.Rational.KTypes.orbit_finite
#print axioms GlnChallenge.Draft.Rational.KTypes.center_mem
