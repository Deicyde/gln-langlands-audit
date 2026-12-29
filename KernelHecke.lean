import KernelLength

/-!
# Compact intertwiners are stable under the spherical Hecke action

Removing the component of a compact adele at one prime leaves a
translation commuting with the full local group. This works before
passing to any quotient.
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

namespace KTypes
local notation "AF" => FiniteAdeleRingOf ℚ
local notation "FinGL" => GL (Fin n) AF
abbrev LocalGL (n : ℕ) (v : Pl ℚ) := GL (Fin n) (v.adicCompletion ℚ)

def coord (v : Pl ℚ) : FinGL →* LocalGL n v :=
  GeneralLinearGroup.map (FiniteAdeleRing.evalRingHom (𝓞 ℚ) ℚ v)

theorem coord_one (v : Pl ℚ) (g : LocalGL n v) (w : Pl ℚ) :
    coord w (emb (singleEntry v) g) =
      Function.update (fun w : Pl ℚ => (1 : LocalGL n w)) v g w := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact (singleCoord v g w i j).symm

theorem commutes_away (v : Pl ℚ) (a : FinGL) (ha : coord v a = 1) (g : LocalGL n v) :
    a * emb (singleEntry v) g = emb (singleEntry v) g * a := by
  have h (w : Pl ℚ) :
      coord w (a * emb (singleEntry v) g) = coord w (emb (singleEntry v) g * a) := by
    rw [map_mul,map_mul,coord_one]
    by_cases he : w = v
    · subst w
      rw [ha,one_mul,mul_one]
    · rw [Function.update_of_ne he,one_mul,mul_one]
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply DFunLike.ext
  intro w
  exact congrArg (fun z => z.val i j) (h w)

theorem split (x : K n) (v : Pl ℚ) :
    ∃ (r : G ℚ n) (u : LocalGL n v), u ∈ KO v n ∧ x.val = r * finitePlaceEmbedding v u ∧
      ∀ g, r * finitePlaceEmbedding v g = finitePlaceEmbedding v g * r := by
  obtain ⟨k,_,a,ha,e⟩ := decompose x
  let u := coord v a
  let b := a * (emb (singleEntry v) u)⁻¹
  have hb : coord v b = 1 := by
    unfold b
    rw [map_mul,map_inv,coord_one,Function.update_self]
    exact mul_inv_cancel u
  refine ⟨jArch k * finiteAdelicInclusion b,u,?_,?_,?_⟩
  · apply (integral_iff (v.adicCompletionIntegers ℚ).toSubring u).mpr
    intro i j
    unfold u
    rw [← map_inv]
    exact (atFinite _).mp ha i j v
  · rw [e,← singleEmb, mul_assoc,← map_mul]
    unfold b
    rw [inv_mul_cancel_right]
  · intro g
    rw [← singleEmb,mul_assoc,← map_mul,commutes_away v b hb g,map_mul,
      ← mul_assoc,commute,mul_assoc]

def localRep (v : Pl ℚ) : Representation ℂ (LocalGL n v) (Space n) where
  toFun g := right (finitePlaceEmbedding v g)
  map_one' := LinearMap.ext fun φ => by
    change rt (finitePlaceEmbedding v 1) φ = φ
    rw [map_one]
    funext x
    simp [rt]
  map_mul' g h := LinearMap.ext fun φ => by
    change rt (finitePlaceEmbedding v (g*h)) φ =
      rt (finitePlaceEmbedding v g) (rt (finitePlaceEmbedding v h) φ)
    rw [map_mul,compose]

def Fixed (v : Pl ℚ) (φ : Space n) : Prop :=
  ∀ k ∈ KO v n, rt (finitePlaceEmbedding v k) φ = φ

theorem fixed_sum (v : Pl ℚ) (g : LocalGL n v) {φ : Space n} (hφ : Fixed v φ) :
    Fixed v (hecke v g φ) := by
  rw [hecke_sum]
  exact sphericalSum_fixed (KO v n) (localRep v) φ hφ g _

private theorem away (v : Pl ℚ) (r : G ℚ n)
    (hc : ∀ g, r * finitePlaceEmbedding v g = finitePlaceEmbedding v g * r)
    (φ : Space n) (g : LocalGL n v) :
    rt r (rt (finitePlaceEmbedding v g) φ) = rt (finitePlaceEmbedding v g) (rt r φ) := by
  rw [compose,compose,hc]

/-- Compact translations commute with the Hecke action on fixed vectors. -/
theorem equivariant (x : K n) (v : Pl ℚ) (g : LocalGL n v) {φ : Space n} (hφ : Fixed v φ) :
    hecke v g (rt x.val φ) = rt x.val (hecke v g φ) := by
  obtain ⟨r,u,hu,e,hc⟩ := split x v
  rw [e,← compose,← compose,hφ u hu,fixed_sum v g hφ u hu]
  change _ = right r (hecke v g φ)
  rw [hecke_sum,hecke_sum,map_sum]
  exact Finset.sum_congr rfl fun t _ => (away v r hc φ t.out).symm

/-- To check an intertwining identity on a cyclic compact module it
suffices to test it on the translates of the generating vector. -/
private theorem cyclic (φ : Space n) (S : orbit φ →ₗ[ℂ] Space n)
    (he : ∀ k, S (act φ k ⟨φ,orbit_mem φ⟩) = rt k.val (S ⟨φ,orbit_mem φ⟩))
    (y : orbit φ) (k : K n) : S (act φ k y) = rt k.val (S y) := by
  let A := S.comp (act φ k)
  let D := (right k.val).comp S
  suffices ∀ t (ht : t ∈ orbit φ), A ⟨t,ht⟩ = D ⟨t,ht⟩ from this y.val y.property
  intro t ht
  unfold orbit at ht
  induction ht using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l,rfl⟩ := hz
    let x : orbit φ := ⟨φ,orbit_mem φ⟩
    change S (act φ k (act φ l x)) = rt k.val (S (act φ l x))
    rw [← Module.End.mul_apply,← map_mul,he,he,compose]
    rfl
  | zero => exact (map_zero A).trans (map_zero D).symm
  | add a b ha hb ia ib =>
    change A (⟨a,ha⟩ + ⟨b,hb⟩) = D (⟨a,ha⟩ + ⟨b,hb⟩)
    rw [map_add,map_add,ia,ib]
  | smul c a ha ia =>
    change A (c • ⟨a,ha⟩) = D (c • ⟨a,ha⟩)
    rw [map_smul,map_smul,ia]

/-- No exceptional primes are needed for this implication. -/
theorem hecke_mem_range {B : Part n} (hb : Stable B) {φ ψ : Space n}
    (hψ : ψ ∈ LinearMap.range (evaluate φ B)) (v : Pl ℚ) (g : LocalGL n v)
    (hf : Fixed v ψ) : hecke v g ψ ∈ LinearMap.range (evaluate φ B) := by
  obtain ⟨T,rfl⟩ := hψ
  let S := (heckeLinear v g).comp T.val
  have he (k : K n) :
      S (act φ k ⟨φ,orbit_mem φ⟩) = rt k.val (S ⟨φ,orbit_mem φ⟩) := by
    unfold S
    rw [LinearMap.comp_apply, (T.property _).2]
    exact equivariant k v g hf
  have hs : S ∈ maps (act φ) B := by
    intro y
    refine ⟨?_,cyclic φ S he y⟩
    change hecke v g (T.val y) ∈ B
    rw [hecke_sum]
    apply B.sum_mem
    intro t _
    rw [← singleEmb]
    exact (hb _ (T.property y).1).2.2 _
  exact ⟨⟨S,hs⟩,rfl⟩

theorem good {B : Part n} (hb : Stable B) (φ : Space n) :
    GoodHecke (LinearMap.range (evaluate φ B)) := by
  apply Eventually.of_forall
  intro p
  obtain ⟨u,hu⟩ := uniformizerExists (rationalPlace p)
  exact ⟨u,hu,fun _ _ _ hψ => hecke_mem_range hb hψ _ _⟩

end KTypes

open KTypes

/-- The compact orbit of the generator is the only compact representation
tested here. The resulting finite space itself is stable at all fixed primes. -/
theorem finite_space (π : Rep ℚ n) (ha : π.Admissible) {φ : Space n} (hv : φ ∈ π.V)
    (hm : FiniteDimensional ℂ (maps (act φ) π.W)) :
    ∃ U : Part n, φ ∈ U ∧ FiniteDimensional ℂ U ∧
      (∀ Y : Slices n, ev (groupEquiv n) Y ∈ U →
        ∀ z : Center n, ev (groupEquiv n) (z • Y) ∈ U) ∧ GoodHecke U := by
  have : FiniteDimensional ℂ (orbit φ) := orbit_finite (π.aut _ hv)
  have : FiniteDimensional ℂ (maps (act φ) π.V) := finite_step _ π ha hm
  have hr : FiniteDimensional ℂ (LinearMap.range (evaluate φ π.V)) := by
    exact Module.Finite.of_surjective (evaluate φ π.V).rangeRestrict (evaluate φ π.V).surjective_rangeRestrict
  exact ⟨_, contains π.irr.2.1 hv, hr,
    center_mem π.irr.2.1 π.aut, good π.irr.2.1 φ⟩

/-- In particular, the lower space may have any finite number of
infinite-dimensional composition factors. -/
theorem kernelBound_of_series (h : type_of% Results.words) (π : Rep ℚ n)
    (hs : HasSeries π.W) : KernelBound π := by
  intro φ hv
  have : FiniteDimensional ℂ (orbit φ) := orbit_finite (π.aut _ hv)
  have ha := ((h.2.2.2.2.2.2.1.2 ℚ).1 n π).1
  obtain ⟨U,hu,hf,hc,hh⟩ := finite_space π ha hv (finite_maps (act φ) h hs)
  exact ⟨U,hu,Submodule.finiteDimensional_of_le inf_le_left,hc,hh⟩

/-- The smallest stable subspace containing a vector. -/
def generated (φ : Space n) : Part n := sInf {B | Stable B ∧ φ ∈ B}

theorem generated_stable (φ : Space n) : Stable (generated φ) := by
  intro f hf
  have hs := fun U (h : Stable U ∧ φ ∈ U) => h.1 f (Submodule.mem_sInf.mp hf U h)
  exact ⟨fun w => ⟨fun e X => Submodule.mem_sInf.mpr
      (fun U hU => ((hs U hU).1 w).1 e X),
    fun e he X => Submodule.mem_sInf.mpr (fun U hU => ((hs U hU).1 w).2 e he X)⟩,
    fun k hk => Submodule.mem_sInf.mpr (fun U hU => (hs U hU).2.1 k hk),
    fun g => Submodule.mem_sInf.mpr (fun U hU => (hs U hU).2.2 g)⟩

/-- Only the multiplicity of this generator's compact representation
in the lower space of a cyclic quotient remains to be bounded. -/
def CyclicMultiplicity : Prop :=
  ∀ n, 0 < n → ∀ (π : Rep ℚ n) (φ : Space n), π.V = generated φ →
    φ ∉ π.W → π.Admissible → FiniteDimensional ℂ (maps (act φ) π.W)

/-- A sufficient finite-length condition on the kernels, imposed only
when the whole upper space is generated by a single surviving vector. -/
def CyclicLength : Prop :=
  ∀ n, 0 < n → ∀ (π : Rep ℚ n) (φ : Space n), π.V = generated φ →
    φ ∉ π.W → π.Admissible → HasSeries π.W

theorem multiplicity_of_length (h : type_of% Results.words) (hl : CyclicLength) :
    CyclicMultiplicity := by
  intro n hn π φ he hw ha
  have hv : φ ∈ π.V := he.symm ▸ (show φ ∈ generated φ from Submodule.mem_sInf.mpr fun _ h => h.2)
  have : FiniteDimensional ℂ (orbit φ) := orbit_finite (π.aut _ hv)
  exact finite_maps (act φ) h (hl n hn π φ he hw ha)

/-- The original representative may even lie in the old lower space.
We choose a cyclic quotient in which that representative survives,
then bound the full orbit before taking any quotient. -/
theorem kernelFinite_of_multiplicity (h : type_of% Results.words)
    (hm : CyclicMultiplicity) : KernelFinite := by
  intro n hn π _ _ φ hv
  by_cases hz : φ = 0
  · subst φ
    refine ⟨⊥, Submodule.zero_mem _, Submodule.finiteDimensional_of_le inf_le_left, ?_, ?_⟩
    · intro Y hy z
      change ev (groupEquiv n) Y = 0 at hy
      have e : Y = 0 := Smooth.ev_inj (groupEquiv n)
        (hy.trans (map_zero (ev (groupEquiv n))).symm)
      rw [e,smul_zero,map_zero]
      exact Submodule.zero_mem _
    · apply Eventually.of_forall
      intro p
      obtain ⟨u,hu⟩ := uniformizerExists (rationalPlace p)
      refine ⟨u,hu,fun i _ ψ hψ _ => ?_⟩
      rw [Submodule.mem_bot] at hψ ⊢
      rw [hψ]
      exact map_zero (heckeLinear (rationalPlace p) (blockScalarDiagonal (n := n) i u))
  have hV : generated φ ≤ π.V :=
    sInf_le (show π.V ∈ {B : Part n | Stable B ∧ φ ∈ B} from ⟨π.irr.2.1,hv⟩)
  obtain ⟨ρ,hρ,hv',hw'⟩ := irreducibleQuotient (generated_stable φ)
    (fun x hx => π.aut _ (hV hx)) (show φ ∈ generated φ from Submodule.mem_sInf.mpr fun _ h => h.2) hz
  have e : ρ.V = generated φ := le_antisymm hρ
    (sInf_le (show ρ.V ∈ {B : Part n | Stable B ∧ φ ∈ B} from ⟨ρ.irr.2.1,hv'⟩))
  have ha := ((h.2.2.2.2.2.2.1.2 ℚ).1 n ρ).1
  obtain ⟨U,hu,hf,hc,hh⟩ := finite_space ρ ha hv' (hm n hn ρ φ e hw' ha)
  exact ⟨U,hu,Submodule.finiteDimensional_of_le inf_le_left,hc,hh⟩

theorem kernelFinite_of_length (h : type_of% Results.words) (hl : CyclicLength) :
    KernelFinite :=
  kernelFinite_of_multiplicity h (multiplicity_of_length h hl)

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.KTypes.equivariant
#print axioms GlnChallenge.Draft.Rational.KTypes.hecke_mem_range
#print axioms GlnChallenge.Draft.Rational.finite_space
#print axioms GlnChallenge.Draft.Rational.kernelBound_of_series
#print axioms GlnChallenge.Draft.Rational.kernelFinite_of_multiplicity
#print axioms GlnChallenge.Draft.Rational.kernelFinite_of_length
