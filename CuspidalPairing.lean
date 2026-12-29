import UnipotentCell
import LineMultiplicity

/-!
# Splitting a cuspidal quotient by its compact multiplicities

First project the generator onto the finite-dimensional range of compact
intertwiners into the lower space. To test orthogonality against an
arbitrary lower vector, project again onto the compact orbit of that
vector. The second projection is equivariant and lands back in the first
test space on the generator and its correction. Definiteness forces its
value on their difference to be zero.

This uses only finite-dimensional projections. No closedness or analytic
completion of the lower space is assumed.
-/

noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents

open Matrix Matrix.GeneralLinearGroup
open AutomorphicRepresentation (Rep Stable IsAut rt jArch finiteAdelicInclusion
  UnitaryMatrices InfiniteAdeleSpace HasVanishingConstantTerms)
open RamanujanSelberg (G lie)
open KTypes (Space Part)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- Solve the finite system of pairing tests against a basis. -/
private theorem finite_projection {M : Type} [AddCommGroup M] [Module ℂ M]
    (B : M →ₗ[ℂ] M →ₗ⋆[ℂ] ℂ) (U : Submodule ℂ M) [FiniteDimensional ℂ U]
    (hd : ∀ x ∈ U, B x x = 0 → x = 0) :
    ∃ P : Module.End ℂ M, (∀ x, P x ∈ U) ∧ ∀ x y, y ∈ U → B (x - P x) y = 0 := by
  let d := Module.finrank ℂ U
  let b := Module.finBasis ℂ U
  let T : M →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun x i => B x (b i).val
      map_add' := fun x y => by funext i; rw [map_add]; rfl
      map_smul' := fun a x => by funext i; rw [map_smul]; rfl }
  have orth (x : M) (h : T x = 0) (y : U) : B x y.val = 0 := by
    have eq := congrArg U.subtype (b.sum_repr y)
    change B x (U.subtype y) = 0
    rw [← eq,map_sum,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul,map_smulₛₗ,show B x (U.subtype (b i)) = 0 from congrFun h i,smul_zero]
  let F := T.comp U.subtype
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    exact Subtype.ext (hd _ x.property (orth _ hx x))
  have he : Module.finrank ℂ U = Module.finrank ℂ (Fin d → ℂ) := by
    rw [Module.finrank_pi,Fintype.card_fin]
  let e := LinearEquiv.ofBijective F ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩
  let P := U.subtype.comp (e.symm.toLinearMap.comp T)
  refine ⟨P,fun x => (e.symm (T x)).property,fun x y hy => orth _ ?_ ⟨y,hy⟩⟩
  rw [map_sub,sub_eq_zero]
  exact (e.apply_symm_apply (T x)).symm

/-- A sesquilinear pairing tested only on the upper space against the lower.
Definiteness is needed only on the lower space. Scalar multipliers permit
a common character twist of an invariant Hermitian form. -/
structure Pairing (π : Rep ℚ n) where
  form : Space n →ₗ[ℂ] Space n →ₗ⋆[ℂ] ℂ
  definite : ∀ y ∈ π.W, form y y = 0 → y = 0
  compact : ∀ k ∈ UnitaryMatrices n (InfiniteAdeleSpace ℚ),
    ∀ x ∈ π.V, ∀ y ∈ π.W, form (rt (jArch k) x) (rt (jArch k) y) = form x y
  finite : ∀ g, ∃ c : ℂ, ∀ x ∈ π.V, ∀ y ∈ π.W,
    form (rt (finiteAdelicInclusion g) x) (rt (finiteAdelicInclusion g) y) = c * form x y
  skew : ∀ X, ∃ c : ℂ, ∀ x ∈ π.V, ∀ y ∈ π.W,
    form (lie (arch n) X x) y + form x (lie (arch n) X y) = c * form x y

namespace Pairing
variable {π : Rep ℚ n} (p : Pairing π)

private lemma move (k : KTypes.K n) {x y : Space n} (hx : x ∈ π.V) (hy : y ∈ π.W)
    (ho : p.form x y = 0) : p.form (rt k.val x) (rt k.val y) = 0 := by
  obtain ⟨a,ha,b,_,he⟩ := KTypes.decompose k
  obtain ⟨c,hc⟩ := p.finite b
  rw [he,← KTypes.compose,← KTypes.compose,p.compact a ha _ ((π.irr.2.1 _ hx).2.2 _)
    _ ((π.irr.1 _ hy).2.2 _),hc _ hx _ hy,ho,mul_zero]

def complement : Part n where
  carrier := {x | x ∈ π.V ∧ ∀ y ∈ π.W, p.form x y = 0}
  zero_mem' := ⟨π.V.zero_mem,fun _ _ => by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨π.V.add_mem hx.1 hy.1,fun z hz => ?_⟩
    rw [map_add,LinearMap.add_apply,hx.2 _ hz,hy.2 _ hz,zero_add]
  smul_mem' := by
    intro a x hx
    refine ⟨π.V.smul_mem a hx.1,fun z hz => ?_⟩
    rw [map_smul,LinearMap.smul_apply,hx.2 _ hz,smul_zero]

private lemma undo (g : G ℚ n) (f : Space n) : rt g (rt g⁻¹ f) = f := by
  rw [KTypes.compose,mul_inv_cancel]
  funext t
  simp [rt]

theorem invariant : Invariant p.complement := by
  intro a x hx
  refine ⟨upper π _ _ hx.1,fun y hy => ?_⟩
  cases a with
  | infinitesimal X =>
    rw [derivative X (π.aut _ hx.1)]
    obtain ⟨c,hc⟩ := p.skew X
    have h := hc x hx.1 y hy
    rwa [hx.2 (lie (arch n) X y) (derivativeStable π.irr.1 _ hy X),add_zero,hx.2 _ hy,mul_zero] at h
  | compact k hk =>
    have hi : k⁻¹.val = star k.val :=
      left_inv_eq_right_inv k.inv_mul (Matrix.mem_unitaryGroup_iff.mp hk)
    have hk' : k⁻¹ ∈ UnitaryMatrices n (InfiniteAdeleSpace ℚ) := by
      change k⁻¹.val ∈ unitaryGroup _ _
      rw [hi]
      exact Unitary.star_mem hk
    have hy' := (π.irr.1 _ hy).2.1 _ hk'
    have h := p.compact k hk _ hx.1 _ hy'
    rw [hx.2 _ hy',map_inv,undo] at h
    exact h
  | finite g =>
    obtain ⟨c,hc⟩ := p.finite g
    have hy' := (π.irr.1 _ hy).2.2 g⁻¹
    have h := hc _ hx.1 _ hy'
    rw [hx.2 _ hy',map_inv,undo,mul_zero] at h
    exact h

/-- The algebraic projection onto any compact orbit inside the lower
space intertwines the compact action on the upper space. -/
theorem project_orbit (y : Space n) (hy : y ∈ π.W) :
    ∃ P : Module.End ℂ (Space n), (∀ x, P x ∈ KTypes.orbit y) ∧
      (∀ x z, z ∈ KTypes.orbit y → p.form (x - P x) z = 0) ∧
      ∀ k : KTypes.K n, ∀ x ∈ π.V, P (rt k.val x) = rt k.val (P x) := by
  let U := KTypes.orbit y
  have hU : U ≤ π.W := KTypes.orbit_le π.irr.1 hy
  have : FiniteDimensional ℂ U := KTypes.orbit_finite (π.aut _ (π.irr.2.2.1.le hy))
  obtain ⟨P,hP,ho⟩ := finite_projection p.form U (fun _ h => p.definite _ (hU h))
  refine ⟨P,hP,ho,fun k x hx => ?_⟩
  have h (z) (hz : z ∈ U) : p.form (rt k.val x - rt k.val (P x)) z = 0 := by
    have hz' := KTypes.stable_right y k⁻¹ _ hz
    have e := p.move k (π.V.sub_mem hx (π.irr.2.2.1.le (hU (hP x)))) (hU hz') (ho _ _ hz')
    rw [Subgroup.coe_inv,undo] at e
    exact e
  apply sub_eq_zero.mp
  have hz := U.sub_mem (hP (rt k.val x)) (KTypes.stable_right y k _ (hP x))
  apply p.definite _ (hU hz)
  have e := sub_eq_zero.mpr ((h _ hz).trans (ho (rt k.val x) _ hz).symm)
  rw [← LinearMap.sub_apply,← map_sub,sub_sub_sub_cancel_left] at e
  exact e

theorem complement_hit (hm : ExactMultiplicity n) (φ : Space n)
    (he : π.V = generated φ) (hn : φ ∉ π.W) : ¬ p.complement ≤ π.W := by
  have hφ : φ ∈ π.V := he.symm ▸ (show φ ∈ generated φ from Submodule.mem_sInf.mpr fun _ h => h.2)
  let D := LinearMap.range (KTypes.evaluate φ π.W)
  have hD : D ≤ π.W := by
    rintro _ ⟨T,rfl⟩
    exact (T.property _).1
  have hm' := multiplicityAt hm π φ he
  have : FiniteDimensional ℂ D := by unfold D; infer_instance
  obtain ⟨P,hP,ho⟩ := finite_projection p.form D (fun _ h => p.definite _ (hD h))
  have hit : φ - P φ ∈ p.complement := by
    refine ⟨π.V.sub_mem hφ (π.irr.2.2.1.le (hD (hP φ))),fun y hy => ?_⟩
    obtain ⟨Q,hQ,hZ,hk⟩ := p.project_orbit y hy
    have qW (x) : Q x ∈ π.W := KTypes.orbit_le π.irr.1 hy (hQ x)
    have mem (T : KTypes.maps (KTypes.act φ) π.V) :
        Q (KTypes.evaluate φ π.V T) ∈ D := by
      refine ⟨⟨Q.comp T.val,fun x => ⟨qW _,fun k => ?_⟩⟩,rfl⟩
      rw [LinearMap.comp_apply,(T.property x).2]
      exact hk k _ (T.property x).1
    have hz : Q (φ - P φ) ∈ D := by
      rw [map_sub]
      apply D.sub_mem
      · obtain ⟨T,hT⟩ := KTypes.contains π.irr.2.1 hφ
        exact hT ▸ mem T
      obtain ⟨T,hT⟩ := hP φ
      let S : KTypes.maps (KTypes.act φ) π.V :=
        ⟨T.val,fun x => ⟨π.irr.2.2.1.le (T.property x).1,(T.property x).2⟩⟩
      exact hT ▸ mem S
    have eq : Q (φ - P φ) = 0 := by
      apply p.definite _ (hD hz)
      have e := hZ (φ - P φ) _ (hQ (φ - P φ))
      rwa [map_sub,LinearMap.sub_apply,ho _ _ hz,zero_sub,neg_eq_zero] at e
    have h := hZ (φ - P φ) _ (KTypes.orbit_mem y)
    rwa [eq,sub_zero] at h
  exact fun h => hn (by simpa using π.W.add_mem (h hit) (hD (hP φ)))

end Pairing

theorem split_of_pairing (hm : ExactMultiplicity n) (π : Rep ℚ n)
    (hc : ∃ f ∉ π.W, π.V = generated f)
    (hvan : ∀ f ∈ π.V, HasVanishingConstantTerms f)
    (hn : 0 < n) (p : Pairing π) :
    ∃ ρ : Rep ℚ n, ρ.Cuspidal ∧ π.IsoTo ρ.W ρ.V := by
  obtain ⟨φ,hφ,he⟩ := hc
  obtain ⟨ρ,hV,hW,hi⟩ := shrink π (U := p.complement)
    (fun _ h => h.1) p.invariant (p.complement_hit hm φ he hφ)
  refine ⟨ρ,⟨hn,?_,?_⟩,hi⟩
  · rw [hW]
    apply eq_bot_iff.mpr
    exact fun x hx => p.definite x hx.2 (hx.1.2 x hx.2)
  · rw [hV]
    exact fun _ h => hvan _ h.1

end GlnChallenge.Draft.Rational.Constituents
end

#print axioms GlnChallenge.Draft.Rational.Constituents.split_of_pairing
