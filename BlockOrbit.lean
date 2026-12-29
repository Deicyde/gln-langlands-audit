module
public import BlockIdeal
public import FactorOrbit

/-!
# Finite central action on each smaller group

Take the quotient by the joint annihilator of the restrictions. The
two monic factors multiply to the same scalar polynomial for every
member of the family, so each coefficient algebra has finite image.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {r s : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι]
variable {H : E →ₗ[ℂ] (ι → smoothGL (Fin (r+s)))}

theorem relation (h : Along r H) (χ : detAlg (r+s) →ₐ[ℂ] ℂ)
    (hc : ∀ t e i, envelopingAction (HC.Capelli.det (r+s) t) (H e i) =
      χ (detGenerator (r+s) t) • H e i) (t : ℂ) :
    second r s (detGenerator s (t + (r:ℂ)/2)) * first r s (detGenerator r (t - (s:ℂ)/2)) -
      algebraMap ℂ (Pair r s) (χ (detGenerator (r+s) t)) ∈ ann H := by
  intro e i a b
  rw [map_sub,map_mul,joint_first,joint_second,AlgHom.commutes,map_sub,LinearMap.sub_apply,
    AlgHom.commutes,Module.algebraMap_end_apply]
  exact sub_eq_zero.mpr (blocks_eigen (H e i) (fun v hv => h.invariant v hv e i) t _
    (hc t e i) a b)

omit [Fintype ι] in
theorem kills_first (H : E →ₗ[ℂ] (ι → smoothGL (Fin (r+s)))) (z : detAlg r)
    (hz : first r s z ∈ ann H) : z • (fun (p : E × GL (Fin s) ℝ) (i : ι) =>
      sliceFirst p.2 (H p.1 i)) = 0 := by
  funext p i
  apply Subtype.ext
  funext a
  have e := hz p.1 i a p.2
  rw [joint_first,← sliceFirst_val,sliceFirst_action] at e
  exact e

omit [Fintype ι] in
theorem kills_second (H : E →ₗ[ℂ] (ι → smoothGL (Fin (r+s)))) (z : detAlg s)
    (hz : second r s z ∈ ann H) : z • (fun (p : E × GL (Fin r) ℝ) (i : ι) =>
      sliceSecond p.2 (H p.1 i)) = 0 := by
  funext p i
  apply Subtype.ext
  funext b
  have e := hz p.1 i p.2 b
  rw [joint_second,← sliceSecond_val,sliceSecond_action] at e
  exact e

attribute [local instance 100] LieRing.ofAssociativeRing

private def augmentation (n : ℕ) : detAlg n →ₐ[ℂ] ℂ :=
  (UniversalEnvelopingAlgebra.lift ℂ (0 : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ ℂ)).comp
    ((centerUniversalEnveloping (Fin n)).val.comp (detAlg n).val)

private theorem eigen_family (h : Along r H) :
    ∃ χ : detAlg (r+s) →ₐ[ℂ] ℂ, ∀ t e i, envelopingAction (HC.Capelli.det (r+s) t) (H e i) =
      χ (detGenerator (r+s) t) • H e i := by
  by_cases h0 : (fun e i => H e i) = 0
  · refine ⟨augmentation _,fun t e i => ?_⟩
    rw [show H e i = 0 from congrFun (congrFun h0 e) i,map_zero,smul_zero]
  exact detCharacter h0 h.eigen

theorem block_orbits (h : Along r H) :
    FiniteDimensional ℂ (orbit (detAlg r)
      (fun (p : E × GL (Fin s) ℝ) (i : ι) => sliceFirst p.2 (H p.1 i))) ∧
    FiniteDimensional ℂ (orbit (detAlg s)
      (fun (p : E × GL (Fin r) ℝ) (i : ι) => sliceSecond p.2 (H p.1 i))) := by
  obtain ⟨χ,hχ⟩ := eigen_family h
  let x := fun (p : E × GL (Fin s) ℝ) (i : ι) => sliceFirst p.2 (H p.1 i)
  let y := fun (p : E × GL (Fin r) ℝ) (i : ι) => sliceSecond p.2 (H p.1 i)
  exact finite_pair (A := Pair r s) (r := r) (s := s) (n := r+s) (ann H) (first r s) (second r s)
    χ (relation h χ hχ) x y (kills_first H) (kills_second H)

end GlnChallenge.Draft.JointCenter.System
end
end -- section
#print axioms GlnChallenge.Draft.JointCenter.System.block_orbits
