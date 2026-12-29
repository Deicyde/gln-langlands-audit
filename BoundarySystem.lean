module
public import ArithmeticCover

public import SiegelSampling
/-!
# Finite rank of the boundary averages suffices

Take the finitely many translates from arithmetic reduction and the
proper maximal parabolics. Their averaging maps have a common kernel
of finite codimension whenever each map has finite rank. On that kernel,
conjugation in a Siegel set and the real gradient estimate apply.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup Sampling MeasureTheory AutomorphicForm
open scoped Classical Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E]
local notation "G" => GL (Fin n) ℝ
local notation "Z" => GL (Fin n) ℤ
local notation "ιℤ" => GeneralLinearGroup.map (Int.castRingHom ℝ)
variable (F : E →ₗ[ℂ] (ι → smoothGL (Fin n)))

/-- A bounded positive average along a rectangular radical at one cusp.
Both the measure space and the parametrization of the radical are free. -/
def Mean (p : G) (r : ℕ) (N : Set G) (T : E →ₗ[ℂ] (ι → G → ℂ)) : Prop :=
  ∃ (β : Type) (_ : MeasurableSpace β) (μ : Measure β) (v : β → G),
    IsFiniteMeasure μ ∧ 0 < μ.real Set.univ ∧ (∀ᵐ t ∂μ, v t ∈ N ∧ Radical r (v t)) ∧
    ∀ e i y, Integrable (fun t => (F e i).val (p * (v t * y))) μ ∧
      T e i y = ∫ t, (F e i).val (p * (v t * y)) ∂μ

def BoundaryFinite : Prop := ∀ γ : Z, ∀ r : ℕ, 0 < r → r < n →
  ∃ N : Set G, IsCompact N ∧ ∃ T : E →ₗ[ℂ] (ι → G → ℂ),
    FiniteDimensional ℂ T.range ∧ Mean F (ιℤ γ) r N T

lemma mean_bound {p : G} {r : ℕ} {N : Set G} {T : E →ₗ[ℂ] (ι → G → ℂ)}
    (hm : Mean F p r N T) {e : E} (hz : T e = 0)
    (i : ι) (y : G) (B : ℝ) (hb : ∀ v ∈ N, Radical r v →
      ‖(F e i).val (p * (v*y)) - (F e i).val (p*y)‖ ≤ B) :
    ‖(F e i).val (p*y)‖ ≤ B := by
  obtain ⟨β,m,μ,v,hf,hp,hv,h⟩ := hm
  obtain ⟨hint,he⟩ := h e i y
  have ha : ∀ᵐ t ∂μ, ‖(F e i).val (p * (v t * y)) - (F e i).val (p*y)‖ ≤ B :=
    hv.mono fun t ht => hb _ ht.1 ht.2
  have hle := norm_integral_le_of_norm_le_const ha
  rw [integral_sub hint (integrable_const _),← he,hz,Pi.zero_apply,Pi.zero_apply,
    zero_sub,norm_neg,integral_const,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hle
  exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_comm B] using hle)

theorem kernel (hb : BoundaryFinite F) (P : Set Z) (hp : P.Finite) :
    ∃ L : Submodule ℂ E, FiniteDimensional ℂ (E ⧸ L) ∧
      RadicalCancellation (F.comp L.subtype) (ιℤ '' P) := by
  let J := P ×ˢ Set.Ioo 0 n
  have : Finite J := (hp.prod (Set.finite_Ioo ..)).to_subtype
  choose N hN T hT hm using fun j : J => hb j.val.1 j.val.2 j.property.2.1 j.property.2.2
  let M : E →ₗ[ℂ] (∀ j, (T j).range) := LinearMap.pi fun j => (T j).rangeRestrict
  have : ∀ j, FiniteDimensional ℂ (T j).range := hT
  refine ⟨M.ker, LinearEquiv.finiteDimensional (V := ↥M.range) M.quotKerEquivRange.symm,
    ⋃ j, N j, isCompact_iUnion hN,?_⟩
  rintro _ ⟨γ,hγ,rfl⟩ r hr hr' e i y B _ h
  let j : J := ⟨(γ,r),hγ,hr,hr'⟩
  have he : M e.val = 0 := e.property
  have hz : T j e.val = 0 := congrArg Subtype.val (congrFun he j)
  exact mean_bound F (hm j) hz i y B fun v hv => h v (Set.mem_iUnion.mpr ⟨j,hv⟩)

theorem finite_of_boundary [NeZero n] [Fintype ι]
    (A : Matrix ι ι ℂ) (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j)
    (hF : Function.Injective F)
    (hg : ∀ e i, IsSlowlyIncreasing (F e i).val)
    (hr : Reduction n) (ha : Arithmetic F) {c : ℂ}
    (hc : ∀ e i, lieDeriv 1 (F e i) = c • F e i)
    (hb : BoundaryFinite F) : FiniteDimensional ℂ E := by
  obtain ⟨P,hP,hcov⟩ := cover F hr ha hc
  obtain ⟨L,hL,hl⟩ := kernel F hb P hP
  have hr' : SiegelCover (F.comp L.subtype) (weight c) (ιℤ '' P) := by
    obtain ⟨B,H,b,hB,hH,hred⟩ := hcov
    refine ⟨B,H,b,hB,hH,fun y => ?_⟩
    obtain ⟨p,hp,u,hu,k,hk,a,ht,hs,ha',d,hd,hw,hf⟩ := hred y
    exact ⟨p,hp,u,hu,k,hk,a,ht,hs,ha',d,hd,hw,fun e => hf e.val⟩
  have : FiniteDimensional ℂ L :=
    finite_of_siegel (F.comp L.subtype) A (fun e => h e.val) (hF.comp Subtype.val_injective)
      (fun e => hg e.val) (weight c) (weight_continuous c) (weight_one c) (weight_mul c)
      _ (hP.image _).isCompact hr' hl
  exact Module.Finite.of_submodule_quotient L

end GlnChallenge.Draft.JointCenter.System
end
end -- section
#print axioms GlnChallenge.Draft.JointCenter.System.finite_of_boundary
