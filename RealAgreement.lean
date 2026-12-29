import CentralIntertwiner
import SmoothSection
import Regularity
import RationalWindow
import OrderedWeights
import PrincipalStability

/-!
# The real-place comparison in all ranks

A nonzero intertwiner from the actual gln real test module determines the
central action on its image. Irreducibility extends the action to every
smooth vector in the adelic subquotient.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm IsDedekindDomain
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (AdelicFunction Rep Fam IsAut Stable jArch)
open AutomorphicTensorProduct (Isob)
open MainClauses.ArithmeticGeometry
open RamanujanSelberg (G lie infinitePlaceEmbedding)
open JointCenter (Center Points Slices)
open Transport
open Smooth (locus ev)
open scoped Classical ContDiff IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {k : Fld} [NumberField k] (σ : k ≃+* ℚ) (w : InfinitePlace k)

/-- Smoothness along the real factor follows directly from gln smoothness. -/
theorem slices_of_aut {φ : AdelicFunction ℚ n} (h : IsAut φ) :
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

private theorem all_of_one (π : Rep ℚ n) (χ : Center n →ₐ[ℂ] ℂ)
    (h : ∃ φ ∈ π.V, φ ∉ π.W ∧ φ ∈ locus (groupEquiv n) π.W χ) :
    π.V ≤ locus (groupEquiv n) π.W χ := by
  let E := groupEquiv n
  let U := π.V ⊓ locus E π.W χ
  have hw := π.irr.1
  have hv := π.irr.2.1
  have hsub := π.irr.2.2.1.le
  have lower : π.W ≤ U := by
    intro f hf
    exact ⟨hsub hf, Smooth.lower E (arch n) arch_map π.W χ (derivativeStable hw) f hf
      (slices_of_aut (π.aut _ (hsub hf)))⟩
  have hu : Stable U := by
    intro f hf
    refine ⟨infinity_test ?_, ?_, ?_⟩
    · intro X
      exact ⟨derivativeStable hv f hf.1 X,
        Smooth.locus_lie E (arch n) arch_map π.W χ (derivativeStable hw) f hf.2 X⟩
    · intro k hk
      exact ⟨(hv _ hf.1).2.1 k hk,
        Smooth.locus_rt E π.W χ (jArch k) (fun _ hx => (hw _ hx).2.1 k hk) f hf.2⟩
    · intro a
      exact ⟨(hv _ hf.1).2.2 a,
        Smooth.locus_rt E π.W χ (AutomorphicRepresentation.finiteAdelicInclusion a)
          (fun _ hx => (hw _ hx).2.2 a) f hf.2⟩
  rcases π.irr.2.2.2 U hu lower inf_le_left with h0|h1
  · obtain ⟨f,hf,hn,hl⟩ := h
    exact (hn (h0 ▸ (show f ∈ U from ⟨hf,hl⟩))).elim
  · exact (le_inf_iff.mp h1.ge).2

private theorem of_module (π : Rep ℚ n) (e : Fin n → ℕ) (u : Fin n → ℂ) (l : Fin n → ℤ)
    (h : π.Receives (arch n) (Principal.realModule e u l)) :
    π.V ≤ locus (groupEquiv n) π.W
      (HC.Character.character ((fun i => u i + (l i : ℂ) / 2) - rho n)) := by
  obtain ⟨T, ⟨f,hf,hne⟩, he⟩ := h
  let μ := fun i => u i + (l i : ℂ) / 2
  let F : smoothGL (Fin n) := ⟨f, Principal.principal_smooth hf.1⟩
  have hi : HC.Induced μ F := by
    apply HC.induced_of_borel e
    intro b g hb
    have eq := hf.1.2.2 b g hb
    simp only [Module.finrank_self, Nat.cast_one, one_mul] at eq
    exact eq
  apply all_of_one
  refine ⟨T f, (he f hf).1, hne, ?_⟩
  exact Smooth.principal_image (groupEquiv n) (arch n) arch_map π.W
    (derivativeStable π.irr.1) _ T (fun y hy X => Principal.real_stable e u l y.val hy X)
    (fun y hy => slices_of_aut (π.aut _ (he y hy).1))
    (fun y hy X => (he y.val hy).2.2 X) hf hi

/-- The real parameter on any adelic subquotient, before any assertion
that the parameter family is isobaric. -/
theorem orderedCentral (π : Rep ℚ n) (ψ : Fam ℚ n) {rec : LocalCorrespondence.Rec}
    (hπ : π.Rec rec ψ) (τ : ℚ →+* ℂ) :
    ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (l : Fin n → ℤ) (u : Fin n → ℂ),
      ArchimedeanLanglandsParameter.IsOrderedWeightBasis (ψ.inf τ) b l u ∧
      π.V ≤ locus (groupEquiv n) π.W
        (HC.Character.character ((fun i => u i + (l i : ℂ) / 2) - rho n)) := by
  have hreal := (hπ.2 τ).1
  have he : ArchimedeanLanglandsParameter.IsRealParameterOf (π.Receives (arch n)) (ψ.inf τ) := by
    rw [show InfinitePlace.mk τ = (default : InfinitePlace ℚ) from Subsingleton.elim _ _] at hreal
    exact hreal (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
  obtain ⟨b,l,u,e,_,_,ho,_,h⟩ := he
  exact ⟨b,l,u,ho,of_module π e u l h⟩

/-- All central operators, all representatives and all orderings of the
weights, with the precise shift in the FC draft. -/
theorem archAgreement {A : Isob k} {μ : Fin n → ℂ}
    (hμ : Finset.univ.val.map μ = LocalLanglandsTheory.isobaricInfinityType₂ A w.embedding)
    {rec : LocalCorrespondence.Rec} {ψ : Fam ℚ n} {π : Rep ℚ n}
    (hm : Model.Has σ ψ A) (hπ : π.Rec rec ψ) :
    π.V ≤ locus (groupEquiv n) π.W (HC.Character.character (μ - rho n)) := by
  let τ := algebraMap ℚ ℂ
  obtain ⟨b,l,u,hb,he⟩ := orderedCentral π ψ hπ τ
  have heq := (orderedWeights σ w A ψ hm τ b l u hb).trans hμ.symm
  have hw := HC.weyl (χ := HC.Character.character ((fun i => u i + (l i : ℂ)/2) - rho n))
    (HC.Character.character_weight _) heq
  rw [← HC.Character.identifies _ hw]
  exact he

theorem centralAgreement {A : Isob k} {μ : Fin n → ℂ}
    (hμ : Finset.univ.val.map μ = LocalLanglandsTheory.isobaricInfinityType₂ A w.embedding)
    {rec : LocalCorrespondence.Rec} {ψ : Fam ℚ n} {π : Rep ℚ n}
    (hm : Model.Has σ ψ A) (hπ : π.Rec rec ψ) (Y : Slices n)
    (hY : realize (groupEquiv n) Y ∈ π.V) (z : Center n) :
    realize (groupEquiv n) (z • Y) -
      HC.Character.character (μ - rho n) z • realize (groupEquiv n) Y ∈ π.W :=
  Smooth.locus_mem _ _ _ Y (archAgreement σ w hμ hm hπ hY) z

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.slices_of_aut
#print axioms GlnChallenge.Draft.Rational.orderedCentral
#print axioms GlnChallenge.Draft.Rational.centralAgreement
