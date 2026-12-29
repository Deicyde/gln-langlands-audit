/- For a central matrix the Hecke double coset consists of a single coset.
This identifies the last Hecke eigenvalue with the action of the finite
central translation, using the draft's own definitions. -/
module

public import FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.Eigenform

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix Matrix.GeneralLinearGroup
set_option autoImplicit false
set_option maxHeartbeats 1600000

section Hecke
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : Representation ℂ G V} {K : Subgroup G}
open Representation

/-- On a vector fixed by the entire group, the scalar is the number of cosets. -/
lemma constantHecke (hK : K.IsHeckePair) (g : G) (v : ρ.subgroupInvariants K)
    (hfix : ∀ a : G, ρ a v.val = v.val) :
    ∃ c : ℂ, ρ.heckeOperator K hK g v = c • v := by
  have htrans (x : G ⧸ K) : translateOn v x = v.val := by
    induction x using QuotientGroup.induction_on with
    | _ x => exact hfix x
  refine ⟨(hK.finite_image_mk g).toFinset.card, Subtype.ext ?_⟩
  simp [heckeOperator, htrans, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- The central double coset acts by the underlying group element. -/
lemma centralHecke (hK : K.IsHeckePair) (g : G) (hg : ∀ k : G, g * k = k * g)
    (v : ρ.subgroupInvariants K) :
    (ρ.heckeOperator K hK g v).val = ρ g v.val := by
  classical
  have hsingleton : (hK.finite_image_mk g).toFinset = {(QuotientGroup.mk g : G ⧸ K)} := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mul_singleton, Set.image_image,
      Set.mem_image, Finset.mem_singleton, SetLike.mem_coe]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [← hg k]
      exact QuotientGroup.mk_mul_of_mem _ hk
    · rintro rfl
      exact ⟨1, K.one_mem, by rw [one_mul]⟩
  simp only [heckeOperator, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_mk,
    hsingleton, Finset.sum_singleton, translateOn_mk]

end Hecke

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
variable {m : ℕ} {p : Nat.Primes} {f : automorphicForms (Fin m)} {a : Fin (m + 1) → ℂ}

/-- The constant automorphic form has a Hecke eigensystem at every prime. -/
theorem constantEigen (m : ℕ) : IsAutomorphicEigenform
    (⟨fun _ => 1, isAutomorphicForm_one (Fin m)⟩ : automorphicForms (Fin m)) := by
  refine ⟨∅, ?_⟩
  intro p _
  let f : automorphicForms (Fin m) := ⟨fun _ => 1, isAutomorphicForm_one (Fin m)⟩
  have hu : IsUnramifiedAt p f := isUnramifiedAt_iff.mpr fun _ _ => Subtype.ext rfl
  let v : (localRepresentation p).subgroupInvariants (integralSubgroup (Fin m) ℤ_[p] ℚ_[p]) :=
    ⟨f, hu⟩
  have hT (i : Fin (m + 1)) : ∃ c : ℂ, adelicHeckeT p i.val v = c • v := by
    unfold adelicHeckeT T sphericalHeckeOperator
    exact constantHecke _ _ _ (fun _ => Subtype.ext rfl)
  choose b hb using hT
  refine ⟨b, hu, ?_, hb⟩
  intro hzero
  have hf : f = 0 := congrArg Subtype.val hzero
  exact one_ne_zero (congrArg (fun u : automorphicForms (Fin m) => u.val (1, 1)) hf)

/-- The last Hecke operator translates by the scalar p at p. -/
theorem lastEigen (h : HasHeckeEigensystemAt p f a) :
    localRepresentation p (Matrix.GeneralLinearGroup.scalar (Fin m) (padicUnit p)) f =
      a (Fin.last m) • f := by
  obtain ⟨hu, he⟩ := h
  have hg : diagOn (padicUnit p) (initSeg m (Fin.last m).val) =
      Matrix.GeneralLinearGroup.scalar (Fin m) (padicUnit p) := by
    apply Units.ext
    rw [coe_diagOn, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    simp [initSeg]
  have ht := congrArg Subtype.val (he.eigen (Fin.last m))
  unfold T sphericalHeckeOperator at ht
  rw [hg, centralHecke _ _ (Matrix.GeneralLinearGroup.scalar_commute _)] at ht
  exact ht

/-- The last eigenvalue of the constant form is one. -/
theorem lastConstant (h : HasHeckeEigensystemAt p
    (⟨fun _ => 1, isAutomorphicForm_one (Fin m)⟩ : automorphicForms (Fin m)) a) :
    a (Fin.last m) = 1 := by
  have ht := congrArg (fun u : automorphicForms (Fin m) => u.val (1, 1)) (lastEigen h)
  change (1 : ℂ) = a (Fin.last m) * 1 at ht
  exact (ht.trans (mul_one _)).symm

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.constantEigen
#print axioms GlnChallenge.Draft.lastEigen
#print axioms GlnChallenge.Draft.lastConstant
