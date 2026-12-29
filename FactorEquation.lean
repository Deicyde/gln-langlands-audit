module
public import MonicDivisor
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Scalar products of monic polynomial families

The ring of operators on a generalized eigenspace can have nilpotents.
Separate polynomial coefficients with complex linear functionals instead
of assuming that ring is a domain.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem scalar_ext (p q : A[X])
    (h : ∀ x : ℂ, p.eval (algebraMap ℂ A x) = q.eval (algebraMap ℂ A x)) : p = q := by
  let f := p - q
  have hf (x : ℂ) : f.eval (algebraMap ℂ A x) = 0 := by rw [show f = p-q from rfl,eval_sub,h,sub_self]
  apply sub_eq_zero.mp
  ext i
  rw [coeff_zero]
  by_contra hn
  obtain ⟨L,hL,_⟩ := Submodule.exists_le_ker_of_notMem
    (show f.coeff i ∉ (⊥ : Submodule ℂ A) from hn)
  let t : ℂ[X] := f.sum fun j a => monomial j (L a)
  have ht : t = 0 := by
    apply Polynomial.funext
    intro x
    have e := congrArg L (hf x)
    rw [eval_eq_sum,Polynomial.sum,map_sum,map_zero] at e
    simp only [t, Polynomial.sum,eval_finsetSum,eval_monomial,eval_zero]
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) e
    rw [← map_pow,mul_comm (f.coeff j),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have hi : t.coeff i = L (f.coeff i) := by
    unfold t
    rw [coeff_sum]
    simp only [Polynomial.sum,coeff_monomial,Finset.sum_ite_eq',mem_support_iff]
    exact ite_eq_left hn
  exact hL (hi.symm.trans (by rw [ht,coeff_zero]))

theorem shifted_dvd (p u : A[X]) (q : ℂ[X]) (a b : ℂ)
    (h : ∀ x : ℂ, p.eval (algebraMap ℂ A x) * u.eval (algebraMap ℂ A (x+a)) =
      algebraMap ℂ A (q.eval (x+b))) :
    p ∣ (q.comp (X + C b)).map (algebraMap ℂ A) := by
  refine ⟨u.comp (X + C (algebraMap ℂ A a)),scalar_ext _ _ fun x => ?_⟩
  rw [eval_map,eval₂_at_apply,eval_comp,eval_add,eval_X,eval_C,
    eval_mul,eval_comp,eval_add,eval_X,eval_C,← map_add]
  exact (h x).symm

lemma eval_algHom {B : Type} [CommRing B] [Algebra ℂ B]
    (f : B →ₐ[ℂ] A) (p : B[X]) (x : ℂ) :
    (p.map f).eval (algebraMap ℂ A x) = f (p.eval (algebraMap ℂ B x)) := by
  rw [eval_map,← f.commutes x]
  exact eval₂_at_apply f.toRingHom _

end GlnChallenge.Draft.JointCenter.System
end
end -- section

#print axioms GlnChallenge.Draft.JointCenter.System.shifted_dvd
