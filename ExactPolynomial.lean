import ExactOperators

/-! # Extending scalar equations through zeros of the Capelli polynomial -/
noncomputable section
namespace GlnChallenge.Draft.Rational.Operators
open Matrix Matrix.GeneralLinearGroup AutomorphicForm Filter
open RamanujanSelberg (G capelli)
open KTypes (Space)
open JointCenter System Smooth
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

open Polynomial
def Poly (f : ℂ → ℂ) := ∃ p : Polynomial ℂ, ∀ t : ℂ, p.eval t = f t

theorem Poly.mul {f g : ℂ → ℂ} (hf : Poly f) (hg : Poly g) : Poly (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun t => by rw [eval_mul,hp,hq]⟩

theorem Poly.const (a : ℂ) : Poly (fun _ => a) := ⟨C a,fun _ => eval_C⟩

theorem Poly.extend {f g : ℂ → ℂ} (hf : Poly f) (hg : Poly g)
    (e : f =ᶠ[cofinite] g) (t : ℂ) : f t = g t := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply frequently_cofinite_iff_infinite.mp
    apply Eventually.frequently
    filter_upwards [e] with x h
    exact (hp x).trans (h.trans (hq x).symm)
  rw [← hp,← hq,he]

theorem poly (f : Space n) (x : G ℚ n) (a : ℂ) :
    Poly (fun t => central n (t + a) f x) := by
  let Y := (ev (groupEquiv n)).leftInverse f
  let L : detAlg n →ₗ[ℂ] ℂ := (LinearMap.proj x).comp ((ev (groupEquiv n)).comp
    ((LinearMap.toSpanSingleton (detAlg n) (Slices n) Y).restrictScalars ℂ))
  let p := detPolynomial n
  let P := p.sum fun j b => monomial j (L b)
  refine ⟨P.comp (X + C a),fun t => ?_⟩
  have e : CentralOrbit.gen n (t+a) = detCenter n (t+a) :=
    Subtype.ext (capelli_eq_det _ _)
  rw [eval_comp,eval_add,eval_X,eval_C]
  change P.eval (t+a) = ev (groupEquiv n) (CentralOrbit.gen n (t+a) • Y) x
  rw [e]
  change _ = L (detGenerator n (t+a))
  conv => rhs; rw [← detPolynomial_eval,eval_eq_sum,Polynomial.sum,map_sum]
  simp only [P,p,Polynomial.sum,eval_finsetSum,eval_monomial]
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_pow,mul_comm ((detPolynomial n).coeff j),← Algebra.smul_def,
    map_smul,smul_eq_mul,mul_comm]

def weights (α : Multiset ℂ) (t : ℂ) : ℂ := (α.map (t + ·)).prod

theorem weights_poly (α : Multiset ℂ) : Poly (weights α) := by
  induction α using Multiset.induction_on with
  | empty => unfold weights; simpa using Poly.const 1
  | @cons x α ih =>
    have h : Poly (fun t => t + x) := ⟨X + C x,by simp⟩
    unfold weights at *
    simpa only [Multiset.map_cons,Multiset.prod_cons] using h.mul ih

theorem weights_ne (α : Multiset ℂ) : ∀ᶠ t in cofinite, weights α t ≠ 0 := by
  induction α using Multiset.induction_on with
  | empty => simp [weights]
  | @cons x α ih =>
    filter_upwards [ih,eventually_cofinite_ne (-x)] with t ht h
    rw [weights,Multiset.map_cons,Multiset.prod_cons]
    exact mul_ne_zero (fun e => h (eq_neg_of_add_eq_zero_left e)) ht

theorem line {f : Space n} (hf : f ≠ 0) {a : ℂ}
    (he : ∀ᶠ t in cofinite, ∃ u : ℂ, central n (t+a) f = u • f) :
    ∃ χ : ℂ → ℂ, Poly χ ∧ ∀ t, central n (t+a) f = χ t • f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  let χ := fun t => central n (t+a) f x * (f x)⁻¹
  have hp : Poly χ := (poly f x a).mul (Poly.const _)
  refine ⟨χ,hp,fun t => funext fun y => (poly f y a).extend (hp.mul (Poly.const (f y))) ?_ t⟩
  filter_upwards [he] with v hv
  obtain ⟨u,hu⟩ := hv
  simp only [χ,hu,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_right₀ (show f x ≠ 0 from hx)]

theorem product {r s : ℕ} {f : Space r} {g : Space s} {a b : ℂ} {α : Multiset ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (he : ∀ t, weights α t ≠ 0 → ∃ l m : ℂ,
      central r (t+a) f = l • f ∧ central s (t+b) g = m • g ∧ l*m = weights α t) :
    ∃ χ ψ : ℂ → ℂ, (∀ u, central r u f = χ u • f) ∧
      (∀ u, central s u g = ψ u • g) ∧ ∀ t, χ (t+a) * ψ (t+b) = weights α t := by
  obtain ⟨χ,hχ,hf'⟩ := line hf (a := a) (by
    filter_upwards [weights_ne α] with t ht
    obtain ⟨l,m,hl,_⟩ := he t ht
    exact ⟨l,hl⟩)
  obtain ⟨ψ,hψ,hg'⟩ := line hg (a := b) (by
    filter_upwards [weights_ne α] with t ht
    obtain ⟨l,m,_,hm,_⟩ := he t ht
    exact ⟨m,hm⟩)
  refine ⟨fun u => χ (u-a),fun u => ψ (u-b),fun u => by simpa using hf' (u-a),
    fun u => by simpa using hg' (u-b),?_⟩
  simp only [add_sub_cancel_right]
  apply (hχ.mul hψ).extend (weights_poly α)
  filter_upwards [weights_ne α] with t ht
  obtain ⟨l,m,hl,hm,e⟩ := he t ht
  rw [smul_left_injective ℂ hf ((hf' t).symm.trans hl),
    smul_left_injective ℂ hg ((hg' t).symm.trans hm),e]

end GlnChallenge.Draft.Rational.Operators
end
#print axioms GlnChallenge.Draft.Rational.Operators.product
