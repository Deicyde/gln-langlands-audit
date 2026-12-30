/- The central character varies polynomially along every polynomial
one-parameter family of highest weights. -/
module
public import Proof.HCCharacter

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC
open Polynomial Matrix.GeneralLinearGroup
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}
local notation "𝔤" => Matrix (Fin m) (Fin m) ℂ
local notation "𝒰" => universalEnveloping (Fin m)
local notation "𝒫" => VermaModel.P m

def Poly (f : ℂ → ℂ) : Prop := ∃ p : ℂ[X], ∀ t, f t = eval t p

namespace Poly
lemma const (c : ℂ) : Poly (fun _ => c) := ⟨C c, fun _ => (eval_C).symm⟩
lemma var : Poly (fun t => t) := ⟨X, fun _ => eval_X.symm⟩
lemma add {f g} (hf : Poly f) (hg : Poly g) : Poly (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, fun t => by simp only [hp, hq, eval_add]⟩
lemma sub {f g} (hf : Poly f) (hg : Poly g) : Poly (fun t => f t - g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q, fun t => by simp only [hp, hq, eval_sub]⟩
lemma mul {f g} (hf : Poly f) (hg : Poly g) : Poly (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, fun t => by simp only [hp, hq, eval_mul]⟩
lemma sum (f : Fin m → ℂ → ℂ) (h : ∀ i, Poly (f i)) : Poly (fun t => ∑ i, f i t) := by
  unfold Poly at h
  choose p hp using h
  exact ⟨∑ i, p i, fun t => by simp [hp, eval_finsetSum]⟩

lemma ext_nat {f g} (hf : Poly f) (hg : Poly g)
    (he : ∀ n : ℕ, f (n+1) = g (n+1)) (t : ℂ) : f t = g t := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have hinj : Function.Injective (fun n : ℕ => (n : ℂ) + 1) :=
    fun _ _ h => Nat.cast_injective (add_right_cancel h : (_ : ℂ) = _)
  have hh : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    exact ((hp _).symm.trans (he n)).trans (hq _)
  rw [hp, hq, hh]
end Poly

def PolyVec (v : ℂ → 𝒫) : Prop := ∀ ℓ : 𝒫 →ₗ[ℂ] ℂ, Poly fun t => ℓ (v t)

theorem poly_action {lam : ℂ → Fin m → ℂ} (h : ∀ i, Poly fun t => lam t i)
    (a : 𝒰) (v : ℂ → 𝒫) (hv : PolyVec v) : PolyVec (fun t => action (lam t) a (v t)) := by
  obtain ⟨u, rfl⟩ := (show Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ 𝔤)
    from RingCon.mkₐ_surjective _) a
  induction u using TensorAlgebra.induction generalizing v with
  | algebraMap c =>
    intro ℓ
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, smul_eq_mul]
    exact (Poly.const c).mul (hv ℓ)
  | «ι» A =>
    intro ℓ
    let B (i : Fin m) := VermaModel.wt (i.val+1) A - VermaModel.wt i.val A
    change Poly fun t => ℓ ((action (lam t)) (UniversalEnvelopingAlgebra.ι ℂ A) (v t))
    simp only [action, UniversalEnvelopingAlgebra.lift_ι_apply,
      show ∀ μ, VermaModel.rep μ A = VermaModel.act μ A from fun _ => rfl,
      VermaModel.act_apply, VermaModel.potential, Finset.sum_mul, smul_mul_assoc,
      map_add, map_sum, map_smul, smul_eq_mul]
    refine Poly.add (hv (ℓ.comp (VermaModel.D A).toLinearMap)) ?_
    apply Poly.sum
    intro i
    exact (h i).mul (hv (ℓ.comp (Algebra.lmul ℂ 𝒫 (B i))))
  | add x y hx hy =>
    intro ℓ
    simp only [map_add, LinearMap.add_apply]
    exact (hx v hv ℓ).add (hy v hv ℓ)
  | mul x y hx hy =>
    simp only [map_mul, Module.End.mul_apply]
    exact hx _ (hy v hv)

theorem poly_scalar {lam : ℂ → Fin m → ℂ} (h : ∀ i, Poly fun t => lam t i)
    (z : ↥(centerUniversalEnveloping (Fin m))) :
    Poly fun t => Character.character (lam t) z := by
  let ℓ : 𝒫 →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun _ : VermaModel.Idx m => 0)
  have h₁ : PolyVec (fun _ => (1 : 𝒫)) := fun ξ => Poly.const (ξ 1)
  have he : (fun t => Character.character (lam t) z) =
      (fun t => ℓ (highest (lam t) z.val)) := by
    funext t
    rw [Character.value_spec, map_smul, map_one, smul_eq_mul, mul_one]
    rfl
  rw [he]
  exact poly_action h z.val _ h₁ ℓ.toLinearMap

end GlnChallenge.Draft.HC
end
end
