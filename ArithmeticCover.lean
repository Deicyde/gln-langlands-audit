module
public import ScalarSystem
public import SiegelData

/-!
# From reduction modulo integral matrices to a weighted cover

Separate the geometric reduction problem from all automorphic data.
Only the determinant-normalized group enters the reduction hypothesis.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup Sampling
open scoped Classical Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E]
local notation "G" => GL (Fin n) ℝ
local notation "Z" => GL (Fin n) ℤ
local notation "V" => smoothGL (Fin n)
local notation "ιℤ" => GeneralLinearGroup.map (Int.castRingHom ℝ)

def Reduction (n : ℕ) : Prop :=
  ∃ (B H : Set (GL (Fin n) ℝ)) (b : ℝ), IsCompact B ∧ IsCompact H ∧
    ∀ y : GL (Fin n) ℝ, time y = 0 → ∃ γ : GL (Fin n) ℤ, ∃ u ∈ B, ∃ k ∈ H,
      ∃ a : Fin n → ℝ, u.val.BlockTriangular id ∧ (∑ i, a i) = 0 ∧
      (∀ i j, i < j → a j ≤ a i + b) ∧ y = ιℤ γ * (u * diagExp a * k)

lemma time_int (γ : Z) : time (ιℤ γ) = 0 := by
  have he : (ιℤ γ).val.det = Int.castRingHom ℝ (GeneralLinearGroup.det γ).val :=
    ((Int.castRingHom ℝ).map_det γ.val).symm
  rw [time,he]
  rcases Int.units_eq_one_or (GeneralLinearGroup.det γ) with h|h <;> rw [h] <;> simp

variable (F : E →ₗ[ℂ] (ι → smoothGL (Fin n)))

def shift (γ : Z) := fun e i (x : G) => (F e i).val (ιℤ γ * x)
def Arithmetic : Prop := (Set.range (shift F)).Finite

theorem representatives (ha : Arithmetic F) :
    ∃ P : Set (GL (Fin n) ℤ), P.Finite ∧
      ∀ γ : GL (Fin n) ℤ, ∃ δ ∈ P, shift F δ = shift F γ := by
  let T := Set.range (shift F)
  have : Finite T := ha.to_subtype
  choose δ hδ using fun t : T => t.property
  exact ⟨Set.range δ, Set.finite_range _, fun γ =>
    ⟨_,⟨⟨_,γ,rfl⟩,rfl⟩,hδ ⟨_,γ,rfl⟩⟩⟩

theorem cover [NeZero n] (hr : Reduction n) (ha : Arithmetic F)
    {c : ℂ} (hc : ∀ e i, lieDeriv 1 (F e i) = c • F e i) :
    ∃ P : Set (GL (Fin n) ℤ), P.Finite ∧ SiegelCover F (weight c) (ιℤ '' P) := by
  obtain ⟨P,hp,rep⟩ := representatives F ha
  obtain ⟨B,H,b,hB,hH,red⟩ := hr
  refine ⟨P,hp,B,H,b,hB,hH,?_⟩
  intro y
  let t := time y
  have ht : time (y * scale n (-t)) = 0 := by rw [time_mul,time_scale]; exact add_neg_cancel _
  obtain ⟨γ,u,hu,k,hk,a,htri,hsum,hb,he⟩ := red _ ht
  obtain ⟨δ,hδ,hrep⟩ := rep γ
  let z := u * diagExp a * k
  have hz : time (ιℤ δ * z) = 0 := by
    rw [he,time_mul,time_int,zero_add] at ht
    rw [time_mul,time_int,zero_add]
    exact ht
  refine ⟨_,⟨δ,hδ,rfl⟩,u,hu,k,hk,a,htri,hsum,hb,Complex.exp (c * ↑(-t)),
    norm_pos_iff.mpr (Complex.exp_ne_zero _),?_,?_⟩
  · change weight c (ιℤ δ * z) ≤ _
    rw [weight,hz, Complex.ofReal_zero,mul_zero,Complex.exp_zero,norm_one,max_self,
      Complex.ofReal_neg,mul_neg,Complex.exp_neg,norm_inv]
    exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Complex.exp_ne_zero (c * t)))).symm.le.trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  intro e i h
  change (F e i).val (ιℤ δ * z * h) = _
  rw [mul_assoc]
  refine (congrFun (congrFun (congrFun hrep e) i) (z*h)).trans ?_
  change (F e i).val (ιℤ γ * (z*h)) = _
  rw [← mul_assoc, show ιℤ γ * z = _ from he.symm,mul_assoc,commute_scale,← mul_assoc]
  exact character (hc e i) _ _

end GlnChallenge.Draft.JointCenter.System
end
end -- section
#print axioms GlnChallenge.Draft.JointCenter.System.cover
