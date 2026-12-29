module
public import DerivativeGrowth

/-!
# A sufficient local estimate on the real group alone

All finite adelic data can be dropped from the remaining analytic estimate.
A uniform bound for a first derivative at the centre of a translated bounded
set, in terms of a bound for the function there, implies moderate growth.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter
open Matrix Matrix.GeneralLinearGroup AutomorphicForm
open scoped IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "H" => GL (Fin n) 𝔸ᶠ[ℤ, ℚ]
local notation "G" => GL (Fin n) ℝ

/-- The restricted family of right translates on any individual real slice
lies in a linear image of the finite-dimensional global orbit. -/
lemma slice_compact_finite (f : automorphicForms (Fin n)) (x : H) :
    IsKFinite (orthogonalSubgroup (Fin n)) ℂ (archSlices f x).val := by
  let K := (⊥ : Subgroup H).prod (orthogonalSubgroup (Fin n))
  let V := rightTranslateSpan K ℂ f.val
  let T := LinearMap.funLeft ℂ ℂ (fun y : G => (x,y))
  have : FiniteDimensional ℂ V := f.property.kFinite
  apply Submodule.finiteDimensional_of_le (S₂ := V.map T)
  apply Submodule.span_le.mpr
  apply Set.range_subset_iff.mpr
  intro k
  let t : K := ⟨(1,k.val), Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _,k.property⟩⟩
  refine ⟨fun z => f.val (z * t.val), Submodule.subset_span ⟨t, rfl⟩, ?_⟩
  funext y
  change f.val (x * 1, y * k.val) = f.val (x, y * k.val)
  rw [mul_one]

lemma slice_center_finite (f : automorphicForms (Fin n)) (x : H) :
    IsZFinite ℂ (Center n) (archSlices f x) := by
  obtain ⟨I, hI, hann⟩ := (show IsZFinite ℂ (Center n) (archSlices f) from f.property.zFinite)
  exact ⟨I, hI, fun z hz => congrFun (hann z hz) x⟩

/-- A local estimate on GL(n,ℝ) for K-finite, Z-finite smooth functions.
The constants may depend on the function and the derivative direction. -/
def LocalEstimate : Prop :=
  ∀ (n : ℕ) [NeZero n] (φ : smoothGL (Fin n)),
    IsKFinite (orthogonalSubgroup (Fin n)) ℂ φ.val → IsZFinite ℂ (Center n) φ →
    ∀ X : Matrix (Fin n) (Fin n) ℝ, ∃ (C D : ℝ), 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (y : GL (Fin n) ℝ) (B : ℝ), 0 ≤ B →
        (∀ h : GL (Fin n) ℝ, gnorm h ≤ D → ‖φ.val (y * h)‖ ≤ B) →
        ‖(lieDeriv X φ).val y‖ ≤ C * B

lemma firstGrowth_of_local (he : LocalEstimate) : FirstGrowth := by
  intro n _ f X x
  obtain ⟨C, D, hc, hd, hb⟩ := he n (archSlices f x)
    (slice_compact_finite f x) (slice_center_finite f x) X
  obtain ⟨c, r, hg⟩ := f.property.slowlyIncreasing x
  let d := (n : ℝ) * D
  have hd' : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) hd
  refine ⟨C * (|c| * d ^ r), r, fun y => ?_⟩
  rw [mul_assoc C, mul_assoc |c|, ← mul_pow]
  apply hb
  · exact mul_nonneg (abs_nonneg _) (pow_nonneg (mul_nonneg hd' (gnorm_nonneg _)) _)
  intro h hh
  have hbound : gnorm (y * h) ≤ d * gnorm y := by
    apply (Rational.gnorm_product y h).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
      (gnorm_nonneg y)
  exact (hg _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (gnorm_nonneg _) hbound _)
    (pow_nonneg (gnorm_nonneg _) _) (abs_nonneg _))

end GlnChallenge.Draft.JointCenter
end
end
#print axioms GlnChallenge.Draft.JointCenter.firstGrowth_of_local
