module
public import CenterGrowth
public import SplitGL
public import RationalPrime

/-!
# Analysis in the unique real component of the mixed space of ℚ

Smoothness and polynomial growth of an FC slice imply the corresponding
conditions in gln's real coordinates, with the base point of translation
arbitrary. Orthogonality also descends through the real projection.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational
open Matrix Matrix.GeneralLinearGroup NumberField
open scoped Classical Matrix.Norms.Frobenius NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

local notation "A" => mixedEmbedding.mixedSpace ℚ
local notation "G" => GL (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "H" => GL (Fin n) A

def evalMixed : A →+* ℝ where
  toFun x := x.1 ⟨default, Rat.isReal_infinitePlace⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma evalMixed_infty (x : A) :
    infty ((InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).symm x) = evalMixed x := by
  obtain ⟨y, rfl⟩ := (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).surjective x
  rw [RingEquiv.symm_apply_apply]
  rfl

abbrev mixedGL : H →* G := GeneralLinearGroup.map evalMixed

lemma mixedGL_orthogonal (k : H) (hk : k.val ∈ unitaryGroup (Fin n) A) :
    mixedGL k ∈ orthogonalSubgroup (Fin n) := by
  rw [mem_orthogonalSubgroup_iff_mul_transpose]
  have eq : evalMixed.mapMatrix (star k.val) = (mixedGL k).valᵀ := rfl
  change evalMixed.mapMatrix k.val * _ = _
  rw [← eq, ← map_mul, (Matrix.mem_unitaryGroup_iff.mp hk), map_one]

private def realMatrix (n : ℕ) : (Fin n → Fin n → A) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun X := evalMixed.mapMatrix (Matrix.of X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma smooth_mixed (φ : smoothGL (Fin n)) (g : G) :
    ∃ Φ : (Fin n → Fin n → A) → ℂ,
      ContDiffOn ℝ ∞ Φ {x | IsUnit (Matrix.of x).det} ∧
      ∀ h : H, φ.val (g * mixedGL h) = Φ h.val := by
  obtain ⟨F, hF, hv⟩ := φ.property
  refine ⟨fun X => F (g.val * realMatrix n X), ?_, fun h => (hv _).symm⟩
  have hs : ContDiff ℝ ∞ (realMatrix n) := (realMatrix n).toContinuousLinearMap.contDiff
  apply hF.comp (contDiff_const.mul hs).contDiffOn
  intro X hX
  exact (isUnit_coe g).mul (((Matrix.of X).isUnit_iff_isUnit_det.mpr hX).map
    evalMixed.mapMatrix)

lemma entry_bound {X : M} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, ‖X i j‖ ≤ c) :
    entrySup X ≤ c := by
  let b : ℝ≥0 := ⟨c, hc⟩
  refine NNReal.coe_le_coe.mpr (show (Finset.univ.sup fun i => Finset.univ.sup fun j => ‖X i j‖₊) ≤ b from ?_)
  exact Finset.sup_le fun i _ => Finset.sup_le fun j _ => NNReal.coe_le_coe.mp (h i j)

private lemma entry_product (g h : G) :
    entrySup (g.val * h.val) ≤ (n : ℝ) * gnorm g * gnorm h := by
  apply entry_bound (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (gnorm_nonneg _))
    (gnorm_nonneg _))
  intro i j
  rw [Matrix.mul_apply, Real.norm_eq_abs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have bound (k : Fin n) : |g.val i k * h.val k j| ≤ gnorm g * gnorm h := by
    rw [abs_mul]
    exact mul_le_mul ((le_entrySup _ _ _).trans (le_max_left _ _))
      ((le_entrySup _ _ _).trans (le_max_left _ _)) (abs_nonneg _) (gnorm_nonneg _)
  exact (Finset.sum_le_sum fun k _ => bound k).trans (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])

lemma gnorm_product (g h : G) :
    gnorm (g * h) ≤ (n : ℝ) * gnorm g * gnorm h := by
  apply max_le (entry_product g h)
  rw [_root_.mul_inv_rev]
  have e := entry_product h⁻¹ g⁻¹
  rw [gnorm_inv, gnorm_inv, mul_assoc, mul_comm (gnorm h) (gnorm g), ← mul_assoc] at e
  exact e

def mixedHeight (h : H) : ℝ :=
  1 + ∑ i, ∑ j, (‖h.val i j‖ + ‖h⁻¹.val i j‖)

lemma mixedHeight_nonneg (h : H) : 0 ≤ mixedHeight h := by
  unfold mixedHeight
  positivity

lemma norm_evalMixed (x : A) : ‖evalMixed x‖ ≤ ‖x‖ :=
  (norm_le_pi_norm x.1 ⟨default, Rat.isReal_infinitePlace⟩).trans (le_max_left _ ‖x.2‖)

lemma mixedGL_height (h : H) : gnorm (mixedGL h) ≤ mixedHeight h := by
  have hb (i j : Fin n) : ‖h.val i j‖ + ‖h⁻¹.val i j‖ ≤ mixedHeight h := by
    let B := fun i j => ‖h.val i j‖ + ‖h⁻¹.val i j‖
    have hb' (a b) : 0 ≤ B a b := add_nonneg (norm_nonneg _) (norm_nonneg _)
    exact (Finset.single_le_sum (f := B i) (fun j _ => hb' i j) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun a => ∑ b, B a b)
        (fun a _ => Finset.sum_nonneg fun b _ => hb' a b) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one))
  refine max_le (entry_bound (mixedHeight_nonneg h) fun i j => ?_)
    (entry_bound (mixedHeight_nonneg h) fun i j => ?_)
  · exact (norm_evalMixed (h.val i j)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hb i j))
  · exact (norm_evalMixed (h⁻¹.val i j)).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hb i j))

lemma growth_mixed {φ : G → ℂ} (hφ : IsSlowlyIncreasing φ) (g : G) :
    ∃ (C : ℝ) (N : ℕ), ∀ h : H, ‖φ (g * mixedGL h)‖ ≤ C * mixedHeight h ^ N := by
  obtain ⟨c, N, hc⟩ := hφ
  refine ⟨|c| * ((n : ℝ) * gnorm g) ^ N, N, fun h => ?_⟩
  have hle := (gnorm_product g (mixedGL h)).trans
    (mul_le_mul_of_nonneg_left (mixedGL_height h)
      (mul_nonneg (Nat.cast_nonneg _) (gnorm_nonneg _)))
  rw [mul_assoc, ← mul_pow]
  exact (hc _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (gnorm_nonneg _) hle _)
    (pow_nonneg (gnorm_nonneg _) _) (abs_nonneg _))

end GlnChallenge.Draft.Rational
end
end
#print axioms GlnChallenge.Draft.Rational.smooth_mixed
#print axioms GlnChallenge.Draft.Rational.growth_mixed
#print axioms GlnChallenge.Draft.Rational.mixedGL_orthogonal
