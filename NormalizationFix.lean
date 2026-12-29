/- Checks for the correction to the finite-place rule. -/
module
public import DraftStatement
public import Normalization

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix.GeneralLinearGroup
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {m p : ℕ}

private lemma sqrt_ne (hp : 0 < p) : (√(p : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hp)).ne'

/-- Applying the corrected root rule to the normalized Hecke scalars from
the gln specification recovers exactly the original analytic parameters. -/
theorem recover (hp : 0 < p) (α : Fin m → ℂ) :
    analyticRoots p (normalizedHecke p α) = Finset.univ.val.map α := by
  change (satakeParameters p (normalizedHecke p α)).map _ = _
  rw [satakeParameters_normalized, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => mul_div_cancel_left₀ _ (pow_ne_zero _ (sqrt_ne hp))

/-- The corrected root product in every rank is the central eigenvalue. -/
theorem analytic_product (hp : 0 < p) (a : Fin (m+1) → ℂ) (ha : a 0 = 1) :
    (analyticRoots p a).prod = a (Fin.last m) := by
  have he : ((√(p : ℝ) : ℂ) ^ (m - 1)) ^ m = (p : ℂ) ^ m.choose 2 := by
    have hr : (√(p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
      simp [← Complex.ofReal_pow, Real.sq_sqrt]
    have h := shift_exponent m (le_refl m)
    rw [Nat.sub_self, mul_zero, add_zero] at h
    rw [← pow_mul, ← h, pow_mul, hr]
  rw [analyticRoots, Multiset.prod_map_div, Multiset.map_const', Multiset.prod_replicate,
    Satake.card_satakeParameters ha, he]
  have e : (Satake.satakeParameters p a).prod = (p : ℂ) ^ m.choose 2 * a (Fin.last m) :=
    satakeParameters_prod p a ha
  simpa only [Multiset.map_id', e] using
    (mul_div_cancel_left₀ (a (Fin.last m)) (pow_ne_zero (m.choose 2)
      (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne')))

/-- The corrected symmetric square in rank three gives b₆ = a₃⁴.
For the constant input the forced central eigenvalue is now 1. -/
theorem correctedCentral (hp : 0 < p) (a : Fin (3+1) → ℂ) (b : Fin (6+1) → ℂ)
    (ha : a 0 = 1) (hb : b 0 = 1) (α : Fin 3 → ℂ)
    (hin : analyticRoots p a = Finset.univ.val.map α)
    (hout : analyticRoots p b = Satake.symPowTransferFamily 2 α) :
    b (Fin.last 6) = a (Fin.last 3) ^ 4 := by
  rw [← analytic_product hp b hb, ← analytic_product hp a ha, hin, hout]
  change (symPowTransferFamily 2 α).prod = _
  rw [symSq_three_prod, Finset.prod_map_val]
  simp [Fin.prod_univ_succ, mul_assoc]

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.recover
#print axioms GlnChallenge.Draft.correctedCentral
