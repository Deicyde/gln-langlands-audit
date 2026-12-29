/- Finite dictionary. In rank n the arithmetic root polynomial determines
every Hecke scalar. This proof works with multisets, even at repeated roots. -/
module
public import NormalizationFix
public import CorrectedReduction

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix.GeneralLinearGroup Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

def eigenvalues (n p : ℕ) (s : Multiset ℂ) (j : Fin (n + 1)) : ℂ :=
  (√(p : ℝ) : ℂ) ^ (j.val * (n - j.val)) * s.esymm j.val

private lemma coeff_hecke (p : ℕ) (a : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    (Satake.heckePolynomial p a).coeff (n - j.val) =
        (-1) ^ j.val * (p : ℂ) ^ j.val.choose 2 * a j := by
  rw [Satake.heckePolynomial, finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [coeff_C_mul_X_pow]; simp
  · intro i _ hij
    have h : n - i.val ≠ n - j.val := by omega
    rw [coeff_C_mul_X_pow]; simp [Ne.symm h]

theorem roots_injective {p : ℕ} (hp : 0 < p) {a b : Fin (n+1) → ℂ}
    (ha : a 0 = 1) (hb : b 0 = 1) (he : analyticRoots p a = analyticRoots p b) :
    a = b := by
  let c : ℂ := (√(p : ℝ) : ℂ) ^ (n-1)
  have hc : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by exact_mod_cast hp)).ne')
  have restore (d : Fin (n+1) → ℂ) :
      (analyticRoots p d).map (· * c) = (Satake.heckePolynomial p d).roots := by
    rw [analyticRoots, Multiset.map_map]
    change ((Satake.heckePolynomial p d).roots.map fun x => x / c * c) = _
    simp [hc]
  have hh := (restore a).symm.trans ((congrArg (Multiset.map (· * c)) he).trans (restore b))
  have eq : Satake.heckePolynomial p a = Satake.heckePolynomial p b := by
    rw [(IsAlgClosed.splits (Satake.heckePolynomial p a)).eq_prod_roots_of_monic
          (Satake.monic_heckePolynomial ha),
        (IsAlgClosed.splits (Satake.heckePolynomial p b)).eq_prod_roots_of_monic
          (Satake.monic_heckePolynomial hb), hh]
  funext j
  have h := congrArg (fun P : ℂ[X] => P.coeff (n-j.val)) eq
  simp only [coeff_hecke] at h
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne'))) h

theorem roots_eigenvalues {p : ℕ} (hp : 0 < p) {s : Multiset ℂ} (hs : s.card = n) :
    analyticRoots p (eigenvalues n p s) = s := by
  have hl : s.toList.length = n := by simpa only [Multiset.length_toList] using hs
  obtain ⟨α, hα⟩ : ∃ α : Fin n → ℂ, Finset.univ.val.map α = s := by
    rw [← hl]
    exact ⟨s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  have he : eigenvalues n p s = normalizedHecke p α := by
    funext j
    rw [eigenvalues, ← hα, Finset.esymm_map_val]
    rfl
  rw [he, recover hp, hα]

theorem analyticRoots_eq_iff {p : ℕ} (hp : 0 < p) {a : Fin (n+1) → ℂ}
    (ha : a 0 = 1) (s : Multiset ℂ) :
    analyticRoots p a = s ↔ s.card = n ∧ a = eigenvalues n p s := by
  constructor
  · intro e
    have hc : s.card = n := by
      rw [← e, analyticRoots, Multiset.card_map, Satake.card_satakeParameters ha]
    exact ⟨hc, roots_injective hp ha (by simp [eigenvalues])
      (e.trans (roots_eigenvalues hp hc).symm)⟩
  · rintro ⟨hc, rfl⟩
    exact roots_eigenvalues hp hc

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.analyticRoots_eq_iff
