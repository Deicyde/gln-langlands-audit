module
public import FiniteAdeles

/-!
# Rational ideles at finite places

A single positive rational scalar clears all valuations of a finite
idele simultaneously. This is the rank-one class number calculation.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter IsDedekindDomain Rat.HeightOneSpectrum
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]

private theorem unit_norm (a b : AF) (hab : a * b = 1) (p : Nat.Primes) :
    ‖project (𝓞 ℚ) p a‖ * ‖project (𝓞 ℚ) p b‖ = 1 := by
  rw [← norm_mul,← map_mul,hab,map_one,norm_one]

private theorem norm_eventually (a b : AF) (hab : a * b = 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ‖project (𝓞 ℚ) p a‖ = 1 := by
  filter_upwards [integral (𝓞 ℚ) a,integral (𝓞 ℚ) b] with p ha hb
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine le_antisymm (by rw [hx]; exact x.property) ?_
  rw [← unit_norm a b hab p]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [hy];exact y.property)

private theorem clear (a b : AF) (hab : a * b = 1) :
    ∃ r : ℚ, 0 < r ∧ ∀ p : Nat.Primes, ‖(r : ℚ_[p])‖ * ‖project (𝓞 ℚ) p a‖ = 1 := by
  let S := (eventually_cofinite.mp (norm_eventually a b hab)).toFinset
  let e (p : Nat.Primes) := -(project (𝓞 ℚ) p a).valuation
  refine ⟨∏ q ∈ S, (q.val : ℚ) ^ (e q),Finset.prod_pos (fun q _ => zpow_pos (by exact_mod_cast q.2.pos) _),?_⟩
  intro p
  have hn : project (𝓞 ℚ) p a ≠ 0 := by
    intro h
    have hh := unit_norm a b hab p
    simp [h] at hh
  simp only [Rat.cast_prod,Rat.cast_zpow,Rat.cast_natCast,norm_prod]
  have off (q : Nat.Primes) (_ : q ∈ S) (hne : q ≠ p) : ‖(q.val : ℚ_[p]) ^ (e q)‖ = 1 := by
    rw [norm_zpow, Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes p.2 q.2).mpr (fun h => hne (Subtype.ext h.symm))),one_zpow]
  by_cases h : p ∈ S
  · rw [Finset.prod_eq_single_of_mem p h off,Padic.norm_p_zpow,Padic.norm_eq_zpow_neg_valuation hn]
    unfold e
    rw [zpow_neg,inv_mul_cancel₀]
    exact ne_of_gt (zpow_pos (by exact_mod_cast p.2.pos) _)
  · have eq : ‖project (𝓞 ℚ) p a‖ = 1 := by
      by_contra h'
      exact h ((Set.Finite.mem_toFinset _).mpr h')
    rw [Finset.prod_eq_one (fun q hq => off q hq (fun e => h (e ▸ hq))),eq,mul_one]

theorem integral_of_norm (a : AF) (h : ∀ p : Nat.Primes, ‖project (𝓞 ℚ) p a‖ = 1)
    (v : HeightOneSpectrum (𝓞 ℚ)) : a v ∈ v.adicCompletionIntegers ℚ := by
  obtain ⟨p,rfl⟩ := (primesEquiv (R := 𝓞 ℚ)).symm.surjective v
  let x : ℤ_[p] := ⟨project (𝓞 ℚ) p a, (h p).le⟩
  have e : a ((primesEquiv (R := 𝓞 ℚ)).symm p) = Padic.adicCompletionEquiv (𝓞 ℚ) p (x : ℚ_[p]) :=
    ((Padic.adicCompletionEquiv (𝓞 ℚ) p).apply_symm_apply _).symm
  rw [e,← PadicInt.coe_adicCompletionIntegersEquiv_apply]
  exact (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p x).property

theorem rational_rescale (a b : AF) (hab : a * b = 1) :
    ∃ r : ℚ, 0 < r ∧ ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (algebraMap ℚ AF r * a) v ∈ v.adicCompletionIntegers ℚ ∧
      (b * algebraMap ℚ AF r⁻¹) v ∈ v.adicCompletionIntegers ℚ := by
  obtain ⟨r,hr,h⟩ := clear a b hab
  have h₁ (p : Nat.Primes) : ‖project (𝓞 ℚ) p (algebraMap ℚ AF r * a)‖ = 1 := by
    have er : project (𝓞 ℚ) p (algebraMap ℚ AF r) = (r : ℚ_[p]) :=
      DFunLike.congr_fun (RingHom.ext_rat ((project (𝓞 ℚ) p).comp (algebraMap ℚ AF))
        (Rat.castHom ℚ_[p])) r
    rw [map_mul,norm_mul,er,h]
  refine ⟨r,hr,fun v => ⟨integral_of_norm _ h₁ v,integral_of_norm _ (fun p => ?_) v⟩⟩
  have hh := unit_norm (algebraMap ℚ AF r * a) (b * algebraMap ℚ AF r⁻¹) (by
    rw [← mul_assoc,mul_assoc _ a b,hab,mul_one,← map_mul,mul_inv_cancel₀ hr.ne',map_one]) p
  rwa [h₁,one_mul] at hh

end GlnChallenge.Draft.Rational
end
end
#print axioms GlnChallenge.Draft.Rational.rational_rescale
