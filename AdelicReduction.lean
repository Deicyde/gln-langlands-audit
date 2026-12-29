module
public import RationalUnits
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Rational reduction of a finite adelic matrix

We first clear all entry denominators at once. A positive integer N
clearing the inverse determinant then bounds the remaining bad primes.
At each bad prime p a dependence between rows modulo p gives a rational
row operation of determinant 1/p. This preserves integrality everywhere
and replaces N by N/p. At termination the integral matrix has an integral
inverse. No hypothesis on the rank is needed.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix IsDedekindDomain Rat.HeightOneSpectrum
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Reduction
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "P" => project (𝓞 ℚ)
local notation "D" => GeneralLinearGroup.map (algebraMap ℚ AF)
variable {n : ℕ}

private lemma nat_bound (p : Nat.Primes) (a : ℕ) : ‖(a : ℚ_[p])‖ ≤ 1 := by
  simpa only [PadicInt.coe_natCast] using (a : ℤ_[p]).property

private lemma norm_dvd (p : Nat.Primes) (a b : ℕ) (h : a ∣ b) :
    ‖(b : ℚ_[p])‖ ≤ ‖(a : ℚ_[p])‖ := by
  obtain ⟨c,rfl⟩ := h
  rw [Nat.cast_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (nat_bound p _)

/-- A common rational denominator at every finite place. -/
private lemma denominator (x : AF) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : Nat.Primes, ‖(d : ℚ_[p])‖ * ‖P p x‖ ≤ 1 := by
  have aux (p : Nat.Primes) : ∃ d : ℕ, 0 < d ∧ ‖(d : ℚ_[p])‖ * ‖P p x‖ ≤ 1 := by
    obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt (p := p.val)
      (show 0 < (‖P p x‖+1)⁻¹ by positivity)
    refine ⟨p.val ^ k,pow_pos p.2.pos _,?_⟩
    rw [Nat.cast_pow, Padic.norm_p_pow]
    apply le_trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
    exact (inv_mul_le_iff₀ (by positivity : 0 < ‖P p x‖+1)).mpr (by simp)
  choose d hd h using aux
  let S := (eventually_cofinite.mp (integral (𝓞 ℚ) x)).toFinset
  refine ⟨∏ p ∈ S, d p, Finset.prod_pos fun i _ => hd i, fun p => ?_⟩
  by_cases hp : p ∈ S
  · exact le_trans (mul_le_mul_of_nonneg_right
      (norm_dvd p _ _ (Finset.dvd_prod_of_mem d hp)) (norm_nonneg _)) (h p)
  · obtain ⟨y,hy⟩ : ∃ y : ℤ_[p], P p x = (y : ℚ_[p]) := by
      by_contra he
      exact hp ((Set.Finite.mem_toFinset _).mpr he)
    rw [hy]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (nat_bound p _)) y.property

private def loc (g : GL (Fin n) AF) (p : Nat.Primes) :
    Matrix (Fin n) (Fin n) ℚ_[p] := (P p).mapMatrix g.val

private def good (g : GL (Fin n) AF) : Prop :=
  ∀ p : Nat.Primes, ∀ i j, ‖loc g p i j‖ ≤ 1

private lemma proj_rat (p : Nat.Primes) (r : ℚ) :
    P p (algebraMap ℚ AF r) = (r : ℚ_[p]) :=
  DFunLike.congr_fun (RingHom.ext_rat ((P p).comp (algebraMap ℚ AF))
    (Rat.castHom ℚ_[p])) r

private lemma loc_mul (g : GL (Fin n) AF) (γ : GL (Fin n) ℚ) (p : Nat.Primes) :
    loc (D γ * g) p = (Rat.castHom ℚ_[p]).mapMatrix γ.val * loc g p := by
  unfold loc
  rw [Units.val_mul,map_mul]
  congr 1
  apply Matrix.ext
  intro i j
  exact proj_rat _ _

private lemma clear (g : GL (Fin n) AF) : ∃ γ : GL (Fin n) ℚ, good (D γ * g) := by
  choose d hd h using fun z : Fin n × Fin n => denominator (g.val z.1 z.2)
  let N := ∏ z, d z
  have hn : 0 < N := Finset.prod_pos fun i _ => hd i
  let γ : GL (Fin n) ℚ := Units.map (Matrix.scalar (Fin n)).toMonoidHom
    (Units.mk0 (N : ℚ) (by positivity))
  refine ⟨γ, fun p i j => ?_⟩
  rw [loc_mul]
  have e : (Rat.castHom ℚ_[p]).mapMatrix γ.val = Matrix.diagonal (fun _ => (N : ℚ_[p])) := by
    apply Matrix.ext
    intro i j
    change ((Matrix.diagonal (fun _ : Fin n => (N : ℚ)) i j : ℚ) : ℚ_[p]) = _
    by_cases he : i = j <;> simp [he]
  rw [e,Matrix.diagonal_mul,norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_right
    (norm_dvd p _ N (Finset.dvd_prod_of_mem d (Finset.mem_univ (i,j)))) (norm_nonneg _))
    (h (i,j) p)

/-- Singular reduction supplies an integral row combination divisible by p.
Its coefficient at the pivot is exactly one as an integer. -/
private lemma kernel (p : Nat.Primes) (A : Matrix (Fin n) (Fin n) ℤ_[p])
    (h : ¬IsUnit A.det) :
    ∃ (i : Fin n) (a : Fin n → ℕ), a i = 1 ∧
      ∀ j, (p.val : ℤ_[p]) ∣ ∑ k, (a k : ℤ_[p]) * A k j := by
  let f := (PadicInt.toZMod : ℤ_[p] →+* ZMod p.val)
  have hz (x : ℤ_[p]) : f x = 0 ↔ (p.val : ℤ_[p]) ∣ x := by
    rw [← RingHom.mem_ker]
    unfold f
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have he : (f.mapMatrix A).det = 0 := by
    rw [← RingHom.map_det, hz, ← PadicInt.norm_lt_one_iff_dvd]
    exact PadicInt.not_isUnit_iff.mp h
  obtain ⟨v,hv,hv'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr he
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let u := (v i)⁻¹ • v
  have hu : u i = 1 := inv_mul_cancel₀ hi
  have h1 : Fact (1 < p.val) := ⟨p.2.one_lt⟩
  refine ⟨i, fun k => (u k).val, by change (u i).val = 1; rw [hu,ZMod.val_one], fun j => ?_⟩
  rw [← hz]
  have hx : u ᵥ* f.mapMatrix A = 0 := by
    unfold u
    rw [Matrix.smul_vecMul,hv',smul_zero]
  simpa only [map_sum,map_mul,map_natCast,ZMod.natCast_zmod_val,Matrix.vecMul_apply,
    dotProduct,Matrix.col_apply,RingHom.mapMatrix_apply,Matrix.map_apply,Pi.zero_apply]
    using congrFun hx j

private lemma pivot (p : Nat.Primes) (i : Fin n) (a : Fin n → ℕ) (ha : a i = 1) :
    ∃ γ : GL (Fin n) ℚ, γ.val.det = (p.val : ℚ)⁻¹ ∧
      γ.val = (1 : Matrix (Fin n) (Fin n) ℚ).updateRow i
        ((p.val : ℚ)⁻¹ • (fun k => (a k : ℚ))) := by
  let A : Matrix (Fin n) (Fin n) ℚ := 1
  let v := fun k => (a k : ℚ)
  have e : (A.updateRow i ((p.val : ℚ)⁻¹ • v)).det = (p.val : ℚ)⁻¹ := by
    have h : v = ∑ j, v j • A j := (Matrix.vecMul_one v).symm.trans (Matrix.vecMul_eq_sum v A)
    rw [Matrix.det_updateRow_smul, h, Matrix.det_updateRow_sum]
    simp [v,ha,A]
  have hp : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ (ne_of_eq_of_ne e (inv_ne_zero hp)),e,rfl⟩

private lemma acted (γ : GL (Fin n) ℚ) (p : Nat.Primes) (i : Fin n) (a : Fin n → ℕ)
    (hγ : γ.val = (1 : Matrix (Fin n) (Fin n) ℚ).updateRow i
        ((p.val : ℚ)⁻¹ • (fun k => (a k : ℚ)))) (q : Nat.Primes)
    (B : Matrix (Fin n) (Fin n) ℚ_[q]) :
    (Rat.castHom ℚ_[q]).mapMatrix γ.val * B = B.updateRow i
      ((p.val : ℚ_[q])⁻¹ • ((fun k => (a k : ℚ_[q])) ᵥ* B)) := by
  rw [hγ,RingHom.mapMatrix_apply,Matrix.map_updateRow,← RingHom.mapMatrix_apply,
    map_one,Matrix.updateRow_mul,Matrix.one_mul,← Matrix.smul_vecMul]
  congr 2
  funext k
  simp [Function.comp_apply]

private def liftInt (g : GL (Fin n) AF) (h : good g) (p : Nat.Primes) :
    Matrix (Fin n) (Fin n) ℤ_[p] :=
  Matrix.of fun i j => ⟨loc g p i j, h p i j⟩

private lemma lift_det (g : GL (Fin n) AF) (h : good g) (p : Nat.Primes) :
    ‖(liftInt g h p).det‖ = ‖(loc g p).det‖ := by
  rw [PadicInt.norm_def, ← PadicInt.algebraMap_apply,RingHom.map_det]
  rfl

private lemma replace (g : GL (Fin n) AF) (h : good g) (p : Nat.Primes)
    (a : Fin n → ℕ) (ha : ∀ j, (p.val : ℤ_[p]) ∣
      ∑ k, (a k : ℤ_[p]) * liftInt g h p k j) (q : Nat.Primes) (j : Fin n) :
    ‖((p.val : ℚ_[q])⁻¹ • ((fun k => (a k : ℚ_[q])) ᵥ* loc g q)) j‖ ≤ 1 := by
  let y : ℤ_[q] := ∑ k, (a k : ℤ_[q]) * liftInt g h q k j
  have hy : ((fun k => (a k : ℚ_[q])) ᵥ* loc g q) j = (y : ℚ_[q]) := by
    simp only [y,Matrix.vecMul_apply, dotProduct,Matrix.col_apply,
      PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_natCast]
    rfl
  rw [Pi.smul_apply,hy,smul_eq_mul]
  by_cases hq : q = p
  · subst q
    obtain ⟨x,hx⟩ := ha j
    change y = _ at hx
    rw [hx,PadicInt.coe_mul,PadicInt.coe_natCast,inv_mul_cancel_left₀]
    · exact x.property
    · exact_mod_cast p.2.ne_zero
  · rw [norm_mul,norm_inv,Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes q.2 p.2).mpr (fun h => hq (Subtype.ext h))),inv_one,one_mul]
    exact y.property

/-- One rational elementary row operation lowers the determinant by p
while preserving integrality at every prime. -/
private lemma improve (g : GL (Fin n) AF) (h : good g) (p : Nat.Primes)
    (hp : ‖(loc g p).det‖ < 1) :
    ∃ γ : GL (Fin n) ℚ, good (D γ * g) ∧
      ∀ q : Nat.Primes, (loc (D γ * g) q).det =
        (p.val : ℚ_[q])⁻¹ * (loc g q).det := by
  have hs : ¬ IsUnit (liftInt g h p).det :=
    PadicInt.not_isUnit_iff.mpr ((lift_det g h p).trans_lt hp)
  obtain ⟨i,a,ha,hd⟩ := kernel p _ hs
  obtain ⟨γ,hdet,hγ⟩ := pivot p i a ha
  refine ⟨γ, fun q r j => ?_, fun q => ?_⟩
  · rw [loc_mul, acted γ p i a hγ q,Matrix.updateRow_apply]
    split
    · exact replace g h p a hd q j
    · exact h q r j
  · rw [loc_mul, Matrix.det_mul,← RingHom.map_det,hdet]
    simp

/-- The inverse determinant bound strictly decreases after each row operation. -/
private lemma descent (N : ℕ) (hN : 0 < N) (g : GL (Fin n) AF) (h : good g)
    (bound : ∀ p : Nat.Primes, ‖(N : ℚ_[p])‖ ≤ ‖(loc g p).det‖) :
    ∃ γ : GL (Fin n) ℚ, good (D γ * g) ∧ ∀ p : Nat.Primes, 1 ≤ ‖(loc (D γ * g) p).det‖ := by
  induction N using Nat.strong_induction_on generalizing g with
  | h N ih =>
    by_cases hu : ∀ p : Nat.Primes, 1 ≤ ‖(loc g p).det‖
    · exact ⟨1,by rw [map_one,one_mul]; exact ⟨h,hu⟩⟩
    push Not at hu
    obtain ⟨p,hp⟩ := hu
    obtain ⟨γ,hg,hdet⟩ := improve g h p hp
    have hd : p.val ∣ N := Padic.norm_natCast_lt_one_iff.mp ((bound p).trans_lt hp)
    obtain ⟨m,hm⟩ := hd
    have hm0 : 0 < m := (Nat.mul_pos_iff_of_pos_left p.2.pos).mp (hm ▸ hN)
    have hmN : m < N := hm.symm ▸ lt_mul_of_one_lt_left hm0 p.2.one_lt
    have hb (q : Nat.Primes) : ‖(m : ℚ_[q])‖ ≤ ‖(loc (D γ * g) q).det‖ := by
      rw [hdet,norm_mul,norm_inv]
      have hpq : (p.val : ℚ_[q]) ≠ 0 := by exact_mod_cast p.2.ne_zero
      apply (le_inv_mul_iff₀ (norm_pos_iff.mpr hpq)).mpr
      rw [← norm_mul,← Nat.cast_mul,← hm]
      exact bound q
    obtain ⟨δ,hδ⟩ := ih m hmN hm0 _ hg hb
    exact ⟨δ * γ,by rw [map_mul,mul_assoc]; exact hδ⟩

private lemma inverse_good (g : GL (Fin n) AF) (h : good g)
    (hdet : ∀ p : Nat.Primes, 1 ≤ ‖(loc g p).det‖) : good g⁻¹ := by
  intro p i j
  let A := liftInt g h p
  have ha : IsUnit A.det := PadicInt.isUnit_iff.mpr
    (le_antisymm A.det.property ((hdet p).trans_eq (lift_det g h p).symm))
  let u := ((Matrix.isUnit_iff_isUnit_det A).mpr ha).unit
  let f := GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (n := Fin n)
  let π := GeneralLinearGroup.map (P p) (n := Fin n)
  have he : π g = f u := Units.ext rfl
  change ‖(π g⁻¹).val i j‖ ≤ 1
  rw [map_inv,he,← map_inv]
  exact (u⁻¹.val i j).property

private lemma toIntegral (g : GL (Fin n) AF) (h : good g)
    (i j : Fin n) (v : HeightOneSpectrum (𝓞 ℚ)) :
    g.val i j v ∈ v.adicCompletionIntegers ℚ := by
  obtain ⟨p,rfl⟩ := (primesEquiv (R := 𝓞 ℚ)).symm.surjective v
  let x : ℤ_[p] := ⟨P p (g.val i j), h p i j⟩
  have e : g.val i j ((primesEquiv (R := 𝓞 ℚ)).symm p) =
      Padic.adicCompletionEquiv (𝓞 ℚ) p (x : ℚ_[p]) :=
    ((Padic.adicCompletionEquiv (𝓞 ℚ) p).apply_symm_apply _).symm
  rw [e,← PadicInt.coe_adicCompletionIntegersEquiv_apply]
  exact (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p x).property

private lemma bound (g : GL (Fin n) AF) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : Nat.Primes, ‖(N : ℚ_[p])‖ ≤ ‖(loc g p).det‖ := by
  obtain ⟨N,hN,h⟩ := denominator g⁻¹.val.det
  refine ⟨N,hN,fun p => ?_⟩
  have e : P p g⁻¹.val.det * (loc g p).det = 1 := by
    unfold loc
    rw [← RingHom.map_det,← map_mul,← Matrix.det_mul,g.inv_mul,Matrix.det_one,map_one]
  have hh := mul_le_mul_of_nonneg_right (h p) (norm_nonneg (loc g p).det)
  rwa [one_mul,mul_assoc,← norm_mul,e,norm_one,mul_one] at hh

/-- A rational left translate and its inverse can simultaneously be made
integral at every finite place of ℚ. -/
theorem global (x : GL (Fin n) AF) :
    ∃ γ : GL (Fin n) ℚ, ∀ i j v,
      (D γ * x).val i j v ∈ v.adicCompletionIntegers ℚ ∧
      (D γ * x)⁻¹.val i j v ∈ v.adicCompletionIntegers ℚ := by
  obtain ⟨γ,hγ⟩ := clear x
  obtain ⟨N,hN,h⟩ := bound (D γ * x)
  obtain ⟨δ,hd,hu⟩ := descent N hN _ hγ h
  refine ⟨δ * γ, fun i j v => ?_⟩
  rw [map_mul,mul_assoc]
  exact ⟨toIntegral _ hd i j v,toIntegral _ (inverse_good _ hd hu) i j v⟩

end Reduction
end GlnChallenge.Draft.Rational
end
end
#print axioms GlnChallenge.Draft.Rational.Reduction.global
