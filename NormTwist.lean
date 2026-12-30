import NormTwistArch

/-!
# Satake parameters under a determinant twist over the rationals

The block diagonal with a uniformizer in the first i positions has
the same determinant valuations as the rational number p^i. This
computes the twist on its entire double coset at once.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.NormTwist
open NumberField Matrix Matrix.GeneralLinearGroup IsDedekindDomain
open AutomorphicRepresentation (rt finiteAdelicInclusion FiniteAdeleRingOf)
open RamanujanSelberg (G Pl finitePlaceEmbedding KO emb blockScalarDiagonal hecke Unif q)
open KTypes (Space)
open CuspNorm
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {f : Space n} {v : Pl ℚ}

local notation "F" => FiniteAdeleRingOf ℚ
local notation "evAt" => FiniteAdeleRing.evalRingHom (𝓞 ℚ) ℚ
local notation "detGL" => GeneralLinearGroup.det

private lemma modulus_eq (x y : Fˣ) (h : ∀ w : Pl ℚ, Valued.v (x.val w) = Valued.v (y.val w)) :
    modulus x = modulus y := by
  have h₁ (x y : Fˣ) (h : ∀ w : Pl ℚ, Valued.v (x.val w) = Valued.v (y.val w)) :
      (x * y⁻¹).val ∈ CuspNorm.integral := by
    intro w
    let r := evAt w
    change Valued.v (r (x * y⁻¹).val) ≤ 1
    have hy : r y⁻¹.val = (r y.val)⁻¹ :=
      (show ((Units.map r.toMonoidHom) y⁻¹).val = _ by
        rw [map_inv,Units.val_inv_eq_inv_val];rfl)
    have hn : r y.val ≠ 0 := (Units.map r.toMonoidHom y).ne_zero
    have he : Valued.v (r x.val) = Valued.v (r y.val) := h w
    rw [Units.val_mul,map_mul,hy,map_mul,map_inv₀,he,mul_inv_cancel₀ ((Valued.v.ne_zero_iff).mpr hn)]
  have h₂ : x * y⁻¹ ∈ integralUnits := by
    refine ⟨h₁ x y h,?_⟩
    rw [_root_.mul_inv_rev,inv_inv]
    exact h₁ y x fun w => (h w).symm
  have he := congrArg modulus (inv_mul_cancel_right x y)
  rw [map_mul,modulus_integral h₂,one_mul] at he
  exact he.symm

private lemma away_prime (p : Nat.Primes) (w : Pl ℚ) (hw : w ≠ place p) :
    Valued.v (p.val : w.adicCompletion ℚ) = 1 := by
  have h : w.intValuation (p.val : 𝓞 ℚ) = 1 := by
    apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
    intro hx
    apply hw
    apply HeightOneSpectrum.ext
    symm
    apply (place p).isMaximal.eq_of_le w.isMaximal.ne_top
    rw [ideal,Ideal.span_singleton_le_iff_mem]
    exact hx
  rw [← w.valuation_of_algebraMap (K := ℚ),← w.valuedAdicCompletion_eq_valuation (K := ℚ)] at h
  simpa only [map_natCast] using h

private lemma det_coord (g : GL (Fin n) (v.adicCompletion ℚ)) (w : Pl ℚ) :
    (detGL (emb (singleEntry v) g)).val w =
      (Function.update (fun w : Pl ℚ => (1 : GL (Fin n) (w.adicCompletion ℚ))) v g w).val.det := by
  have e : GeneralLinearGroup.map (evAt w) (emb (singleEntry v) g) =
      Function.update (fun w : Pl ℚ => (1 : GL (Fin n) (w.adicCompletion ℚ))) v g w :=
    Units.ext (Matrix.ext fun i j => (singleCoord v g w i j).symm)
  rw [← e,← GeneralLinearGroup.val_det_apply,GeneralLinearGroup.map_det]
  rfl

private lemma det_block (u : (v.adicCompletion ℚ)ˣ) {i : ℕ} (hi : i ≤ n) :
    (blockScalarDiagonal (n := n) i u).val.det = u.val ^ i := by
  change (Matrix.diagonal (fun a : Fin n => if a.val < i then u.val else 1)).det = _
  rw [Matrix.det_diagonal,Fin.prod_univ_eq_prod_range (fun a => if a < i then u.val else 1)]
  have h : (Finset.range n).filter (· < i) = Finset.range i := by
    ext a; simp; omega
  rw [← Finset.prod_filter,h,Finset.prod_const,Finset.card_range]

private lemma modulus_block (u : (v.adicCompletion ℚ)ˣ) (hu : Unif v u)
    {i : ℕ} (hi : i ≤ n) :
    modulus (detGL (emb (singleEntry v) (blockScalarDiagonal (n := n) i u))) =
      (q v ^ i)⁻¹ := by
  obtain ⟨p,rfl⟩ := place.surjective v
  let y : ℚˣ := Units.mk0 (p.val : ℚ) (Nat.cast_ne_zero.mpr p.2.ne_zero)
  have hr (w : Pl ℚ) : (rational (y ^ i)).val w = (p.val : w.adicCompletion ℚ) ^ i := by
    change evAt w (algebraMap ℚ F (y ^ i).val) = _
    rw [Units.val_pow_eq_pow_val, map_pow,map_pow]
    change (evAt w (algebraMap ℚ F (p.val : ℚ))) ^ i = _
    rw [map_natCast,map_natCast]
  trans modulus (rational (y ^ i))
  · apply modulus_eq
    intro w
    rw [hr,det_coord]
    by_cases he : w = place p
    · subst w
      rw [Function.update_self,det_block u hi,map_pow,map_pow,hu,uniformizer]
    rw [Function.update_of_ne he,Units.val_one,Matrix.det_one,map_one,map_pow,away_prime p w he,
      one_pow]
  rw [modulus_rational,Units.val_pow_eq_pow_val,Rat.cast_pow,abs_pow,q,size]
  simp [y]

private lemma compact_power (t : ℝ) (k : GL (Fin n) (v.adicCompletion ℚ)) (hk : k ∈ KO v n) :
    power n t (finitePlaceEmbedding v k) = 1 := by
  rw [← singleEmb]
  apply twist_finite
  apply (KTypes.atFinite _).mpr
  intro i j w
  rw [← map_inv,← singleCoord,← singleCoord]
  by_cases h : w = v
  · subst w
    rw [Function.update_self,Function.update_self]
    exact (KTypes.integral_iff (v.adicCompletionIntegers ℚ).toSubring _).mp hk i j
  rw [Function.update_of_ne h,Function.update_of_ne h]
  exact (KTypes.integral_iff (w.adicCompletionIntegers ℚ).toSubring _).mp
    ((KO w n).one_mem) i j

variable [NeZero n]

theorem power_block (t : ℝ) {u : (v.adicCompletion ℚ)ˣ} (hu : Unif v u) {i : ℕ} (hi : i ≤ n) :
    power n t (finitePlaceEmbedding v (blockScalarDiagonal (n := n) i u)) =
      (q v ^ (-t)) ^ i := by
  have hp : 0 < q v := by
    obtain ⟨p,rfl⟩ := place.surjective v
    rw [q,size]
    exact_mod_cast p.2.pos
  rw [← singleEmb,power_eq,logDet,finite_rm,finite_fm,JointCenter.System.time,
    Units.val_one,Matrix.det_one,abs_one,Real.log_one,zero_div,zero_add,modulus_block _ hu hi,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)),
    Real.rpow_pow_comm hp.le, Real.rpow_def_of_pos (pow_pos hp _),Real.log_inv,neg_mul,mul_neg]

omit [NeZero n] in
private lemma power_coset (t : ℝ) (g : GL (Fin n) (v.adicCompletion ℚ))
    (h : _ ⧸ KO v n) (hh : h ∈ MulAction.orbit (KO v n) (g : _ ⧸ KO v n)) :
    power n t (finitePlaceEmbedding v h.out) = power n t (finitePlaceEmbedding v g) := by
  obtain ⟨k,hk⟩ := hh
  have he : (QuotientGroup.mk (k.val * g) : _ ⧸ KO v n) = QuotientGroup.mk h.out := by
    rw [QuotientGroup.out_eq']
    exact hk
  have hu := compact_power t _ (QuotientGroup.eq.mp he)
  have e := congrArg (fun x => power n t (finitePlaceEmbedding v x))
    (mul_inv_cancel_left (k.val * g) h.out)
  simp only [map_mul] at e
  rw [← e, compact_power _ _ k.property, one_mul]
  rw [map_mul,map_mul] at hu
  rw [hu,mul_one]

omit [NeZero n] in
theorem hecke_shift (t : ℝ) (g : GL (Fin n) (v.adicCompletion ℚ)) (f : Space n) :
    hecke v g (apply t f) =
      (↑(power n t (finitePlaceEmbedding v g)) : ℂ) • apply t (hecke v g f) := by
  rw [hecke_sum,hecke_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro h hh
  have e := power_coset t g h (by simpa using hh)
  funext x
  simp only [rt,eval,Pi.smul_apply,smul_eq_mul,map_mul,e,Complex.ofReal_mul]
  ring

theorem spherical (t : ℝ) {α : Multiset ℂ} (h : SphericalAt f v α) :
    SphericalAt (apply t f) v (α.map (fun z => ((q v ^ (-t) : ℝ) : ℂ) * z)) := by
  refine ⟨by rw [Multiset.card_map,h.1],?_,?_⟩
  · intro k hk
    funext x
    change apply t f (x * finitePlaceEmbedding v k) = apply t f x
    rw [eval,map_mul,compact_power t k hk,mul_one,eval]
    exact congrArg (_ * ·) (congrFun (h.2.1 k hk) x)
  intro u hu i hi
  rw [hecke_shift,power_block t hu hi,h.2.2 u hu i hi,map_smul,smul_smul,Complex.ofReal_pow]
  have e : (α.map (fun z => ((q v ^ (-t) : ℝ) : ℂ) * z)).esymm i =
      ((q v ^ (-t) : ℝ) : ℂ) ^ i * α.esymm i :=
    (Multiset.pow_smul_esymm ((q v ^ (-t) : ℝ) : ℂ) i α).symm
  rw [e,mul_left_comm]

end GlnChallenge.Draft.Rational.NormTwist
end
#print axioms GlnChallenge.Draft.Rational.NormTwist.spherical
#print axioms GlnChallenge.Draft.Rational.NormTwist.aut
#print axioms GlnChallenge.Draft.Rational.NormTwist.eigen
