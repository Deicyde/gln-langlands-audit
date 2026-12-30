import CuspNormLocal
import RationalDecomposition
import ScalarSystem

/-!
# Central normalization on the rational adelic group

The logarithmic determinant is additive after the finite absolute value
is included. For any scalar exponent this gives a continuous positive
character cancelling the growth of products of two cusp vectors.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.CuspNorm
open NumberField Matrix Matrix.GeneralLinearGroup IsDedekindDomain
open AutomorphicRepresentation (finiteAdelicInclusion jArch UnitaryMatrices InfiniteAdeleSpace)
open RamanujanSelberg (G Ad)
open JointCenter.System (time time_mul scale val_scale)
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "AH" => InfiniteAdeleRing ℚ
local notation "D" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))
local notation "detGL" => GeneralLinearGroup.det
local notation "scal" => GeneralLinearGroup.scalar
local notation "mGL" => GeneralLinearGroup.map
variable {n : ℕ}

abbrev rm : Ad ℚ →+* ℝ := infty.toRingHom.comp (RingHom.fst AH AF)
abbrev fm : Ad ℚ →+* AF := RingHom.snd AH AF

lemma arch_rm (a : GL (Fin n) ℝ) : mGL rm (arch n a) = a :=
  congrArg Prod.snd (arch_map a)

lemma arch_fm (a : GL (Fin n) ℝ) : mGL fm (arch n a) = 1 := by
  apply (matrixEquiv finEquiv n).injective
  rw [map_one]
  exact congrArg Prod.fst (arch_map a)

lemma finite_rm (a : GL (Fin n) AF) : mGL rm (finiteAdelicInclusion a) = 1 :=
  congrArg Prod.snd (finite_group_map a)

lemma finite_fm (a : GL (Fin n) AF) : mGL fm (finiteAdelicInclusion a) = a :=
  (matrixEquiv finEquiv n).injective (congrArg Prod.fst (finite_group_map a))

lemma rational_rm (γ : GL (Fin n) ℚ) : mGL rm (D γ) = mGL (Rat.castHom ℝ) γ := by
  apply Units.ext
  exact Matrix.ext fun i j => infty_algebraMap (γ.val i j)

lemma rational_fm (γ : GL (Fin n) ℚ) : mGL fm (D γ) = mGL (algebraMap ℚ AF) γ := rfl

private lemma projections (x y : G ℚ n) (hr : mGL rm x = mGL rm y)
    (hf : mGL fm x = mGL fm y) : x = y :=
  (groupEquiv n).injective (Prod.ext (congrArg (matrixEquiv finEquiv n) hf) hr)

def logDet (x : G ℚ n) : ℝ :=
  time (mGL rm x) + Real.log (modulus (detGL (mGL fm x))) / n

lemma logDet_mul (x y : G ℚ n) : logDet (x*y) = logDet x + logDet y := by
  rw [logDet,logDet,logDet,map_mul,map_mul,map_mul,map_mul,time_mul,
    Real.log_mul (modulus_pos _).ne' (modulus_pos _).ne',add_div,add_add_add_comm]

lemma logDet_rational (γ : GL (Fin n) ℚ) : logDet (D γ) = 0 := by
  rw [logDet,rational_rm,rational_fm,time,← GeneralLinearGroup.val_det_apply,
    GeneralLinearGroup.map_det,GeneralLinearGroup.map_det]
  change Real.log |((detGL γ).val : ℝ)| / n + Real.log (modulus (rational (detGL γ))) / n = 0
  rw [modulus_rational,Real.log_inv,neg_div,add_neg_cancel]

lemma logDet_finite (a : GL (Fin n) AF) (ha : a ∈ KTypes.integerGL n) :
    logDet (finiteAdelicInclusion a) = 0 := by
  obtain ⟨k,rfl⟩ := ha
  rw [logDet,finite_rm,finite_fm,time,Units.val_one,det_one,abs_one,Real.log_one,
    zero_div,zero_add,GeneralLinearGroup.map_det,modulus_integral,Real.log_one,zero_div]
  exact ⟨(detGL k).val.property,(detGL k)⁻¹.val.property⟩

lemma logDet_arch (a : GL (Fin n) ℝ) : logDet (arch n a) = time a := by
  rw [logDet,arch_rm,arch_fm,map_one,map_one,Real.log_one,zero_div,add_zero]

lemma logDet_compact (k : GL (Fin n) (InfiniteAdeleSpace ℚ))
    (hk : k ∈ UnitaryMatrices n (InfiniteAdeleSpace ℚ)) : logDet (jArch k) = 0 := by
  have eq : jArch k = arch n (mixedGL k) := by
    apply (groupEquiv n).injective
    rw [mixed_map,arch_map]
  have h := mem_orthogonalSubgroup_iff_mul_transpose.mp (mixedGL_orthogonal k hk)
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_transpose,det_one,← sq] at hd
  have hu : |(mixedGL k).val.det| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,hd,Real.sqrt_one]
  rw [eq,logDet_arch,time,hu,Real.log_one,zero_div]

lemma logDet_continuous (n : ℕ) : Continuous (logDet (n := n)) := by
  have r : Continuous rm :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal
      (v := (default : InfinitePlace ℚ)) Rat.isReal_infinitePlace).continuous.comp
        ((_root_.continuous_apply default).comp continuous_fst)
  have f : Continuous fm := continuous_snd
  have hr : Continuous (GeneralLinearGroup.map (n := Fin n) rm) := r.generalLinearGroup_map
  have hf : Continuous (GeneralLinearGroup.map (n := Fin n) fm) := f.generalLinearGroup_map
  have a : Continuous (fun x : G ℚ n => (mGL rm x).val.det) :=
    (Units.continuous_val.comp hr).matrix_det
  have b : Continuous (fun x : G ℚ n => modulus (detGL (mGL fm x))) :=
    modulus_continuous.comp (GeneralLinearGroup.continuous_det.comp hf)
  exact ((a.abs.log (fun x => abs_ne_zero.mpr (mGL rm x).det_ne_zero)).div_const _).add
    ((b.log (fun _ => (modulus_pos _).ne')).div_const _)

def twist (n : ℕ) (c : ℂ) : G ℚ n →* ℝ where
  toFun x := (‖Complex.exp (c * logDet x)‖ ^ 2)⁻¹
  map_one' := by simp [logDet,time]
  map_mul' x y := by
    rw [logDet_mul,Complex.ofReal_add,mul_add,Complex.exp_add,norm_mul,mul_pow,mul_inv]

theorem twist_pos (c : ℂ) (g : G ℚ n) : 0 < twist n c g :=
  inv_pos.mpr (pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) _)

theorem twist_continuous (n : ℕ) (c : ℂ) : Continuous (twist n c) := by
  have ht : Continuous fun g : G ℚ n => Complex.exp (c * logDet g) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (logDet_continuous n))).cexp
  exact (ht.norm.pow 2).inv₀ (fun g => pow_ne_zero _ (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)))

theorem twist_rational (c : ℂ) (γ : GL (Fin n) ℚ) : twist n c (D γ) = 1 := by
  simp [twist,logDet_rational]

theorem twist_finite (c : ℂ) (a : GL (Fin n) AF) (ha : a ∈ KTypes.integerGL n) :
    twist n c (finiteAdelicInclusion a) = 1 := by
  simp [twist,logDet_finite a ha]

theorem twist_arch (c : ℂ) (a : GL (Fin n) ℝ) :
    twist n c (arch n a) = (‖Complex.exp (c * time a)‖ ^ 2)⁻¹ := by
  simp [twist,logDet_arch]

theorem twist_compact (c : ℂ) (k : GL (Fin n) (InfiniteAdeleSpace ℚ))
    (hk : k ∈ UnitaryMatrices n (InfiniteAdeleSpace ℚ)) :
    twist n c (jArch k) = 1 := by
  simp [twist,logDet_compact k hk]

private theorem signed_clear (z : (Ad ℚ)ˣ) :
    ∃ q : ℚˣ, 0 < (q.val : ℝ) * rm z.val ∧ rational q * Units.map fm.toMonoidHom z ∈ integralUnits := by
  obtain ⟨q,hq⟩ := clear (Units.map fm.toMonoidHom z)
  have h : (q.val : ℝ) * rm z.val ≠ 0 :=
    mul_ne_zero (by exact_mod_cast q.ne_zero) (Units.map rm.toMonoidHom z).ne_zero
  rcases lt_or_gt_of_ne h with hn|hp
  · have hm : rational (-1) ∈ integralUnits := by
      have hz : (rational (-1)).val = -1 := by
        change algebraMap ℚ AF ((-1 : ℚˣ).val) = -1
        simp
      refine ⟨hz.symm ▸ integral.neg_mem integral.one_mem,?_⟩
      rw [← map_inv,inv_neg,inv_one,hz]
      exact integral.neg_mem integral.one_mem
    refine ⟨(-1) * q,?_,?_⟩
    · simpa only [Units.val_mul,Units.val_neg,Units.val_one,Rat.cast_mul,Rat.cast_neg,
        Rat.cast_one,one_mul,neg_mul] using neg_pos.mpr hn
    rw [map_mul,mul_assoc]
    exact integralUnits.mul_mem hm hq
  exact ⟨q,hp,hq⟩

private theorem scalar_integral (z : AFˣ) (hz : z ∈ integralUnits) :
    scal (Fin n) z ∈ KTypes.integerGL n := by
  let u : KTypes.integralRingˣ := ⟨⟨z.val,hz.1⟩,⟨z⁻¹.val,hz.2⟩,
    Subtype.ext z.val_inv,Subtype.ext z.inv_val⟩
  exact ⟨scal (Fin n) u, GeneralLinearGroup.map_scalar KTypes.integralRing.subtype u⟩

private theorem scalar_commutes (z : AFˣ) (x : G ℚ n) :
    finiteAdelicInclusion (scal (Fin n) z) * x = x * finiteAdelicInclusion (scal (Fin n) z) := by
  apply projections
  · rw [map_mul,map_mul,finite_rm,one_mul,mul_one]
  rw [map_mul,map_mul,finite_fm,GeneralLinearGroup.scalar_commute]

private lemma scalar_scale (r : ℝˣ) (h : 0 < r.val) :
    scal (Fin n) r = scale n (Real.log r.val) := by
  apply Units.ext
  rw [GeneralLinearGroup.coe_scalar, val_scale,Real.exp_log h, Matrix.scalar_apply,smul_one_eq_diagonal]

/-- A rational scalar can be chosen to absorb the sign at the real
place while placing the remaining finite scalar in the compact group. -/
theorem center (n : ℕ) (z : (Ad ℚ)ˣ) :
    ∃ (γ : GL (Fin n) ℚ) (t : ℝ) (a : GL (Fin n) AF), a ∈ KTypes.integerGL n ∧
      (∀ x : G ℚ n, finiteAdelicInclusion a * x = x * finiteAdelicInclusion a) ∧
      D γ * scal (Fin n) z = arch n (scale n t) * finiteAdelicInclusion a := by
  obtain ⟨q,hp,hf⟩ := signed_clear z
  let t := Real.log ((q.val : ℝ) * rm z.val)
  refine ⟨scal (Fin n) q,t,scal (Fin n) (rational q * Units.map fm.toMonoidHom z),
    scalar_integral _ hf,scalar_commutes _,?_⟩
  apply projections
  · rw [map_mul,map_mul,rational_rm,arch_rm,finite_rm,mul_one,
      GeneralLinearGroup.map_scalar,GeneralLinearGroup.map_scalar,← map_mul]
    exact scalar_scale _ hp
  rw [map_mul,map_mul,rational_fm,arch_fm,finite_fm,one_mul,
    GeneralLinearGroup.map_scalar,GeneralLinearGroup.map_scalar,← map_mul]
  rfl

end GlnChallenge.Draft.Rational.CuspNorm
end
#print axioms GlnChallenge.Draft.Rational.CuspNorm.twist_continuous
#print axioms GlnChallenge.Draft.Rational.CuspNorm.twist_rational
#print axioms GlnChallenge.Draft.Rational.CuspNorm.twist_finite
#print axioms GlnChallenge.Draft.Rational.CuspNorm.twist_compact
#print axioms GlnChallenge.Draft.Rational.CuspNorm.twist_arch
#print axioms GlnChallenge.Draft.Rational.CuspNorm.center
