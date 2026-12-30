module
public import RationalCell
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The absolute value of a finite rational idele

After clearing the valuations of a finite idele, a second choice of
rational multiplier differs by a unit in ℤ. Thus the absolute value of
the multiplier gives a well-defined continuous character. This also
supplies the product formula on rational points.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational.CuspNorm
open NumberField IsDedekindDomain Filter Rat.HeightOneSpectrum
open scoped Classical IsDedekindDomain.FiniteAdeleRing Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "P" => project (𝓞 ℚ)

def integral : Subring AF where
  carrier := {x | ∀ v, x v ∈ v.adicCompletionIntegers ℚ}
  zero_mem' := fun v => (v.adicCompletionIntegers ℚ).zero_mem
  one_mem' := fun v => (v.adicCompletionIntegers ℚ).one_mem
  add_mem' := fun hx hy v => (v.adicCompletionIntegers ℚ).add_mem _ _ (hx v) (hy v)
  neg_mem' := fun hx v => (v.adicCompletionIntegers ℚ).neg_mem _ (hx v)
  mul_mem' := fun hx hy v => (v.adicCompletionIntegers ℚ).mul_mem _ _ (hx v) (hy v)

theorem integral_open : IsOpen (integral : Set AF) := by
  let I := HeightOneSpectrum (𝓞 ℚ)
  let inc := RestrictedProduct.structureMap (fun v : I => v.adicCompletion ℚ)
    (fun v => v.adicCompletionIntegers ℚ) cofinite
  have h : Topology.IsOpenEmbedding inc :=
    RestrictedProduct.isOpenEmbedding_structureMap
      (R := fun v : I => v.adicCompletion ℚ)
      (A := fun v => v.adicCompletionIntegers ℚ) (fun _ => Valued.isOpen_valuationSubring _)
  have he : Set.range inc = (integral : Set AF) := RestrictedProduct.range_structureMap _ _
  rw [← he]
  exact h.isOpen_range

private lemma int_rat (q : ℚ) (hq : algebraMap ℚ AF q ∈ integral) : ∃ z : ℤ, q = z := by
  have h : q.den = 1 := by
    by_contra h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    let _ : Fact p.Prime := ⟨hp⟩
    have hh : ‖(q : ℚ_[p])‖ ≤ 1 := by
      let t : Nat.Primes := ⟨p,hp⟩
      have e : P t (algebraMap ℚ AF q) = (q : ℚ_[t]) :=
        DFunLike.congr_fun (RingHom.ext_rat ((P t).comp (algebraMap ℚ AF))
          (Rat.castHom ℚ_[t])) q
      let y : ((primesEquiv (R := 𝓞 ℚ)).symm t).adicCompletionIntegers ℚ := ⟨_, hq _⟩
      have he : P t (algebraMap ℚ AF q) =
          (((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) t).symm y : ℤ_[t]) : ℚ_[t]) :=
        (PadicInt.coe_adicCompletionIntegersEquiv_symm_apply (𝓞 ℚ) t y).symm
      change ‖(q : ℚ_[t])‖ ≤ 1
      rw [← e,he]
      exact ((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) t).symm y).property
    have he := PadicInt.isUnit_iff.mp (PadicInt.isUnit_den q hh)
    have hl := PadicInt.norm_natCast_lt_one_iff.mpr hd
    exact hl.ne he
  exact ⟨q.num,by simpa [h] using Rat.mul_den_eq_num q⟩

def integralUnits : Subgroup AFˣ where
  carrier := {x | x.val ∈ integral ∧ x⁻¹.val ∈ integral}
  one_mem' := ⟨integral.one_mem, integral.one_mem⟩
  mul_mem' {x y} hx hy := ⟨integral.mul_mem hx.1 hy.1, by
    rw [mul_inv_rev,Units.val_mul]
    exact integral.mul_mem hy.2 hx.2⟩
  inv_mem' hx := ⟨hx.2,hx.1⟩

abbrev rational : ℚˣ →* AFˣ := Units.map (algebraMap ℚ AF)

private theorem rat_integral (q : ℚˣ) (h : rational q ∈ integralUnits) :
    |(q.val : ℝ)| = 1 := by
  obtain ⟨a,ha⟩ := int_rat q.val h.1
  obtain ⟨b,hb⟩ := int_rat q⁻¹.val h.2
  have e : a * b = 1 := by
    have h' : q.val * q⁻¹.val = 1 := q.val_inv
    rw [ha,hb] at h'
    exact_mod_cast h'
  have h' : IsUnit a := ⟨⟨a,b,e,(mul_comm ..).trans e⟩,rfl⟩
  rw [ha, Rat.cast_intCast]
  rcases Int.isUnit_iff.mp h' with h1|h2
  · rw [h1, Int.cast_one, abs_one]
  · rw [h2, Int.cast_neg,Int.cast_one,abs_neg,abs_one]

theorem clear (x : AFˣ) : ∃ q : ℚˣ, rational q * x ∈ integralUnits := by
  obtain ⟨r,hr,h⟩ := rational_rescale x.val x⁻¹.val x.val_inv
  let q : ℚˣ := Units.mk0 r hr.ne'
  refine ⟨q,fun v => (h v).1,?_⟩
  rw [mul_inv_rev,← map_inv]
  exact fun v => (h v).2

def correction (x : AFˣ) := |((clear x).choose.val : ℝ)|

private lemma correction_eq (x : AFˣ) (q : ℚˣ) (h : rational q * x ∈ integralUnits) :
    correction x = |(q.val : ℝ)| := by
  let p := (clear x).choose
  have hm := integralUnits.mul_mem ((clear x).choose_spec) (integralUnits.inv_mem h)
  change rational p * x * (rational q * x)⁻¹ ∈ integralUnits at hm
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right,← map_inv,← map_mul] at hm
  have e := rat_integral _ hm
  rw [Units.val_mul,Units.val_inv_eq_inv_val,Rat.cast_mul,Rat.cast_inv,abs_mul,abs_inv] at e
  exact (mul_inv_eq_one₀ (abs_ne_zero.mpr (by exact_mod_cast q.ne_zero))).mp e

def modulus : AFˣ →* ℝ where
  toFun := correction
  map_one' := by
    have h : rational 1 * 1 ∈ integralUnits := by rw [map_one,one_mul]; exact integralUnits.one_mem
    rw [correction_eq _ _ h,Units.val_one,Rat.cast_one,abs_one]
  map_mul' x y := by
    obtain ⟨p,hp⟩ := clear x
    obtain ⟨q,hq⟩ := clear y
    have h : rational (p*q) * (x*y) ∈ integralUnits := by
      rw [map_mul,mul_mul_mul_comm]
      exact integralUnits.mul_mem hp hq
    rw [correction_eq _ _ h,correction_eq _ _ hp,correction_eq _ _ hq,Units.val_mul,
      Rat.cast_mul,abs_mul]

lemma modulus_pos (x : AFˣ) : 0 < modulus x :=
  abs_pos.mpr (by exact_mod_cast (clear x).choose.ne_zero)

lemma modulus_integral {x : AFˣ} (h : x ∈ integralUnits) : modulus x = 1 := by
  have h' : rational 1 * x ∈ integralUnits := by rw [map_one,one_mul]; exact h
  change correction x = 1
  rw [correction_eq _ _ h',Units.val_one,Rat.cast_one,abs_one]

lemma modulus_rational (q : ℚˣ) : modulus (rational q) = |(q.val : ℝ)|⁻¹ := by
  have h : rational q⁻¹ * rational q ∈ integralUnits := by
    rw [map_inv,inv_mul_cancel]
    exact integralUnits.one_mem
  change correction _ = _
  rw [correction_eq _ _ h,Units.val_inv_eq_inv_val,Rat.cast_inv,abs_inv]

lemma modulus_continuous : Continuous modulus := by
  apply continuous_of_continuousAt_one
  have h : IsOpen (integralUnits : Set AFˣ) :=
    (integral_open.preimage Units.continuous_val).inter
      (integral_open.preimage Units.continuous_coe_inv)
  change Tendsto _ (𝓝 1) _
  rw [map_one]
  apply tendsto_const_nhds.congr'
  filter_upwards [h.mem_nhds integralUnits.one_mem] with x hx
  exact (modulus_integral hx).symm

end GlnChallenge.Draft.Rational.CuspNorm
end
end

#print axioms GlnChallenge.Draft.Rational.CuspNorm.modulus_continuous
#print axioms GlnChallenge.Draft.Rational.CuspNorm.modulus_rational
