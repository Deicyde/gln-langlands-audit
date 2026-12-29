import KernelLength
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Reduction modulo a uniformizer at a rational finite place

Use the integral comparison with the p-adic integers and reduction to
`ZMod p`. Multiplication by the inverse of the chosen uniformizer tests
divisibility by p, since the two elements have identical valuation.
-/

noncomputable section
namespace GlnChallenge.Draft.Lattice
open NumberField IsDedekindDomain
open RamanujanSelberg (Pl Unif)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

private theorem inverse_nat_mem {F : Type} [Field F] (R : Subring F) (m : ℕ)
    (hm : (m : F) ≠ 0) (a : R) : (m : F)⁻¹ * (a : F) ∈ R ↔ (m : R) ∣ a := by
  have he : ((m : R) : F) = (m : F) := map_natCast R.subtype m
  constructor
  · intro h
    refine ⟨⟨_,h⟩, Subtype.ext ?_⟩
    change (a : F) = ((m : R) : F) * ((m : F)⁻¹ * (a : F))
    rw [he,mul_inv_cancel_left₀ hm]
  · rintro ⟨b,rfl⟩
    change (m : F)⁻¹ * (((m : R) : F) * (b : F)) ∈ R
    rw [he,inv_mul_cancel_left₀ hm]
    exact b.property

theorem residueMap {v : Pl ℚ} {z : (v.adicCompletion ℚ)ˣ} (hu : Unif v z) :
    let R := (v.adicCompletionIntegers ℚ).toSubring
    z.val ∈ R ∧ ∃ (k : Type) (_ : Field k) (_ : Fintype k) (r : R →+* k),
      Fintype.card k = Ideal.absNorm v.asIdeal ∧ Function.Surjective r ∧
      ∀ a : R, z⁻¹.val * (a : v.adicCompletion ℚ) ∈ R ↔ r a = 0 := by
  obtain ⟨p,rfl⟩ := Rational.place.surjective v
  let R := (Rational.IntegersAt p).toSubring
  let e : R ≃+* ℤ_[p] := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv
  let r : R →+* ZMod p.val := PadicInt.toZMod.comp e.toRingHom
  have hz : Valued.v z.val = WithZero.exp (-1 : ℤ) := hu
  refine ⟨?_,ZMod p.val,inferInstance,inferInstance,r,?_,?_,?_⟩
  · change Valued.v z.val ≤ 1
    rw [hz,← WithZero.exp_zero (M := ℤ),WithZero.exp_le_exp]
    norm_num
  · rw [ZMod.card,Rational.size]
  · exact (ZMod.ringHom_surjective PadicInt.toZMod).comp e.surjective
  intro a
  have hm : (p.val : Rational.FieldAt p) ≠ 0 := by
    intro h
    have hh := Rational.uniformizer p
    rw [h,map_zero] at hh
    exact WithZero.exp_ne_zero hh.symm
  have eq : z⁻¹.val * (a : Rational.FieldAt p) ∈ R ↔
      (p.val : Rational.FieldAt p)⁻¹ * (a : Rational.FieldAt p) ∈ R := by
    change Valued.v (z⁻¹.val * (a : Rational.FieldAt p)) ≤ 1 ↔ Valued.v
      ((p.val : Rational.FieldAt p)⁻¹ * (a : Rational.FieldAt p)) ≤ 1
    rw [Units.val_inv_eq_inv_val, map_mul, map_mul, map_inv₀, map_inv₀,
       hz,Rational.uniformizer]
  change z⁻¹.val * (a : Rational.FieldAt p) ∈ R ↔ PadicInt.toZMod (e a) = 0
  rw [eq,inverse_nat_mem R p.val hm,← RingHom.mem_ker,PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,← map_dvd_iff e,map_natCast]

end GlnChallenge.Draft.Lattice
end
#print axioms GlnChallenge.Draft.Lattice.residueMap
