/- Cyclotomic prime counts and character polynomials used in the reduction. -/
module
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.Ideal.Int

@[expose] public section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

-- Finite arithmetic in cyclotomic fields and their character groups.

noncomputable section
open scoped Classical
open Finset Polynomial

namespace CyclotomicCharacters

variable {m : ℕ} [NeZero m]

/-- The image of evaluation at a unit consists of all roots of the indicated order. -/
theorem evaluation_image {a : ZMod m} (ha : IsUnit a) :
    univ.image (fun χ : DirichletCharacter ℂ m => χ a) =
      nthRootsFinset (orderOf a) (1 : ℂ) := by
  let S := univ.image (fun χ : DirichletCharacter ℂ m => χ a)
  have hs : S.Nonempty := univ_nonempty.image _
  have hz : ∏ z ∈ S, z ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro z h
    obtain ⟨χ, _, rfl⟩ := mem_image.mp h
    exact MulChar.apply_ne_zero_iff.mpr ha
  have hall (χ : DirichletCharacter ℂ m) : χ a ^ S.card = 1 := by
    have inj : Function.Injective (fun z : ℂ => χ a * z) :=
      fun _ _ h => mul_left_cancel₀ (MulChar.apply_ne_zero_iff.mpr ha) h
    have he : S.image (fun z => χ a * z) = S := by
      refine eq_of_subset_of_card_le ?_ (card_image_of_injective S inj).ge
      intro y hy
      obtain ⟨z, hz', rfl⟩ := mem_image.mp hy
      obtain ⟨ψ, _, rfl⟩ := mem_image.mp hz'
      exact mem_image.mpr ⟨χ * ψ, mem_univ _, rfl⟩
    have h := congrArg (fun T : Finset ℂ => ∏ z ∈ T, z) he
    rw [prod_image inj.injOn, prod_mul_distrib, prod_const] at h
    exact mul_right_cancel₀ hz (h.trans (one_mul _).symm)
  have he : a ^ S.card = 1 := by
    by_contra h
    obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ h
    exact hχ (by rw [map_pow, hall])
  have hpos := ha.isOfFinOrder.orderOf_pos
  let : NeZero (orderOf a) := ⟨hpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (orderOf a)
  refine eq_of_subset_of_card_le ?_ ?_
  · intro z hz'
    obtain ⟨χ, _, rfl⟩ := mem_image.mp hz'
    rw [mem_nthRootsFinset hpos, ← map_pow, pow_orderOf_eq_one, map_one]
  · rw [hζ.card_nthRootsFinset]
    exact Nat.le_of_dvd (card_pos.mpr hs) (orderOf_dvd_of_pow_eq_one he)

/-- Group Euler factors by the value of the character at a fixed unit. -/
theorem unit_factor {a : ZMod m} (ha : IsUnit a) (X : ℂ) :
    (∏ χ : DirichletCharacter ℂ m, (1 - χ a * X)) =
    (1 - X ^ orderOf a) ^ (Nat.totient m / orderOf a) := by
  let f := fun χ : DirichletCharacter ℂ m => χ a
  let S := nthRootsFinset (orderOf a) (1 : ℂ)
  have hpos := ha.isOfFinOrder.orderOf_pos
  let : NeZero (orderOf a) := ⟨hpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (orderOf a)
  have hS : S.card = orderOf a := hζ.card_nthRootsFinset
  have hmaps : ∀ χ ∈ univ, f χ ∈ S := by
    intro χ hχ
    rw [show S = univ.image f from (evaluation_image ha).symm]
    exact mem_image_of_mem _ hχ
  let k := #{χ ∈ univ | f χ = 1}
  have hf (z : ℂ) (hz : z ∈ S) : #{χ ∈ univ | f χ = z} = k := by
    rw [show S = univ.image f from (evaluation_image ha).symm] at hz
    obtain ⟨ψ, _, rfl⟩ := mem_image.mp hz
    symm
    refine card_bijective (ψ * ·) (Group.mulLeft_bijective ψ) ?_
    intro χ
    have hp : ψ a ≠ 0 := MulChar.apply_ne_zero_iff.mpr ha
    simp [f, MulChar.mul_apply, hp]
  have ht : Nat.totient m = orderOf a * k := by
    rw [← DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m,
      Nat.card_eq_fintype_card, ← card_univ]
    rw [card_eq_sum_card_fiberwise (f := f) (t := S) (fun i h => hmaps i h)]
    exact (sum_congr rfl hf).trans (by rw [sum_const, smul_eq_mul, hS])
  rw [ht, Nat.mul_div_cancel_left k hpos]
  have hr : 1 - X ^ orderOf a = ∏ z ∈ S, (1 - z * X) := by
    simpa only [one_pow] using hζ.pow_sub_pow_eq_prod_sub_mul 1 X hpos
  rw [hr, ← prod_pow, ← prod_fiberwise_of_maps_to hmaps]
  refine prod_congr rfl fun z hz => ?_
  rw [← hf z hz, ← prod_const]
  exact prod_congr rfl fun χ hχ => by rw [show χ a = z from (mem_filter.mp hχ).2]

theorem prime_factor (q : Nat.Primes) (X : ℂ) :
    (∏ χ : DirichletCharacter ℂ m, (1 - χ q * X)) =
    (1 - X ^ orderOf ((q : ℕ) : ZMod m)) ^
      (if (q : ℕ) ∣ m then 0 else Nat.totient m / orderOf ((q : ℕ) : ZMod m)) := by
  have h := (ZMod.isUnit_iff_coprime q m).trans q.2.coprime_iff_not_dvd
  split_ifs with hd
  · have hn : ¬ IsUnit ((q : ℕ) : ZMod m) := fun u => (h.mp u) hd
    simp [MulChar.map_nonunit _ hn]
  · exact unit_factor (h.mpr hd) X

end CyclotomicCharacters
end

noncomputable section
open NumberField IsDedekindDomain Ideal IsCyclotomicExtension.Rat
open scoped Classical

namespace CyclotomicSplit
variable {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K]

def below (v : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  ⟨(v.asIdeal.under ℤ).absNorm, Nat.absNorm_under_prime v.asIdeal⟩

omit [NumberField K] in
lemma below_eq (v : HeightOneSpectrum (𝓞 K)) (q : Nat.Primes) :
    below v = q ↔ v.asIdeal.LiesOver (span {(q.val : ℤ)}) := by
  rw [liesOver_iff]
  constructor
  · intro h
    subst q
    exact Int.ideal_span_absNorm_eq_self _
  · intro h
    apply Subtype.ext
    change (v.asIdeal.under ℤ).absNorm = q.val
    rw [← h]
    simp

lemma splitting_count (q : Nat.Primes) (hm : ¬ q.val ∣ m) :
    ((span {(q.val : ℤ)}).primesOver (𝓞 K)).ncard =
      m.totient / orderOf (q.val : ZMod m) := by
  have : Fact (Nat.Prime q.val) := ⟨q.property⟩
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(q.val : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [ramificationIdxIn_eq_of_not_dvd q.val K hm, one_mul,
    inertiaDegIn_eq_of_not_dvd q.val K hm,
    IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, finrank m K] at h
  have hpos : 0 < orderOf (q.val : ZMod m) := by
    have : 0 < m.totient := Nat.totient_pos.mpr (NeZero.pos m)
    rw [← h] at this
    exact Nat.pos_of_mul_pos_left this
  rw [← h, Nat.mul_div_cancel _ hpos]

/-- The prime below a finite place, its residue degree, and the multiplicity of
each rational prime after excluding places above the primes dividing the modulus. -/
theorem finite_splitting :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
    ∃ p : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} → Nat.Primes,
    ∃ fib : ∀ q : Nat.Primes, Fintype {v // p v = q},
    (∀ v, v.val.asIdeal.absNorm = (p v : ℕ) ^ orderOf ((p v : ℕ) : ZMod m)) ∧
    (∀ q : Nat.Primes, @Fintype.card {v // p v = q} (fib q) =
      if (q : ℕ) ∣ m then 0 else Nat.totient m / orderOf ((q : ℕ) : ZMod m)) := by
  have hfin (q : Nat.Primes) :
      (below (K := K) ⁻¹' {q}).Finite := by
    have : Fact (Nat.Prime q.val) := ⟨q.property⟩
    apply Set.Finite.subset ((IsDedekindDomain.primesOver_finite
      (span {(q.val : ℤ)}) (𝓞 K)).preimage HeightOneSpectrum.asIdeal_injective.injOn)
    exact fun v hv => ⟨v.isPrime, (below_eq v q).mp hv⟩
  have hbad := m.primeFactors.finite_toSet.preimage Nat.Primes.coe_nat_injective.injOn
  have hs := hbad.preimage' (fun q _ => hfin q)
  let S := hs.toFinset
  have hS (v : HeightOneSpectrum (𝓞 K)) : v ∈ S ↔ (below v).val ∣ m := by
    unfold S
    rw [Set.Finite.mem_toFinset]
    change (below v).val ∈ m.primeFactors ↔ _
    simp [Nat.mem_primeFactors, (below v).property, NeZero.ne m]
  let p : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} → Nat.Primes := fun v => below v.val
  have hm (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) : ¬ (p v).val ∣ m :=
    mt (hS v.val).mpr v.property
  let proj (q : Nat.Primes) (v : {v // p v = q}) :
      (span {(q.val : ℤ)}).primesOver (𝓞 K) :=
    ⟨v.val.val.asIdeal, v.val.val.isPrime, (below_eq _ _).mp v.property⟩
  have hinj (q : Nat.Primes) : Function.Injective (proj q) :=
    fun _ _ h => Subtype.ext (Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h)))
  let fib (q : Nat.Primes) : Fintype {v // p v = q} :=
    have : Fact (Nat.Prime q.val) := ⟨q.property⟩
    Fintype.ofInjective (proj q) (hinj q)
  refine ⟨S, p, fib, ?_, ?_⟩
  · intro v
    have : Fact (Nat.Prime (p v).val) := ⟨(p v).property⟩
    have : v.val.asIdeal.LiesOver (span {((p v).val : ℤ)}) := (below_eq _ _).mp rfl
    rw [← pow_inertiaDeg (p v).val v.val.asIdeal,
      inertiaDeg_eq_of_not_dvd (p v).val K v.val.asIdeal (hm v)]
  · intro q
    have : Fact (Nat.Prime q.val) := ⟨q.property⟩
    let := fib q
    split_ifs with h
    · have : IsEmpty {v // p v = q} := ⟨fun v => hm v.val (by rw [v.property]; exact h)⟩
      exact Fintype.card_eq_zero
    · have hsurj : Function.Surjective (proj q) := by
        intro P
        have hne : (span {(q.val : ℤ)}) ≠ ⊥ := by
          simpa using q.property.ne_zero
        let v : HeightOneSpectrum (𝓞 K) :=
          ⟨P.val, P.property.1, ne_bot_of_mem_primesOver hne P.property⟩
        have he : below v = q := (below_eq _ _).mpr P.property.2
        have hout : v ∉ S := by rw [hS, he]; exact h
        exact ⟨⟨⟨v, hout⟩, he⟩, rfl⟩
      rw [Fintype.card_of_bijective ⟨hinj q, hsurj⟩, Set.fintypeCard_eq_ncard]
      exact splitting_count q h

end CyclotomicSplit
end

end
