module
public import FiniteTransport
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! # Rational local coordinates -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Matrix Matrix.GeneralLinearGroup IsDedekindDomain
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

def place : Nat.Primes ≃ HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm

theorem ideal (p : Nat.Primes) : (place p).asIdeal = Ideal.span {(p.val : 𝓞 ℚ)} := by
  change (Ideal.span {(p.val : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm = _
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

theorem size (p : Nat.Primes) : Ideal.absNorm (place p).asIdeal = p.val := by
  rw [ideal, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

abbrev FieldAt (p : Nat.Primes) := (place p).adicCompletion ℚ
abbrev IntegersAt (p : Nat.Primes) := (place p).adicCompletionIntegers ℚ

theorem uniformizer (p : Nat.Primes) :
    Valued.v (p.val : FieldAt p) = WithZero.exp (-1 : ℤ) := by
  have h := (place p).intValuation_singleton (Nat.cast_ne_zero.mpr p.2.ne_zero) (ideal p)
  rw [← (place p).valuation_of_algebraMap (K := ℚ), ← (place p).valuedAdicCompletion_eq_valuation (K := ℚ)] at h
  simpa only [map_natCast] using h

def matrixEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (n : ℕ) :
    GL (Fin n) R ≃* GL (Fin n) S where
  toFun := GeneralLinearGroup.map e.toRingHom
  invFun := GeneralLinearGroup.map e.symm.toRingHom
  left_inv _ := Units.ext (Matrix.ext fun _ _ => e.symm_apply_apply _)
  right_inv _ := Units.ext (Matrix.ext fun _ _ => e.apply_symm_apply _)
  map_mul' := map_mul _

def localIso (p : Nat.Primes) (n : ℕ) : GL (Fin n) (FieldAt p) ≃* GL (Fin n) ℚ_[p] :=
  matrixEquiv (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv n

theorem compact (p : Nat.Primes) (n : ℕ) (g : GL (Fin n) (FieldAt p)) :
    g ∈ (GeneralLinearGroup.map (IntegersAt p).subtype).range ↔
    localIso p n g ∈ integralSubgroup (Fin n) ℤ_[p] ℚ_[p] := by
  let b := matrixEquiv
    (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv n
  have hb (u : GL (Fin n) (IntegersAt p)) :
      GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (b u) =
        localIso p n (GeneralLinearGroup.map (IntegersAt p).subtype u) :=
    Units.ext (Matrix.ext fun i j =>
      PadicInt.coe_adicCompletionIntegersEquiv_symm_apply (𝓞 ℚ) p (u.val i j))
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨b u, hb u⟩
  · rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := b.surjective x
    exact ⟨u, (localIso p n).injective ((hb u).symm.trans hx)⟩

theorem diagonal (p : Nat.Primes) (n i : ℕ) (g : GL (Fin n) (FieldAt p))
    (hg : g.val = Matrix.diagonal fun a => if a.val < i then (p.val : FieldAt p) else 1) :
    localIso p n g = diagOn (padicUnit p) (initSeg n i) := by
  apply Units.ext
  change (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv.toRingHom.mapMatrix
      g.val = _
  rw [hg]
  ext a b
  by_cases ha : a = b
  · subst b
    by_cases hi : a.val < i <;> simp [diagOn, initSeg, hi]
  · simp [diagOn, ha]

end GlnChallenge.Draft.Rational
end
end
#print axioms GlnChallenge.Draft.Rational.size
#print axioms GlnChallenge.Draft.Rational.uniformizer
#print axioms GlnChallenge.Draft.Rational.compact
#print axioms GlnChallenge.Draft.Rational.diagonal
