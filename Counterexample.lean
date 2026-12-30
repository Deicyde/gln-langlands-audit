/- Counterexample to the full symmetric-power draft at GL₃, k = 2.
This module is independent of the gln specification. -/
module
public import Challenge
public import Proof.VermaNonzero
public import Proof.ConstantWeight
public import Proof.ArchCenter
public import Proof.CentralHecke
public import Proof.AdeleCenter
public import Proof.Normalization
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix.GeneralLinearGroup
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

/-- The full FC draft at bwangpj/formal-conjectures, 4eec9b3599e94f916f5cff2c8b8bdbcb3af16cad,
FormalConjectures/Langlands/SymmetricPowerFunctoriality.lean, lines 113–126.
The authors released the draft under Apache-2.0. -/
def Original : Prop := Statement (@Satake.satakeParameters)

/-- Definitional agreement with the full quantified proposition in the draft. -/
theorem original_expanded : Original ↔
    ∀ (k m : ℕ) [NeZero m] (f : automorphicForms (Fin m)), IsAutomorphicEigenform f →
    ∃ g : automorphicForms (Fin ((m + k - 1).choose k)), IsAutomorphicEigenform g ∧
      (∃ S : Finset Nat.Primes, ∀ p ∉ S, ∀ (a : Fin (m + 1) → ℂ)
        (b : Fin ((m + k - 1).choose k + 1) → ℂ),
        HasHeckeEigensystemAt p f a → HasHeckeEigensystemAt p g b →
          ∃ α : Fin m → ℂ,
            Satake.satakeParameters (p : ℕ) a = Finset.univ.val.map α ∧
              Satake.satakeParameters (p : ℕ) b = Satake.symPowTransferFamily k α) ∧
      ∀ (χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ) (ν : Fin m → ℂ),
        HasInfinitesimalCharacter f χ → HasHarishChandraParameter χ ν →
          ∃ (χ' : ↥(centerUniversalEnveloping (Fin ((m + k - 1).choose k))) →ₐ[ℂ] ℂ)
            (ν' : Fin ((m + k - 1).choose k) → ℂ),
            HasInfinitesimalCharacter g χ' ∧ HasHarishChandraParameter χ' ν' ∧
              Finset.univ.val.map ν' = symPowWeightFamily k ν := Iff.rfl

private theorem incompatible (p : Nat.Primes) (z : ℂ)
    (he : ((p : ℕ) : ℂ) ^ 15 * z = ((p : ℕ) : ℂ) ^ 12)
    (h : ∃ n : ℕ, 0 < n ∧ z ^ n = 1) : False := by
  obtain ⟨n, hn, hz⟩ := h
  have e := congrArg (fun x : ℂ => x ^ n) he
  simp only [mul_pow, hz, mul_one, ← pow_mul] at e
  have e' : (p : ℕ) ^ (15*n) = (p : ℕ) ^ (12*n) := by exact_mod_cast e
  exact (Nat.pow_lt_pow_right p.2.one_lt (show 12*n < 15*n by omega)).ne e'.symm

/-- The constant GL₃ eigenform. -/
def oneThree : automorphicForms (Fin 3) :=
  ⟨fun _ => 1, isAutomorphicForm_one (Fin 3)⟩

/-- There is no single GL₆ eigenform meeting both clauses for this input. -/
theorem noSymmetricSquare :
    ¬ Conclusion (@Satake.satakeParameters) 2 3 6 oneThree := by
  rintro ⟨g, ⟨T, hT⟩, ⟨S, hS⟩, hinf⟩
  obtain ⟨hχ, hν⟩ := constantWeight 3
  obtain ⟨χ', ν', hχ', hν', hv⟩ := hinf _ _ hχ hν
  have hinv := SemanticAudit.archInvariant hχ' hν'
    (SemanticAudit.symSquareTrace hv) (VermaModel.proper _)
  obtain ⟨U, hU⟩ := constantEigen 3
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (S ∪ T ∪ U)
  simp only [Finset.mem_union, not_or] at hp
  obtain ⟨a, ha⟩ := hU p hp.2
  obtain ⟨b, hb⟩ := hT p hp.1.2
  obtain ⟨α, hα, hβ⟩ := hS p hp.1.1 a b ha hb
  have hcentral := centralPower p g _ hb.ne_zero hinv (lastEigen hb)
  have he := symSq_three_last p.val a b ha.eigenvalue_zero hb.eigenvalue_zero
    (lastConstant ha) α hα hβ
  exact incompatible p _ he hcentral

/-- Negation of the full draft proposition. Neither the finite-only variant
nor analytically normalized functoriality is contradicted by this proof. -/
theorem not_original : ¬ Original := by
  intro h
  exact noSymmetricSquare (h 2 3 oneThree (constantEigen 3))

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.noSymmetricSquare
#print axioms GlnChallenge.Draft.not_original
