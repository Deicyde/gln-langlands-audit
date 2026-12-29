module
public import Counterexample
@[expose] public section
namespace SymmetricPowerFunctoriality

open Matrix.GeneralLinearGroup

/-- `Sym^k` of a nontrivial group is nontrivial: `(m + k - 1).choose k ≠ 0` when `m ≠ 0`. -/
local instance {m k : ℕ} [NeZero m] : NeZero ((m + k - 1).choose k) :=
  ⟨(Nat.choose_pos (by have := NeZero.pos m; omega)).ne'⟩

theorem literal_refutation : ¬ (∀ (k m : ℕ) [NeZero m] (f : automorphicForms (Fin m))
    (hf : IsAutomorphicEigenform f),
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
              Finset.univ.val.map ν' = symPowWeightFamily k ν) :=
  GlnChallenge.Draft.not_original
#print axioms literal_refutation
end SymmetricPowerFunctoriality
end
