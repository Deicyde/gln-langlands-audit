/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/- Adapted from bwangpj/formal-conjectures, 4eec9b3599e94f916f5cff2c8b8bdbcb3af16cad,
FormalConjectures/Langlands/SymmetricPowerFunctoriality.lean lines 113–126.
Use a proposition in place of a placeholder theorem. Factor out the choice of
Satake normalization and output rank. The last lemma checks the expansion. -/
module
public import FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.Algebraic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix.GeneralLinearGroup
set_option autoImplicit false

abbrev RootRule := ∀ {n : ℕ}, ℕ → (Fin (n + 1) → ℂ) → Multiset ℂ

/-- The common conclusion, with both finite and infinite conditions on one form. -/
def Conclusion (roots : RootRule) (k m N : ℕ) (f : automorphicForms (Fin m)) : Prop :=
    ∃ g : automorphicForms (Fin N), IsAutomorphicEigenform g ∧
      (∃ S : Finset Nat.Primes, ∀ p ∉ S, ∀ (a : Fin (m + 1) → ℂ)
        (b : Fin (N + 1) → ℂ),
        HasHeckeEigensystemAt p f a → HasHeckeEigensystemAt p g b →
          ∃ α : Fin m → ℂ,
            roots (p : ℕ) a = Finset.univ.val.map α ∧
              roots (p : ℕ) b = Satake.symPowTransferFamily k α) ∧
      ∀ (χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ) (ν : Fin m → ℂ),
        HasInfinitesimalCharacter f χ → HasHarishChandraParameter χ ν →
          ∃ (χ' : ↥(centerUniversalEnveloping (Fin N)) →ₐ[ℂ] ℂ)
            (ν' : Fin N → ℂ),
            HasInfinitesimalCharacter g χ' ∧ HasHarishChandraParameter χ' ν' ∧
              Finset.univ.val.map ν' = symPowWeightFamily k ν

def Statement (roots : RootRule) : Prop :=
  ∀ (k m : ℕ) [NeZero m] (f : automorphicForms (Fin m)), IsAutomorphicEigenform f →
    Conclusion roots k m ((m + k - 1).choose k) f

def Original : Prop := Statement (@Satake.satakeParameters)

/-- Divide every arithmetic Satake root by the rank-dependent local scale. -/
def analyticRoots {n : ℕ} (p : ℕ) (a : Fin (n + 1) → ℂ) : Multiset ℂ :=
  (Satake.satakeParameters p a).map (fun z => z / (√(p : ℝ) : ℂ) ^ (n - 1))

def Corrected : Prop := Statement (@analyticRoots)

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

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.Original
#print axioms GlnChallenge.Draft.Corrected
