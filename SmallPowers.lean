/- The corrected statement on the original Borel–Jacquet spaces at k = 0, 1.
Both proofs exhibit the same output eigenform at the finite and infinite
places without any hypothesis from the gln challenge. -/
module
public import DraftStatement
public import CentralHecke
public import ConstantWeight
public import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix.GeneralLinearGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {m : ℕ}

/-- Enumerating the analytic roots needs no separability assumption. -/
theorem enumerateAnalyticRoots {p : Nat.Primes} {f : automorphicForms (Fin m)}
    {a : Fin (m + 1) → ℂ} (h : HasHeckeEigensystemAt p f a) :
    ∃ α : Fin m → ℂ, analyticRoots p a = Finset.univ.val.map α := by
  have enum (s : Multiset ℂ) (n : ℕ) (hs : s.card = n) :
      ∃ α : Fin n → ℂ, s = Finset.univ.val.map α := by
    subst n
    induction s using Quotient.inductionOn with
    | _ l =>
      refine ⟨l.get, ?_⟩
      change (l : Multiset ℂ) = Finset.univ.val.map l.get
      rw [Fin.univ_val_map, List.ofFn_get]
  apply enum
  rw [analyticRoots, Multiset.card_map, h.card_satakeParameters]

private theorem singletonPower (α : Fin m → ℂ) :
    Satake.symPowTransferFamily 1 α = Finset.univ.val.map α := by
  rw [Satake.symPowTransferFamily, ← Multiset.map_univ_val_equiv
    (Sym.oneEquiv : Fin m ≃ Sym (Fin m) 1), Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  change (({i} : Multiset (Fin m)).map α).prod = α i
  simp

private theorem singletonWeight (ν : Fin m → ℂ) :
    symPowWeightFamily 1 ν = Finset.univ.val.map ν := by
  rw [symPowWeightFamily, ← Multiset.map_univ_val_equiv
    (Sym.oneEquiv : Fin m ≃ Sym (Fin m) 1), Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  change (({i} : Multiset (Fin m)).map ν).sum = ν i
  simp

/-- The identity transfer witnesses the entire corrected statement for k = 1. -/
theorem correctedOne (m : ℕ) [NeZero m] (f : automorphicForms (Fin m))
    (hf : IsAutomorphicEigenform f) :
    Conclusion (@analyticRoots) 1 m ((m + 1 - 1).choose 1) f := by
  rw [Nat.add_sub_cancel, Nat.choose_one_right]
  refine ⟨f, hf, ⟨∅, ?_⟩, ?_⟩
  · intro p _ a b ha hb
    obtain ⟨α, hα⟩ := enumerateAnalyticRoots ha
    exact ⟨α, hα, by rw [← ha.unique hb, hα, singletonPower]⟩
  · intro χ ν hχ hν
    exact ⟨χ, ν, hχ, hν, (singletonWeight ν).symm⟩

open Polynomial in
private theorem constantRoot {p : Nat.Primes} {a : Fin (1 + 1) → ℂ}
    (h : HasHeckeEigensystemAt p
      (⟨fun _ => 1, isAutomorphicForm_one (Fin 1)⟩ : automorphicForms (Fin 1)) a) :
    analyticRoots p a = {1} := by
  have ha : a 1 = 1 := lastConstant h
  have hp : Satake.heckePolynomial p a = X - C 1 := by
    simp [Satake.heckePolynomial, Fin.sum_univ_succ, h.eigenvalue_zero, ha, sub_eq_add_neg]
  rw [analyticRoots, Satake.satakeParameters, hp, roots_X_sub_C]
  simp

/-- The trivial rank-one eigenform realizes the empty product at all finite
places and the empty sum at infinity. -/
theorem correctedZero (m : ℕ) [NeZero m] (f : automorphicForms (Fin m))
    (_hf : IsAutomorphicEigenform f) :
    Conclusion (@analyticRoots) 0 m ((m + 0 - 1).choose 0) f := by
  rw [Nat.choose_zero_right]
  refine ⟨_, constantEigen 1, ⟨∅, ?_⟩, ?_⟩
  · intro p _ a b ha hb
    obtain ⟨α, hα⟩ := enumerateAnalyticRoots ha
    refine ⟨α, hα, ?_⟩
    rw [constantRoot hb, Satake.symPowTransferFamily, Finset.univ_unique]
    change _ = (({Sym.nil} : Multiset (Sym (Fin m) 0)).map _)
    simp
  · intro χ ν _ _
    refine ⟨_, _, (constantWeight 1).1, (constantWeight 1).2, ?_⟩
    rw [symPowWeightFamily, Finset.univ_unique, Finset.univ_unique]
    change ({(0 : Fin 1)} : Multiset (Fin 1)).map (rho 1) =
      ({Sym.nil} : Multiset (Sym (Fin m) 0)).map _
    simp [rho]

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.correctedZero
#print axioms GlnChallenge.Draft.correctedOne
