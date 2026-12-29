/- The character of the draft at a highest weight is invariant under
permutations of its Harish-Chandra parameter. First establish simple
reflections on integral walls, then interpolate on a complex line. -/
module
public import HCIntegral
public import HCLines
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC
open Matrix.GeneralLinearGroup
open Character (character)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ}

/-- Equality of indexed multisets provides a permutation, including in
the presence of repeated entries. -/
theorem exists_permutation {ν ν' : Fin m → ℂ}
    (h : Finset.univ.val.map ν = Finset.univ.val.map ν') :
    ∃ σ : Equiv.Perm (Fin m), ν' = ν ∘ σ := by
  classical
  have hcard (f : Fin m → ℂ) (z : ℂ) :
      Fintype.card {a // f a = z} = (Finset.univ.val.map f).count z := by
    rw [Fintype.card_subtype, Multiset.count_map]
    simp only [eq_comm (a := z)]
    rfl
  let e : ∀ z, {a // ν' a = z} ≃ {a // ν a = z} :=
    fun z => Fintype.equivOfCardEq (by rw [hcard, hcard, h])
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

lemma integral_swap (ν : Fin m → ℂ) (i j : Fin m) (hadj : i.val + 1 = j.val)
    (n : ℕ) (h : ν i - ν j = (n : ℂ) + 1) :
    character (ν - rho m) = character (ν ∘ Equiv.swap i j - rho m) := by
  have hr : rho m i - rho m j = 1 := by
    simp only [rho, ← hadj, Nat.cast_add, Nat.cast_one]
    ring
  have hl : (ν - rho m) i - (ν - rho m) j = (n : ℂ) := by
    simp only [Pi.sub_apply]
    linear_combination h - hr
  rw [integral _ i j hadj n hl]
  apply congrArg character
  have hij : i ≠ j := by omega
  funext a
  by_cases hi : a = i
  · subst a
    simp only [shifted, Pi.sub_apply, Nat.cast_succ, Function.comp_apply, Equiv.swap_apply_left,
      ite_eq_right hij, ↓reduceIte]
    linear_combination h
  by_cases hj : a = j
  · subst a
    simp only [shifted, Pi.sub_apply, Nat.cast_succ, Function.comp_apply, Equiv.swap_apply_right,
      ite_eq_right hij.symm, ↓reduceIte]
    linear_combination -h
  simp [shifted, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

lemma adjacent (ν : Fin m → ℂ) (i j : Fin m) (hadj : i.val + 1 = j.val) :
    character (ν - rho m) = character (ν ∘ Equiv.swap i j - rho m) := by
  let L := fun (t : ℂ) (a : Fin m) => if a = i then ν j + t else ν a
  have hij : i ≠ j := by omega
  have hL (a : Fin m) : Poly (fun t => L t a) := by
    by_cases ha : a = i
    · simp only [L, ite_eq_left ha]
      exact (Poly.const _).add Poly.var
    · simp only [L, ite_eq_right ha]
      exact Poly.const _
  have eq : L (ν i - ν j) = ν := by
    funext a
    by_cases ha : a = i
    · subst a; simp [L]
    · simp [L, ha]
  ext z
  have hf := poly_scalar (lam := fun t => L t - rho m)
    (fun a => (hL a).sub (Poly.const _)) z
  have hg := poly_scalar (lam := fun t => L t ∘ Equiv.swap i j - rho m)
    (fun a => (hL (Equiv.swap i j a)).sub (Poly.const _)) z
  have he : ∀ n : ℕ, character (L (n+1) - rho m) z =
      character (L (n+1) ∘ Equiv.swap i j - rho m) z := by
    intro n
    rw [integral_swap _ i j hadj n (by simp [L, hij.symm])]
  simpa only [eq] using Poly.ext_nat hf hg he (ν i - ν j)

/-- The shifted central character is a symmetric function of the parameter. -/
theorem permute (σ : Equiv.Perm (Fin m)) (ν : Fin m → ℂ) :
    character (ν - rho m) = character (ν ∘ σ - rho m) := by
  cases m with
  | zero =>
    have e : ν ∘ σ = ν := funext fun i => Fin.elim0 i
    rw [e]
  | succ m =>
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    induction hσ using Submonoid.closure_induction generalizing ν with
    | mem σ h =>
      obtain ⟨i, rfl⟩ := h
      exact adjacent ν i.castSucc i.succ rfl
    | one => rfl
    | mul a b _ _ ha hb => exact (ha ν).trans (hb (ν ∘ a))

/-- Weyl invariance using precisely the definition in the draft. -/
theorem weyl {χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ}
    {ν ν' : Fin m → ℂ} (h : HasHarishChandraParameter χ ν)
    (he : Finset.univ.val.map ν = Finset.univ.val.map ν') :
    HasHarishChandraParameter χ ν' := by
  obtain ⟨σ, rfl⟩ := exists_permutation he
  rw [Character.identifies _ h, permute σ ν]
  exact Character.character_weight _

theorem parameter_iff {χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ}
    {ν : Fin m → ℂ} (h : HasHarishChandraParameter χ ν) (ν' : Fin m → ℂ) :
    HasHarishChandraParameter χ ν' ↔ Finset.univ.val.map ν = Finset.univ.val.map ν' :=
  ⟨unique h, weyl h⟩

end GlnChallenge.Draft.HC
end
end
#print axioms GlnChallenge.Draft.HC.weyl
#print axioms GlnChallenge.Draft.HC.parameter_iff
