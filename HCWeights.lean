/- A central character determines the multiset of Harish-Chandra parameters
in the Borel–Jacquet draft. The central traces separate orbits, without
assuming an abstract Harish-Chandra isomorphism. -/
module
public import HCTrace
public import HCMoments
public import VermaModel

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC
open Matrix Matrix.GeneralLinearGroup
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}
local notation "𝔤" => Matrix (Fin m) (Fin m) ℂ
local notation "𝒰" => universalEnveloping (Fin m)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)
local notation "𝒫" => VermaModel.P m

def action (lam : Fin m → ℂ) : 𝒰 →ₐ[ℂ] Module.End ℂ 𝒫 :=
  UniversalEnvelopingAlgebra.lift ℂ (VermaModel.rep lam)

def highest (lam : Fin m → ℂ) : 𝒰 →ₗ[ℂ] 𝒫 :=
  (LinearMap.applyₗ (R := ℂ) (1 : 𝒫)).comp (action lam).toLinearMap

lemma highest_mul (lam : Fin m → ℂ) (a b : 𝒰) :
    highest lam (a * b) = action lam a (highest lam b) := by
  change action lam (a * b) 1 = action lam a (action lam b 1)
  rw [map_mul, Module.End.mul_apply]

lemma highest_one (lam : Fin m → ℂ) : highest lam 1 = 1 := by
  change action lam 1 1 = 1
  rw [map_one (action lam), Module.End.one_apply]

lemma highest_upper (lam : Fin m → ℂ) {i j : Fin m} (h : i < j) :
    highest lam (E i j) = 0 := by
  change action lam (ι (single i j 1)) 1 = 0
  rw [action, UniversalEnvelopingAlgebra.lift_ι_apply]
  apply VermaModel.rep_upper
  intro a b hba
  exact single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl,rfl⟩; exact h.not_ge hba)

lemma highest_diag (lam : Fin m → ℂ) (i : Fin m) :
    highest lam (E i i) = lam i • (1 : 𝒫) := by
  change action lam (ι (single i i 1)) 1 = _
  rw [action, UniversalEnvelopingAlgebra.lift_ι_apply, ← diagonal_single, VermaModel.rep_diag]
  simp [Pi.single_apply]

lemma highest_ideal (lam : Fin m → ℂ) {u : 𝒰} (hu : u ∈ vermaAnnihilator lam) :
    highest lam u = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, w, hw, rfl⟩ := hx
    rw [highest_mul]
    suffices highest lam w = 0 by rw [this, map_zero]
    change action lam w 1 = 0
    rcases hw with ⟨X, h, rfl⟩ | ⟨d, rfl⟩
    · rw [action, UniversalEnvelopingAlgebra.lift_ι_apply]
      exact VermaModel.rep_upper _ _ h
    · rw [action, map_sub, UniversalEnvelopingAlgebra.lift_ι_apply, AlgHom.commutes,
        LinearMap.sub_apply, Module.algebraMap_end_apply, VermaModel.rep_diag, diagWeight, sub_self]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

lemma highest_comm (lam : Fin m → ℂ) (k : ℕ) {i t : Fin m} (h : i < t) (j : Fin m) :
    highest lam (E i t * entry k t j) =
      highest lam (entry k i j - if i = j then entry k t t else 0) := by
  have he := congrArg (highest lam) (comm_entry k i t t j)
  rw [map_sub, highest_mul lam (entry k t j), highest_upper lam h, map_zero,
      sub_zero, ite_eq_left rfl] at he
  exact he

lemma highest_upper_entry (lam : Fin m → ℂ) (k : ℕ) {i j : Fin m} (h : i < j) :
    highest lam (entry k i j) = 0 := by
  induction k generalizing i j with
  | zero => simp [entry, h.ne]
  | succ k ih =>
    rw [entry, map_sum]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : i < t
    · rw [highest_comm lam k ht, ite_eq_right h.ne, sub_zero, ih h]
    · rw [highest_mul, ih ((not_lt.mp ht).trans_lt h), map_zero]

/-- The usual Weyl shift plus a constant independent of the coordinate. -/
def shift (lam : Fin m → ℂ) (i : Fin m) : ℂ := lam i + (Finset.Ioi i).card

lemma highest_diag_entry (lam : Fin m → ℂ) (k : ℕ) (i : Fin m) :
    highest lam (entry k i i) = moment (shift lam) k i • (1 : 𝒫) := by
  induction k generalizing i with
  | zero => simp [entry, moment, highest_one]
  | succ k ih =>
    let d := moment (shift lam) k
    have term (t : Fin m) :
        highest lam (E i t * entry k t i) =
        ((if t = i then lam i * d i else 0) +
         (if i < t then d i - d t else 0)) • (1 : 𝒫) := by
      rcases lt_trichotomy i t with h|rfl|h
      · rw [highest_comm lam k h, ite_eq_left rfl, map_sub, ih, ih]
        simp only [ite_eq_right h.ne', ite_eq_left h, zero_add, sub_smul, d]
      · rw [highest_mul, ih, map_smul]
        change _ • highest lam (E i i) = _
        rw [highest_diag, smul_smul, mul_comm]
        simp [d]
      · rw [highest_mul, highest_upper_entry lam k h, map_zero]
        simp [h.ne, h.not_gt]
    rw [entry, map_sum]
    simp_rw [term, ← Finset.sum_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_eq_left, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun t => i < t) = Finset.Ioi i := by ext; simp
    rw [hf, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, moment]
    congr 1
    unfold d shift
    ring

lemma shift_rho (ν : Fin m → ℂ) :
    shift (ν - rho m) = fun i => ν i + ((m : ℂ) - 1) / 2 := by
  funext i
  rw [shift, Pi.sub_apply, rho, Fin.card_Ioi, Nat.cast_sub (show i.val ≤ m - 1 by omega),
    Nat.cast_sub (show 1 ≤ m from Nat.zero_lt_of_lt i.isLt), Nat.cast_one]
  ring

/-- Central power traces determine every moment in the triangular recurrence. -/
theorem trace_value {χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ}
    {ν : Fin m → ℂ} (h : HasHarishChandraParameter χ ν) (k : ℕ) :
    χ (traceCentral m k) = ∑ i, moment (shift (ν - rho m)) k i := by
  have hz := highest_ideal _ (h (traceCentral m k))
  change highest (ν - rho m) (traceElement m k -
    algebraMap ℂ 𝒰 (χ (traceCentral m k))) = 0 at hz
  rw [map_sub, sub_eq_zero, Algebra.algebraMap_eq_smul_one, map_smul, highest_one,
      traceElement, map_sum] at hz
  simp only [highest_diag_entry, ← Finset.sum_smul] at hz
  exact smul_left_injective ℂ (one_ne_zero : (1 : 𝒫) ≠ 0) hz.symm

/-- Any two Harish-Chandra parameters of the same infinitesimal character have
identical entries including multiplicity, in every rank. -/
theorem unique {χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ}
    {ν ν' : Fin m → ℂ} (h : HasHarishChandraParameter χ ν)
    (h' : HasHarishChandraParameter χ ν') :
    Finset.univ.val.map ν = Finset.univ.val.map ν' := by
  have e := recover (fun k => (trace_value h k).symm.trans (trace_value h' k))
  rw [shift_rho, shift_rho] at e
  apply Multiset.map_injective
    (show Function.Injective (fun z : ℂ => z + ((m : ℂ) - 1) / 2) from
      fun _ _ h => add_right_cancel h)
  rw [Multiset.map_map, Multiset.map_map]
  exact e

/-- The same conclusion for two choices of infinitesimal character of one
nonzero automorphic form. -/
theorem form_unique {f : automorphicForms (Fin m)} (hf : f ≠ 0)
    {χ χ' : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ} {ν ν' : Fin m → ℂ}
    (hχ : HasInfinitesimalCharacter f χ) (h : HasHarishChandraParameter χ ν)
    (hχ' : HasInfinitesimalCharacter f χ') (h' : HasHarishChandraParameter χ' ν') :
    Finset.univ.val.map ν = Finset.univ.val.map ν' := by
  obtain rfl := HasInfinitesimalCharacter.unique hf hχ hχ'
  exact unique h h'

end GlnChallenge.Draft.HC
end
end
#print axioms GlnChallenge.Draft.HC.unique
#print axioms GlnChallenge.Draft.HC.form_unique
