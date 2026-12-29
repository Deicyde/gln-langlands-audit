/- Integral simple-reflection symmetry by two nonzero highest weight
vectors in the same representation. -/
module
public import HCStrings
public import HCTensor
public import HCCharacter

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC
open Matrix Matrix.GeneralLinearGroup TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}
local notation "𝔤" => Matrix (Fin m) (Fin m) ℂ
local notation "𝒰" => universalEnveloping (Fin m)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)
local notation "𝒫" => VermaModel.P m
local notation "𝒯" => (𝒫 ⊗[ℂ] 𝒫)

section General
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {act : universalEnveloping (Fin m) →ₐ[ℂ] Module.End ℂ V} {lam : Fin m → ℂ} {v : V}

lemma IsHighest.central (h : IsHighest act lam v) (z : ↥(centerUniversalEnveloping (Fin m))) :
    act z.val v = Character.character lam z • v := by
  have hs (a b : Fin m) (c : ℂ) : ι (single a b c) = c • E a b := by
    rw [E, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have he (u : 𝒰) (hu : u ∈ vermaAnnihilator lam) : act u v = 0 := by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, w, hw, rfl⟩ := hx
      rw [map_mul, Module.End.mul_apply]
      suffices act w v = 0 by rw [this, map_zero]
      rcases hw with ⟨X, hX, rfl⟩ | ⟨d, rfl⟩
      · rw [matrix_eq_sum_single X]
        simp only [map_sum, LinearMap.sum_apply, hs, map_smul, LinearMap.smul_apply]
        refine Finset.sum_eq_zero ?_
        intro a _
        refine Finset.sum_eq_zero ?_
        intro b _
        by_cases hab : a < b
        · rw [h.upper a b hab, smul_zero]
        · rw [hX a b (not_lt.mp hab), zero_smul]
      · rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Module.algebraMap_end_apply,
          ← sum_single_eq_diagonal, diagWeight, Finset.sum_smul]
        simp only [map_sum, LinearMap.sum_apply, hs, map_smul, LinearMap.smul_apply, h.diag,
          smul_smul, sub_self]
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul c _ _ ha => simp [ha]
  have hh := he _ (Character.character_weight lam z)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, AlgHom.commutes, Module.algebraMap_end_apply] at hh
  exact hh

lemma chain_eq (i j : Fin m) (n : ℕ) :
    chain act i j v n = (act (E j i) ^ n) v := by
  induction n with
  | zero => rw [chain_zero, pow_zero, Module.End.one_apply]
  | succ n ih => rw [chain_succ, ih, pow_succ', Module.End.mul_apply]

lemma IsHighest.central_chain (h : IsHighest act lam v) (i j : Fin m)
    (z : ↥(centerUniversalEnveloping (Fin m))) (n : ℕ) :
    act z.val (chain act i j v n) = Character.character lam z • chain act i j v n := by
  induction n with
  | zero => exact h.central z
  | succ n ih =>
    rw [chain_succ, ← Module.End.mul_apply, ← map_mul,
      ← Subalgebra.mem_center_iff.mp z.property _, map_mul, Module.End.mul_apply,
      ih, map_smul]

end General

lemma bigHighest (lam μ : Fin m → ℂ) :
    IsHighest (tensorAct lam μ) (lam + μ) ((1 : 𝒫) ⊗ₜ[ℂ] (1 : 𝒫)) := by
  constructor
  · intro a b hab
    rw [tensorAct_apply, highest_upper _ hab, highest_upper _ hab, zero_tmul, tmul_zero, add_zero]
  · intro a
    rw [tensorAct_apply, highest_diag, highest_diag, ← smul_tmul', tmul_smul,
      Pi.add_apply, add_smul]

lemma tensor_nonzero (lam μ : Fin m → ℂ) (i j : Fin m) (hij : i < j)
    (hd : lam i - lam j = -1) (n : ℕ) :
    chain (tensorAct lam μ) i j ((1 : 𝒫) ⊗ₜ[ℂ] (1 : 𝒫)) n ≠ 0 := by
  let H := left lam (E j j)
  let F := left lam (E j i)
  let T := tensorAct lam μ (E j i)
  have hf : H * F = F * H + F := by
    have h := congrArg (left lam) (comm_unit j j j i)
    simp only [ite_eq_right hij.ne', map_sub, map_mul, sub_zero] at h
    exact sub_eq_iff_eq_add'.mp h
  have ht : H * T = T * H + F := by
    unfold T H
    rw [tensorAct_entry, mul_add, hf, left_right, add_mul]
    abel
  have hc : F * T = T * F := by
    unfold T F
    rw [tensorAct_entry, mul_add, left_right, add_mul]
  have hv : H ((1 : 𝒫) ⊗ₜ[ℂ] (1 : 𝒫)) = lam j • ((1 : 𝒫) ⊗ₜ[ℂ] (1 : 𝒫)) := by
    change highest lam (E j j) ⊗ₜ[ℂ] (1 : 𝒫) = _
    rw [highest_diag, smul_tmul']
  rw [chain_eq]
  intro hz
  have hn := graded_zero ht hc hf hv n hz
  have hpow : (F ^ n) ((1 : 𝒫) ⊗ₜ[ℂ] (1 : 𝒫)) =
      (chain (action lam) i j (1 : 𝒫) n) ⊗ₜ[ℂ] (1 : 𝒫) := by
    clear hn hz
    induction n with
    | zero => rw [pow_zero, Module.End.one_apply, chain_zero]
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, chain_succ]; rfl
  rw [hpow] at hn
  have hμ := congrArg (LinearMap.mul' ℂ 𝒫) hn
  rw [LinearMap.mul'_apply, mul_one, map_zero] at hμ
  have htop : IsHighest (action lam) lam (1 : 𝒫) :=
    ⟨fun _ _ hab => highest_upper lam hab, highest_diag lam⟩
  exact htop.nonzero_chain hij one_ne_zero hd n hμ

theorem integral (lam : Fin m → ℂ) (i j : Fin m)
    (hadj : i.val + 1 = j.val) (n : ℕ) (h : lam i - lam j = (n : ℂ)) :
    Character.character lam = Character.character (shifted lam i j (n+1)) := by
  let a : Fin m → ℂ := fun k => if k = i then -1 else 0
  let b := lam - a
  have hij : i < j := by omega
  have he : a + b = lam := add_sub_cancel _ _
  have htop := bigHighest a b
  rw [he] at htop
  have hbot := htop.singular hadj n h
  have hne := tensor_nonzero a b i j hij (by simp [a, hij.ne']) (n+1)
  ext z
  exact smul_left_injective ℂ hne
    ((htop.central_chain i j z (n+1)).symm.trans (hbot.central z))

end GlnChallenge.Draft.HC
end
end
#print axioms GlnChallenge.Draft.HC.integral
