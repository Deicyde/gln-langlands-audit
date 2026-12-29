/- Comparing the finite-place conclusion with the arithmetic polynomial in
the bwangpj draft. See Normalization.lean for sources and definitions. -/
module
public import NewChallenge
public import Normalization

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [NumberField K]

/-- Turn the multiset indexed by monomials into a tuple of the correct rank.
No distinctness hypothesis is needed. -/
theorem enumeratePower {m : ℕ} (k : ℕ) (α : Fin m → ℂ) :
    ∃ β : Fin ((m + k - 1).choose k) → ℂ,
      Finset.univ.val.map β = symPowTransferFamily k α := by
  let e : Fin ((m + k - 1).choose k) ≃ Sym (Fin m) k :=
    Fintype.equivOfCardEq (by rw [Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_fin])
  let F := fun t : Sym (Fin m) k => (t.val.map α).prod
  refine ⟨F ∘ e.toEmbedding, ?_⟩
  rw [← Multiset.map_map, ← Finset.map_val, Finset.univ_map_equiv_to_embedding]
  rfl

/-- At each good place, reconstruct the Hecke polynomial of the input and
of a tuple enumerating the output, scaled by a specified local factor.
The global output remains a multiset of constituents, not a Borel–Jacquet
eigenform. There is no global realization claim for the rescaled tuple. -/
def PolynomialTransfer (K : Type) [Field K] [NumberField K] (m k : ℕ)
    (factor : ℕ → ℂ) : Prop :=
  ∀ f : Cusp K m, ∃ L : Multiset (Constituent K), totalRank L = (m + k - 1).choose k ∧
    ∀ᶠ v in cofinite, let p := v.asIdeal.absNorm
      ∃ (α : Fin m → ℂ) (β : Fin ((m + k - 1).choose k) → ℂ),
        Finset.univ.val.map β = parameters L v ∧
        satakeParameters p (normalizedHecke p (f.roots v)) = Finset.univ.val.map α ∧
        satakeParameters p (normalizedHecke p (fun j => factor p * β j)) =
          symPowTransferFamily k α

/-- Convert the analytic rule to the arithmetic polynomial at all ranks. -/
theorem polynomialTransfer (H : SymmetricPowerTransfer K) (m k : ℕ)
    (factor : ℕ → ℂ)
    (hf : ∀ p : ℕ, p ≠ 0 → (√(p : ℝ) : ℂ) ^ ((m + k - 1).choose k - 1) * factor p =
      ((√(p : ℝ) : ℂ) ^ (m - 1)) ^ k) :
    PolynomialTransfer K m k factor := by
  intro f
  obtain ⟨L, hL, he⟩ := H m k f
  refine ⟨L, hL, ?_⟩
  filter_upwards [he] with v hv
  let p := v.asIdeal.absNorm
  have hp : p ≠ 0 := by simpa [p, Ideal.absNorm_eq_zero_iff] using v.ne_bot
  obtain ⟨β, hβ⟩ := enumeratePower k (f.roots v)
  refine ⟨_, β, hβ.trans hv.symm, satakeParameters_normalized p (f.roots v), ?_⟩
  rw [satakeParameters_normalized, symPowTransferFamily_scale, ← hβ, Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro i _
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * β i) (hf p hp))

/-- Explicit correction factor for all m and k. -/
theorem corrected (H : SymmetricPowerTransfer K) (m k : ℕ) :
    PolynomialTransfer K m k (fun p =>
      ((√(p : ℝ) : ℂ) ^ (m - 1)) ^ k / (√(p : ℝ) : ℂ) ^ ((m + k - 1).choose k - 1)) := by
  apply polynomialTransfer H
  intro p hp
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  have hc : (√(p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  exact mul_div_cancel₀ _ (pow_ne_zero _ hc)

/-- For GL₂ the draft's arithmetic Satake rule needs no correction factor. -/
theorem glTwo (H : SymmetricPowerTransfer K) (k : ℕ) :
    PolynomialTransfer K 2 k (fun _ => 1) := by
  apply polynomialTransfer H
  intro p _
  rw [show 2 + k - 1 = k + 1 by omega, Nat.choose_succ_self_right]
  simp

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.corrected
#print axioms GlnChallenge.Draft.glTwo
