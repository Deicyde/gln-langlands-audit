/- A cyclic subquotient containing the nonzero class of a prescribed vector. -/
module
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Zorn

@[expose] public section
namespace GlnChallenge.Draft
set_option autoImplicit false

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

theorem cyclicQuotient (P : Submodule R V → Prop) (zero : P ⊥)
    (inter : ∀ s : Set (Submodule R V), (∀ U ∈ s, P U) → P (sInf s))
    (chain : ∀ s : Set (Submodule R V), s.Nonempty → IsChain (· ≤ ·) s →
      (∀ U ∈ s, P U) → P (sSup s))
    {B : Submodule R V} (hB : P B) {x : V} (hx : x ∈ B) (hn : x ≠ 0) :
    ∃ W U : Submodule R V, P W ∧ P U ∧ U ≤ B ∧ x ∈ U ∧ x ∉ W ∧ W < U ∧
      ∀ L, P L → W ≤ L → L ≤ U → L = W ∨ L = U := by
  let s : Set (Submodule R V) := {L | P L ∧ x ∈ L}
  let U := sInf s
  have hu : P U := inter s (fun _ h => h.1)
  have hxU : x ∈ U := Submodule.mem_sInf.mpr (fun _ h => h.2)
  let t : Set (Submodule R V) := {L | P L ∧ L ≤ U ∧ x ∉ L}
  have h0 : (⊥ : Submodule R V) ∈ t := ⟨zero, bot_le, by simpa using hn⟩
  have hub : ∀ c ⊆ t, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ ub ∈ t, ∀ L ∈ c, L ≤ ub := by
    intro c hc hd hne
    refine ⟨sSup c, ⟨chain c hne hd (fun _ h => (hc h).1),
      sSup_le (fun _ h => (hc h).2.1), ?_⟩, fun _ h => le_sSup h⟩
    intro h
    obtain ⟨L, hL, hxL⟩ := (Submodule.mem_sSup_of_directed hne hd.directedOn).mp h
    exact (hc hL).2.2 hxL
  obtain ⟨W, _, hw, hmax⟩ := zorn_le_nonempty₀ t (fun c hc hd y hy => hub c hc hd ⟨y, hy⟩) _ h0
  refine ⟨W, U, hw.1, hu, sInf_le (show B ∈ s from ⟨hB, hx⟩), hxU,
    hw.2.2, ⟨hw.2.1, fun h => hw.2.2 (h hxU)⟩, ?_⟩
  intro L hL hWL hLU
  by_cases he : x ∈ L
  · exact Or.inr (le_antisymm hLU (sInf_le (show L ∈ s from ⟨hL, he⟩)))
  · exact Or.inl (le_antisymm (hmax ⟨hL, hLU, he⟩ hWL) hWL)

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.cyclicQuotient
