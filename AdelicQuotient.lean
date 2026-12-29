import Challenge
import CyclicQuotient

/-!
# Cyclic descent in the gln space of adelic functions

Keep a prescribed nonzero vector alive in an irreducible subquotient.
Any literal Hecke equations on it descend to that quotient.
-/
noncomputable section
namespace GlnChallenge.Draft
open NumberField Filter Matrix RamanujanSelberg AutomorphicRepresentation
open MainClauses.ArithmeticGeometry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

private theorem stable_bot : Stable (⊥ : Submodule ℂ (AdelicFunction F n)) := by
  intro φ hφ
  rw [Submodule.mem_bot] at hφ
  subst φ
  refine ⟨fun w => ⟨fun e X => ?_, fun e _ X => ?_⟩,
    fun k _ => by rw [Submodule.mem_bot]; rfl, fun h => by rw [Submodule.mem_bot]; rfl⟩ <;>
    rw [Submodule.mem_bot] <;> funext g <;> simp [lie]

private theorem stable_inf (s : Set (Submodule ℂ (AdelicFunction F n)))
    (h : ∀ U ∈ s, Stable U) : Stable (sInf s) := by
  intro φ hφ
  have hs := fun U hU => h U hU φ (Submodule.mem_sInf.mp hφ U hU)
  exact ⟨fun w => ⟨fun e X => Submodule.mem_sInf.mpr
      (fun U hU => ((hs U hU).1 w).1 e X),
    fun e he X => Submodule.mem_sInf.mpr (fun U hU => ((hs U hU).1 w).2 e he X)⟩,
    fun k hk => Submodule.mem_sInf.mpr (fun U hU => (hs U hU).2.1 k hk),
    fun g => Submodule.mem_sInf.mpr (fun U hU => (hs U hU).2.2 g)⟩

private theorem stable_chain (s : Set (Submodule ℂ (AdelicFunction F n))) (hne : s.Nonempty)
    (hd : IsChain (· ≤ ·) s) (h : ∀ U ∈ s, Stable U) : Stable (sSup s) := by
  intro φ hφ
  obtain ⟨U, hU, hx⟩ := (Submodule.mem_sSup_of_directed hne hd.directedOn).mp hφ
  have hs := h U hU φ hx
  have hl : U ≤ sSup s := le_sSup hU
  exact ⟨fun w => ⟨fun e X => hl ((hs.1 w).1 e X), fun e he X => hl ((hs.1 w).2 e he X)⟩,
    fun k hk => hl (hs.2.1 k hk), fun g => hl (hs.2.2 g)⟩

/-- A single stable ambient space suffices, without admissibility, cuspidality
or any assumptions on the local spectrum. -/
theorem irreducibleQuotient {B : Submodule ℂ (AdelicFunction F n)} (hb : Stable B)
    (haut : ∀ x ∈ B, IsAut x) {φ : AdelicFunction F n} (hx : φ ∈ B) (hn : φ ≠ 0) :
    ∃ π : Rep F n, π.V ≤ B ∧ φ ∈ π.V ∧ φ ∉ π.W := by
  obtain ⟨W, V, hw, hv, hl, hx', hn', hi⟩ :=
    cyclicQuotient Stable stable_bot stable_inf stable_chain hb hx hn
  exact ⟨⟨V, W, fun x h => haut x (hl h), hw, hv, hi⟩, hl, hx', hn'⟩

/-- Use the precise unramified normalization and every uniformizer in gln. -/
def SphericalAt (φ : AdelicFunction F n) (v : Pl F) (s : Multiset ℂ) : Prop :=
  s.card = n ∧ (∀ k ∈ KO v n, rt (finitePlaceEmbedding v k) φ = φ) ∧
    ∀ ϖ, Unif v ϖ → ∀ i ≤ n, hecke v (blockScalarDiagonal i ϖ) φ =
      ((√(q v) : ℂ) ^ (i * (n - i)) * s.esymm i) • φ

theorem SphericalAt.descend {φ : AdelicFunction F n} {v : Pl F} {s : Multiset ℂ}
    (h : SphericalAt φ v s) {π : Rep F n} (hv : φ ∈ π.V) (hw : φ ∉ π.W) :
    π.HasSatakeParameters v s :=
  ⟨h.1, φ, hv, hw, h.2.1, fun ϖ hϖ i hi => by
    rw [h.2.2 ϖ hϖ i hi, sub_self]
    exact π.W.zero_mem⟩

/-- The same subquotient works for every finite equation. Flath's theorem
identifies its family, without asserting that this family is isobaric. -/
theorem classifiedQuotient (h : type_of% Results.words)
    {B : Submodule ℂ (AdelicFunction F n)} (hb : Stable B) (haut : ∀ x ∈ B, IsAut x)
    {φ : AdelicFunction F n} (hx : φ ∈ B) (hn : φ ≠ 0) :
    ∃ (π : Rep F n), π.V ≤ B ∧ φ ∈ π.V ∧ φ ∉ π.W ∧ π.Admissible ∧
      (∀ v s, SphericalAt φ v s → π.HasSatakeParameters v s) ∧
      ∃ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec ∧
        ∃ ψ : Fam F n, π.Rec rec ψ ∧ (∀ ψ', π.Rec rec ψ' ↔ ψ.Iso ψ') ∧
          ∃ c : FlathDecomposition.Components F n, c.HasLocalComponents π ∧ c.Rec rec ψ := by
  obtain ⟨π, hl, hv, hw⟩ := irreducibleQuotient hb haut hx hn
  obtain ⟨a, ε, rec, he⟩ := h.2.1.2.2.1
  have flath := h.2.2.2.2.2.2.1.2 F
  obtain ⟨hadm, ⟨c, hc⟩, _⟩ := flath.1 _ π
  obtain ⟨⟨ψ, hψ⟩, hu⟩ := flath.2 a ε rec he _ π
  exact ⟨π, hl, hv, hw, hadm, fun _ _ hg => hg.descend hv hw,
    a, ε, rec, he, ψ, hψ, (hu ψ hψ).1, c, hc, ((hu ψ hψ).2.1 c).mp hc⟩

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.irreducibleQuotient
#print axioms GlnChallenge.Draft.SphericalAt.descend
#print axioms GlnChallenge.Draft.classifiedQuotient
