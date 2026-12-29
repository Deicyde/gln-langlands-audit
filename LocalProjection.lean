module
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Order.Zorn
public import Mathlib.Tactic.Abel

/-!
# Detecting local eigenvalues on an irreducible factor

Suppose a vector modulo a stable subspace lies in the span of images of
one irreducible representation. Enlarge the subspace maximally while keeping
the vector nonzero. In the new quotient any nonzero image of the factor
contains the chosen class, and irreducibility makes the map injective.
Thus a single vector in the factor satisfies all the original eigenrelations.
-/

@[expose] public section
namespace GlnChallenge.Draft
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k G V U : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup U] [Module k U]

theorem localProjection (ρ : Representation k G V) (hirr : ρ.IsIrreducible)
    (R : G → U →ₗ[k] U) (W : Submodule k U) (hw : ∀ g, ∀ x ∈ W, R g x ∈ W)
    (x : U) (hx : x ∉ W)
    (span : ∀ B : Submodule k U, W ≤ B →
      (∀ L : V →ₗ[k] U, (∀ g z, L (ρ g z) - R g (L z) ∈ W) → ∀ z, L z ∈ B) →
      x ∈ B) :
    ∃ y : V, y ≠ 0 ∧ ∀ (ι : Type) (s : Finset ι) (g : ι → G) (a : k),
      (∑ i ∈ s, R (g i) x) - a • x ∈ W → (∑ i ∈ s, ρ (g i) y) = a • y := by
  classical
  let stable (B : Submodule k U) := ∀ g, ∀ z ∈ B, R g z ∈ B
  let S := {B : Submodule k U | W ≤ B ∧ stable B ∧ x ∉ B}
  have h0 : W ∈ S := ⟨le_rfl, hw, hx⟩
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ B ∈ c,
      ∃ D ∈ S, ∀ E ∈ c, E ≤ D := by
    intro c hc hd B hb
    have exh (z : U) := Submodule.mem_sSup_of_directed (z := z) (show c.Nonempty from ⟨B, hb⟩) hd.directedOn
    refine ⟨sSup c, ⟨(hc hb).1.trans (le_sSup hb), ?_, ?_⟩, fun _ h => le_sSup h⟩
    · intro g z hz
      obtain ⟨E, hE, he⟩ := (exh _).mp hz
      exact (le_sSup hE : E ≤ sSup c) ((hc hE).2.1 g _ he)
    · intro hm
      obtain ⟨E, hE, he⟩ := (exh _).mp hm
      exact (hc hE).2.2 he
  obtain ⟨B, _, ⟨hWB, hB, hn⟩, hmax⟩ := zorn_le_nonempty₀ S hchain W h0
  have hgen := mt (span B hWB) hn
  push Not at hgen
  obtain ⟨L, hL, z, hz⟩ := hgen
  have hsup : stable (B ⊔ LinearMap.range L) := by
    intro g w h
    obtain ⟨b, hb, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add]
    refine Submodule.mem_sup.mpr ⟨R g b - (L (ρ g u) - R g (L u)),
      B.sub_mem (hB g _ hb) (hWB (hL g u)), L (ρ g u), ⟨_, rfl⟩, ?_⟩
    abel
  have hx' : x ∈ B ⊔ LinearMap.range L := by
    by_contra h
    exact hz (hmax ⟨hWB.trans le_sup_left, hsup, h⟩ le_sup_left
      (Submodule.mem_sup_right (LinearMap.mem_range_self L z)))
  obtain ⟨b, hb, _, ⟨y, rfl⟩, hby⟩ := Submodule.mem_sup.mp hx'
  let K : Subrepresentation ρ := {
    toSubmodule := B.comap L
    apply_mem_toSubmodule := by
      intro g u hu
      change L u ∈ B at hu
      change L (ρ g u) ∈ B
      simpa only [sub_add_cancel] using B.add_mem (hWB (hL g u)) (hB g _ hu) }
  have hK : K = ⊥ := (eq_bot_or_eq_top K).resolve_right (fun h => hz
    (show z ∈ K from h.symm ▸ (show z ∈ (⊤ : Subrepresentation ρ) from trivial)))
  refine ⟨y, ?_, ?_⟩
  · intro he
    rw [he, map_zero, add_zero] at hby
    exact hn (hby ▸ hb)
  intro ι s g a h
  have hm : (∑ i ∈ s, ρ (g i) y) - a • y ∈ K := by
    change L _ ∈ B
    rw [map_sub, map_sum, map_smul]
    have h1 : ∑ i ∈ s, (L (ρ (g i) y) - R (g i) (L y)) ∈ B :=
      Submodule.sum_mem _ fun i _ => hWB (hL (g i) _)
    have h2 : (∑ i ∈ s, R (g i) b) - a • b ∈ B :=
      B.sub_mem (Submodule.sum_mem _ fun i _ => hB (g i) _ hb) (B.smul_mem _ hb)
    rw [← hby] at h
    simp only [map_add, Finset.sum_add_distrib, smul_add] at h
    rw [Finset.sum_sub_distrib] at h1
    convert B.add_mem h1 (B.sub_mem (hWB h) h2) using 1
    abel
  rw [hK] at hm
  exact sub_eq_zero.mp hm

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.localProjection
