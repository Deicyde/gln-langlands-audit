/- Reduction of eigenform comparison to true simultaneous eigenvectors. -/
module
public import SliceHecke

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter
open Matrix Matrix.GeneralLinearGroup AutomorphicForm
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

abbrev Center (m : ℕ) := ↥(centerUniversalEnveloping (Fin m))

/-- The orbit construction keeps all the finite Hecke eigensystems and
every infinitesimal character the original automorphic form already had. -/
structure Joint {m : ℕ} (f : automorphicForms (Fin m)) (Y : Slices m)
    (χ : Center m →ₐ[ℂ] ℂ) : Prop where
  nonzero : Y ≠ 0
  eigen : ∀ z : Center m, z • Y = χ z • Y
  finite : ∀ p a, HasHeckeEigensystemAt p f a → LocalSystem p (sliceRep m p) Y a
  retain : ∀ ψ, HasInfinitesimalCharacter f ψ → ∀ z : Center m, z • Y = ψ z • Y

variable {m : ℕ} {f : automorphicForms (Fin m)}

lemma slices_nonzero (hf : IsAutomorphicEigenform f) : archSlices f ≠ 0 := by
  obtain ⟨S, hS⟩ := hf
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset S
  obtain ⟨a, ha⟩ := hS p hp
  intro e
  apply ha.ne_zero
  apply arch_injective
  rw [map_zero]
  exact e

/-- No growth or stability hypothesis is needed for the slice statement.
If an infinitesimal character is present we can take c = 1. -/
theorem extract (hf : IsAutomorphicEigenform f) :
    ∃ (c : Center m) (χ : Center m →ₐ[ℂ] ℂ), Joint f (c • archSlices f) χ ∧
      ((∃ ψ, HasInfinitesimalCharacter f ψ) → c = 1) := by
  have hn := slices_nonzero hf
  by_cases h : ∃ ψ, HasInfinitesimalCharacter f ψ
  · obtain ⟨ψ, hψ⟩ := h
    refine ⟨1, ψ, ?_, fun _ => rfl⟩
    rw [one_smul]
    exact ⟨hn, hψ, fun _ _ h => system_iff.mp h, fun _ h => h⟩
  have hz : IsZFinite ℂ (Center m) (archSlices f) := f.property.zFinite
  obtain ⟨c, χ, hc, hχ⟩ := exists_joint hn hz
  refine ⟨c, χ, ⟨hc, hχ, fun _ _ => system_shift c hc, ?_⟩, fun hh => (h hh).elim⟩
  intro ψ hψ z
  rw [smul_comm z c, hψ z, smul_comm c (ψ z)]

/-- Remaining analytic obligation when one wants an actual new FC form.
This is closure under the central differential operators, with no mention
of eigenvalues or functoriality. -/
def Stable : Prop :=
  ∀ m (f : automorphicForms (Fin m)) (z : Center m),
    ∃ g : automorphicForms (Fin m), archSlices g = z • archSlices f

theorem extract_form (stable : Stable) (hf : IsAutomorphicEigenform f) :
    ∃ (g : automorphicForms (Fin m)) (χ : Center m →ₐ[ℂ] ℂ),
      IsAutomorphicEigenform g ∧ HasInfinitesimalCharacter g χ ∧
      (∀ p a, HasHeckeEigensystemAt p f a → HasHeckeEigensystemAt p g a) ∧
      (∀ ψ, HasInfinitesimalCharacter f ψ → HasInfinitesimalCharacter g ψ) ∧
      ((∃ ψ, HasInfinitesimalCharacter f ψ) → g = f) := by
  obtain ⟨c, χ, hc, h1⟩ := extract hf
  obtain ⟨g, hg⟩ := stable _ f c
  rw [← hg] at hc
  have hfin (p a) (h : HasHeckeEigensystemAt p f a) : HasHeckeEigensystemAt p g a :=
    system_iff.mpr (hc.finite p a h)
  refine ⟨g, χ, ?_, hc.eigen, hfin, hc.retain, ?_⟩
  · obtain ⟨S, hS⟩ := hf
    exact ⟨S, fun p hp => (hS p hp).imp (hfin p)⟩
  · intro h
    apply arch_injective
    change archSlices g = archSlices f
    rw [hg, h1 h, one_smul]

end GlnChallenge.Draft.JointCenter
end
end
#print axioms GlnChallenge.Draft.JointCenter.extract
#print axioms GlnChallenge.Draft.JointCenter.extract_form
