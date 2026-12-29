import RealSystem
import RealSpectrum

/-! # From real boundary averages to higher compact multiplicity -/
noncomputable section
namespace GlnChallenge.Draft.Rational
open Matrix Matrix.GeneralLinearGroup AutomorphicForm
open AutomorphicRepresentation (IsAut)
open RamanujanSelberg (capelli)
open JointCenter System
open KTypes (Space Part evaluate)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

theorem exact_of_boundary [NeZero n] (hr : System.Reduction n) (hb : BoundaryEstimate n) :
    ExactMultiplicity n := by
  intro φ hφ c U hU hu
  have haut : ∀ f ∈ U, IsAut f := fun f hf => (hu f hf).1
  let := KTypes.orbit_finite hφ
  let ι := Fin (Module.finrank ℂ (KTypes.orbit φ))
  let b : Module.Basis ι ℂ (KTypes.orbit φ) := Module.finBasis ℂ _
  obtain ⟨F,hf,hk,hz,hg⟩ := Restriction.family hU hu
  obtain ⟨B,hB⟩ := Restriction.bundle F hf b
  have hi : Function.Injective B := by
    apply Restriction.faithful F b hB
    intro u h
    exact KTypes.restrictInjective hU haut u fun y x => (hf y u x).symm.trans (h y x)
  have ha : System.Arithmetic B := by
    let pick := fun g : KTypes.orbit φ → U → GL (Fin n) ℝ → ℂ =>
      fun (u : U) (i : ι) => g (b i) u
    apply ((KTypes.restrictFinite hφ hU haut).image pick).subset
    rintro _ ⟨γ,rfl⟩
    refine ⟨_,⟨γ,rfl⟩,?_⟩
    funext u i x
    simp only [pick,System.shift,hB,hf]
  have hg' : ∀ u i, IsSlowlyIncreasing (B u i).val := fun u i => by
    rw [hB]; exact hg _ _
  have hd : System.Data B := by
    refine ⟨ha,hg',?_,?_⟩
    · intro k h
      obtain ⟨A,hA⟩ := Restriction.compact_type F b hk k h
      exact ⟨A,fun u i x => by simpa only [hB] using hA u i x⟩
    intro t
    obtain ⟨d,hd⟩ := hz t
    exact ⟨d,fun u i => by rw [hB]; exact hd _ _⟩
  obtain ⟨a,he⟩ := scalar_eigen F hz
  obtain ⟨A,hA⟩ := laplace_system F hk hz b
  refine finite_of_boundary B A ?_ hi hg' hr ha (c := a) ?_ (hb B hd)
  · intro u i
    simpa only [hB] using hA u i
  · intro u i
    rw [hB]
    exact he _ _

theorem higher_of_boundary
    (hb : ∀ n, 2 ≤ n → BoundaryEstimate n) : HigherMultiplicity := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  exact exact_of_boundary (reduction n) (hb n hn)

end GlnChallenge.Draft.Rational
end

#print axioms GlnChallenge.Draft.Rational.higher_of_boundary
