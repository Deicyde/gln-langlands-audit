module
public import DetProduct

/-! # The scalar Capelli character and finite quotients of the central algebra -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {ι E : Type}

theorem detCharacter {f : E → ι → smoothGL (Fin n)} (h : f ≠ 0)
    (he : ∀ t, ∃ c : ℂ, ∀ e i, envelopingAction (HC.Capelli.det n t) (f e i) = c • f e i) :
    ∃ χ : detAlg n →ₐ[ℂ] ℂ, ∀ t e i, envelopingAction (HC.Capelli.det n t) (f e i) =
      χ (detGenerator n t) • f e i := by
  have hs (z : Center n) (hz : z ∈ detAlg n) : ∃ a : ℂ, z • f = a • f := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨t,rfl⟩ := hx
      obtain ⟨c,hc⟩ := he t
      exact ⟨c,funext fun e => funext (hc e)⟩
    | algebraMap c => exact ⟨c, algebraMap_smul _ _ _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,by rw [add_smul,ha,hb,add_smul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨b*a,by rw [mul_smul,hb,smul_comm x b,ha,smul_smul]⟩
  obtain ⟨χ,hχ⟩ := eigenLine h (fun z : detAlg n => hs z.val z.property)
  exact ⟨χ, fun t e i => congrFun (congrFun (hχ (detGenerator n t)) e) i⟩

theorem orbit_factor {Z A M : Type} [CommRing Z] [Algebra ℂ Z] [CommRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M] [Module Z M] [IsScalarTower ℂ Z M]
    (φ : Z →ₐ[ℂ] A) (hφ : FiniteDimensional ℂ φ.range) (v : M)
    (h : ∀ z, φ z = 0 → z • v = 0) : FiniteDimensional ℂ (orbit Z v) := by
  let Q := (LinearMap.toSpanSingleton Z M v).restrictScalars ℂ
  have hd : FiniteDimensional ℂ φ.toLinearMap.range := hφ
  obtain ⟨U,hU,hu⟩ := Multiplicity.bound_range φ.toLinearMap Q hd ⊥ (by infer_instance)
    (fun z hz => h z hz)
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  rintro _ ⟨z,rfl⟩
  exact hu z

end GlnChallenge.Draft.JointCenter.System
end
end -- section

#print axioms GlnChallenge.Draft.JointCenter.System.detCharacter
