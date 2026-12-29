/- Joint eigenvectors for the infinitesimal center of the FC definition. -/
module
public import FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.Algebraic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter
open Matrix Matrix.GeneralLinearGroup AutomorphicForm
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

section General
variable {Z M : Type*} [CommRing Z] [Algebra ℂ Z] [AddCommGroup M] [Module ℂ M]
    [Module Z M] [IsScalarTower ℂ Z M]

def orbit (Z : Type*) [CommRing Z] [Algebra ℂ Z] [Module Z M] [IsScalarTower ℂ Z M]
    (v : M) : Submodule ℂ M :=
  LinearMap.range ((LinearMap.toSpanSingleton Z M v).restrictScalars ℂ)

lemma mem_orbit {x v : M} : x ∈ orbit Z v ↔ ∃ z : Z, z • v = x := Iff.rfl

lemma self_mem_orbit (v : M) : v ∈ orbit Z v := mem_orbit.mpr ⟨1, one_smul Z v⟩

lemma orbit_le {x v : M} (h : x ∈ orbit Z v) : orbit Z x ≤ orbit Z v := by
  obtain ⟨z, rfl⟩ := mem_orbit.mp h
  intro y hy
  obtain ⟨w, rfl⟩ := mem_orbit.mp hy
  exact mem_orbit.mpr ⟨w * z, mul_smul w z v⟩

/-- The FC finite-codimension annihilator really gives a finite-dimensional
space of slices. The argument works for any commutative complex algebra. -/
lemma orbit_finite {v : M} (hf : IsZFinite ℂ Z v) : FiniteDimensional ℂ (orbit Z v) := by
  obtain ⟨I, hI, hkill⟩ := hf
  let F := I.liftQ (LinearMap.toSpanSingleton Z M v) (fun _ h => hkill _ h)
  have hmem (u : Z ⧸ I) : F u ∈ orbit Z v := by
    obtain ⟨z, rfl⟩ := I.mkQ_surjective u
    exact mem_orbit.mpr ⟨z, rfl⟩
  apply FiniteDimensional.of_surjective ((F.restrictScalars ℂ).codRestrict (orbit Z v) hmem)
  rintro ⟨x, hx⟩
  obtain ⟨z, rfl⟩ := mem_orbit.mp hx
  exact ⟨I.mkQ z, rfl⟩

variable [SMulCommClass Z ℂ M]

lemma eigenLine {x : M} (hx : x ≠ 0) (h : ∀ z : Z, ∃ a : ℂ, z • x = a • x) :
    ∃ χ : Z →ₐ[ℂ] ℂ, ∀ z : Z, z • x = χ z • x := by
  choose c hc using h
  have cancel {a b : ℂ} (h : a • x = b • x) : a = b := smul_left_injective ℂ hx h
  refine ⟨{ toFun := c
            map_one' := cancel (by rw [← hc, one_smul, one_smul])
            map_mul' := fun a b => cancel (by
              rw [← hc, mul_smul, hc b, smul_comm a, hc a, ← mul_smul, mul_comm])
            map_zero' := cancel (by rw [← hc, zero_smul, zero_smul])
            map_add' := fun a b => cancel (by rw [← hc, add_smul, add_smul, hc a, hc b])
            commutes' := fun a => cancel (by rw [← hc, algebraMap_smul]; rfl) }, hc⟩

/-- Choose an orbit of minimum positive dimension. For each central operator
the span of any of its eigenvectors is still invariant under the entire center,
hence must be this minimum orbit. -/
theorem exists_joint {v : M} (hv : v ≠ 0) (hf : IsZFinite ℂ Z v) :
    ∃ (c : Z) (χ : Z →ₐ[ℂ] ℂ), c • v ≠ 0 ∧ ∀ z : Z, z • (c • v) = χ z • (c • v) := by
  classical
  let P := fun d : ℕ => ∃ x ∈ orbit Z v, x ≠ 0 ∧ Module.finrank ℂ (orbit Z x) = d
  have hP : ∃ d, P d := ⟨_, v, self_mem_orbit _, hv, rfl⟩
  obtain ⟨x, hx, hn, hd⟩ := Nat.find_spec hP
  have := orbit_finite hf
  have := Submodule.finiteDimensional_of_le (orbit_le hx)
  have : Nontrivial (orbit Z x) := ⟨⟨⟨x, self_mem_orbit _⟩, 0, fun e =>
    hn (congrArg Subtype.val e)⟩⟩
  have he (z : Z) : ∃ μ : ℂ, z • x = μ • x := by
    let T : Module.End ℂ M := Algebra.lsmul ℂ ℂ M z
    have hT (y : M) (hy : y ∈ orbit Z x) : T y ∈ orbit Z x :=
      orbit_le hy (mem_orbit.mpr ⟨z, rfl⟩)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T.restrict hT)
    obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
    have hny : y.val ≠ 0 := fun e => hy.2 (Subtype.ext e)
    have hle : orbit Z y.val ≤ orbit Z x := orbit_le y.property
    have hmin : Module.finrank ℂ (orbit Z x) ≤ Module.finrank ℂ (orbit Z y.val) := by
      rw [hd]
      exact Nat.find_min' hP ⟨_, orbit_le hx y.property, hny, rfl⟩
    have hxy : x ∈ orbit Z y.val := by
      rw [Submodule.eq_of_le_of_finrank_le hle hmin]
      exact self_mem_orbit _
    obtain ⟨w, hw⟩ := mem_orbit.mp hxy
    have hzy : z • y.val = μ • y.val := congrArg Subtype.val hy.apply_eq_smul
    refine ⟨μ, ?_⟩
    calc
      z • x = z • (w • y.val) := congrArg (z • ·) hw.symm
      _ = μ • (w • y.val) := by rw [smul_comm z w, hzy, smul_comm w μ]
      _ = μ • x := congrArg (μ • ·) hw
  obtain ⟨χ, hχ⟩ := eigenLine hn he
  obtain ⟨c, rfl⟩ := mem_orbit.mp hx
  exact ⟨c, χ, hn, hχ⟩

end General
end GlnChallenge.Draft.JointCenter
end
end
