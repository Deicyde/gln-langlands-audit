/- Stability of the FC space under central operators, reduced to the
moderate-growth estimate for central derivatives. -/
module
public import KFiniteLie

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter
open Matrix Matrix.GeneralLinearGroup AutomorphicForm Filter
open scoped IsDedekindDomain.FiniteAdeleRing Matrix.Norms.Frobenius Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ}
local notation "H" => GL (Fin m) 𝔸ᶠ[ℤ, ℚ]
local notation "G" => GL (Fin m) ℝ

lemma smooth_continuous (φ : smoothGL (Fin m)) : Continuous φ.val := by
  have he : φ.val = extendGL φ.val ∘ (fun y : G => y.val) :=
    funext fun y => (extendGL_coe φ.property y).symm
  rw [he]
  exact (contDiffOn_extendGL φ.property).continuousOn.comp_continuous
    Units.continuous_val (fun x => isUnit_coe x)

/-- The open finite level makes the whole family of smooth functions
locally constant in the finite variable, even after differentiation. -/
lemma smooth_of_level (Y : Slices m) (U : Subgroup H) (ho : IsOpen (U : Set H))
    (hfix : ∀ u ∈ U, ∀ x : H, Y (x * u) = Y x) : IsSmoothAdelic (flatten m Y) := by
  have hloc : IsLocallyConstant Y := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ht : Tendsto (fun y : H => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
      have h : Tendsto (fun y : H => x⁻¹ * y) (𝓝 x) (𝓝 (x⁻¹ * x)) :=
        (continuous_const.mul continuous_id : Continuous (fun y : H => x⁻¹ * y)).tendsto x
      rwa [inv_mul_cancel] at h
    filter_upwards [ht (ho.mem_nhds U.one_mem)] with y hy
    simpa using hfix (x⁻¹ * y) hy x
  refine ⟨?_, fun y => hloc.comp (fun φ => φ.val y), fun x => (Y x).property⟩
  rw [continuous_iff_continuousAt]
  intro p
  apply ((smooth_continuous (Y p.1)).comp continuous_snd).continuousAt.congr
  filter_upwards [continuous_fst.continuousAt.eventually (hloc.eventually_eq p.1)] with q hq
  change (Y p.1).val q.2 = (Y q.1).val q.2
  rw [hq]

/-- Left translation commutes with the invariant differential operators. -/
lemma left_action (u : universalEnveloping (Fin m)) (g : G) :
    ∀ φ ψ : smoothGL (Fin m), (∀ y, φ.val (g * y) = ψ.val y) →
      ∀ y, (envelopingAction u φ).val (g * y) = (envelopingAction u ψ).val y := by
  let : LieRing (Matrix (Fin m) (Fin m) ℂ) := LieRing.ofAssociativeRing
  obtain ⟨t, rfl⟩ := (show Function.Surjective
    (UniversalEnvelopingAlgebra.mkAlgHom ℂ (Matrix (Fin m) (Fin m) ℂ))
    from RingCon.mkₐ_surjective _) u
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    intro φ ψ h y
    simp [Module.algebraMap_end_apply, h]
  | ι X =>
    intro φ ψ h y
    have e (Y : Matrix (Fin m) (Fin m) ℝ) :
        (lieDeriv Y φ).val (g * y) = (lieDeriv Y ψ).val y := by
      simp only [coe_lieDeriv, lieDerivFun, mul_assoc, h]
    simp only [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply',
      show lieDerivHom X = lieDerivC X from rfl, lieDerivC,
      LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, SetLike.val_smul,
      Pi.add_apply, Pi.smul_apply, e]
  | mul a b ha hb =>
    intro φ ψ h y
    simp only [map_mul, Module.End.mul_apply]
    exact ha _ _ (hb _ _ h) y
  | add a b ha hb =>
    intro φ ψ h y
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
      ha φ ψ h y, hb φ ψ h y]

lemma center_finite (f : automorphicForms (Fin m)) (z : Center m) :
    IsZFinite ℂ (Center m) (z • archSlices f) := by
  obtain ⟨I, hI, hann⟩ := (show IsZFinite ℂ (Center m) (archSlices f) from f.property.zFinite)
  refine ⟨I, hI, fun w hw => ?_⟩
  rw [smul_comm w z, hann w hw, smul_zero]

/-- For each specific central derivative, the FC axioms other than growth
follow from those for the original form. -/
theorem automorphic_iff_growth (f : automorphicForms (Fin m)) (z : Center m) :
    IsAutomorphicForm (flatten m (z • archSlices f)) ↔
      ∀ x, IsSlowlyIncreasing ((z • archSlices f) x).val := by
  refine ⟨fun h => h.slowlyIncreasing, fun hg => ?_⟩
  obtain ⟨U, ho, hc, hU⟩ := f.property.right_invariant
  have hfix (u : H) (hu : u ∈ U) (x : H) :
      (z • archSlices f) (x * u) = (z • archSlices f) x := by
    have eq : archSlices f (x * u) = archSlices f x :=
      Subtype.ext (funext fun y => hU u hu (x, y))
    rw [Pi.smul_apply, Pi.smul_apply, eq]
  refine ⟨smooth_of_level _ U ho hfix, ?_, ⟨U, ho, hc, ?_⟩, ?_, center_finite f z, hg⟩
  · intro γ hγ x
    exact left_action z.val γ.2 (archSlices f (γ.1 * x.1)) (archSlices f x.1)
      (fun y => f.property.left_invariant γ hγ (x.1, y)) x.2
  · intro u hu x
    exact congrArg (fun φ : smoothGL (Fin m) => φ.val x.2) (hfix u hu x.1)
  · exact kFinite_enveloping z.val (archSlices f) f.property.kFinite

def CenterGrowth : Prop :=
  ∀ (m : ℕ) (f : automorphicForms (Fin m)) (z : Center m),
    ∀ x, IsSlowlyIncreasing ((z • archSlices f) x).val

theorem stable_iff_growth : Stable ↔ CenterGrowth := by
  constructor
  · intro h m f z
    obtain ⟨g, hg⟩ := h m f z
    rw [← hg]
    exact g.property.slowlyIncreasing
  · intro h m f z
    exact ⟨⟨flatten m (z • archSlices f), (automorphic_iff_growth f z).mpr (h m f z)⟩,
      funext fun _ => Subtype.ext rfl⟩
end GlnChallenge.Draft.JointCenter
end
end
#print axioms GlnChallenge.Draft.JointCenter.stable_iff_growth
