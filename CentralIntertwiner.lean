module
public import CentralTransport
public import PrincipalSeries

/-! # A real Lie intertwiner preserves the whole central character -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Smooth
open Matrix Matrix.GeneralLinearGroup AutomorphicForm JointCenter Transport
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] {n : ℕ}
local notation "𝔤" => Matrix (Fin n) (Fin n) ℂ
local notation "𝔯" => Matrix (Fin n) (Fin n) ℝ
local notation "𝒰" => universalEnveloping (Fin n)
local notation "R" => GL (Fin n) ℝ
local notation "V" => smoothGL (Fin n)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)

variable (e : G ≃* Points n) (j : GL (Fin n) ℝ →* G) (he : ∀ a, e (j a) = (1,a))
  (W : Submodule ℂ (G → ℂ)) (hd : ∀ f ∈ W, ∀ X, rightDerivative j X f ∈ W)
  (M : Set (GL (Fin n) ℝ → ℂ)) (T : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] (G → ℂ))

private def Intertwines (u : 𝒰) : Prop :=
  ∀ f : V, f.val ∈ M → ∀ Y : Slices n, ev e Y = T f.val →
    T (envelopingAction u f).val - ev e (act u Y) ∈ W

private lemma intertwines_add {u v : 𝒰}
    (hu : Intertwines e W M T u) (hv : Intertwines e W M T v) :
    Intertwines e W M T (u+v) := by
  intro f hf Y hY
  have ha : act (u+v) Y = act u Y + act v Y := by funext; simp [act]
  rw [ha, map_add, map_add, LinearMap.add_apply]
  change T ((_ : V).val + (_ : V).val) - _ ∈ W
  rw [map_add, ← sub_add_sub_comm]
  exact W.add_mem (hu f hf Y hY) (hv f hf Y hY)

private lemma intertwines_smul {u : 𝒰} (hu : Intertwines e W M T u) (c : ℂ) :
    Intertwines e W M T (c • u) := by
  intro f hf Y hY
  have ha : act (c • u) Y = c • act u Y := by funext; simp [act]
  rw [ha, map_smul, map_smul, LinearMap.smul_apply]
  change T (c • (_ : V).val) - _ ∈ W
  rw [map_smul, ← smul_sub]
  exact W.smul_mem c (hu f hf Y hY)

variable (hm : ∀ f : smoothGL (Fin n), f.val ∈ M → ∀ X, (lieDeriv X f).val ∈ M)
  (hs : ∀ f ∈ M, ∃ Y, ev e Y = T f)
  (ht : ∀ f : smoothGL (Fin n), f.val ∈ M → ∀ X,
    T (lieDeriv X f).val - rightDerivative j X (T f.val) ∈ W)

include he hd hm hs ht

private lemma intertwines_right {u : 𝒰} (hu : Intertwines e W M T u) (A : 𝔯) :
    Intertwines e W M T (u * ι (A.map Complex.ofReal)) := by
  intro f hf Y hY
  obtain ⟨Z,hZ⟩ := hs _ (hm f hf A)
  have hdiff : ev e (Z - D A Y) ∈ W := by
    rw [map_sub, hZ, eval_D e j he, hY]
    exact ht f hf A
  have hw : ev e (act u (Z - D A Y)) ∈ W :=
    realize_act_mem e W j he hd u _ hdiff
  have hact : act u (Z - D A Y) = act u Z - act u (D A Y) := by
    funext; simp only [act, Pi.sub_apply, map_sub]
  have hu' : envelopingAction (ι (A.map Complex.ofReal)) = lieDeriv A := by
    rw [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact complex_direction A
  have heq : act (u * ι (A.map Complex.ofReal)) Y = act u (D A Y) := by
    funext x
    simp only [act, map_mul, Module.End.mul_apply, hu', D]
  rw [hact, map_sub] at hw
  rw [heq, map_mul, Module.End.mul_apply, hu']
  simpa only [sub_add_sub_cancel] using W.add_mem (hu _ (hm f hf A) Z hZ) hw

private theorem intertwines_all (u : 𝒰) : Intertwines e W M T u := by
  suffices ∀ v, Intertwines e W M T v → Intertwines e W M T (v*u) by
    rw [← one_mul u]
    apply this
    intro f hf Y hY
    rw [map_one, Module.End.one_apply, show act 1 Y = Y from by funext; simp [act], hY, sub_self]
    exact W.zero_mem
  obtain ⟨x, rfl⟩ := (show Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ 𝔤)
    from RingCon.mkₐ_surjective _) u
  induction x using TensorAlgebra.induction with
  | algebraMap c =>
    intro v hv
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    exact intertwines_smul e W M T hv c
  | «ι» X =>
    intro v hv
    have hx : X = (X.map Complex.re).map Complex.ofReal +
        Complex.I • (X.map Complex.im).map Complex.ofReal := by
      ext i j
      simp [mul_comm Complex.I]
    change Intertwines _ _ _ _ (v * ι X)
    rw [hx, map_add, map_smul, mul_add, mul_smul_comm]
    apply intertwines_add
    · exact intertwines_right e j he W hd M T hm hs ht hv _
    · exact intertwines_smul e W M T (intertwines_right e j he W hd M T hm hs ht hv _) _
  | add x y hx hy =>
    intro v hv
    rw [map_add, mul_add]
    exact intertwines_add e W M T (hx v hv) (hy v hv)
  | mul x y hx hy =>
    intro v hv
    rw [map_mul, ← mul_assoc]
    exact hy _ (hx _ hv)

theorem principal_image {μ : Fin n → ℂ} {f : V} (hf : f.val ∈ M) (hi : HC.Induced μ f) :
    T f.val ∈ locus e W (HC.Character.character (μ - rho n)) := by
  obtain ⟨Y, hY⟩ := hs _ hf
  refine ⟨Y, hY, fun z => ?_⟩
  have h := intertwines_all e j he W hd M T hm hs ht z.val f hf Y hY
  rw [hi.central z] at h
  let c := HC.Character.character (μ - rho n) z
  change T (c • f.val) - ev e (z • Y) ∈ W at h
  rw [map_smul, ← hY] at h
  rw [map_sub, map_smul (ev e) (HC.Character.character (μ - rho n) z) Y]
  simpa only [neg_sub] using W.neg_mem h

end GlnChallenge.Draft.Smooth
end
end
#print axioms GlnChallenge.Draft.Smooth.principal_image
