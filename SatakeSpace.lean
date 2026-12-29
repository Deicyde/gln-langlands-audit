import SatakeUnramified

/-! ## The upper triangular group and the normalized induction space -/

noncomputable section
namespace GlnChallenge.Draft
open NumberField Matrix
open RamanujanSelberg (Pl Unif KO blockScalarDiagonal)
open LocalCorrespondence (lf Irr Ind)
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace PrincipalGeneration

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V]

def Smooth (f : G → V) : Prop := IsOpen {k | ∀ g, f (g*k) = f g}

omit [AddCommGroup V] [Module ℂ V] in
theorem smoothOf (f : G → V) (U : Set G) (ho : IsOpen U) (hu : 1 ∈ U)
    (h : ∀ u ∈ U, ∀ g, f (g*u) = f g) : Smooth f := by
  apply isOpen_iff_forall_mem_open.mpr
  intro k hk
  refine ⟨_,?_,ho.preimage (continuous_const (y := k⁻¹) |>.mul continuous_id),?_⟩
  · intro x hx g
    simpa only [mul_assoc, mul_inv_cancel_left] using (h (k⁻¹*x) hx (g*k)).trans (hk g)
  · change k⁻¹ * k ∈ U
    simpa using hu

def space (B : Subgroup G) (χ : G → ℂ) : Submodule ℂ (G → V) where
  carrier := {f | Smooth f ∧ ∀ b ∈ B, ∀ x, f (b*x) = χ b • f x}
  zero_mem' := by simp [Smooth]
  add_mem' := by
    intro f g hf hg
    refine ⟨smoothOf _ _ (IsOpen.inter hf.1 hg.1) (by constructor <;> simp) ?_,?_⟩
    · intro k hk x
      simp only [Pi.add_apply,hk.1 x,hk.2 x]
    · intro b hb x
      rw [Pi.add_apply,Pi.add_apply,hf.2 _ hb,hg.2 _ hb,smul_add]
  smul_mem' := by
    intro a f hf
    refine ⟨smoothOf _ _ hf.1 (by simp) ?_,?_⟩
    · intro k hk x
      simp only [Pi.smul_apply,hk x]
    · intro b hb x
      rw [Pi.smul_apply,Pi.smul_apply,hf.2 _ hb,smul_comm]


structure Law (B K : Subgroup G) (χ : G → ℂ) : Prop where
  mul (x y) : x ∈ B → y ∈ B → χ (x*y) = χ x * χ y
  unit (x) : x ∈ B → x ∈ K → χ x = 1


variable {n : ℕ} {v : Pl ℚ}

def upper (v : Pl ℚ) (n : ℕ) : Subgroup ((lf v).G n) where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := by
    intro i j h
    exact Matrix.one_apply_ne (show i ≠ j from (show j < i from h).ne')
  mul_mem' h h' := Matrix.BlockTriangular.mul h h'
  inv_mem' := by
    intro p hp
    let _ : Invertible p.val := p.invertible
    change (p⁻¹).val.BlockTriangular id
    rw [GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hp

theorem valUnit (x : (lf v).K) :
    x ∈ v.adicCompletionIntegers ℚ ↔ ‖x‖ ≤ 1 := by
  rw [NumberField.FinitePlace.norm_def]
  change Valued.v x ≤ 1 ↔ _
  rw [← (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le]
  simp

theorem integral (g : (lf v).G n) : g ∈ KO v n ↔
    (∀ i j, ‖g.val i j‖ ≤ 1) ∧ (∀ i j, ‖(g⁻¹).val i j‖ ≤ 1) := by
  simp_rw [← valUnit]
  let U := (v.adicCompletionIntegers ℚ).toSubring
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨fun i j => (h.val i j).2, fun i j => (h.inv i j).2⟩
  · rintro ⟨h, h'⟩
    let x := Matrix.of fun i j => (⟨g.val i j, h i j⟩ : U)
    let y := Matrix.of fun i j => (⟨g.inv i j, h' i j⟩ : U)
    have inj : Function.Injective (U.subtype.mapMatrix (m := Fin n)) := by
      intro a b h
      apply Matrix.ext
      intro i j
      exact Subtype.ext (congrArg (fun m => m i j) h)
    have hx : U.subtype.mapMatrix x = g.val := rfl
    have hy : U.subtype.mapMatrix y = (g⁻¹).val := rfl
    exact ⟨⟨x,y,inj (by rw [map_mul,hx,hy,g.mul_inv,map_one]),
      inj (by rw [map_mul,hx,hy,g.inv_mul,map_one])⟩,Units.ext rfl⟩

end PrincipalGeneration
end GlnChallenge.Draft
end

#print axioms GlnChallenge.Draft.PrincipalGeneration.integral
