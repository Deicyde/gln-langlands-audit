/- A quotient character of a commuting family in finite dimension occurs on a line.
The resulting line can lie inside the kernel of the quotient map. -/
module
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Module Module.End
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Any family, possibly infinite, of commuting operators acting by specified
scalars on a nonzero quotient has the same joint character on a line in V. -/
theorem simultaneous (T : ι → End ℂ V) (a : ι → ℂ)
    (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (W : Submodule ℂ V) (hw : W ≠ ⊤)
    (hq : ∀ i x, T i x - a i • x ∈ W) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, T i x = a i • x := by
  classical
  let stable (U : Submodule ℂ V) := ∀ i, ∀ x ∈ U, T i x ∈ U
  let S : Set (Submodule ℂ V) := {U | stable U ∧ ¬ U ≤ W}
  have ht : (⊤ : Submodule ℂ V) ∈ S := ⟨fun _ _ _ => Submodule.mem_top, by simpa using hw⟩
  obtain ⟨U, ⟨hU, hu⟩, hmin⟩ := WellFoundedLT.exists_minimal
    (inferInstance : WellFoundedLT (Submodule ℂ V)) S ⟨_, ht⟩
  let R : Set (Submodule ℂ V) := {B | stable B ∧ B ≤ U ∧ B ≠ ⊥}
  have hne : U ≠ ⊥ := fun h => hu (h ▸ bot_le)
  obtain ⟨B, ⟨hB, hBU, hb⟩, hsmall⟩ := WellFoundedLT.exists_minimal
    (inferInstance : WellFoundedLT (Submodule ℂ V)) R ⟨U, hU, le_rfl, hne⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  refine ⟨x, hx0, fun i => ?_⟩
  have : Nontrivial B := ⟨⟨⟨x,hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  let L : End ℂ B := (T i).restrict (fun y hy => hB i y hy)
  obtain ⟨c, hc⟩ := L.exists_eigenvalue
  obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
  have hz' : T i z.val = c • z.val := congrArg Subtype.val hz.apply_eq_smul
  have hz0 : z.val ≠ 0 := fun h => hz.2 (Subtype.ext h)
  have he : B ≤ B ⊓ (T i).eigenspace c := by
    refine hsmall ⟨?_, inf_le_left.trans hBU, ?_⟩ inf_le_left
    · intro j y hy
      refine ⟨hB j y hy.1, mem_eigenspace_iff.mpr ?_⟩
      rw [comm, mem_eigenspace_iff.mp hy.2, map_smul]
    · intro h
      have hzmem : z.val ∈ B ⊓ (T i).eigenspace c :=
        ⟨z.property, mem_eigenspace_iff.mpr hz'⟩
      rw [h] at hzmem
      exact hz0 hzmem
  have hca : c = a i := by
    by_contra hdiff
    let D := T i - c • (LinearMap.id : End ℂ V)
    have Dapp (y : V) : D y = T i y - c • y := rfl
    have hDU : U.map D ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      exact U.sub_mem (hU i y hy) (U.smul_mem c hy)
    have hinv : stable (U.map D) := by
      rintro j _ ⟨y, hy, rfl⟩
      exact ⟨T j y, hU j y hy, by rw [Dapp, Dapp, comm, map_sub, map_smul]⟩
    have hnot : ¬ U.map D ≤ W := by
      intro h
      apply hu
      intro y hy
      have h1 := W.sub_mem (hq i y) (h (Submodule.mem_map_of_mem hy))
      rw [Dapp, sub_sub_sub_cancel_left, ← sub_smul] at h1
      simpa [smul_smul, sub_ne_zero.mpr hdiff] using W.smul_mem (c - a i)⁻¹ h1
    have hback : U ≤ U.map D := hmin ⟨hinv, hnot⟩ hDU
    let D' : End ℂ U := D.restrict fun y hy => hDU (Submodule.mem_map_of_mem hy)
    have surj : Function.Surjective D' := by
      intro y
      obtain ⟨w, hw', eq⟩ := hback y.property
      exact ⟨⟨w,hw'⟩, Subtype.ext eq⟩
    have hi := LinearMap.injective_iff_surjective.mpr surj
    apply hz0
    have eq : D' ⟨z.val, hBU z.property⟩ = D' 0 := by
      rw [map_zero]
      exact Subtype.ext (show D z.val = 0 from sub_eq_zero.mpr hz')
    exact congrArg Subtype.val (hi eq)
  rw [← hca]
  exact mem_eigenspace_iff.mp (he hx).2

/-- It suffices to know the quotient equations on a single nonzero class.
The common preimage of the eigenspaces is invariant by commutation. -/
theorem simultaneousClass (T : ι → End ℂ V) (a : ι → ℂ)
    (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (W : Submodule ℂ V) (hw : ∀ i x, x ∈ W → T i x ∈ W)
    {v : V} (hv : v ∉ W) (hq : ∀ i, T i v - a i • v ∈ W) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, T i x = a i • x := by
  let U := ⨅ i, W.comap (T i - a i • (LinearMap.id : End ℂ V))
  have mem (x : V) : x ∈ U ↔ ∀ i, T i x - a i • x ∈ W := by unfold U; rw [Submodule.mem_iInf]; rfl
  have stab (j : ι) (x : V) (h : x ∈ U) : T j x ∈ U := by
    refine (mem _).mpr fun i => ?_
    have he := hw j _ ((mem _).mp h i)
    rw [map_sub, map_smul, comm] at he
    exact he
  let R : ι → End ℂ U := fun i => (T i).restrict (stab i)
  have hR : ∀ i j x, R i (R j x) = R j (R i x) :=
    fun i j x => Subtype.ext (comm i j x.val)
  have hne : W.comap U.subtype ≠ ⊤ := by
    intro h
    have hmem : (⟨v, (mem _).mpr hq⟩ : U) ∈ W.comap U.subtype := h.symm ▸ Submodule.mem_top
    exact hv hmem
  obtain ⟨x, hx, he⟩ := simultaneous R a hR (W.comap U.subtype) hne
    (fun i y => (mem _).mp y.property i)
  exact ⟨x.val, fun h => hx (Subtype.ext h), fun i => congrArg Subtype.val (he i)⟩

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.simultaneous
#print axioms GlnChallenge.Draft.simultaneousClass
