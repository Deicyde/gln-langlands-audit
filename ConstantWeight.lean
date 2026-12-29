/- The infinitesimal character of the constant automorphic form in the
   Formal Conjectures draft. The proof needs only triangular spanning
   and separation of the strictly positive grades. -/
module
public import FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.Algebraic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace GlnChallenge.Draft.ConstantWeight
open Matrix Matrix.GeneralLinearGroup
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ}
local notation "𝔤" => Matrix (Fin m) (Fin m) ℂ
local notation "𝒰" => universalEnveloping (Fin m)
local notation "𝒥" => vermaAnnihilator (0 : Fin m → ℂ)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)

lemma leftIdeal (x : 𝒰) {y : 𝒰} (hy : y ∈ 𝒥) : x * y ∈ 𝒥 := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨v, w, hw, rfl⟩ := h
    rw [← mul_assoc]
    exact mul_mem_vermaAnnihilator _ hw
  | zero => rw [mul_zero]; exact (𝒥).zero_mem
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact (𝒥).add_mem h₁ h₂
  | smul c _ _ h => rw [mul_smul_comm]; exact (𝒥).smul_mem c h

lemma diag_mem (d : Fin m → ℂ) : ι (diagonal d) ∈ 𝒥 := by
  simpa [diagWeight] using diagonal_sub_mem_vermaAnnihilator (0 : Fin m → ℂ) d

/-- Triangular spanning, with no uniqueness or linear independence required. -/
inductive Tri : 𝒰 → Prop where
  | one : Tri 1
  | ideal {x : 𝒰} (h : x ∈ 𝒥) : Tri x
  | add {x y : 𝒰} (hx : Tri x) (hy : Tri y) : Tri (x + y)
  | smul (c : ℂ) {x : 𝒰} (hx : Tri x) : Tri (c • x)
  | lower {i j : Fin m} (h : j < i) (c : ℂ) {x : 𝒰} (hx : Tri x) :
      Tri (ι (single i j c) * x)

lemma tri_sum {α : Type} (s : Finset α) (f : α → 𝒰) (h : ∀ i, Tri (f i)) :
    Tri (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .ideal (𝒥).zero_mem
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact .add (h a) ih

lemma tri_matrix (X : 𝔤) : Tri (ι X) := by
  rw [matrix_eq_sum_single X]
  simp only [map_sum]
  apply tri_sum
  intro i
  apply tri_sum
  intro j
  rcases lt_trichotomy i j with h | rfl | h
  · apply Tri.ideal
    apply ι_mem_vermaAnnihilator_of_isStrictlyUpper
    intro a b hba
    exact single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact h.not_ge hba)
  · rw [← diagonal_single]
    exact .ideal (diag_mem _)
  · simpa only [mul_one] using Tri.lower h (X i j) Tri.one

lemma tri_mul_matrix {x : 𝒰} (hx : Tri x) (X : 𝔤) : Tri (ι X * x) := by
  induction hx generalizing X with
  | one => rw [mul_one]; exact tri_matrix X
  | ideal h => exact .ideal (leftIdeal _ h)
  | add _ _ h₁ h₂ => rw [mul_add]; exact .add (h₁ X) (h₂ X)
  | smul c _ h => rw [mul_smul_comm]; exact .smul c (h X)
  | @lower i j h c x _ ih =>
    let Y := single i j c
    have e : ι X * (ι Y * x) = ι ⁅X,Y⁆ * x + ι Y * (ι X * x) := by
      rw [LieHom.map_lie, Ring.lie_def]
      noncomm_ring
    rw [e]
    exact .add (ih _) (.lower h c (ih X))

lemma tri_all (x : 𝒰) : Tri x := by
  suffices ∀ y : 𝒰, Tri y → Tri (x * y) by simpa using this 1 .one
  obtain ⟨t, rfl⟩ := (show Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ 𝔤)
    from RingCon.mkₐ_surjective _) x
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    intro y hy
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact .smul c hy
  | «ι» X => exact fun _ h => tri_mul_matrix h X
  | mul a b ha hb =>
    intro y hy
    rw [map_mul, mul_assoc]
    exact ha _ (hb _ hy)
  | add a b ha hb =>
    intro y hy
    rw [map_add, add_mul]
    exact .add (ha _ hy) (hb _ hy)

/-- Grade by the adjoint action of diag(0,1,...,m-1). -/
def grade : 𝒰 →ₗ[ℂ] 𝒰 where
  toFun x := ι (diagonal fun i => (i.val : ℂ)) * x - x * ι (diagonal fun i => (i.val : ℂ))
  map_add' a b := by noncomm_ring
  map_smul' c x := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

lemma grade_mem {x : 𝒰} (h : x ∈ 𝒥) : grade x ∈ 𝒥 :=
  (𝒥).sub_mem (leftIdeal _ h) (leftIdeal x (diag_mem _))

lemma grade_mul (x y : 𝒰) : grade (x * y) = grade x * y + x * grade y := by
  simp only [grade, LinearMap.coe_mk, AddHom.coe_mk]
  noncomm_ring

lemma grade_lower (i j : Fin m) (h : j < i) (c : ℂ) :
    grade (ι (single i j c)) = ((i.val - j.val : ℕ) : ℂ) • ι (single i j c) := by
  let D : 𝔤 := diagonal fun i => (i.val : ℂ)
  change ⁅ι D, ι (single i j c)⁆ = _
  rw [← LieHom.map_lie, ← map_smul]
  apply congrArg ι
  rw [Ring.lie_def]
  ext a b
  simp only [D, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, single_apply, Nat.cast_sub (Nat.le_of_lt h)]
  split
  · obtain ⟨rfl, rfl⟩ := ‹i = a ∧ j = b›
    ring
  · simp

/-- Span of the eigenvectors whose grades lie in {1,...,n}. -/
def pos (m n : ℕ) : Submodule ℂ (universalEnveloping (Fin m)) :=
  Submodule.span ℂ {x | ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ grade x = (k : ℂ) • x}

lemma pos_mono {n n' : ℕ} (h : n ≤ n') : pos m n ≤ pos m n' := by
  apply Submodule.span_mono
  rintro x ⟨k, hk, hkn, hx⟩
  exact ⟨k, hk, hkn.trans h, hx⟩

lemma pos_mul {x y : 𝒰} {k n : ℕ} (hk : 0 < k) (hx : grade x = (k : ℂ) • x)
    (hy : y ∈ pos m n) : x * y ∈ pos m (k + n) := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨d, _, hdn, hd⟩ := h
    apply Submodule.subset_span
    refine ⟨k + d, by omega, by omega, ?_⟩
    rw [grade_mul, hx, hd, smul_mul_assoc, mul_smul_comm, Nat.cast_add, add_smul]
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

lemma split_grades (x : 𝒰) :
    ∃ (c : ℂ) (y : 𝒰) (n : ℕ), y ∈ pos m n ∧ x - (c • (1 : 𝒰) + y) ∈ 𝒥 := by
  induction tri_all x with
  | one => exact ⟨1, 0, 0, Submodule.zero_mem _, by simp⟩
  | ideal h => exact ⟨0, 0, 0, Submodule.zero_mem _, by simpa using h⟩
  | @add a b _ _ ha hb =>
    obtain ⟨c, y, n, hy, h⟩ := ha
    obtain ⟨d, z, l, hz, h'⟩ := hb
    refine ⟨c + d, y + z, max n l, Submodule.add_mem _ (pos_mono (le_max_left _ _) hy)
      (pos_mono (le_max_right _ _) hz), ?_⟩
    rw [add_smul, add_add_add_comm (c • (1 : 𝒰)) (d • (1 : 𝒰)), ← sub_add_sub_comm]
    exact (𝒥).add_mem h h'
  | smul c _ ih =>
    obtain ⟨d, y, n, hy, h⟩ := ih
    refine ⟨c * d, c • y, n, Submodule.smul_mem _ _ hy, ?_⟩
    rw [← smul_smul, ← smul_add, ← smul_sub]
    exact (𝒥).smul_mem _ h
  | @lower i j h c u _ ih =>
    obtain ⟨d, y, n, hy, h'⟩ := ih
    let X := ι (single i j c)
    let k := i.val - j.val
    have hk : 0 < k := Nat.sub_pos_of_lt h
    have hX : grade X = (k : ℂ) • X := grade_lower i j h c
    have hmem : X ∈ pos m (k + n) :=
      Submodule.subset_span ⟨k, hk, Nat.le_add_right _ _, hX⟩
    refine ⟨0, d • X + X * y, k + n, Submodule.add_mem _
      (Submodule.smul_mem _ _ hmem) (pos_mul hk hX hy), ?_⟩
    simpa only [mul_sub, mul_add, mul_smul_comm, mul_one, zero_smul, zero_add] using
      leftIdeal X h'

/-- Applying (n+1) - ad(H) removes the largest possible grade. -/
lemma remove_top {x : 𝒰} {n : ℕ} (hx : x ∈ pos m (n+1)) :
    ((n+1 : ℕ) : ℂ) • x - grade x ∈ pos m n := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨d, h0, hn, hd⟩ := h
    rcases hn.eq_or_lt with rfl | hlt
    · rw [hd, sub_self]
      exact Submodule.zero_mem _
    · have hmem : x ∈ pos m n := Submodule.subset_span ⟨d, h0, by omega, hd⟩
      rw [hd]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hmem) (Submodule.smul_mem _ _ hmem)
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [smul_add, map_add, ← sub_add_sub_comm]
    exact Submodule.add_mem _ ha hb
  | smul c _ _ ha =>
    rw [map_smul, smul_comm _ c, ← smul_sub]
    exact Submodule.smul_mem _ c ha

lemma reduce_positive {n : ℕ} {x : 𝒰} (hx : x ∈ pos m n) (h : grade x ∈ 𝒥) : x ∈ 𝒥 := by
  induction n generalizing x with
  | zero =>
    have hbot : pos m 0 = ⊥ := by simp [pos]
    rw [hbot, Submodule.mem_bot] at hx
    rw [hx]
    exact (𝒥).zero_mem
  | succ n ih =>
    have h' := ih (remove_top hx) (by
      rw [map_sub, map_smul]
      exact (𝒥).sub_mem ((𝒥).smul_mem _ h) (grade_mem h))
    have h'' := (𝒥).add_mem h' h
    rw [sub_add_cancel] at h''
    exact ((𝒥).smul_mem_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) :
      ((n+1 : ℕ) : ℂ) ≠ 0)).mp h''

lemma central_scalar (z : ↥(centerUniversalEnveloping (Fin m))) :
    ∃ c : ℂ, (z : 𝒰) - c • (1 : 𝒰) ∈ 𝒥 := by
  obtain ⟨c, y, n, hy, h⟩ := split_grades (z : 𝒰)
  have hz : grade (z : 𝒰) = 0 := sub_eq_zero.mpr (Subalgebra.mem_center_iff.mp z.property _)
  have hone : grade (1 : 𝒰) = 0 := by simp [grade]
  have hg := grade_mem h
  rw [map_sub, map_add, map_smul, hz, hone, smul_zero, zero_add, zero_sub,
    Submodule.neg_mem_iff] at hg
  have h' := (𝒥).add_mem h (reduce_positive hy hg)
  rw [← sub_sub, sub_add_cancel] at h'
  exact ⟨c, h'⟩

-- Evaluation on the line of constant functions identifies the scalar.
lemma matrix_kills_one (X : 𝔤) : envelopingAction (ι X) (oneSmoothGL (Fin m)) = 0 := by
  rw [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
  change lieDerivC X (oneSmoothGL (Fin m)) = 0
  simp [lieDerivC, show ∀ Y, lieDeriv Y (oneSmoothGL (Fin m)) = 0 from fun Y =>
    Subtype.ext (by simpa [oneSmoothGL] using lieDerivFun_const Y 1)]

lemma ideal_kills_one {x : 𝒰} (h : x ∈ 𝒥) :
    envelopingAction x (oneSmoothGL (Fin m)) = 0 := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨v, w, hw, rfl⟩ := h
    rw [map_mul, Module.End.mul_apply]
    have h₀ : envelopingAction w (oneSmoothGL (Fin m)) = 0 := by
      rcases hw with ⟨X, _, rfl⟩ | ⟨d, rfl⟩
      · exact matrix_kills_one _
      · simpa [diagWeight] using matrix_kills_one (diagonal d)
    rw [h₀, map_zero]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | smul c _ _ h => rw [map_smul, LinearMap.smul_apply, h, smul_zero]

lemma highest (m : ℕ) : HasHighestWeight (constantsCharacter (Fin m)) 0 := by
  intro z
  obtain ⟨c, h⟩ := central_scalar z
  have h' := ideal_kills_one h
  rw [map_sub, LinearMap.sub_apply, map_smul, map_one, LinearMap.smul_apply,
    Module.End.one_apply, sub_eq_zero] at h'
  have he : constantsCharacter (Fin m) z = c := by
    change ((envelopingAction z.val (oneSmoothGL (Fin m)) : smoothGL (Fin m)) :
      GL (Fin m) ℝ → ℂ) 1 = c
    rw [h']
    simp [oneSmoothGL]
  rw [he, Algebra.algebraMap_eq_smul_one]
  exact h

end GlnChallenge.Draft.ConstantWeight

namespace GlnChallenge.Draft
open Matrix.GeneralLinearGroup

/-- The constant automorphic form has infinitesimal character of highest
weight zero, hence Harish-Chandra parameter ρ in the draft's convention. -/
theorem constantWeight (m : ℕ) :
    HasInfinitesimalCharacter (⟨fun _ => 1, isAutomorphicForm_one (Fin m)⟩ :
      automorphicForms (Fin m)) (constantsCharacter (Fin m)) ∧
    HasHarishChandraParameter (constantsCharacter (Fin m)) (rho m) := by
  constructor
  · intro z
    funext x
    exact eq_smul_oneSmoothGL_of_mem_span (smul_oneSmoothGL_mem_span z)
  · rw [HasHarishChandraParameter, sub_self]
    exact ConstantWeight.highest m

#print axioms constantWeight
end GlnChallenge.Draft
end
end
