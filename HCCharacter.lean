/- Arbitrary highest weights, by triangular reduction and separation of grades.
This generalizes ConstantWeight.lean and reuses its grading lemmas. -/
module
public import HCWeights
public import ConstantWeight

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC.Character
open Matrix Matrix.GeneralLinearGroup
open ConstantWeight (grade grade_lower grade_mul pos pos_mono pos_mul remove_top)
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ} (lam : Fin m → ℂ)
local notation "𝔤" => Matrix (Fin m) (Fin m) ℂ
local notation "𝒰" => universalEnveloping (Fin m)
local notation "𝒥" => vermaAnnihilator lam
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

/-- Triangular spanning, with no uniqueness or linear independence required. -/
inductive Tri : 𝒰 → Prop where
  | one : Tri 1
  | ideal {x : 𝒰} (h : x ∈ 𝒥) : Tri x
  | add {x y : 𝒰} (hx : Tri x) (hy : Tri y) : Tri (x + y)
  | smul (c : ℂ) {x : 𝒰} (hx : Tri x) : Tri (c • x)
  | lower {i j : Fin m} (h : j < i) (c : ℂ) {x : 𝒰} (hx : Tri x) :
      Tri (ι (single i j c) * x)

lemma tri_sum {α : Type} (s : Finset α) (f : α → 𝒰) (h : ∀ i, Tri lam (f i)) :
    Tri lam (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .ideal (𝒥).zero_mem
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact .add (h a) ih

lemma tri_matrix (X : 𝔤) : Tri lam (ι X) := by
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
    have h := diagonal_sub_mem_vermaAnnihilator lam (Pi.single i (X i i))
    rw [Algebra.algebraMap_eq_smul_one] at h
    simpa using Tri.add (Tri.ideal h) (Tri.smul (diagWeight lam (Pi.single i (X i i))) Tri.one)
  · simpa only [mul_one] using Tri.lower h (X i j) (Tri.one (lam := lam))

lemma tri_mul_matrix {x : 𝒰} (hx : Tri lam x) (X : 𝔤) : Tri lam (ι X * x) := by
  induction hx generalizing X with
  | one => rw [mul_one]; exact tri_matrix lam X
  | ideal h => exact .ideal (leftIdeal lam _ h)
  | add _ _ h₁ h₂ => rw [mul_add]; exact .add (h₁ X) (h₂ X)
  | smul c _ h => rw [mul_smul_comm]; exact .smul c (h X)
  | @lower i j h c x _ ih =>
    let Y := single i j c
    have e : ι X * (ι Y * x) = ι ⁅X,Y⁆ * x + ι Y * (ι X * x) := by
      rw [LieHom.map_lie, Ring.lie_def]
      noncomm_ring
    rw [e]
    exact .add (ih _) (.lower h c (ih X))

lemma tri_all (x : 𝒰) : Tri lam x := by
  suffices ∀ y : 𝒰, Tri lam y → Tri lam (x * y) by simpa using this 1 .one
  obtain ⟨t, rfl⟩ := (show Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ 𝔤)
    from RingCon.mkₐ_surjective _) x
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    intro y hy
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact .smul c hy
  | «ι» X => exact fun _ h => tri_mul_matrix lam h X
  | mul a b ha hb =>
    intro y hy
    rw [map_mul, mul_assoc]
    exact ha _ (hb _ hy)
  | add a b ha hb =>
    intro y hy
    rw [map_add, add_mul]
    exact .add (ha _ hy) (hb _ hy)

lemma grade_mem {x : 𝒰} (h : x ∈ 𝒥) : grade x ∈ 𝒥 := by
  let d := fun i : Fin m => (i.val : ℂ)
  let t := diagWeight lam d
  have ha := leftIdeal lam x (diagonal_sub_mem_vermaAnnihilator lam d)
  rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at ha
  have hb := (𝒥).add_mem ha ((𝒥).smul_mem t h)
  rw [show t = diagWeight lam d from rfl, sub_add_cancel] at hb
  exact (𝒥).sub_mem (leftIdeal lam _ h) hb

lemma split_grades (x : 𝒰) :
    ∃ (c : ℂ) (y : 𝒰) (n : ℕ), y ∈ pos m n ∧ x - (c • (1 : 𝒰) + y) ∈ 𝒥 := by
  induction tri_all lam x with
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
      leftIdeal lam X h'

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
      exact (𝒥).sub_mem ((𝒥).smul_mem _ h) (grade_mem lam h))
    have h'' := (𝒥).add_mem h' h
    rw [sub_add_cancel] at h''
    exact ((𝒥).smul_mem_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) :
      ((n+1 : ℕ) : ℂ) ≠ 0)).mp h''

lemma central_scalar (z : ↥(centerUniversalEnveloping (Fin m))) :
    ∃ c : ℂ, (z : 𝒰) - c • (1 : 𝒰) ∈ 𝒥 := by
  obtain ⟨c, y, n, hy, h⟩ := split_grades lam (z : 𝒰)
  have hz : grade (z : 𝒰) = 0 := sub_eq_zero.mpr (Subalgebra.mem_center_iff.mp z.property _)
  have hone : grade (1 : 𝒰) = 0 := by simp [grade]
  have hg := grade_mem lam h
  rw [map_sub, map_add, map_smul, hz, hone, smul_zero, zero_add, zero_sub,
    Submodule.neg_mem_iff] at hg
  have h' := (𝒥).add_mem h (reduce_positive lam hy hg)
  rw [← sub_sub, sub_add_cancel] at h'
  exact ⟨c, h'⟩

local notation "𝒫" => VermaModel.P m

def value (z : ↥(centerUniversalEnveloping (Fin m))) := (central_scalar lam z).choose

lemma value_spec (z : ↥(centerUniversalEnveloping (Fin m))) : highest lam z.val = value lam z • (1 : 𝒫) := by
  apply sub_eq_zero.mp
  have h := highest_ideal _ (central_scalar lam z).choose_spec
  rw [map_sub, map_smul, highest_one] at h
  exact h

lemma value_eq {z : ↥(centerUniversalEnveloping (Fin m))} {c : ℂ} (h : highest lam z.val = c • (1 : 𝒫)) :
    value lam z = c :=
  smul_left_injective ℂ (one_ne_zero : (1 : 𝒫) ≠ 0) ((value_spec lam z).symm.trans h)

/-- The central scalar at every complex highest weight, as a character. -/
def character : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ where
  toFun := value lam
  map_add' z w := by
    apply value_eq
    rw [Subalgebra.coe_add, map_add, value_spec, value_spec, add_smul]
  map_mul' z w := by
    apply value_eq
    rw [Subalgebra.coe_mul, highest_mul, value_spec, map_smul]
    change _ • highest lam z.val = _
    rw [value_spec, smul_smul, mul_comm]
  map_zero' := by apply value_eq; simp
  map_one' := by apply value_eq; simp [highest_one]
  commutes' c := by
    apply value_eq
    change highest lam (algebraMap ℂ 𝒰 c) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smul, highest_one]
    rfl

theorem character_weight : HasHighestWeight (character lam) lam := by
  intro z
  rw [Algebra.algebraMap_eq_smul_one]
  exact (central_scalar lam z).choose_spec

theorem identifies {χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ} (h : HasHighestWeight χ lam) :
    χ = character lam := by
  ext z
  symm
  apply value_eq
  have hz := highest_ideal _ (h z)
  rw [map_sub, sub_eq_zero, Algebra.algebraMap_eq_smul_one, map_smul, highest_one] at hz
  exact hz

theorem existsUnique (ν : Fin m → ℂ) :
    ∃! χ, HasHarishChandraParameter χ ν :=
  ⟨character (ν - rho m), character_weight _, fun _ h => identifies _ h⟩

end GlnChallenge.Draft.HC.Character
end
end
#print axioms GlnChallenge.Draft.HC.Character.existsUnique
