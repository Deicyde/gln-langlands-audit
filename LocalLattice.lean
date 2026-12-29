import KernelLength
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The minuscule Hecke orbit as a Grassmannian

For the diagonal matrix with a uniformizer in positions J, the right
coset of k times that matrix remembers exactly the residue subspace
spanned by the columns of k outside J.
-/
noncomputable section
namespace GlnChallenge.Draft.Lattice
open Matrix Matrix.GeneralLinearGroup NumberField
open RamanujanSelberg (Pl Unif KO blockScalarDiagonal)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {F k : Type} [Field F] [Field k] {R : Subring F}
local notation "M" => GL (Fin n)

def coord (J : Finset (Fin n)) (k : Type) [Field k] : Submodule k (Fin n → k) where
  carrier := {x | ∀ i ∈ J, x i = 0}
  add_mem' hx hy i hi := by rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  zero_mem' _ _ := rfl
  smul_mem' a _ hx i hi := by rw [Pi.smul_apply,hx i hi,smul_zero]

def lin (g : M k) : (Fin n → k) ≃ₗ[k] (Fin n → k) :=
  (GeneralLinearGroup.toLin g).toLinearEquiv

def plane (J : Finset (Fin n)) (g : M k) := (coord J k).map (lin g).toLinearMap

theorem mem (J : Finset (Fin n)) (g : M k) (x : Fin n → k) :
    x ∈ plane J g ↔ ∀ i ∈ J, (g⁻¹.val *ᵥ x) i = 0 := by
  rw [plane, Submodule.mem_map_equiv]
  rfl

theorem rank (J : Finset (Fin n)) (g : M k) :
    Module.finrank k (plane J g) = Module.finrank k (coord J k) :=
  (lin g).finrank_map_eq _

private lemma plane_le (J T : Finset (Fin n)) (g h : M k) :
    plane T h ≤ plane J g ↔ ∀ i ∈ J, ∀ j ∉ T, (g⁻¹ * h).val i j = 0 := by
  constructor
  · intro hle i hi j hj
    have hp : Pi.single j (1 : k) ∈ coord T k := by
      intro a ha
      exact Pi.single_eq_of_ne (show a ≠ j from fun e => hj (e ▸ ha)) _
    have he := (mem J g _).mp (hle (Submodule.mem_map_of_mem hp)) i hi
    change (g⁻¹.val *ᵥ h.val *ᵥ Pi.single j (1 : k)) i = 0 at he
    rw [mulVec_mulVec, mulVec_single] at he
    simpa using he
  · rintro hle _ ⟨x,hx,rfl⟩
    rw [mem]
    intro i hi
    change (g⁻¹.val *ᵥ h.val *ᵥ x) i = 0
    rw [mulVec_mulVec, mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ T
    · exact mul_eq_zero_of_right _ (hx j hj)
    · exact mul_eq_zero_of_left (hle i hi j hj) _

def d (J : Finset (Fin n)) (z : Fˣ) : M F :=
  ⟨diagonal fun i => if i ∈ J then z.val else 1,
    diagonal fun i => if i ∈ J then z⁻¹.val else 1,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext i; split_ifs <;> simp,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext i; split_ifs <;> simp⟩

abbrev inc (R : Subring F) := GeneralLinearGroup.map R.subtype (n := Fin n)
abbrev compact (R : Subring F) (n : ℕ) := (inc R (n := n)).range

def point (J : Finset (Fin n)) (z : Fˣ) (g : M R) : M F ⧸ compact R n :=
  QuotientGroup.mk (inc R g * d J z)

variable {z : Fˣ} (hz : z.val ∈ R) {r : R →+* k}
    (test : ∀ a : R, z⁻¹.val * (a : F) ∈ R ↔ r a = 0)
include hz test

private lemma entries (J T : Finset (Fin n)) (g h : M R) :
    (∀ i j, ((inc R g * d J z)⁻¹ * (inc R h * d T z)).val i j ∈ R) ↔
    plane T (GeneralLinearGroup.map r h) ≤ plane J (GeneralLinearGroup.map r g) := by
  rw [plane_le, ← map_inv, ← map_mul, _root_.mul_inv_rev,
    mul_assoc, ← mul_assoc (inc R g)⁻¹, ← map_inv, ← map_mul]
  have eq (i j : Fin n) :
      ((d J z)⁻¹ * (inc R (g⁻¹ * h) * d T z)).val i j =
      (if i ∈ J then z⁻¹.val else 1) *
        ((↑((g⁻¹ * h).val i j) : F) * if j ∈ T then z.val else 1) := by
    rw [Units.val_mul, Units.val_mul]
    exact (diagonal_mul _ _ _ _).trans (congrArg _ (mul_diagonal _ _ _ _))
  simp_rw [eq]
  constructor
  · intro a i hi j hj
    exact (test _).mp (by simpa only [ite_eq_left hi,ite_eq_right hj,mul_one] using a i j)
  intro a i j
  split_ifs with hi hj hj
  · rw [mul_left_comm, z.inv_mul, mul_one]
    exact Subtype.property _
  · rw [mul_one]
    exact (test _).mpr (a i hi j hj)
  · rw [one_mul]
    exact R.mul_mem (Subtype.property _) hz
  · rw [one_mul,mul_one]
    exact Subtype.property _

theorem point_eq (J T : Finset (Fin n)) (g h : M R) :
    point J z g = point T z h ↔
    plane J (GeneralLinearGroup.map r g) = plane T (GeneralLinearGroup.map r h) := by
  rw [point, point, QuotientGroup.eq, compact, inc, Rational.KTypes.integral_iff,
    le_antisymm_iff]
  have he (a b : M F) : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by rw [_root_.mul_inv_rev,inv_inv]
  simp only [he, forall_and]
  exact and_comm.trans ((entries hz test T J h g).and (entries hz test J T g h))

private def permutation (σ : Equiv.Perm (Fin n)) (R : Subring F) : M R :=
  ⟨σ.permMatrix R, σ⁻¹.permMatrix R,
    by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one],
    by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]⟩

omit hz test in
private lemma reduce_permutation (σ : Equiv.Perm (Fin n)) (r : R →+* k) :
    (GeneralLinearGroup.map r (permutation σ R))⁻¹.val = σ⁻¹.permMatrix k := by
  ext i j
  change r (σ⁻¹.permMatrix R i j) = _
  simp [Equiv.Perm.permMatrix,apply_ite r]

def orbit (R : Subring F) (I : Finset (Fin n)) (z : Fˣ) :=
  MulAction.orbit (compact R n) (QuotientGroup.mk (d I z) : M F ⧸ compact R n)

omit hz test in
theorem orbit_iff (I : Finset (Fin n)) (b : M F ⧸ compact R n) :
    b ∈ orbit R I z ↔ ∃ g : M R, point I z g = b := by
  rw [orbit, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g,⟨y,rfl⟩⟩,rfl⟩
    exact ⟨y,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨⟨inc R g,⟨g,rfl⟩⟩,rfl⟩

theorem in_orbit (I J : Finset (Fin n)) (h : I.card = J.card) (g : M R) :
    point J z g ∈ orbit R I z := by
  obtain ⟨σ,he⟩ := Equiv.Perm.exists_map_finset_eq I J h
  have hp : point I z (permutation σ⁻¹ R) = point J z (1 : M R) := by
    rw [point_eq hz test, map_one]
    ext x
    rw [mem, mem, reduce_permutation, inv_inv, permMatrix_mulVec, inv_one, Units.val_one,
      one_mulVec, ← he]
    simp
    constructor
    · intro hx i hi
      simpa using hx (σ.symm i) hi
    · intro hx i hi
      exact hx _ (by simpa using hi)
  rw [orbit_iff]
  refine ⟨g * permutation σ⁻¹ R,?_⟩
  have hh := congrArg (fun b : M F ⧸ compact R n => inc R g • b) hp
  change QuotientGroup.mk (inc R g * (inc R (permutation σ⁻¹ R) * d I z)) =
    (QuotientGroup.mk (inc R g * (inc R 1 * d J z)) : M F ⧸ compact R n) at hh
  simpa only [point, map_mul, mul_assoc, map_one, one_mul] using hh

/-- A choice of left representative gives a well-defined residue space
on the orbit, including for representatives using other diagonal patterns. -/
theorem classify (I : Finset (Fin n)) :
    ∃ U : (M F ⧸ compact R n) → Submodule k (Fin n → k),
      Set.InjOn U (orbit R I z) ∧
      (∀ b ∈ orbit R I z, Module.finrank k (U b) = Module.finrank k (coord I k)) ∧
      ∀ J : Finset (Fin n), I.card = J.card → ∀ g : M R,
        point J z g ∈ orbit R I z ∧ U (point J z g) = plane J (GeneralLinearGroup.map r g) := by
  have get (b : M F ⧸ compact R n) : ∃ g : M R, b ∈ orbit R I z → point I z g = b := by
    by_cases hb : b ∈ orbit R I z
    · obtain ⟨g,hg⟩ := (orbit_iff I b).mp hb
      exact ⟨g,fun _ => hg⟩
    · exact ⟨1,fun h => (hb h).elim⟩
  choose f hf using get
  refine ⟨fun b => plane I (GeneralLinearGroup.map r (f b)), ?_,fun _ _ => rank _ _,?_⟩
  · intro x hx y hy he
    exact (hf x hx).symm.trans (((point_eq hz test I I _ _).mpr he).trans (hf y hy))
  · intro J he g
    have hm := in_orbit hz test I J he g
    exact ⟨hm, (point_eq hz test I J _ _).mp (hf _ hm)⟩

end GlnChallenge.Draft.Lattice
end

#print axioms GlnChallenge.Draft.Lattice.point_eq
#print axioms GlnChallenge.Draft.Lattice.classify
