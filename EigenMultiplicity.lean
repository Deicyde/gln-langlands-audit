module
public import JointCenter
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# From exact eigenvectors to uniform finite multiplicity

A commutative algebra acts on a complex vector space. Suppose every
relation killing a single vector of finite orbit kills the entire
subspace X. Then it suffices to bound ordinary simultaneous eigenspaces
inside X. No semisimplicity or finite generation of X is needed.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Multiplicity
open Matrix.GeneralLinearGroup AutomorphicForm JointCenter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

section
variable {V E M : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup M] [Module ℂ M]

theorem bound_range (P : V →ₗ[ℂ] E) (Q : V →ₗ[ℂ] M)
    (hP : FiniteDimensional ℂ (LinearMap.range P))
    (D : Submodule ℂ M) (hD : FiniteDimensional ℂ D)
    (h : ∀ x, P x = 0 → Q x ∈ D) :
    ∃ B : Submodule ℂ M, FiniteDimensional ℂ B ∧ ∀ x, Q x ∈ B := by
  obtain ⟨S,hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  refine ⟨D ⊔ LinearMap.range (Q.comp S),by infer_instance,fun x => ?_⟩
  let y := P.rangeRestrict x
  have e : P (S y) = P x := congrArg Subtype.val (LinearMap.congr_fun hs y)
  exact Submodule.mem_sup.mpr ⟨_,h (x - S y) (by rw [map_sub,e,sub_self]),
    Q (S y),⟨y,rfl⟩,by rw [map_sub,sub_add_cancel]⟩

end

variable {Z M : Type} [CommRing Z] [Algebra ℂ Z] [AddCommGroup M] [Module ℂ M]
    [Module Z M] [IsScalarTower ℂ Z M] [SMulCommClass Z ℂ M]
    (X : Submodule ℂ M)

/-- Operators whose images on X are finite-dimensional form an ideal. -/
def small (Z : Type) [CommRing Z] [Algebra ℂ Z] [Module Z M]
    [IsScalarTower ℂ Z M] [SMulCommClass Z ℂ M] : Ideal Z where
  carrier := {a | ∃ B : Submodule ℂ M, FiniteDimensional ℂ B ∧ ∀ x ∈ X, a • x ∈ B}
  zero_mem' := ⟨⊥,by infer_instance,fun x _ => by rw [zero_smul]; exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro a b ⟨U,hu,ha⟩ ⟨V,hv,hb⟩
    exact ⟨U ⊔ V,by infer_instance,fun x hx => by
      rw [add_smul]; exact Submodule.add_mem_sup (ha x hx) (hb x hx)⟩
  smul_mem' := by
    rintro c a ⟨U,hu,ha⟩
    refine ⟨U.map (Algebra.lsmul ℂ ℂ M c),by infer_instance,fun x hx => ?_⟩
    exact ⟨a • x,ha x hx,(mul_smul c a x).symm⟩

variable {X} {v : M}

private theorem finite_quotient
    (hv : FiniteDimensional ℂ (orbit Z v))
    (hk : ∀ z : Z, z • v = 0 → ∀ x ∈ X, z • x = 0) :
    FiniteDimensional ℂ (Z ⧸ small X Z) := by
  let J := small X Z
  let P := (LinearMap.toSpanSingleton Z M v).restrictScalars ℂ
  let Q := (Ideal.Quotient.mkₐ ℂ J).toLinearMap
  obtain ⟨B,hb,h⟩ := bound_range P Q hv ⊥ (by infer_instance) (by
    intro z h
    rw [Submodule.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show z ∈ J from
      ⟨⊥,by infer_instance,fun x hx => by rw [hk z h x hx]; exact Submodule.zero_mem _⟩))
  apply FiniteDimensional.of_surjective B.subtype
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨⟨Q z,h z⟩,rfl⟩

omit [SMulCommClass Z ℂ M] in
/-- Finitely many elements of J detect annihilation by all of J on X. -/
private theorem finite_test (J : Ideal Z) (hv : FiniteDimensional ℂ (orbit Z v))
    (hk : ∀ z : Z, z • v = 0 → ∀ x ∈ X, z • x = 0) :
    ∃ s : Finset Z, (∀ z ∈ s, z ∈ J) ∧
      ∀ x ∈ X, (∀ z ∈ s, z • x = 0) → ∀ z ∈ J, z • x = 0 := by
  let P := (LinearMap.toSpanSingleton Z M v).restrictScalars ℂ
  let U := (J.restrictScalars ℂ).map P
  have hu : FiniteDimensional ℂ U :=
    Submodule.finiteDimensional_of_le (S₂ := orbit Z v) (by
      rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩)
  let b := Module.finBasis ℂ U
  choose a ha he using fun i => Submodule.mem_map.mp (b i).property
  refine ⟨Finset.univ.image a,?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact ha i
  intro x hx hs z hz
  let y : U := ⟨P z,z,hz,rfl⟩
  let t := ∑ i, (b.repr y i) • a i
  have ht : P t = P z := by
    have eq := congrArg U.subtype (b.sum_repr y)
    rw [map_sum] at eq
    simp only [map_smul,Submodule.subtype_apply] at eq
    unfold t
    simp only [map_sum,map_smul,he]
    exact eq
  have he' := hk (z-t) (by change P (z-t) = 0; rw [map_sub,ht,sub_self]) x hx
  have htx : t • x = 0 := by
    unfold t
    rw [Finset.sum_smul]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_assoc,hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),smul_zero]
  rwa [sub_smul,htx,sub_zero] at he'

/-- The eigenspaces may be bounded separately for each character.
The bound on the orbit of v is independent of the size of X. -/
theorem finite_of_eigen
    (hv : FiniteDimensional ℂ (orbit Z v))
    (hk : ∀ z : Z, z • v = 0 → ∀ x ∈ X, z • x = 0)
    (hs : ∀ z : Z, ∀ x ∈ X, z • x ∈ X)
    (he : ∀ χ : Z →ₐ[ℂ] ℂ, ∃ D : Submodule ℂ M, FiniteDimensional ℂ D ∧
      ∀ x ∈ X, (∀ z : Z, z • x = χ z • x) → x ∈ D) :
    FiniteDimensional ℂ X := by
  let J := small X Z
  by_cases h1 : (1 : Z) ∈ J
  · obtain ⟨B,hf,hb⟩ := h1
    apply Submodule.finiteDimensional_of_le (S₂ := B)
    exact fun x hx => by simpa only [one_smul] using hb x hx
  have hn : (1 : Z ⧸ J) ≠ 0 := by
    intro h
    exact h1 (Ideal.Quotient.eq_zero_iff_mem.mp ((map_one (Ideal.Quotient.mk J)).trans h))
  have hf : IsZFinite ℂ Z (1 : Z ⧸ J) := by
    refine ⟨J,finite_quotient hv hk,fun z hz => ?_⟩
    rw [Algebra.smul_def,mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  obtain ⟨a,χ,ha,hχ⟩ := exists_joint hn hf
  have hdiff (z : Z) : z*a - χ z • a ∈ J := by
    have e := hχ z
    simp only [Algebra.smul_def, mul_one] at e
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (Ideal.Quotient.mkₐ ℂ J) _ = 0
    rw [map_sub,map_mul,map_smul,sub_eq_zero,Algebra.smul_def]
    exact e
  obtain ⟨s,hm,ht⟩ := finite_test J hv hk
  have aux (i : s) : ∃ B : Submodule ℂ M, FiniteDimensional ℂ B ∧
      ∀ x ∈ X, i.val • x ∈ B := hm i i.property
  choose B hB hmem using aux
  let P : X →ₗ[ℂ] (∀ i, B i) := LinearMap.pi fun i =>
    ((Algebra.lsmul ℂ ℂ M i.val).domRestrict X).codRestrict (B i) (fun x => hmem i _ x.property)
  let Q := (Algebra.lsmul ℂ ℂ M a).domRestrict X
  obtain ⟨D,hD,hd⟩ := he χ
  obtain ⟨U,hu,hu'⟩ := bound_range P Q (by infer_instance) D hD (by
    intro x hx
    apply hd _ (hs a _ x.property)
    intro z
    have h := ht _ x.property (fun c hc => congrArg Subtype.val (congrFun hx ⟨c,hc⟩))
      _ (hdiff z)
    rw [sub_smul,mul_smul,smul_assoc,sub_eq_zero] at h
    exact h)
  have hJ : a ∈ J := ⟨U,hu,fun x hx => hu' ⟨x,hx⟩⟩
  apply (ha ?_).elim
  rw [Algebra.smul_def,mul_one]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hJ

end GlnChallenge.Draft.Multiplicity
end
end
#print axioms GlnChallenge.Draft.Multiplicity.finite_of_eigen
