module
public import RealSpectrum
public import EigenMultiplicity

/-!
# The induction hypothesis on one real factor

A finite-dimensional orbit of the action on an entire family suffices.
The proof uses the ordinary boundary estimate only at the rank of that factor.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup AutomorphicForm
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι]
local notation "G" => GL (Fin n) ℝ
local notation "V" => smoothGL (Fin n)

def components (F : E →ₗ[ℂ] (ι → smoothGL (Fin n))) :
    (ι → ℂ) →ₗ[ℂ] (E → V) where
  toFun y e := ∑ i, y i • F e i
  map_add' y z := by funext e; simp [add_smul,Finset.sum_add_distrib]
  map_smul' a y := by funext e; simp [smul_smul,Finset.smul_sum]

lemma component (F : E →ₗ[ℂ] (ι → smoothGL (Fin n))) (e : E) (i : ι) :
    components F (Pi.basisFun ℂ ι i) e = F e i := by
  simp [components,Pi.basisFun_apply,Pi.single_apply,ite_smul]

theorem ordinary [NeZero n] (hb : BoundaryEstimate n)
    (F : E →ₗ[ℂ] (ι → smoothGL (Fin n))) (hd : Data F) (hi : Function.Injective F) :
    FiniteDimensional ℂ E := by
  have hk : CompactStable (components F) := by
    intro k hk y
    obtain ⟨A,hA⟩ := hd.compact k hk
    refine ⟨fun j => ∑ i, y i * A i j,fun e x => ?_⟩
    simp only [components,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Finset.sum_apply,
      Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,hA,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  have hz : Eigen (components F) := by
    intro t
    obtain ⟨c,hc⟩ := hd.eigen t
    refine ⟨c,fun y e => ?_⟩
    simp only [components,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,
      hc,Finset.smul_sum,smul_comm (y _) c]
  obtain ⟨c,hc⟩ := scalar_eigen _ hz
  obtain ⟨A,hA⟩ := laplace_system _ hk hz (Pi.basisFun ℂ ι)
  refine finite_of_boundary F A ?_ hi hd.growth (reduction _) hd.arithmetic (c := c) ?_ (hb F hd)
  · intro e i; simpa only [component] using hA e i
  · intro e i; simpa only [component] using hc (Pi.basisFun ℂ ι i) e


/-- A uniform bound on the central action in place of one cyclic vector.
Embed X by constant functions and use its inclusion as the test vector. -/
theorem family_bound {Z M : Type} [CommRing Z] [Algebra ℂ Z]
    [AddCommGroup M] [Module ℂ M] [Module Z M]
    [IsScalarTower ℂ Z M] [SMulCommClass Z ℂ M] (X : Submodule ℂ M)
    (hv : FiniteDimensional ℂ (orbit Z (fun x : X => x.val)))
    (hs : ∀ z : Z, ∀ x ∈ X, z • x ∈ X)
    (he : ∀ χ : Z →ₐ[ℂ] ℂ, ∃ D : Submodule ℂ M, FiniteDimensional ℂ D ∧
      ∀ x ∈ X, (∀ z : Z, z • x = χ z • x) → x ∈ D) :
    FiniteDimensional ℂ X := by
  let C : M →ₗ[ℂ] (X → M) := LinearMap.const
  have h : FiniteDimensional ℂ (X.map C) := by
    refine Multiplicity.finite_of_eigen hv ?_ ?_ ?_
    · rintro z hz _ ⟨x,hx,rfl⟩
      exact funext fun _ => congrFun hz ⟨x,hx⟩
    · rintro z _ ⟨x,hx,rfl⟩
      exact ⟨_,hs z _ hx,rfl⟩
    intro χ
    obtain ⟨D,hD,hd⟩ := he χ
    refine ⟨D.map C,by infer_instance,?_⟩
    rintro _ ⟨x,hx,rfl⟩ hχ
    exact ⟨x,hd _ hx (fun z => congrFun (hχ z) 0),rfl⟩
  exact FiniteDimensional.of_injective (C.restrict (p := X) (q := X.map C)
    (fun x hx => ⟨x,hx,rfl⟩)) fun _ _ e => Subtype.ext (congrFun (congrArg Subtype.val e) 0)

def detCenter (n : ℕ) (t : ℂ) : Center n :=
  ⟨HC.Capelli.det n t,HC.Capelli.central n t⟩

def detAlg (n : ℕ) : Subalgebra ℂ (Center n) :=
  Algebra.adjoin ℂ (Set.range (detCenter n))

variable (X : Submodule ℂ (ι → smoothGL (Fin n)))

structure Regular : Prop where
  arithmetic : Arithmetic (E := ↥X) X.subtype
  growth : ∀ f ∈ X, ∀ i, IsSlowlyIncreasing (f i).val
  compact : ∀ k ∈ orthogonalSubgroup (Fin n), ∃ A : Matrix ι ι ℂ, ∀ f ∈ X, ∀ i x,
    (f i).val (x*k) = ∑ j, A i j * (f j).val x
  stable : ∀ z : detAlg n, ∀ x ∈ X, z • x ∈ X
  central : FiniteDimensional ℂ (orbit (detAlg n) (fun x : X => x.val))


theorem regular_finite [NeZero n] (hb : BoundaryEstimate n) (h : Regular X) :
    FiniteDimensional ℂ X := by
  apply family_bound X h.central h.stable
  intro χ
  let D : Submodule ℂ (ι → V) :=
    { carrier := {f | f ∈ X ∧ ∀ z : detAlg n, z • f = χ z • f}
      zero_mem' := ⟨X.zero_mem,fun z => by rw [smul_zero,smul_zero]⟩
      add_mem' := fun {x y} hx hy => ⟨X.add_mem hx.1 hy.1,
        fun z => by rw [smul_add,hx.2,hy.2,smul_add]⟩
      smul_mem' := fun a {x} hx => ⟨X.smul_mem a hx.1,
        fun z => by rw [smul_comm z a,hx.2,smul_comm a (χ z)]⟩ }
  refine ⟨D,?_,fun x hx he => ⟨hx,he⟩⟩
  apply ordinary (E := ↥D) hb D.subtype _ D.subtype_injective
  constructor
  · let l : D → X := fun x => ⟨x.val,x.property.1⟩
    exact (h.arithmetic.image (fun g => g ∘ l)).subset (by
      rintro _ ⟨γ,rfl⟩
      exact ⟨_,⟨γ,rfl⟩,rfl⟩)
  · exact fun x => h.growth _ x.property.1
  · intro k hk
    obtain ⟨A,hA⟩ := h.compact k hk
    exact ⟨A,fun x => hA _ x.property.1⟩
  · intro t
    let z : detAlg n := ⟨detCenter n t,Algebra.subset_adjoin ⟨t,rfl⟩⟩
    exact ⟨χ z,fun x i => congrFun (x.property.2 z) i⟩

end GlnChallenge.Draft.JointCenter.System
end
end -- section

#print axioms GlnChallenge.Draft.JointCenter.System.regular_finite
