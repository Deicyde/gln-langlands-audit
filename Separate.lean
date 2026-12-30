import JointCenter
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Separating commuting operators on a function of finite rank

The two operators at each index act on opposite variables. The product
acts by a nonzero scalar. Only the operators in the first variable need
to commute, and only on the span of the columns.
-/
noncomputable section
namespace GlnChallenge.Draft.Separate
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {ι U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

theorem simultaneous [Nontrivial U] (T : ι → End ℂ U)
    (hc : ∀ i j, T i * T j = T j * T i) :
    ∃ P : End ℂ U, P ≠ 0 ∧ ∀ i, ∃ a : ℂ, T i * P = a • P ∧ P * T i = a • P := by
  let C (W : Submodule ℂ (End ℂ U)) := W ≠ ⊥ ∧
    ∀ x ∈ W, ∀ i, T i * x ∈ W ∧ T i * x = x * T i
  let D : Submodule ℂ (End ℂ U) :=
    { carrier := {x | ∀ i, T i * x = x * T i}
      zero_mem' := fun _ => by rw [mul_zero,zero_mul]
      add_mem' := fun hx hy i => by rw [mul_add,add_mul,hx,hy]
      smul_mem' := fun a _ hx i => by rw [mul_smul_comm,smul_mul_assoc,hx] }
  have hD : C D := by
    refine ⟨fun h => one_ne_zero (α := End ℂ U) ((Submodule.mem_bot ℂ).mp
      (h ▸ (show 1 ∈ D from fun i => by rw [mul_one,one_mul]))),?_⟩
    intro x hx i
    refine ⟨fun j => ?_,hx i⟩
    rw [← mul_assoc,hc j i,mul_assoc,hx j,← mul_assoc]
  let R := fun d => ∃ W, C W ∧ finrank ℂ W = d
  have ex : ∃ d, R d := ⟨_,D,hD,rfl⟩
  obtain ⟨W,⟨hw,hs⟩,hd⟩ := Nat.find_spec ex
  obtain ⟨P,hP,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  have : Nontrivial W := ⟨⟨⟨P,hP⟩,0,fun e => hne (congrArg Subtype.val e)⟩⟩
  refine ⟨P,hne,fun i => ?_⟩
  let L : End ℂ (End ℂ U) := LinearMap.mulLeft ℂ (T i)
  have hl (x) (hx : x ∈ W) : L x ∈ W := (hs x hx i).1
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (L.restrict hl)
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  let V := W ⊓ L.eigenspace a
  have hv : C V := by
    have hvx : x.val ∈ V :=
      ⟨x.property,End.mem_eigenspace_iff.mpr (congrArg Subtype.val hx.apply_eq_smul)⟩
    refine ⟨fun h => hx.2 (Subtype.ext ((Submodule.mem_bot ℂ).mp (h ▸ hvx))),?_⟩
    rintro y ⟨hy,he⟩ j
    refine ⟨⟨(hs y hy j).1,End.mem_eigenspace_iff.mpr ?_⟩,(hs y hy j).2⟩
    have e : T i * y = a • y := End.mem_eigenspace_iff.mp he
    change T i * (T j * y) = _
    rw [← mul_assoc,hc i j,mul_assoc,e,mul_smul_comm]
  have eq : V = W := Submodule.eq_of_le_of_finrank_le inf_le_left
    (hd.le.trans (Nat.find_min' ex ⟨V,hv,rfl⟩))
  have e : T i * P = a • P := End.mem_eigenspace_iff (f := L) |>.mp (show P ∈ V by rwa [eq]).2
  exact ⟨a,e,(hs P hP i).2.symm.trans e⟩

variable {X Y : Type}

def columns (H : Y → X → ℂ) := Submodule.span ℂ (Set.range H)

def col (H : Y → X → ℂ) (y : Y) : columns H := ⟨H y,Submodule.subset_span ⟨y,rfl⟩⟩

def row (H : Y → X → ℂ) (x : X) (y : Y) := H y x

def value (H : Y → X → ℂ) (x : X) : Dual ℂ (columns H) :=
  (LinearMap.proj x).comp (columns H).subtype

variable (H : Y → X → ℂ) [FiniteDimensional ℂ (columns H)]

theorem row_mem (L : Dual ℂ (columns H)) : (fun y => L (col H y)) ∈ columns (row H) := by
  let W := Submodule.span ℂ (Set.range (value H))
  have hW : L ∈ W := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),Submodule.mem_dualAnnihilator]
    intro u hu
    have he : u = 0 := Subtype.ext (funext fun x =>
      (Submodule.mem_dualCoannihilator u).mp hu (value H x) (Submodule.subset_span ⟨x,rfl⟩))
    rw [he,map_zero]
  induction hW using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,rfl⟩ := h
    exact Submodule.subset_span ⟨x,rfl⟩
  | zero => exact (columns (row H)).zero_mem
  | add _ _ _ _ hx hy => exact (columns (row H)).add_mem hx hy
  | smul c _ _ h => exact (columns (row H)).smul_mem c h

theorem transform (B : End ℂ (Y → ℂ)) (y : Y) :
    ∃ u : columns H, ∀ L : Dual ℂ (columns H), L u = B (fun z => L (col H z)) y := by
  let b := finBasis ℂ (columns H)
  refine ⟨∑ i, B (fun z => b.repr (col H z) i) y • b i,fun L => ?_⟩
  have e : (fun z => L (col H z)) = ∑ i, L (b i) • fun z => b.repr (col H z) i := by
    funext z
    conv => lhs; rw [← b.sum_repr (col H z)]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [e]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

/-- Contraction of the second variable remains in the column space.
A nonzero product eigenvalue then implies surjectivity of the first
operator on that space. -/
theorem stable (A : End ℂ (X → ℂ)) (B : End ℂ (Y → ℂ)) (d : ℂ) (hd : d ≠ 0)
    (he : ∀ x y, B (fun z => A (H z) x) y = d * H y x) :
    ∀ f ∈ columns H, A f ∈ columns H := by
  have le : columns H ≤ (columns H).map A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    obtain ⟨u,hu⟩ := transform H B y
    apply ((Submodule.map A (columns H)).smul_mem_iff hd).mp
    refine ⟨u.val,u.property,funext fun x => ?_⟩
    exact (hu ((LinearMap.proj x).comp (A.comp (columns H).subtype))).trans (he x y)
  have eq := Submodule.eq_of_le_of_finrank_le le (Submodule.finrank_map_le _ _)
  exact fun f hf => eq.ge ⟨f,hf,rfl⟩

theorem separate (hne : H ≠ 0)
    (A : ι → End ℂ (X → ℂ)) (B : ι → End ℂ (Y → ℂ)) (d : ι → ℂ)
    (hd : ∀ i, d i ≠ 0)
    (he : ∀ i x y, B i (fun z => A i (H z) x) y = d i * H y x)
    (hc : ∀ i j, ∀ f ∈ columns H, A i (A j f) = A j (A i f)) :
    ∃ f ∈ columns H, ∃ g ∈ columns (row H), f ≠ 0 ∧ g ≠ 0 ∧
      ∀ i, ∃ a b : ℂ, A i f = a • f ∧ B i g = b • g ∧ a*b = d i := by
  let T := fun i => (A i).restrict (stable H (A i) (B i) (d i) (hd i) (he i))
  have hT (i j) : T i * T j = T j * T i :=
    LinearMap.ext fun x => Subtype.ext (hc i j _ x.property)
  have : Nontrivial (columns H) := by
    by_contra! h
    exact hne (funext fun y => congrArg Subtype.val (Subsingleton.elim (col H y) 0))
  obtain ⟨P,hP,hχ⟩ := simultaneous T hT
  have ex : ∃ y, P (col H y) ≠ 0 := by
    by_contra! kill
    apply hP
    apply LinearMap.ext
    rintro ⟨w,hw⟩
    change w ∈ Submodule.span ℂ (Set.range H) at hw
    change P ⟨w,hw⟩ = 0
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,rfl⟩ := hx
      exact kill y
    | zero => exact map_zero P
    | add x y hx hy h₁ h₂ =>
      change P (⟨x,hx⟩ + ⟨y,hy⟩) = 0
      rw [map_add,h₁,h₂,add_zero]
    | smul a x hx h =>
      change P (a • ⟨x,hx⟩) = 0
      rw [map_smul,h,smul_zero]
  obtain ⟨y,hy⟩ := ex
  have hy' : (P (col H y)).val ≠ 0 := fun e => hy (Subtype.ext e)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hy'
  let L := (value H x).comp P
  let g := fun w => L (col H w)
  have hg : g ≠ 0 := fun e => hx (congrFun e y)
  refine ⟨_,(P (col H y)).property,g,row_mem H L,hy',hg,fun i => ?_⟩
  obtain ⟨a,ha,hpa⟩ := hχ i
  have eq : a • B i g = d i • g := by
    funext w
    obtain ⟨u,hu⟩ := transform H (B i) w
    have et : T i u = d i • col H w := by
      apply Subtype.ext
      funext t
      exact (hu ((value H t).comp (T i))).trans (he i t w)
    change a * B i (fun z => L (col H z)) w = d i * L (col H w)
    rw [← hu, ← smul_eq_mul, ← map_smul, ← smul_eq_mul, ← map_smul,← et]
    apply congrArg (value H x)
    rw [map_smul]
    exact LinearMap.congr_fun hpa.symm u
  have ha0 : a ≠ 0 := by
    intro e
    rw [e,zero_smul] at eq
    exact (smul_ne_zero (hd i) hg) eq.symm
  refine ⟨a,a⁻¹*d i,congrArg Subtype.val (LinearMap.congr_fun ha (col H y)),?_,
    mul_inv_cancel_left₀ ha0 _⟩
  rw [mul_smul,← eq,inv_smul_smul₀ ha0]

end GlnChallenge.Draft.Separate
end
#print axioms GlnChallenge.Draft.Separate.separate
