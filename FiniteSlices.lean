module
public import RealInduction
public import RealParabolic

/-!
# Separate finite-dimensionality on the two blocks

A determining set in the first variable leaves just finitely many slices
in the second variable. The compact action then recovers every value
from the block diagonal by real parabolic decomposition.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup Sampling MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

variable {n r s : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E]

private def plain (n : ℕ) (ι : Type) :
    (ι → smoothGL (Fin n)) →ₗ[ℂ] (ι → GL (Fin n) ℝ → ℂ) where
  toFun f i := (f i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite samples separate points of a finite-dimensional space of functions. -/
theorem tests {A : Type} (X : Submodule ℂ (ι → A → ℂ)) [FiniteDimensional ℂ X] :
    ∃ S : Finset A, ∀ f ∈ X, (∀ i, ∀ a ∈ S, f i a = 0) → f = 0 := by
  let K (S : Finset A) : Submodule ℂ (ι → A → ℂ) :=
    { carrier := {f | f ∈ X ∧ ∀ i, ∀ a ∈ S, f i a = 0}
      zero_mem' := ⟨X.zero_mem,fun _ _ _ => rfl⟩
      add_mem' := fun {f g} hf hg => ⟨X.add_mem hf.1 hg.1,fun i a ha => by
        simp only [Pi.add_apply,hf.2 i a ha,hg.2 i a ha,add_zero]⟩
      smul_mem' := fun c {f} hf => ⟨X.smul_mem c hf.1,fun i a ha => by
        simp only [Pi.smul_apply,hf.2 i a ha,smul_zero]⟩ }
  have hK (S) : FiniteDimensional ℂ (K S) :=
    Submodule.finiteDimensional_of_le (S₂ := X) fun _ hf => hf.1
  let P (d : ℕ) := ∃ S, Module.finrank ℂ (K S) = d
  have hP : ∃ d, P d := ⟨_,∅,rfl⟩
  obtain ⟨S,hS⟩ := Nat.find_spec hP
  refine ⟨S,fun f hf h => ?_⟩
  funext i a
  have le : K (insert a S) ≤ K S :=
    fun _ hg => ⟨hg.1, fun j x hx => hg.2 j x (Finset.mem_insert_of_mem hx)⟩
  have he := Submodule.eq_of_le_of_finrank_le le (hS.le.trans (Nat.find_min' hP ⟨_,rfl⟩))
  have hm : f ∈ K (insert a S) := he.symm ▸ (show f ∈ K S from ⟨hf,h⟩)
  exact hm.2 i a (Finset.mem_insert_self ..)

theorem separate {C : Type} (T : E →ₗ[ℂ] (ι → C → ℂ))
    (m : GL (Fin r) ℝ → GL (Fin s) ℝ → C)
    (ht : ∀ e, (∀ i a b, T e i (m a b) = 0) → T e = 0)
    (X : Submodule ℂ (ι → smoothGL (Fin r))) (Y : Submodule ℂ (ι → smoothGL (Fin s)))
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (hx : ∀ e b, ∃ f ∈ X, ∀ i a, (f i).val a = T e i (m a b))
    (hy : ∀ e a, ∃ f ∈ Y, ∀ i b, (f i).val b = T e i (m a b)) :
    FiniteDimensional ℂ T.range := by
  obtain ⟨S,hS⟩ := tests (X.map (plain r ι))
  let D := Y.map (plain s ι)
  have d (f : T.range) (a : S) : (fun i b => f.val i (m a.val b)) ∈ D := by
    obtain ⟨_,e,rfl⟩ := f
    obtain ⟨g,hg,h⟩ := hy e a.val
    exact ⟨g,hg,funext fun i => funext (h i)⟩
  let P : T.range →ₗ[ℂ] (S → D) :=
    { toFun := fun f a => ⟨_,d f a⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective P
  apply (injective_iff_map_eq_zero P).mpr
  rintro ⟨_,e,rfl⟩ he
  apply Subtype.ext
  apply ht
  intro i a b
  obtain ⟨f,hf,h⟩ := hx e b
  have he' : plain r ι f = 0 := by
    refine hS _ ⟨f,hf,rfl⟩ fun j t hmem => ?_
    change (f j).val t = 0
    rw [h]
    exact congrFun (congrFun (congrArg Subtype.val (congrFun he ⟨t,hmem⟩)) j) b
  rw [← h]
  exact congrFun (congrFun he' i) a

local notation "G" => GL (Fin n) ℝ
local notation "V" => smoothGL (Fin n)
variable [Fintype ι] {F : E →ₗ[ℂ] (ι → smoothGL (Fin n))}
    {p : GL (Fin n) ℝ} {N : Set (GL (Fin n) ℝ)}
    {T : E →ₗ[ℂ] (ι → GL (Fin n) ℝ → ℂ)}

theorem mean_compact (h : Data F) (hm : Mean F p r N T)
    (k : G) (hk : k ∈ orthogonalSubgroup (Fin n)) :
    ∃ A : Matrix ι ι ℂ, ∀ e i x, T e i (x*k) = ∑ j, A i j * T e j x := by
  obtain ⟨β,m,μ,v,_,_,_,hi⟩ := hm
  obtain ⟨A,hA⟩ := h.compact k hk
  refine ⟨A,fun e i x => ?_⟩
  have hs (t : β) : (F e i).val (p * (v t * (x*k))) =
      ∑ j, A i j * (F e j).val (p * (v t * x)) := by
    rw [← mul_assoc (v t),← mul_assoc p,hA]
  rw [(hi e i (x*k)).2]
  simp_rw [hs]
  rw [integral_finsetSum _ (fun j _ => (hi e j x).1.const_mul (A i j))]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,(hi e j x).2]

theorem mean_detected (h : Data F) (hm : Mean F p r N T)
    (hv : ∀ v : G, Radical r v → ∀ e i g, T e i (v*g) = T e i g)
    (e : E) (he : ∀ m, Levi r m → ∀ i, T e i m = 0) : T e = 0 := by
  funext i x
  obtain ⟨v,hv',m,hM,k,hk,rfl⟩ := parabolic r x
  obtain ⟨A,hA⟩ := mean_compact h hm k hk
  rw [hv v hv',hA]
  exact Finset.sum_eq_zero fun j _ => by rw [he m hM, mul_zero]

end GlnChallenge.Draft.JointCenter.System
end
end -- section

#print axioms GlnChallenge.Draft.JointCenter.System.separate
#print axioms GlnChallenge.Draft.JointCenter.System.mean_detected
