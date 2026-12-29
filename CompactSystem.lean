module
public import QuadraticCapelli
public import DerivativeFlows

/-!
# A common elliptic system for compact translates

The parameter space E need not be finite dimensional. Differentiate on
the same finite dimensional compact module Y for every parameter, then
recover the frame Laplacian from the quadratic central operator.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup AutomorphicForm Filter
open scoped Classical Matrix.Norms.Frobenius Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Y E : Type} [AddCommGroup Y] [Module ℂ Y]
local notation "G" => GL (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "V" => smoothGL (Fin n)
local notation "U" => universalEnveloping (Fin n)
variable (F : Y →ₗ[ℂ] (E → smoothGL (Fin n)))

def CompactStable : Prop := ∀ k ∈ orthogonalSubgroup (Fin n), ∀ y, ∃ z,
  ∀ (e : E) (x : G), (F z e).val x = (F y e).val (x*k)

def Eigen : Prop := ∀ t, ∃ c : ℂ, ∀ y e,
  envelopingAction (HC.Capelli.det n t) (F y e) = c • F y e

theorem adjoin_eigen (h : Eigen F) (z : U) (hz : z ∈ Algebra.adjoin ℂ
    (Set.range (HC.Capelli.det n))) : ∃ c : ℂ, ∀ y e,
    envelopingAction z (F y e) = c • F y e := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t,rfl⟩ := hx
    exact h t
  | algebraMap c =>
    refine ⟨c, fun y e => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    rfl
  | add x z _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨a+b, fun y e => by rw [map_add, LinearMap.add_apply, ha, hb, add_smul]⟩
  | mul x z _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨b*a, fun y e => by rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul]⟩

variable [FiniteDimensional ℂ Y]

theorem skew (hk : CompactStable F) {X : M} (hx : Xᵀ = -X) (y : Y) :
    ∃ z, ∀ e, F z e = lieDeriv X (F y e) := by
  let T : Y →ₗ[ℂ] (E × G → ℂ) :=
    { toFun := fun z p => (F z p.1).val p.2
      map_add' := fun u v => by funext p; simp
      map_smul' := fun a u => by funext p; simp }
  let P (t : ℝ) (p : E × G) := (F y p.1).val (p.2 * expGL (t • X))
  have hp (t : ℝ) : P t ∈ T.range := by
    have hm : expGL (t • X) ∈ orthogonalSubgroup (Fin n) := by
      rw [mem_orthogonalSubgroup_iff_mul_transpose, coe_expGL, ← Matrix.exp_transpose,
        transpose_smul, hx, smul_neg, ← Matrix.exp_add_of_commute _ _
          (Commute.refl _).neg_right, add_neg_cancel, NormedSpace.exp_zero]
    obtain ⟨z,hz⟩ := hk _ hm y
    exact ⟨z,funext fun p => hz p.1 p.2⟩
  let Q (t : ℝ) := ((t - 0)⁻¹ : ℝ) • (P t - P 0)
  let D (p : E × G) := (lieDeriv X (F y p.1)).val p.2
  have ht : Tendsto Q (𝓝[≠] (0 : ℝ)) (𝓝 D) := by
    apply tendsto_pi_nhds.mpr
    intro p
    have hd := hasDerivAt_lieDerivFun (F y p.1).property X p.2
    unfold D
    rw [coe_lieDeriv, lieDerivFun_eq_fderiv (F y p.1).property]
    have he : (fun t => Q t p) = slope (fun s => P s p) 0 := by
      funext t
      rw [slope_def_module]
      rfl
    rw [he]
    exact hasDerivAt_iff_tendsto_slope.mp hd
  have hd : D ∈ T.range := by
    apply T.range.closed_of_finiteDimensional.mem_of_tendsto ht
    exact .of_forall fun t => T.range.smul_of_tower_mem _ (T.range.sub_mem (hp t) (hp 0))
  obtain ⟨z,hz⟩ := hd
  exact ⟨z,fun e => Subtype.ext (funext fun x => congrFun hz (e,x))⟩

private lemma casimir_eval (φ : V) :
    envelopingAction (HC.traceElement n 2) φ =
      ∑ i : Fin n, ∑ j : Fin n, lieDeriv (single i j 1) (lieDeriv (single j i 1) φ) := by
  have he (i j : Fin n) : envelopingAction (HC.E i j) = lieDeriv (single i j 1) := by
    let : LieRing (Matrix (Fin n) (Fin n) ℂ) := LieRing.ofAssociativeRing
    rw [HC.E, envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
    have e : (single i j (1 : ℝ)).map Complex.ofReal = single i j 1 := by
      ext; simp [single, of_apply, apply_ite Complex.ofReal]
    rw [← e]
    exact complex_direction _
  have hentry (i j : Fin n) : HC.entry 1 i j = HC.E i j := by
    simp [HC.entry, mul_ite]
  change envelopingAction (HC.traceElement n 2) φ = _
  have h2 (i : Fin n) : HC.entry 2 i i = ∑ j, HC.E i j * HC.entry 1 j i := rfl
  simp only [HC.traceElement, h2, hentry, map_sum, LinearMap.sum_apply, map_mul,
    Module.End.mul_apply, he]

theorem laplace_range (hk : CompactStable F) (hz : Eigen F) (y : Y) :
    (fun e => laplace n (F y e)) ∈ F.range := by
  let D (i j : Fin n) := lieDeriv (single i j 1)
  let C (i j : Fin n) (e : E) := D i j (D j i (F y e))
  let L (i j : Fin n) (e : E) := D i j (D i j (F y e))
  have h (i j : Fin n) : (L i j - C i j) + (L j i - C j i) ∈ F.range := by
    have hs : (single i j (1 : ℝ) - single j i 1)ᵀ = -(single i j 1 - single j i 1) := by
      rw [transpose_sub, transpose_single, transpose_single, neg_sub]
    obtain ⟨u,hu⟩ := skew F hk hs y
    obtain ⟨v,hv⟩ := skew F hk hs u
    refine ⟨v,?_⟩
    funext e
    rw [hv, hu, lieDeriv_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub]
    change (L i j e - C i j e) - (C j i e - L j i e) =
      (L i j e - C i j e) + (L j i e - C j i e)
    rw [sub_eq_add_neg (L i j e - C i j e), neg_sub]
  have hs := F.range.sum_mem (t := Finset.univ) (fun i _ =>
    F.range.sum_mem (t := Finset.univ) (fun j _ => h i j))
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun i j => L j i - C j i), ← two_smul ℂ] at hs
  have hs' := ((F.range.smul_mem_iff (show (2 : ℂ) ≠ 0 by norm_num)).mp hs)
  simp only [Finset.sum_sub_distrib] at hs'
  obtain ⟨c,hc⟩ := adjoin_eigen F hz _ (HC.Capelli.trace_two_mem n)
  have hc' : (∑ i, ∑ j, C i j) ∈ F.range := by
    refine ⟨c • y,?_⟩
    funext e
    rw [map_smul, Pi.smul_apply, ← hc, casimir_eval]
    simp only [Finset.sum_apply, C, D]
  have hsum := F.range.add_mem hs' hc'
  rw [sub_add_cancel] at hsum
  convert hsum using 1
  funext e
  simp only [laplace, LinearMap.sum_apply, Module.End.mul_apply, Finset.sum_apply, L, D]

theorem laplace_system (hk : CompactStable F) (hz : Eigen F)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ Y) :
    ∃ A : Matrix ι ι ℂ, ∀ (e : E) i,
      laplace n (F (b i) e) = ∑ j, A i j • F (b j) e := by
  choose y hy using fun i => LinearMap.mem_range.mp (laplace_range F hk hz (b i))
  refine ⟨Matrix.of fun i j => b.repr (y i) j, fun e i => ?_⟩
  have he := congrFun (hy i) e
  refine he.symm.trans ?_
  conv => lhs; rw [← b.sum_repr (y i)]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.of_apply]

end GlnChallenge.Draft.JointCenter.System
end
end -- section

#print axioms GlnChallenge.Draft.JointCenter.System.laplace_system
