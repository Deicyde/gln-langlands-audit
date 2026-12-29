module
public import SliceEstimate
public import ArchCenter
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Growth along finite-dimensional flows

When the derivative orbit in one direction spans a finite-dimensional space,
the restrictions along the flow satisfy a common linear ODE. The solutions
are determined by the initial value, so all the translates along the flow
span another finite-dimensional space. On that latter space pointwise
limits preserve every linear condition, including moderate growth.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter
open Matrix Matrix.GeneralLinearGroup AutomorphicForm Filter
open scoped Classical Matrix.Norms.Frobenius Topology IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

section Flows

variable {ι G : Type} [Fintype ι]
local notation "E" => ι → ℂ

private theorem trajectory_finite (F : G → ℝ → E) (A : Module.End ℂ E)
    (h : ∀ x t, HasDerivAt (F x) (A (F x t)) t) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range F)) := by
  let W := Submodule.span ℂ (Set.range F)
  have hs (u : W) (t : ℝ) : HasDerivAt u.val (A (u.val t)) t := by
    obtain ⟨u, hu⟩ := u
    change HasDerivAt u (A (u t)) t
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h a t
    | zero => simp only [Pi.zero_apply, map_zero]; exact hasDerivAt_const t 0
    | add x y _ _ hx hy => rw [Pi.add_apply, map_add]; exact hx.add hy
    | smul c x _ hx => rw [Pi.smul_apply, map_smul]; exact hx.const_smul c
  let ev : W →ₗ[ℂ] E := (LinearMap.proj (R := ℂ) (0 : ℝ)).comp W.subtype
  apply FiniteDimensional.of_injective ev
  intro u w hw
  apply Subtype.ext
  exact ODE_solution_unique_univ (s := fun _ => Set.univ) (v := fun _ => A)
    (fun _ => (LinearMap.toContinuousLinearMap A).lipschitzWith.lipschitzOnWith)
    (fun t => ⟨hs u t, Set.mem_univ _⟩) (fun t => ⟨hs w t, Set.mem_univ _⟩)
    (show u.val 0 = w.val 0 from hw)

private theorem translates_finite (F : G → ℝ → E) (A : Module.End ℂ E)
    (h : ∀ x t, HasDerivAt (F x) (A (F x t)) t) (L : E →ₗ[ℂ] ℂ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun t : ℝ => fun x => L (F x t))) := by
  let W := Submodule.span ℂ (Set.range F)
  have : FiniteDimensional ℂ W := trajectory_finite F A h
  let B (x : G) : W := ⟨F x, Submodule.subset_span ⟨x,rfl⟩⟩
  let T : (W →ₗ[ℂ] ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun l x => l (B x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Submodule.finiteDimensional_of_le (S₂ := T.range)
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  exact ⟨L.comp ((LinearMap.proj t).comp W.subtype), rfl⟩

end Flows

variable {n : ℕ}
local notation "G" => GL (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "V" => smoothGL (Fin n)
local notation "H" => GL (Fin n) 𝔸ᶠ[ℤ, ℚ]

private lemma expGL_add (X : M) (t s : ℝ) :
    expGL ((t + s) • X) = expGL (t • X) * expGL (s • X) := by
  apply Units.ext
  rw [Units.val_mul, coe_expGL, coe_expGL, coe_expGL, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left t).smul_right s)

private lemma flow_deriv (X : M) (φ : V) (x : G) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ.val (x * expGL (s • X)))
      ((lieDeriv X φ).val (x * expGL (t • X))) t := by
  rw [coe_lieDeriv, lieDerivFun_eq_fderiv φ.property]
  have h := hasDerivAt_lieDerivFun φ.property X (x * expGL (t • X))
  have he := HasDerivAt.comp_sub_const t t ((sub_self t).symm ▸ h)
  simpa only [mul_assoc, ← expGL_add, add_sub_cancel] using he

private lemma flow_finite (X : M) (U : Submodule ℂ V) [FiniteDimensional ℂ U]
    (hd : ∀ u ∈ U, lieDeriv X u ∈ U) (φ : V) (hφ : φ ∈ U) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun t : ℝ => fun x : G => φ.val (x * expGL (t • X)))) := by
  let : Module.Free ℂ U := Module.Free.of_divisionRing ℂ U
  let ι := Fin (Module.finrank ℂ U)
  let b : Module.Basis ι ℂ U := Module.finBasis ℂ U
  let Y (x : G) (t : ℝ) (i : ι) := (b i).val.val (x * expGL (t • X))
  let P (u : U) : (ι → ℂ) →ₗ[ℂ] ℂ := ∑ j, b.repr u j • LinearMap.proj j
  have hp (u : U) (x : G) (t : ℝ) :
      P u (Y x t) = u.val.val (x * expGL (t • X)) := by
    let L : U →ₗ[ℂ] ℂ :=
      { toFun := fun a => a.val.val (x * expGL (t • X))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have he := congrArg L (b.sum_repr u)
    rw [map_sum] at he
    simp only [map_smul] at he
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]
    exact he
  let D (i : ι) : U := ⟨_, hd _ (b i).property⟩
  let A := LinearMap.pi (fun i => P (D i))
  have hy (x : G) (t : ℝ) : HasDerivAt (Y x) (A (Y x t)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    change HasDerivAt _ (P (D i) (Y x t)) t
    rw [hp]
    exact flow_deriv X (b i).val x t
  have he : (fun t : ℝ => fun x : G => φ.val (x * expGL (t • X))) =
      (fun t : ℝ => fun x : G => P ⟨φ,hφ⟩ (Y x t)) := by
    funext t x
    exact (hp ⟨φ,hφ⟩ x t).symm
  rw [he]
  exact translates_finite Y A hy _

/-- Finite-dimensional spans of translates are closed for pointwise limits. -/
private lemma derivative_mem (X : M) (φ : V) (U : Submodule ℂ (G → ℂ))
    [FiniteDimensional ℂ U] (h : ∀ t : ℝ, (fun x => φ.val (x * expGL (t • X))) ∈ U) :
    (lieDeriv X φ).val ∈ U := by
  let F (t : ℝ) (x : G) := φ.val (x * expGL (t • X))
  let Q (t : ℝ) := ((t - 0)⁻¹ : ℝ) • (F t - F 0)
  have ht : Tendsto Q (𝓝[≠] (0 : ℝ)) (𝓝 (lieDeriv X φ).val) := by
    apply tendsto_pi_nhds.mpr
    intro x
    have hd := hasDerivAt_lieDerivFun φ.property X x
    rw [coe_lieDeriv, lieDerivFun_eq_fderiv φ.property]
    have hw := hasDerivAt_iff_tendsto_slope.mp hd
    have he : (fun t => Q t x) = slope (fun s => F s x) 0 := by
      funext t
      rw [slope_def_module]
      rfl
    rw [he]
    exact hw
  apply U.closed_of_finiteDimensional.mem_of_tendsto ht
  exact .of_forall fun t => U.smul_of_tower_mem _ (U.sub_mem (h t) (h 0))

private lemma growth_span {s : Set (G → ℂ)} (hs : ∀ f ∈ s, IsSlowlyIncreasing f)
    {g : G → ℂ} (hg : g ∈ Submodule.span ℂ s) : IsSlowlyIncreasing g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact isSlowlyIncreasing_const _
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul c _ _ hh => exact hh.const_mul c

lemma growth_of_finite_flow (X : M) (U : Submodule ℂ V) [FiniteDimensional ℂ U]
    (hd : ∀ u ∈ U, lieDeriv X u ∈ U) (φ : V) (hφ : φ ∈ U) (hg : IsSlowlyIncreasing φ.val) :
    IsSlowlyIncreasing (lieDeriv X φ).val := by
  have hf := flow_finite X U hd φ hφ
  apply growth_span (s := Set.range fun t : ℝ => fun x : G => φ.val (x * expGL (t • X)))
  · rintro _ ⟨t,rfl⟩
    exact growth_translate hg _
  exact derivative_mem X φ _ fun t => Submodule.subset_span ⟨t,rfl⟩

lemma scalar_growth (φ : V) (hz : IsZFinite ℂ (Center n) φ)
    (hg : IsSlowlyIncreasing φ.val) : IsSlowlyIncreasing (lieDeriv 1 φ).val := by
  have hf := orbit_finite hz
  refine growth_of_finite_flow _ (orbit (Center n) φ) ?_ _ (self_mem_orbit _) hg
  intro ψ hψ
  have h : (1 : M).map Complex.ofReal = 1 := by
    ext i j
    simp [Matrix.one_apply, apply_ite Complex.ofReal]
  rw [← complex_direction, h, ← SemanticAudit.scalarLieGenerator_action]
  exact orbit_le hψ (mem_orbit.mpr ⟨_,rfl⟩)

lemma compact_growth (X : M) (hx : Xᵀ = -X) (φ : V)
    (hk : IsKFinite (orthogonalSubgroup (Fin n)) ℂ φ.val)
    (hg : IsSlowlyIncreasing φ.val) : IsSlowlyIncreasing (lieDeriv X φ).val := by
  let K := orthogonalSubgroup (Fin n)
  let U := rightTranslateSpan K ℂ φ.val
  apply growth_span (s := Set.range fun k : K => fun y => φ.val (y * k.val))
  · rintro _ ⟨k,rfl⟩
    exact growth_translate hg _
  apply derivative_mem X φ U
  intro t
  have ht : expGL (t • X) ∈ K := by
    rw [mem_orthogonalSubgroup_iff_mul_transpose, coe_expGL, ← Matrix.exp_transpose,
      transpose_smul, hx, smul_neg, ← Matrix.exp_add_of_commute _ _
        (Commute.refl _).neg_right, add_neg_cancel, NormedSpace.exp_zero]
  exact Submodule.subset_span ⟨⟨_, ht⟩,rfl⟩

/-- Real directions whose derivatives preserve moderate growth for every FC form. -/
def growthDirections (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | ∀ f : automorphicForms (Fin n),
    ∀ x, IsSlowlyIncreasing (lieDeriv X (archSlices f x)).val}
  zero_mem' := by
    intro f x
    rw [lieDeriv_zero]
    exact isSlowlyIncreasing_const 0
  add_mem' := by
    intro X Y hx hy f x
    rw [lieDeriv_add]
    exact (hx f x).add (hy f x)
  smul_mem' := by
    intro r X hx f x
    rw [lieDeriv_real_smul]
    exact (hx f x).const_mul r

lemma scalar_direction (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ growthDirections n :=
  fun f x => scalar_growth _ (slice_center_finite f x) (f.property.slowlyIncreasing x)

lemma skew_direction {X : M} (hx : Xᵀ = -X) : X ∈ growthDirections n :=
  fun f x => compact_growth _ hx _ (slice_compact_finite f x) (f.property.slowlyIncreasing x)

lemma derivative_form {X : M} (hx : X ∈ growthDirections n)
    (f : automorphicForms (Fin n)) :
    ∃ g : automorphicForms (Fin n), ∀ x, archSlices g x = lieDeriv X (archSlices f x) := by
  let : LieRing (Matrix (Fin n) (Fin n) ℂ) := LieRing.ofAssociativeRing
  let u := UniversalEnvelopingAlgebra.ι ℂ (X.map Complex.ofReal)
  have e : envelopingAction u = lieDeriv X := by
    unfold u
    rw [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact complex_direction X
  have hf : IsAutomorphicForm (flatten n (Transport.act u (archSlices f))) := by
    apply (derivative_iff_growth _ _).mpr
    intro x
    rw [Transport.act, e]
    exact hx f x
  refine ⟨⟨_,hf⟩,fun x => ?_⟩
  change envelopingAction u (archSlices f x) = _
  rw [e]

/-- Once a derivative has growth, it is itself an FC form. This allows
composition, and hence also commutators, in the known directions. -/
lemma bracket_direction {X Y : M} (hx : X ∈ growthDirections n) (hy : Y ∈ growthDirections n) :
    X * Y - Y * X ∈ growthDirections n := by
  intro f x
  obtain ⟨fx,hfx⟩ := derivative_form hx f
  obtain ⟨fy,hfy⟩ := derivative_form hy f
  rw [lieDeriv_bracket, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    ← hfx, ← hfy]
  have h := (hx fy x).add ((hy fx x).const_mul (-1))
  rw [sub_eq_add_neg, Submodule.coe_add, Submodule.coe_neg]
  simp only [neg_one_mul] at h
  exact h

private lemma skew_unit (a b : Fin n) : single a b 1 - single b a 1 ∈ growthDirections n := by
  apply skew_direction
  rw [transpose_sub, transpose_single, transpose_single, neg_sub]

private lemma reverse_unit (a b : Fin n) (h : single a b 1 ∈ growthDirections n) :
    single b a 1 ∈ growthDirections n := by
  simpa only [sub_sub_cancel] using (growthDirections n).sub_mem h (skew_unit a b)

private lemma row_unit (a b i : Fin n) (hab : a ≠ b) (h : single a b 1 ∈ growthDirections n)
    (hi : i ≠ b) : single i b 1 ∈ growthDirections n := by
  by_cases hia : i = a
  · exact hia.symm ▸ h
  have h' := bracket_direction (skew_unit i a) h
  rwa [sub_mul, mul_sub, single_mul_single_same, one_mul,
    single_mul_single_of_ne _ _ _ _ hia _, single_mul_single_of_ne _ _ _ _ hi.symm _,
    single_mul_single_of_ne _ _ _ _ hab.symm _, sub_zero, sub_zero, sub_zero] at h'

set_option maxHeartbeats 500000

lemma off_diagonal (a b : Fin n) (hab : a ≠ b) (h : single a b 1 ∈ growthDirections n)
    (i j : Fin n) (hij : i ≠ j) : single i j 1 ∈ growthDirections n := by
  by_cases hbj : j = b
  · subst j
    exact row_unit a b i hab h hij
  have hx := row_unit a b j hab h hbj
  exact row_unit b j i (Ne.symm hbj) (reverse_unit _ _ hx) hij

lemma diagonal_unit [NeZero n]
    (h : ∀ i j : Fin n, i ≠ j → single i j 1 ∈ growthDirections n) (i : Fin n) :
    single i i 1 ∈ growthDirections n := by
  have he (j : Fin n) : single i i 1 - single j j 1 ∈ growthDirections n := by
    by_cases hij : i = j
    · rw [hij, sub_self]; exact (growthDirections n).zero_mem
    have ht := bracket_direction (h i j hij) (h j i (Ne.symm hij))
    rw [single_mul_single_same, single_mul_single_same, one_mul] at ht
    exact ht
  have hs := (growthDirections n).sum_mem (t := Finset.univ) (fun j _ => he j)
  rw [Finset.sum_sub_distrib, Matrix.sum_single_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at hs
  have hm := (growthDirections n).add_mem hs (scalar_direction n)
  rw [sub_add_cancel, ← Nat.cast_smul_eq_nsmul ℝ] at hm
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  exact ((growthDirections n).smul_mem_iff hn).mp hm

lemma all_directions [NeZero n]
    (h : ∀ i j : Fin n, i ≠ j → single i j 1 ∈ growthDirections n) :
    ∀ X : M, X ∈ growthDirections n := by
  intro X
  rw [matrix_eq_sum_single X]
  apply (growthDirections n).sum_mem
  intro i _
  apply (growthDirections n).sum_mem
  intro j _
  have hu : single i j 1 ∈ growthDirections n := by
    by_cases he : i = j
    · subst j
      exact diagonal_unit h i
    exact h _ _ he
  simpa only [smul_single, smul_eq_mul, mul_one] using (growthDirections n).smul_mem (X i j) hu

/-- All real first derivatives have moderate growth in rank one. -/
theorem firstGrowth_one (f : automorphicForms (Fin 1))
    (X : Matrix (Fin 1) (Fin 1) ℝ) (x : GL (Fin 1) 𝔸ᶠ[ℤ, ℚ]) :
    IsSlowlyIncreasing (lieDeriv X (archSlices f x)).val := by
  have h : X ∈ growthDirections 1 := all_directions
    (n := 1) (fun i j h => (h (Subsingleton.elim i j)).elim) X
  exact h f x

/-- A single off-diagonal direction suffices in every rank at least two. -/
def RootGrowth : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n), single (⟨0,by omega⟩ : Fin n) ⟨1,hn⟩ 1 ∈ growthDirections n

theorem firstGrowth_iff_root : FirstGrowth ↔ RootGrowth := by
  constructor
  · intro h n hn
    let : NeZero n := ⟨by omega⟩
    intro f x
    exact h n f _ x
  intro h n _ f X x
  have hu (i j : Fin n) (hne : i ≠ j) : single i j 1 ∈ growthDirections n := by
    have hn : 2 ≤ n := by omega
    exact off_diagonal ⟨0,by omega⟩ ⟨1,hn⟩ (by simp) (h n hn) i j hne
  have hx := all_directions hu X
  exact hx f x

private lemma skew_exp_mem {X : M} (hx : Xᵀ = -X) (t : ℝ) :
    expGL (t • X) ∈ orthogonalSubgroup (Fin n) := by
  rw [mem_orthogonalSubgroup_iff_mul_transpose, coe_expGL, ← Matrix.exp_transpose,
    transpose_smul, hx, smul_neg, ← Matrix.exp_add_of_commute _ _
      (Commute.refl _).neg_right, add_neg_cancel, NormedSpace.exp_zero]

private lemma skew_stable {φ ψ : V}
    (hk : IsKFinite (orthogonalSubgroup (Fin n)) ℂ φ.val)
    (hψ : ψ.val ∈ rightTranslateSpan (orthogonalSubgroup (Fin n)) ℂ φ.val)
    {X : M} (hx : Xᵀ = -X) :
    (lieDeriv X ψ).val ∈ rightTranslateSpan (orthogonalSubgroup (Fin n)) ℂ φ.val := by
  apply derivative_mem X ψ
  intro t
  let k : orthogonalSubgroup (Fin n) := ⟨_, skew_exp_mem hx t⟩
  let U := rightTranslateSpan (orthogonalSubgroup (Fin n)) ℂ φ.val
  have ht (g : G → ℂ) (hg : g ∈ U) : (fun y => g (y * k.val)) ∈ U := by
    induction hg using Submodule.span_induction with
    | mem x he =>
      obtain ⟨u,rfl⟩ := he
      exact Submodule.subset_span ⟨k * u, funext fun y => congrArg φ.val (mul_assoc y _ _).symm⟩
    | zero => exact U.zero_mem
    | add _ _ _ _ ha hb => exact U.add_mem ha hb
    | smul c _ _ hh => exact U.smul_mem c hh
  exact ht _ hψ

private lemma deriv_center (X : M) (z : Center n) (φ : V) :
    lieDeriv X (z • φ) = z • lieDeriv X φ := by
  let : LieRing (Matrix (Fin n) (Fin n) ℂ) := LieRing.ofAssociativeRing
  let u := UniversalEnvelopingAlgebra.ι ℂ (X.map Complex.ofReal)
  have he : envelopingAction u = lieDeriv X := by
    unfold u
    rw [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact complex_direction X
  rw [← he]
  change envelopingAction u (envelopingAction z.val φ) = envelopingAction z.val (envelopingAction u φ)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    Subalgebra.mem_center_iff.mp z.property]

lemma jointly_finite (φ : V) (hk : IsKFinite (orthogonalSubgroup (Fin n)) ℂ φ.val)
    (hz : IsZFinite ℂ (Center n) φ) :
    ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ φ ∈ U ∧
      (∀ z : Center n, ∀ ψ ∈ U, z • ψ ∈ U) ∧
      ∀ X : M, Xᵀ = -X → ∀ ψ ∈ U, lieDeriv X ψ ∈ U := by
  obtain ⟨I,hI,hi⟩ := hz
  let T := rightTranslateSpan (orthogonalSubgroup (Fin n)) ℂ φ.val
  let W : Submodule ℂ V :=
    { carrier := {ψ : V | ψ.val ∈ T ∧ ∀ z ∈ I, z • ψ = 0}
      zero_mem' := ⟨T.zero_mem, fun z _ => smul_zero _⟩
      add_mem' := fun ha hb => ⟨T.add_mem ha.1 hb.1, fun z h => by
        rw [smul_add, ha.2 z h, hb.2 z h, add_zero]⟩
      smul_mem' := fun c _ ha => ⟨T.smul_mem c ha.1, fun z h => by
        rw [smul_comm z c, ha.2 z h, smul_zero]⟩ }
  have hw : φ ∈ W := ⟨self_mem_rightTranslateSpan _ _ _, hi⟩
  have hw' (ψ : V) (hψ : ψ ∈ W) (X : M) (hx : Xᵀ = -X) : lieDeriv X ψ ∈ W := by
    refine ⟨skew_stable hk hψ.1 hx, fun z h => ?_⟩
    rw [← deriv_center, hψ.2 z h, map_zero]
  have : FiniteDimensional ℂ T := hk
  have : FiniteDimensional ℂ W := by
    let L : W →ₗ[ℂ] T :=
      { toFun := fun v => ⟨v.val.val,v.property.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective L (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : T => v.val) h)))
  let : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  let b := Module.finBasis ℂ W
  let O (i) := orbit (Center n) (b i).val
  have hfin (i) : FiniteDimensional ℂ (O i) := orbit_finite
    (show IsZFinite ℂ (Center n) (b i).val from ⟨I,hI,(b i).property.2⟩)
  let U := ⨆ i, O i
  have hsub : W ≤ U := by
    intro ψ hψ
    have e := congrArg W.subtype (b.sum_repr (⟨ψ,hψ⟩ : W))
    rw [map_sum] at e
    rw [← show _ = ψ from e]
    exact U.sum_mem fun i _ => by
      rw [map_smul]
      exact U.smul_mem _ (Submodule.mem_iSup_of_mem i (self_mem_orbit (b i).val))
  have hc (z : Center n) (ψ : V) (hψ : ψ ∈ U) : z • ψ ∈ U := by
    refine Submodule.iSup_induction O (motive := fun x => z • x ∈ U) hψ ?_ ?_ ?_
    · intro i x h; exact Submodule.mem_iSup_of_mem i (orbit_le h (mem_orbit.mpr ⟨z,rfl⟩))
    · rw [smul_zero]; exact U.zero_mem
    · intro x y hx hy; rw [smul_add]; exact U.add_mem hx hy
  refine ⟨U, inferInstance, hsub hw, hc, ?_⟩
  intro X hx ψ hψ
  refine Submodule.iSup_induction O (motive := fun x => lieDeriv X x ∈ U) hψ ?_ ?_ ?_
  · intro i x h
    obtain ⟨z,rfl⟩ := mem_orbit.mp h
    rw [deriv_center]
    exact hc z _ (hsub (hw' _ (b i).property X hx))
  · rw [map_zero]; exact U.zero_mem
  · intro x y ha hb; rw [map_add]; exact U.add_mem ha hb

/-- The sum of squares of the left-invariant frame of matrix units. -/
def laplace (n : ℕ) : Module.End ℂ (smoothGL (Fin n)) :=
  ∑ i : Fin n, ∑ j : Fin n, lieDeriv (single i j 1) * lieDeriv (single i j 1)

private lemma casimir_eval (φ : V) :
    HC.traceCentral n 2 • φ =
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

private lemma laplace_stable (U : Submodule ℂ V) (hc : ∀ z : Center n, ∀ ψ ∈ U, z • ψ ∈ U)
    (hk : ∀ X : M, Xᵀ = -X → ∀ ψ ∈ U, lieDeriv X ψ ∈ U)
    (φ : V) (hφ : φ ∈ U) : laplace n φ ∈ U := by
  let D (i j : Fin n) := lieDeriv (single i j 1)
  let C (i j : Fin n) := D i j (D j i φ)
  let L (i j : Fin n) := D i j (D i j φ)
  have h (i j : Fin n) : (L i j - C i j) + (L j i - C j i) ∈ U := by
    have e : (single i j (1 : ℝ) - single j i 1)ᵀ = -(single i j 1 - single j i 1) := by
      rw [transpose_sub, transpose_single, transpose_single, neg_sub]
    have hm := hk _ e _ (hk _ e φ hφ)
    rw [lieDeriv_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub] at hm
    change (L i j - C i j) - (C j i - L j i) ∈ U at hm
    rwa [sub_eq_add_neg (L i j - C i j), neg_sub] at hm
  have hs := U.sum_mem (t := Finset.univ) (fun i _ =>
    U.sum_mem (t := Finset.univ) (fun j _ => h i j))
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun i j => L j i - C j i), ← two_smul ℂ] at hs
  have hs' := ((U.smul_mem_iff (show (2 : ℂ) ≠ 0 by norm_num)).mp hs)
  simp only [Finset.sum_sub_distrib] at hs'
  have hc' := hc (HC.traceCentral n 2) φ hφ
  rw [casimir_eval] at hc'
  have hsum := U.add_mem hs' (show (∑ i, ∑ j, C i j) ∈ U from hc')
  rw [sub_add_cancel] at hsum
  simp only [laplace, LinearMap.sum_apply, Module.End.mul_apply]
  exact hsum

theorem laplace_finite (φ : V) (hk : IsKFinite (orthogonalSubgroup (Fin n)) ℂ φ.val)
    (hz : IsZFinite ℂ (Center n) φ) :
    ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ φ ∈ U ∧ ∀ ψ ∈ U, laplace n ψ ∈ U := by
  obtain ⟨U,hf,hφ,hc,hs⟩ := jointly_finite φ hk hz
  exact ⟨U,hf,hφ,laplace_stable U hc hs⟩

/-- Purely real local estimate for one derivative of a smooth solution of
a polynomial equation in the sum of squares. The finite-dimensional
invariant subspace is a way to state the polynomial equation without
choosing an annihilating polynomial. -/
def LaplaceEstimate : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (U : Submodule ℂ (smoothGL (Fin n))),
    FiniteDimensional ℂ U → (∀ ψ ∈ U, laplace n ψ ∈ U) →
    ∀ φ ∈ U, ∃ (C D : ℝ), 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (y : GL (Fin n) ℝ) (B : ℝ), 0 ≤ B →
        (∀ h : GL (Fin n) ℝ, gnorm h ≤ D → ‖φ.val (y * h)‖ ≤ B) →
        ‖(lieDeriv (single (⟨0,by omega⟩ : Fin n) ⟨1,hn⟩ 1) φ).val y‖ ≤ C * B

theorem firstGrowth_of_laplace (he : LaplaceEstimate) : FirstGrowth := by
  apply firstGrowth_iff_root.mpr
  intro n hn f x
  obtain ⟨U, hu, hm, hΔ⟩ := laplace_finite (archSlices f x) (slice_compact_finite f x)
    (slice_center_finite f x)
  obtain ⟨C, D, hc, hd, hb⟩ := he n hn U hu hΔ _ hm
  obtain ⟨c, r, hg⟩ := f.property.slowlyIncreasing x
  let d := (n : ℝ) * D
  have hd' : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) hd
  refine ⟨C * (|c| * d ^ r), r, fun y => ?_⟩
  rw [mul_assoc C, mul_assoc |c|, ← mul_pow]
  apply hb
  · exact mul_nonneg (abs_nonneg _) (pow_nonneg (mul_nonneg hd' (gnorm_nonneg _)) _)
  intro h hh
  have hbound : gnorm (y * h) ≤ d * gnorm y := by
    apply (Rational.gnorm_product y h).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
      (gnorm_nonneg y)
  exact (hg _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (gnorm_nonneg _) hbound _)
    (pow_nonneg (gnorm_nonneg _) _) (abs_nonneg _))


end GlnChallenge.Draft.JointCenter
end
end
#print axioms GlnChallenge.Draft.JointCenter.scalar_growth
#print axioms GlnChallenge.Draft.JointCenter.compact_growth
#print axioms GlnChallenge.Draft.JointCenter.firstGrowth_one
#print axioms GlnChallenge.Draft.JointCenter.firstGrowth_iff_root
#print axioms GlnChallenge.Draft.JointCenter.laplace_finite
#print axioms GlnChallenge.Draft.JointCenter.firstGrowth_of_laplace
