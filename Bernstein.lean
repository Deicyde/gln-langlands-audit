module
public import DerivativeFlows
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A first derivative estimate on the real general linear group

We use a local maximum principle to control all first derivatives of a
smooth function whose iterates under the sum of squares span a finite
dimensional space. This includes generalized eigenfunctions.

For the matrix-unit fields Dᵢ and the sum of their squares Δ, form successive
layers consisting of f, the Dᵢf, Δf, the DᵢΔf, and so on. At order k multiply
the translated functions by the (k+1)-st power of a fixed smooth cutoff w.
The quantities q accumulate the squared gradients of these cutoff functions
starting with |f|². The identity Δ|u|² = 2|∇u|² + 2 Re ⟪u,Δu⟫ and the product
rule give an inequality for each layer. Young's inequality allows an
arbitrarily small coefficient on the following layer. The lemma
`Ladder.combine` absorbs the intermediate terms by positive linear
combinations. A linear recurrence for Δ closes the last layer. The maximum
of the resulting compactly supported energy bounds the derivative at the
centre of the cutoff, with constants independent of the translation.

In particular, the FC conditions of compact and central finiteness plus
moderate growth imply moderate growth for every first derivative.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.Bernstein
open Matrix Matrix.GeneralLinearGroup AutomorphicForm Filter
open scoped Classical Matrix.Norms.Frobenius Topology ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "G" => GL (Fin n) ℝ
local notation "J" => Fin n × Fin n
local notation "V" => smoothGL (Fin n)

private lemma second_nonpos {f g : ℝ → ℝ} {a : ℝ}
    (h : ∀ t, f t ≤ f 0) (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g a 0) :
    a ≤ 0 := by
  have hm : IsLocalMax f 0 := .of_forall h
  have h0 := hm.hasDerivAt_eq_zero (hf 0)
  by_contra! ha
  have hp := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds ha)
  obtain ⟨s, hs, hm0, hs'⟩ := mem_nhdsWithin.mp hp
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hm0)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g hr
    (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).continuousOn
    (fun t _ => hf t)
  have hc' : 0 < slope g 0 c := hs' (a := c)
    ⟨hr' (by simpa [Real.dist_eq, abs_of_pos hc.1] using hc.2), ne_of_gt hc.1⟩
  rw [slope_def_field, h0, sub_zero, sub_zero, he] at hc'
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h r)) (sub_nonneg.mpr hr.le)) hc.1.le)) hc'

def X (i : J) : Matrix (Fin n) (Fin n) ℝ := single i.1 i.2 1
def D (i : J) : Module.End ℂ V := lieDeriv (X i)
def path (x : G) (i : J) (t : ℝ) := x * expGL (t • X i)
@[simp] lemma path_zero (x : G) (i : J) : path x i 0 = x := by simp [path]
lemma along (f : V) (x : G) (i : J) (t : ℝ) :
    HasDerivAt (fun s => f.val (path x i s)) ((D i f).val (path x i t)) t := by
  have hadd (a b : ℝ) : expGL ((a+b) • X i) = expGL (a • X i) * expGL (b • X i) := by
    apply Units.ext
    rw [Units.val_mul, coe_expGL, coe_expGL, coe_expGL, add_smul]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl (X i)).smul_left a).smul_right b)
  rw [D, coe_lieDeriv, lieDerivFun_eq_fderiv f.property]
  have h := hasDerivAt_lieDerivFun f.property (X i) (x * expGL (t • X i))
  have he := HasDerivAt.comp_sub_const t t ((sub_self t).symm ▸ h)
  simpa only [path, mul_assoc, ← hadd, add_sub_cancel] using he

lemma cont (f : V) : Continuous f.val := by
  have e : f.val = fun x : G => extendGL f.val x.val := by
    funext x; exact (extendGL_coe f.property _).symm
  rw [e]
  exact continuous_iff_continuousAt.mpr fun x =>
    (contDiffAt_extendGL f.property x).continuousAt.comp (Units.continuous_val.continuousAt)

def grad (f : V) (x : G) := ∑ i : J, ‖(D i f).val x‖ ^ 2
def sq (f : V) (x : G) := ‖f.val x‖ ^ 2

lemma lap_val (f : V) (x : G) :
    (laplace n f).val x = ∑ i : J, (D i (D i f)).val x := by
  simp only [laplace, LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sum,
    Finset.sum_apply, Fintype.sum_prod_type, D, X]

structure Test (p q : G → ℝ) : Prop where
  cont : Continuous p
  jet : ∀ x, ∃ (a : J → ℝ → ℝ) (b : J → ℝ),
    (∀ i t, HasDerivAt (fun s => p (path x i s)) (a i t) t) ∧
    (∀ i, HasDerivAt (a i) (b i) 0) ∧ ∑ i, b i = q x

namespace Test
variable {p q r s : GL (Fin n) ℝ → ℝ}
theorem maximum (h : Test p q) (x : G) (hm : ∀ z, p z ≤ p x) : q x ≤ 0 := by
  obtain ⟨a,b,ha,hb,he⟩ := h.jet x
  rw [← he]
  exact Finset.sum_nonpos fun i _ => second_nonpos
    (fun t => by simpa only [path_zero] using hm (path x i t)) (ha i) (hb i)

theorem add (h : Test p q) (k : Test r s) :
    Test (fun x => p x + r x) (fun x => q x + s x) := by
  refine ⟨h.cont.add k.cont, fun x => ?_⟩
  obtain ⟨a,b,ha,hb,he⟩ := h.jet x
  obtain ⟨c,d,hc,hd,hf⟩ := k.jet x
  exact ⟨fun i t => a i t + c i t,fun i => b i + d i,
    fun i t => (ha i t).add (hc i t), fun i => (hb i).add (hd i),
    by rw [Finset.sum_add_distrib,he,hf]⟩

theorem mul (h : Test p q) (c : ℝ) :
    Test (fun x => c * p x) (fun x => c * q x) := by
  refine ⟨continuous_const.mul h.cont, fun x => ?_⟩
  obtain ⟨a,b,ha,hb,he⟩ := h.jet x
  exact ⟨fun i t => c * a i t,fun i => c * b i,
    fun i t => (ha i t).const_mul c, fun i => (hb i).const_mul c,
    by rw [← Finset.mul_sum,he]⟩

theorem square (f : V) :
    Test (sq f) (fun x => 2 * (⟪f.val x, (laplace n f).val x⟫ + grad f x)) := by
  refine ⟨(Bernstein.cont f).norm.pow 2, fun x => ?_⟩
  refine ⟨fun i t => 2 * ⟪f.val (path x i t), (D i f).val (path x i t)⟫,
    fun i => 2 * (⟪f.val x,(D i (D i f)).val x⟫ + ‖(D i f).val x‖ ^ 2),
    fun i t => (along f x i t).norm_sq, fun i => ?_, ?_⟩
  · have h := ((along f x i 0).inner ℝ (along (D i f) x i 0)).const_mul 2
    simpa only [path_zero, real_inner_self_eq_norm_sq] using h
  · rw [← Finset.mul_sum, Finset.sum_add_distrib, lap_val, inner_sum]
    rfl
end Test

local notation "A" => G → G → ℝ
local notation "W" => G → V

def size (F : W) (y x : G) := sq (F y) x
def gamma (F : W) (y x : G) := grad (F y) x
def deltaSq (F : W) (y x : G) :=
  2 * (⟪(F y).val x, (laplace n (F y)).val x⟫ + gamma F y x)

lemma test_sum (s : Finset W) (y : G) :
    Test (fun x => ∑ F ∈ s, size F y x) (fun x => ∑ F ∈ s, deltaSq F y x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuous_const, fun _ => ⟨fun _ _ => 0, fun _ => 0, fun _ t =>
      hasDerivAt_const t 0, fun _ => hasDerivAt_const 0 0, by simp⟩⟩
  | @insert F s h ih =>
    simp only [Finset.sum_insert h]
    exact (Test.square (F y)).add ih

/-- A finite family of cutoff test functions at each differential order.
Here y is the centre of a translated neighbourhood, x the running variable. -/
structure Ladder (n : ℕ) where
  K : Set (GL (Fin n) ℝ)
  compact : IsCompact K
  one : 1 ∈ K
  base : GL (Fin n) ℝ → GL (Fin n) ℝ → ℝ
  pos : ∀ y x, 0 ≤ base y x
  terms : ℕ → Finset (GL (Fin n) ℝ → smoothGL (Fin n))
  supp : ∀ i, ∀ F ∈ terms i, ∀ y x, x ∉ K → (F y).val x = 0

namespace Ladder

variable (L : Ladder n)
def q : ℕ → A
  | 0 => L.base
  | m+1 => fun y x => q m y x + ∑ F ∈ L.terms m, gamma F y x

lemma q_mono (y x : G) : Monotone (fun i => L.q i y x) := by
  apply monotone_nat_of_le_succ
  intro m
  simp only [q, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma qpos (i : ℕ) (y x : G) : 0 ≤ L.q i y x :=
  (L.pos y x).trans (L.q_mono y x (Nat.zero_le i))

def e (i : ℕ) (y x : G) := ∑ F ∈ L.terms i, size F y x
def d (i : ℕ) (y x : G) := ∑ F ∈ L.terms i, deltaSq F y x

lemma epos (i : ℕ) (y x : G) : 0 ≤ L.e i y x := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma esupp (i : ℕ) (y x : G) (hx : x ∉ L.K) : L.e i y x = 0 := by
  exact Finset.sum_eq_zero fun F h => by simp only [size,sq,L.supp i F h y x hx,norm_zero]; norm_num

/-- Pointwise control of each layer. No derivatives of order higher than
those on the right need to be estimated independently. -/
def Step (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ y x, x ∈ L.K → L.e m y x + L.q (m+1) y x ≤
      L.d m y x + C * L.q m y x + ε * L.q (m+2) y x

/-- Eliminate all intermediate terms by adding positive multiples of the
energies at preceding orders, starting at the top. -/
theorem combine (m : ℕ) (h : ∀ i ≤ m, L.Step i) (ε : ℝ) (hε : 0 < ε) :
    ∃ (p r : A) (C : ℝ), 0 < C ∧ (∀ y, Test (p y) (r y)) ∧
      (∀ y x, x ∉ L.K → p y x = 0) ∧
      (∀ y x, (∑ i ∈ Finset.range (m+1), L.e i y x) ≤ p y x) ∧
      ∀ y x, x ∈ L.K → p y x + L.q (m+1) y x ≤
        r y x + C * L.base y x + ε * L.q (m+2) y x := by
  induction m generalizing ε with
  | zero =>
    obtain ⟨C,hC,hc⟩ := h 0 le_rfl ε hε
    exact ⟨L.e 0, L.d 0, C, hC, test_sum _ , L.esupp 0,
      fun y x => by simp, hc⟩
  | succ m ih =>
    obtain ⟨C,hC,hc⟩ := h _ le_rfl (ε / 4) (by positivity)
    let M := C + 1
    have hM : 1 ≤ M := by unfold M; linarith
    have hm : 0 < 2 * M := by linarith
    obtain ⟨p,r,B,hB,ht,hs,hl,hu⟩ := ih (fun i hi => h i (by omega))
      (ε / (4*M)) (by unfold M; positivity)
    refine ⟨fun y x => 2 * L.e (m+1) y x + 2 * M * p y x,
      fun y x => 2 * L.d (m+1) y x + 2 * M * r y x, 2*M*B, mul_pos hm hB,
      fun y => ((test_sum _ y).mul 2).add ((ht y).mul (2*M)), ?_, ?_, ?_⟩
    · intro y x hx; simp only [L.esupp _ _ _ hx, hs _ _ hx, mul_zero, add_zero]
    · intro y x
      rw [Finset.sum_range_succ]
      have hp := (Finset.sum_nonneg fun i _ => L.epos i y x).trans (hl y x)
      linarith [hl y x, L.epos (m+1) y x, mul_le_mul_of_nonneg_right hM hp]
    · intro y x hx
      have hh := mul_le_mul_of_nonneg_left (hu y x hx) hm.le
      have me : 2*M*(ε/(4*M)) = ε/2 := by
        have hn : M ≠ 0 := by linarith
        field_simp
        ring
      rw [mul_add (2*M) _ (ε/(4*M) * _), ← mul_assoc (2*M) (ε/(4*M)), me] at hh
      have hx' : L.q (m+2) y x ≤ L.q (m+3) y x := L.q_mono y x (by omega)
      have hy := mul_le_mul_of_nonneg_left hx' hε.le
      dsimp only
      unfold M at *
      linarith [hc y x hx,L.qpos (m+1) y x,L.qpos (m+2) y x]

/-- A finite ladder, stationary at the last level, gives an interior bound. -/
theorem estimate (m : ℕ) (h : ∀ i ≤ m, L.Step i)
    (stop : L.terms (m+1) = ∅) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : G) (B : ℝ), (∀ x ∈ L.K, L.base y x ≤ B) →
      ∀ i ≤ m, ∀ F ∈ L.terms i, size F y 1 ≤ C * B := by
  obtain ⟨p,r,C,hC,ht,hs,hl,hu⟩ := L.combine m h (1/2) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro y B hb i hi F hf
  obtain ⟨x,hx,hmax⟩ := L.compact.exists_isMaxOn ⟨1,L.one⟩ (ht y).cont.continuousOn
  have hp (z) : 0 ≤ p y z := (Finset.sum_nonneg fun j _ => L.epos j y z).trans (hl y z)
  have hr := (ht y).maximum x fun z => by
    by_cases hz : z ∈ L.K
    · exact hmax hz
    · rw [hs _ _ hz]; exact hp x
  have hq : L.q (m+2) y x = L.q (m+1) y x := by rw [q,stop]; simp
  have hb' := mul_le_mul_of_nonneg_left (hb x hx) hC.le
  calc
    _ ≤ L.e i y 1 := Finset.single_le_sum (f := fun f => size f y 1)
        (fun _ _ => sq_nonneg _) hf
    _ ≤ _ := Finset.single_le_sum (f := fun j => L.e j y 1) (fun j _ => L.epos j y 1)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    _ ≤ p y 1 := hl y 1
    _ ≤ p y x := hmax L.one
    _ ≤ _ := by linarith [hu y x hx, L.qpos (m+1) y x]

/-- A coefficient bound on the cutoff and its Laplacian. -/
def Balanced (i : ℕ) (F : W) : Prop :=
  ∃ (C : ℝ), 0 < C ∧ (∀ y x, x ∈ L.K → size F y x ≤ C * L.q i y x) ∧
    ∀ y x, x ∈ L.K → size F y x * sq (laplace n (F y)) x ≤
      C * L.q i y x * L.q (i+2) y x

lemma balance_one {i : ℕ} {F : W} (h : L.Balanced i F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ y x, x ∈ L.K →
      size F y x + gamma F y x ≤ deltaSq F y x + C * L.q i y x + ε * L.q (i+2) y x := by
  obtain ⟨M,hM,hv,ha⟩ := h
  refine ⟨M + M/ε, by positivity, fun y x hx => ?_⟩
  let a := ‖(F y).val x‖
  let b := ‖(laplace n (F y)).val x‖
  let u := L.q i y x
  let v := L.q (i+2) y x
  have hu : 0 ≤ u := L.qpos i _ _
  have hv' : 0 ≤ v := L.qpos _ _ _
  have hs : a^2 * b^2 ≤ M * u * v := ha _ _ hx
  have hY : 2 * (a*b) ≤ M/ε*u + ε*v := by
    apply le_of_sq_le_sq _ (by positivity)
    have eq : M / ε * ε = M := div_mul_cancel₀ _ hε.ne'
    nlinarith only [hs, sq_nonneg (M/ε*u - ε*v), congrArg (fun t => t * u * v) eq]
  have hi : - (a*b) ≤ ⟪(F y).val x,(laplace n (F y)).val x⟫ :=
    (abs_le.mp (abs_real_inner_le_norm _ _)).1
  have hg : 0 ≤ gamma F y x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold deltaSq
  unfold u v at hY
  linarith only [hv y x hx,hY,hi,hg]

theorem step (i : ℕ) (h : ∀ F ∈ L.terms i, L.Balanced i F) : L.Step i := by
  intro ε hε
  have aux (s : Finset W) (hs : s ⊆ L.terms i) (δ : ℝ) (hδ : 0 < δ) :
      ∃ C : ℝ, 0 < C ∧ ∀ y x, x ∈ L.K →
      (∑ F ∈ s, size F y x) + (∑ F ∈ s, gamma F y x) ≤
      (∑ F ∈ s, deltaSq F y x) + C * L.q i y x + δ * L.q (i+2) y x := by
    induction s using Finset.induction_on generalizing δ with
    | empty =>
      refine ⟨1,one_pos,fun y x _ => ?_⟩
      simp only [Finset.sum_empty]
      linarith [L.qpos i y x,mul_nonneg hδ.le (L.qpos (i+2) y x)]
    | @insert F s hm ih =>
      obtain ⟨C,hC,hc⟩ := ih ((Finset.subset_insert F _).trans hs)
        (δ/2) (by positivity)
      obtain ⟨B,hB,hb⟩ := L.balance_one (h F (hs (Finset.mem_insert_self _ _)))
        (δ/2) (by positivity)
      refine ⟨C+B,by positivity,fun y x hx => ?_⟩
      simp only [Finset.sum_insert hm]
      linarith only [hc y x hx,hb y x hx]
  obtain ⟨C,hC,hc⟩ := aux _ (Finset.Subset.refl _) ε hε
  refine ⟨C+1,by positivity,fun y x hx => ?_⟩
  rw [q]
  unfold e d
  linarith only [hc y x hx]

end Ladder

namespace Ladder

variable (L : Ladder n)

local notation "Z" => G → G → ℂ

def dom (m : ℕ) : Submodule ℂ (G → G → ℂ) where
  carrier := {f | ∃ C : ℝ, 0 < C ∧ ∀ y x, x ∈ L.K → ‖f y x‖^2 ≤ C * L.q m y x}
  zero_mem' := ⟨1,one_pos,fun y x _ => by simpa using L.qpos m y x⟩
  add_mem' := by
    rintro a b ⟨C,hC,hc⟩ ⟨B,hB,hb⟩
    refine ⟨2*(C+B),by positivity,fun y x hx => ?_⟩
    simp only [Pi.add_apply]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a y x) (b y x)) 2
    nlinarith only [h,sq_nonneg (‖a y x‖-‖b y x‖),hc y x hx,hb y x hx]
  smul_mem' := by
    rintro c a ⟨C,hC,hc⟩
    refine ⟨‖c‖^2*C+1,by positivity,fun y x hx => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (hc y x hx) (sq_nonneg ‖c‖),L.qpos m y x]

lemma dom_mono {i j : ℕ} (h : i ≤ j) : L.dom i ≤ L.dom j := by
  rintro a ⟨C,hC,hc⟩
  exact ⟨C,hC,fun y x hx => (hc y x hx).trans
    (mul_le_mul_of_nonneg_left (L.q_mono y x h) hC.le)⟩

lemma coeff (m : ℕ) (c : G → ℂ) (hc : Continuous c) {u : Z}
    (h : u ∈ L.dom m) : (fun y x => c x * u y x) ∈ L.dom m := by
  obtain ⟨C,hC,hc'⟩ := h
  obtain ⟨z,hz,hm⟩ := L.compact.exists_isMaxOn ⟨1,L.one⟩ (hc.norm.pow 2).continuousOn
  refine ⟨‖c z‖^2*C+1, by positivity, fun y x hx => ?_⟩
  rw [norm_mul, mul_pow]
  have he : ‖c x‖^2 ≤ ‖c z‖^2 := hm hx
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ‖u y x‖),
    mul_le_mul_of_nonneg_left (hc' y x hx) (sq_nonneg ‖c z‖),L.qpos m y x]

lemma gamma_dom {i : ℕ} {F : W} (h : F ∈ L.terms i) (j : J) :
    (fun y x => (D j (F y)).val x) ∈ L.dom (i+1) := by
  refine ⟨1,one_pos,fun y x _ => ?_⟩
  rw [one_mul,q]
  apply le_add_of_nonneg_of_le (L.qpos _ _ _)
  apply le_trans _ (Finset.single_le_sum (f := fun E => gamma E y x)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) h)
  exact Finset.single_le_sum (f := fun k => ‖(D k (F y)).val x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

lemma balanced_of_cutoff {i : ℕ} {F : W} (w : V) {u : Z}
    (he : ∀ y x, (F y).val x = w.val x * u y x)
    (h : u ∈ L.dom i)
    (hd : (fun y x => w.val x * (laplace n (F y)).val x) ∈ L.dom (i+2)) :
    L.Balanced i F := by
  obtain ⟨B,hB,hb⟩ := L.coeff i _ (cont w) h
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨T,hT,ht⟩ := hd
  refine ⟨B+C*T,by positivity, ?_, ?_⟩
  · intro y x hx
    unfold size sq
    rw [he]
    exact (hb y x hx).trans (mul_le_mul_of_nonneg_right (by nlinarith) (L.qpos _ _ _))
  intro y x hx
  unfold size sq
  rw [he,norm_mul,mul_pow]
  have h1 := mul_le_mul (hc y x hx) (ht y x hx) (sq_nonneg _)
    (mul_nonneg hC.le (L.qpos _ _ _))
  rw [norm_mul,mul_pow] at h1
  linarith only [h1, mul_nonneg (mul_nonneg hB.le (L.qpos i y x)) (L.qpos (i+2) y x)]
end Ladder

def weight (w : V) (k : ℕ) (f : V) (y : G) : V := by
  refine ⟨fun x => w.val x ^ k * f.val (y*x),
    fun m => extendGL w.val m ^ k * extendGL f.val (y.val * m), ?_, ?_⟩
  · apply ((contDiffOn_extendGL w.property).pow k).mul
    exact (contDiffOn_extendGL f.property).comp
      (contDiff_const.mul contDiff_id).contDiffOn
      (fun z hz => (isUnit_coe y).mul hz)
  · intro x
    dsimp only
    rw [extendGL_coe w.property, ← Units.val_mul, extendGL_coe f.property]

lemma d_weight (w : V) (k : ℕ) (f : V) (y : G) (i : J) (x : G) :
    (D i (weight w (k+1) f y)).val x =
    ((k:ℂ)+1) * (D i w).val x * (weight w k f y).val x +
      (weight w (k+1) (D i f) y).val x := by
  have hc := ((along w x i 0).pow (k+1)).mul (along f (y*x) i 0)
  have he (t) : path (y*x) i t = y * path x i t := mul_assoc _ _ _
  simp only [he,path_zero,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hc
  have hb := (along (weight w (k+1) f y) x i 0).unique hc
  rw [path_zero] at hb
  rw [hb]
  simp only [weight, Pi.pow_apply,path_zero]
  ring

lemma w_d_weight (w : V) (k : ℕ) (f : V) (y : G) (i : J) (x : G) :
    w.val x * (D i (weight w k f y)).val x =
      (k:ℂ) * (D i w).val x * (weight w k f y).val x +
      (weight w (k+1) (D i f) y).val x := by
  cases k with
  | zero =>
    have h := along f (y*x) i 0
    have he (t) : path (y*x) i t = y * path x i t := mul_assoc _ _ _
    have hb := along (weight w 0 f y) x i 0
    simp only [weight,pow_zero,one_mul,he,path_zero] at h hb
    simp only [weight, pow_zero, one_mul]
    rw [hb.unique h]
    simp
  | succ k =>
    rw [d_weight]
    simp only [weight,Nat.cast_succ,pow_succ]
    ring

lemma dd_weight (w : V) (k : ℕ) (f : V) (y : G) (i : J) (x : G) :
    w.val x * (D i (D i (weight w (k+1) f y))).val x =
    (((k:ℂ)+1) * w.val x * (D i (D i w)).val x +
      ((k:ℂ)+1) * k * (D i w).val x ^ 2) * (weight w k f y).val x +
    2 * ((k:ℂ)+1) * (D i w).val x * (weight w (k+1) (D i f) y).val x +
    (weight w (k+2) (D i (D i f)) y).val x := by
  have hc := ((((along (D i w) x i 0).const_mul ((k:ℂ)+1)).mul
    (along (weight w k f y) x i 0)).add (along (weight w (k+1) (D i f) y) x i 0))
  have h := along (D i (weight w (k+1) f y)) x i 0
  simp only [path_zero] at h hc
  simp only [d_weight w k f y i] at h
  have he := h.unique hc
  rw [d_weight] at he
  have eq := w_d_weight w k f y i x
  simp only [weight,pow_succ] at *
  linear_combination w.val x * he + (((k:ℂ)+1) * (D i w).val x) * eq

namespace Ladder
variable (L : Ladder n) (w : smoothGL (Fin n))

def weighted (w : V) (a : ℕ) : V →ₗ[ℂ] (G → G → ℂ) where
  toFun f y x := (weight w a f y).val x
  map_add' := by intro f g; funext y x; simp [weight,mul_add]
  map_smul' := by intro c f; funext y x; simp [weight,mul_left_comm]

def filtered (a b : ℕ) : Submodule ℂ V := (L.dom b).comap (weighted w a)

lemma inc {i j k m : ℕ} (h : i ≤ j) (h' : k ≤ m) :
    L.filtered w i k ≤ L.filtered w j m := by
  intro f hf
  have hb := L.coeff m (fun x => w.val x ^ (j-i)) ((cont w).pow _)
    (L.dom_mono h' (show (fun y x => (weight w i f y).val x) ∈ L.dom k from hf))
  simp only [weight,← mul_assoc,← pow_add, Nat.sub_add_cancel h] at hb
  exact hb

lemma d_mem {k : ℕ} {f : V} (h : f ∈ L.filtered w k k)
    (ht : weight w (k+1) f ∈ L.terms k) (i : J) :
    D i f ∈ L.filtered w (k+1) (k+1) := by
  have h1 := L.gamma_dom ht i
  have h2 := L.coeff k (fun x => ((k:ℂ)+1) * (D i w).val x)
    (continuous_const.mul (cont _))
    (show (fun y x => (weight w k f y).val x) ∈ L.dom k from h)
  have hh := (L.dom (k+1)).sub_mem h1 (L.dom_mono (Nat.le_succ k) h2)
  have he : (fun y x => (D i (weight w (k+1) f y)).val x) -
       (fun y x => ((k:ℂ)+1) * (D i w).val x * (weight w k f y).val x) =
       (fun y x => (weight w (k+1) (D i f) y).val x) := by
    funext y x
    simp only [Pi.sub_apply,d_weight,add_sub_cancel_left]
  rw [he] at hh
  exact hh

lemma balance_weight {k : ℕ} {f : V} (h : f ∈ L.filtered w k k)
    (ht : weight w (k+1) f ∈ L.terms k)
    (hd : laplace n f ∈ L.filtered w (k+2) (k+2)) :
    L.Balanced k (weight w (k+1) f) := by
  apply L.balanced_of_cutoff w (u := fun y x => (weight w k f y).val x)
    (by intro y x; simp only [weight,pow_succ]; ring) h
  let a (i : J) (x : G) := ((k:ℂ)+1) * w.val x * (D i (D i w)).val x +
      ((k:ℂ)+1) * k * (D i w).val x ^ 2
  let b (i : J) (x : G) := 2 * ((k:ℂ)+1) * (D i w).val x
  let R (i : J) (y x : G) := a i x * (weight w k f y).val x +
    b i x * (weight w (k+1) (D i f) y).val x
  have hr (i) : R i ∈ L.dom (k+2) := by
    have ha : Continuous (a i) :=
      ((continuous_const.mul (cont w)).mul (cont _)).add (continuous_const.mul ((cont _).pow 2))
    have hb : Continuous (b i) := continuous_const.mul (cont _)
    exact (L.dom _).add_mem
      (L.coeff _ _ ha (L.dom_mono (by omega : k ≤ k+2)
        (show (fun y x => (weight w k f y).val x) ∈ L.dom k from h)))
      (L.coeff _ _ hb (L.dom_mono (by omega : k+1 ≤ k+2)
        (show (fun y x => (weight w (k+1) (D i f) y).val x) ∈ L.dom (k+1) from L.d_mem w h ht i)))
  have he : (fun y x => w.val x * (laplace n (weight w (k+1) f y)).val x) =
      ∑ i, R i + (fun y x => (weight w (k+2) (laplace n f) y).val x) := by
    funext y x
    simp only [Pi.add_apply,Finset.sum_apply,lap_val,Finset.mul_sum,dd_weight,Finset.sum_add_distrib]
    simp only [R,a,b,weight,lap_val,Finset.mul_sum,Finset.sum_add_distrib]
  rw [he]
  exact (L.dom _).add_mem ((L.dom _).sum_mem fun i _ => hr i) hd

end Ladder

lemma lap_eq (f : V) : laplace n f = ∑ i : J, D i (D i f) := by
  apply Subtype.ext; funext x
  simp only [lap_val,Submodule.coe_sum,Finset.sum_apply]

private lemma product_case (i j : J) :
    lieDeriv (X i * X j) = 0 ∨ ∃ k, lieDeriv (X i * X j) = D k := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  by_cases h : b = c
  · subst c
    exact Or.inr ⟨(a,d), by simp only [X,D,single_mul_single_same,mul_one]⟩
  · exact Or.inl (by simp only [X,single_mul_single_of_ne _ _ _ _ h _,lieDeriv_zero])

private lemma bracket_mem (f : V) (S : Submodule ℂ V) (i j : J)
    (h : ∀ a b, D a (D b f) ∈ S) :
    D i (D i (D j f)) - D j (D i (D i f)) ∈ S := by
  have rel (g : V) : D i (D j g) - D j (D i g) =
      lieDeriv (X i * X j) g - lieDeriv (X j * X i) g := by
    rw [← LinearMap.sub_apply, ← lieDeriv_sub,lieDeriv_bracket]
    rfl
  have pair (a b : J) : (D i (lieDeriv (X a * X b) f)) ∈ S ∧
      (lieDeriv (X a * X b) (D i f)) ∈ S := by
    rcases product_case a b with h0 | ⟨k,hk⟩
    · rw [h0,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
      exact ⟨S.zero_mem,S.zero_mem⟩
    · rw [hk]; exact ⟨h _ _,h _ _⟩
  rw [← sub_add_sub_cancel _ (D i (D j (D i f))), ← map_sub, rel, rel, map_sub]
  exact S.add_mem (S.sub_mem (pair i j).1 (pair j i).1) (S.sub_mem (pair i j).2 (pair j i).2)

lemma comm_mem (f : V) (S : Submodule ℂ V) (j : J)
    (h : ∀ a b, D a (D b f) ∈ S) (ht : D j (laplace n f) ∈ S) :
    laplace n (D j f) ∈ S := by
  have hh : laplace n (D j f) - D j (laplace n f) ∈ S := by
    rw [lap_eq,lap_eq,map_sum,← Finset.sum_sub_distrib]
    exact S.sum_mem fun i _ => bracket_mem f S i j h
  simpa using S.add_mem hh ht

def iter (f : V) : ℕ → V
  | 0 => f
  | k+1 => laplace n (iter f k)

/-- Finite-dimensional Laplace invariance supplies a recurrence. -/
lemma recurrence (U : Submodule ℂ V) [FiniteDimensional ℂ U]
    (hd : ∀ f ∈ U, laplace n f ∈ U) (f : V) (hf : f ∈ U) :
    ∃ m, ∀ S : Submodule ℂ V, (∀ i ≤ m, iter f i ∈ S) → iter f (m+1) ∈ S := by
  have hU (i : ℕ) : iter f i ∈ U := by
    induction i with
    | zero => exact hf
    | succ i ih => exact hd _ ih
  let P : ℕ →o Submodule ℂ U :=
    { toFun := fun j => Submodule.span ℂ {u : U | ∃ i ≤ j, iter f i = u.val}
      monotone' := by
        intro i j hij
        apply Submodule.span_mono
        rintro u ⟨k,hk,he⟩
        exact ⟨k,hk.trans hij,he⟩ }
  obtain ⟨m,hm⟩ := monotone_stabilizes_iff_noetherian.mpr
    (isNoetherian_of_isNoetherianRing_of_finite ℂ U) P
  refine ⟨m,fun S hs => ?_⟩
  have hh : P m ≤ S.comap U.subtype := by
    refine Submodule.span_le.mpr ?_
    rintro u ⟨i,hi,he⟩
    change u.val ∈ S
    rw [← he]; exact hs i hi
  rw [hm _ (Nat.le_succ m)] at hh
  exact hh (show (⟨iter f (m+1),hU _⟩ : U) ∈ P (m+1) from
    Submodule.subset_span ⟨m+1, le_rfl,rfl⟩)

/-- Smooth cutoff at the identity with compact support in the real group. -/
structure Cutoff (n : ℕ) where
  K : Set (GL (Fin n) ℝ)
  compact : IsCompact K
  one : 1 ∈ K
  w : smoothGL (Fin n)
  unit : w.val 1 = 1
  vanish : ∀ x, x ∉ K → w.val x = 0

lemma exists_cutoff (n : ℕ) : Nonempty (Cutoff n) := by
  let R := Matrix (Fin n) (Fin n) ℝ
  obtain ⟨K,hK,h⟩ := exists_compact_mem_nhds (1 : GL (Fin n) ℝ)
  have h1 := mem_of_mem_nhds h
  rw [Units.isOpenEmbedding_val.isInducing.nhds_eq_comap] at h
  obtain ⟨s,hs,hsub⟩ := Filter.mem_comap.mp h
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hs
  let b : ContDiffBump (1 : R) := ⟨r/2,r,by linarith,by linarith⟩
  let w : smoothGL (Fin n) := ⟨fun x => b x.val, fun m => b m,
    (Complex.ofRealCLM.contDiff.comp b.contDiff).contDiffOn, fun _ => rfl⟩
  refine ⟨K,hK,h1,w,?_,?_⟩
  · change ((b (1 : R) : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    rfl
  intro x hx
  have hd : b.rOut ≤ dist x.val (1 : R) := by
    apply le_of_not_gt
    exact fun hh => hx (hsub (hball hh))
  change (b x.val : ℂ) = 0
  rw [b.zero_of_le_dist hd]; rfl

namespace Cutoff

variable (c : Cutoff n) (f : smoothGL (Fin n)) (m : ℕ)

def layer (k : ℕ) : Finset V :=
  if k % 2 = 0 then {iter f (k/2)}
  else Finset.univ.image (fun i => D i (iter f (k/2)))

def tower : Ladder n where
  K := c.K
  compact := c.compact
  one := c.one
  base := fun y x => sq f (y*x)
  pos := fun _ _ => sq_nonneg _
  terms := fun k => if k ≤ 2*m+1 then (layer f k).image (weight c.w (k+1)) else ∅
  supp := by
    intro i F h y x hx
    split at h
    · obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp h
      simp [weight,c.vanish x hx]
    · exact False.elim (Finset.notMem_empty _ h)

lemma tower_even (j : ℕ) (hj : j ≤ m) :
    (c.tower f m).terms (2*j) =
      {weight c.w (2*j+1) (iter f j)} := by
  have hmod : 2*j%2 = 0 := by omega
  have hdiv : 2*j/2 = j := by omega
  simp [tower,layer,show 2*j ≤ 2*m+1 by omega,hmod,hdiv]

lemma tower_odd (j : ℕ) (hj : j ≤ m) :
    (c.tower f m).terms (2*j+1) =
      Finset.univ.image (fun i => weight c.w (2*j+1+1) (D i (iter f j))) := by
  have hmod : (2*j+1)%2 ≠ 0 := by omega
  have hdiv : (2*j+1)/2 = j := by omega
  simp only [tower,layer,show 2*j+1 ≤ 2*m+1 by omega,hmod,↓reduceIte,hdiv,
    Finset.image_image,Function.comp_def]

def stage (k : ℕ) := (c.tower f m).filtered c.w k k

lemma stage_mono {i j : ℕ} (h : i ≤ j) : c.stage f m i ≤ c.stage f m j :=
  Ladder.inc _ _ h h

lemma stage_next {j : ℕ} (hj : j ≤ m) (he : iter f j ∈ c.stage f m (2*j)) (i : J) :
    D i (iter f j) ∈ c.stage f m (2*j+1) :=
  Ladder.d_mem _ _ he (by rw [c.tower_even f m j hj]; exact Finset.mem_singleton_self _) i

lemma stage_next₂ {j : ℕ} (hj : j ≤ m) (he : iter f j ∈ c.stage f m (2*j)) (i r : J) :
    D r (D i (iter f j)) ∈ c.stage f m (2*j+2) :=
  Ladder.d_mem _ _ (c.stage_next f m hj he i) (by
    rw [c.tower_odd f m j hj]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩) r

lemma stage_iter {j : ℕ} (hj : j ≤ m+1) : iter f j ∈ c.stage f m (2*j) := by
  induction j with
  | zero =>
    change (fun y x => (weight c.w 0 f y).val x) ∈ (c.tower f m).dom 0
    refine ⟨1,one_pos,fun y x _ => ?_⟩
    simp only [weight,pow_zero,one_mul]
    exact le_rfl
  | succ j ih =>
    rw [iter, lap_eq,show 2*(j+1) = 2*j+2 by omega]
    exact Submodule.sum_mem _ fun i _ => c.stage_next₂ f m (by omega) (ih (by omega)) i i


private lemma recur_linear {g : ℕ → V} {r : ℕ} (T : Module.End ℂ V) (U : Submodule ℂ V)
    (h : ∀ S : Submodule ℂ V, (∀ i ≤ r, g i ∈ S) → g (r+1) ∈ S)
    (hd : ∀ i ≤ r, T (g i) ∈ U) : T (g (r+1)) ∈ U := by
  simpa only [Submodule.mem_comap] using h (U.comap T) (fun i hi => Submodule.mem_comap.mpr (hd i hi))

lemma d_iter (recurr : ∀ S : Submodule ℂ V, (∀ i ≤ m, iter f i ∈ S) → iter f (m+1) ∈ S)
    {j : ℕ} (hj : j ≤ m) (i : J) :
    D i (iter f (j+1)) ∈ c.stage f m (2*j+3) := by
  rcases hj.eq_or_lt with h | h
  · subst j
    refine recur_linear (g := iter f) (r := m) (D i) (c.stage f m (2*m+3)) recurr ?_
    intro a ha
    exact c.stage_mono f m (by omega : 2*a+1 ≤ 2*m+3)
      (c.stage_next f m ha (c.stage_iter f m (by omega)) i)
  · rw [show 2*j+3 = 2*(j+1)+1 by omega]
    exact c.stage_next f m (by omega) (c.stage_iter f m (by omega)) i

lemma step (recurr : ∀ S : Submodule ℂ V, (∀ i ≤ m, iter f i ∈ S) → iter f (m+1) ∈ S)
    (k : ℕ) (hk : k ≤ 2*m+1) : (c.tower f m).Step k := by
  apply Ladder.step
  intro F hF
  have hc : ∃ j ≤ m, k = 2*j ∨ k = 2*j+1 := ⟨k/2,by omega,by omega⟩
  obtain ⟨j,hj,rfl|rfl⟩ := hc
  · have he := c.stage_iter f m (by omega : j ≤ m+1)
    have he' := c.stage_iter f m (by omega : j+1 ≤ m+1)
    rw [show 2*(j+1) = 2*j+2 by omega,iter] at he'
    have ht := hF
    rw [c.tower_even f m j hj,Finset.mem_singleton] at hF
    subst F
    exact Ladder.balance_weight _ _ he ht he'
  · have he := c.stage_iter f m (by omega : j ≤ m+1)
    have ht := hF
    rw [c.tower_odd f m j hj] at hF
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hF
    refine Ladder.balance_weight _ _ (c.stage_next f m hj he i) ht ?_
    apply comm_mem
    · intro a b
      exact c.stage_mono f m (by omega : 2*j+2 ≤ 2*j+3)
        (c.stage_next₂ f m hj he b a)
    · exact c.d_iter f m recurr hj i

lemma estimate (recurr : ∀ S : Submodule ℂ V, (∀ i ≤ m, iter f i ∈ S) → iter f (m+1) ∈ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : G) (B : ℝ), 0 ≤ B →
      (∀ x ∈ c.K, ‖f.val (y*x)‖ ≤ B) → ∀ i : J, ‖(D i f).val y‖ ≤ C * B := by
  obtain ⟨T,hT,ht⟩ := (c.tower f m).estimate (2*m+1) (c.step f m recurr)
    (by simp [tower])
  refine ⟨Real.sqrt T,Real.sqrt_nonneg _, fun y B hB hb i => ?_⟩
  have h1 : weight c.w 2 (D i f) ∈ (c.tower f m).terms (2*0+1) := by
    rw [c.tower_odd f m 0 (Nat.zero_le m)]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hh := ht y (B^2) (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hb x hx) _)
    _ (by omega) _ h1
  simp only [size,sq,weight,c.unit,one_pow,one_mul,mul_one] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow, Real.sq_sqrt hT.le]

end Cutoff

open scoped NNReal

lemma continuous_gnorm : Continuous (gnorm (n := Fin n)) := by
  have hc (i j : Fin n) : Continuous (fun x : G => ‖x.val i j‖₊) := by fun_prop
  have ha (i : Fin n) : Continuous (fun x : G =>
      (Finset.univ.sup fun j => ‖x.val i j‖₊)) := by
    simpa only [show (fun x : G => Finset.univ.sup fun j => ‖x.val i j‖₊) =
      (Finset.univ.sup fun j => fun x : G => ‖x.val i j‖₊) from by
        funext x; rw [Finset.sup_apply]] using
      Continuous.finset_sup (s := Finset.univ) (fun j _ => hc i j)
  have hb : Continuous (fun x : G => entrySup x.val) := by
    unfold entrySup
    apply NNReal.continuous_coe.comp
    have he : (fun x : G => Finset.univ.sup fun i => Finset.univ.sup fun j => ‖x.val i j‖₊) =
        (Finset.univ.sup fun i => fun x : G => Finset.univ.sup fun j => ‖x.val i j‖₊) := by
      funext x; rw [Finset.sup_apply]
    rw [he]
    exact Continuous.finset_sup (fun i _ => ha i)
  exact hb.max (hb.comp continuous_inv)

/-- A uniform interior estimate for every entry of the gradient, valid at
every point, for solutions of a polynomial equation in the sum of squares. -/
theorem interior_estimate (U : Submodule ℂ V) [FiniteDimensional ℂ U]
    (hd : ∀ f ∈ U, laplace n f ∈ U) (f : V) (hf : f ∈ U) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ (y : G) (B : ℝ), 0 ≤ B →
      (∀ x : G, gnorm x ≤ R → ‖f.val (y*x)‖ ≤ B) → ∀ i : J, ‖(D i f).val y‖ ≤ C * B := by
  obtain ⟨m,hm⟩ := recurrence U hd f hf
  obtain ⟨c⟩ := exists_cutoff n
  obtain ⟨C,hC,hc⟩ := c.estimate f m hm
  obtain ⟨x,hx,hmax⟩ := c.compact.exists_isMaxOn ⟨1,c.one⟩ continuous_gnorm.continuousOn
  exact ⟨C,gnorm x,hC,gnorm_nonneg _,fun y B hB hb =>
    hc y B hB (fun g h => hb g (hmax h))⟩

end Bernstein

theorem laplaceEstimate : LaplaceEstimate := by
  intro n hn U hU hd f hf
  obtain ⟨C,R,hc,hr,h⟩ := Bernstein.interior_estimate U hd f hf
  exact ⟨C,R,hc,hr,fun y B hB hb => h y B hB hb (⟨0,by omega⟩,⟨1,hn⟩)⟩

theorem firstGrowth : FirstGrowth := firstGrowth_of_laplace laplaceEstimate

end GlnChallenge.Draft.JointCenter
end
end

#print axioms GlnChallenge.Draft.JointCenter.Bernstein.interior_estimate
#print axioms GlnChallenge.Draft.JointCenter.laplaceEstimate
#print axioms GlnChallenge.Draft.JointCenter.firstGrowth
