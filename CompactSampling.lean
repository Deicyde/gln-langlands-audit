module
public import Bernstein
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite sampling for systems of Laplace equations

Let F map a vector space linearly to finite tuples of smooth functions on
GL(n, ℝ), satisfying ΔF = A F for one fixed matrix A. We prove an interior
gradient estimate with constants uniform over all solutions and all centres.
The proof uses the compactly supported maximum principle of Bernstein.lean.
In particular, no bound on the dimension of the solution space is assumed.

The mean value theorem gives control of oscillation on a neighbourhood of
each point. A finite subcover then gives finitely many sample points in K.
Provided the supremum on a larger compact set is bounded by a fixed multiple
of the supremum on K, the largest sampled value controls the supremum on K
within a factor of two.

For an injective family, if one compact set controls every compact restriction,
the resulting finite evaluation map is injective. This gives finite dimension.
The compact control assumption must be supplied by the global problem.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.Sampling
open Matrix Matrix.GeneralLinearGroup Filter Bernstein
open scoped Classical Matrix.Norms.Frobenius Topology ContDiff Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E]
local notation "G" => GL (Fin n) ℝ
local notation "V" => smoothGL (Fin n)
local notation "J" => Fin n × Fin n
local notation "W" => G → V

/-- A single compact set detects zero and bounds all other compact
restrictions, with constants uniform in the solution. -/
def CompactControl (F : E →ₗ[ℂ] (ι → V)) : Prop :=
  ∃ K : Set G, IsCompact K ∧
    (∀ e, (∀ i, ∀ x ∈ K, (F e i).val x = 0) → e = 0) ∧
    ∀ L : Set G, IsCompact L → ∃ C : ℝ, 0 ≤ C ∧
      ∀ e B, 0 ≤ B → (∀ i, ∀ x ∈ K, ‖(F e i).val x‖ ≤ B) →
        ∀ i, ∀ x ∈ L, ‖(F e i).val x‖ ≤ C * B

theorem control_of_injective (F : E →ₗ[ℂ] (ι → V)) (hF : Function.Injective F)
    (K : Set G) (hK : IsCompact K)
    (h : ∀ L : Set G, IsCompact L → ∃ C : ℝ, 0 ≤ C ∧
      ∀ e B, 0 ≤ B → (∀ i, ∀ x ∈ K, ‖(F e i).val x‖ ≤ B) →
        ∀ i, ∀ x ∈ L, ‖(F e i).val x‖ ≤ C * B) : CompactControl F := by
  refine ⟨K,hK,fun e he => hF ?_,h⟩
  rw [map_zero]
  funext i
  apply Subtype.ext
  funext x
  obtain ⟨C,_,hc⟩ := h {x} isCompact_singleton
  have hx := hc e 0 le_rfl (fun j y hy => by simp [he j y hy]) i x (Set.mem_singleton x)
  rw [mul_zero] at hx
  exact norm_le_zero_iff.mp hx

/-! ## The Bernstein inequality for a family of simultaneous systems

In the earlier single-function estimate the outer parameter of a ladder
was the centre of a translated neighbourhood. Here it indexes pairs of
a solution and a centre. The two levels are the functions times the
cutoff and their first derivatives times its square.
-/

namespace System

def action (T : Module.End ℂ V) : Module.End ℂ W where
  toFun f y := T (f y)
  map_add' := by intro f g; funext y; exact map_add T _ _
  map_smul' := by intro c f; funext y; exact map_smul T _ _

def partialD (i : J) := action (D i)
def lap (n : ℕ) := action (laplace n)

lemma lap_expansion (f : W) : lap n f = ∑ i : J, partialD i (partialD i f) := by
  funext y
  rw [Finset.sum_apply]
  exact lap_eq (f y)

private lemma product_case (i j : J) :
    action (lieDeriv (X i * X j)) = 0 ∨ ∃ r, action (lieDeriv (X i * X j)) = partialD r := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  by_cases h : b = c
  · subst c
    exact Or.inr ⟨(a,d), by simp only [X,partialD,D,single_mul_single_same,mul_one]⟩
  · left
    simp only [X,single_mul_single_of_ne _ _ _ _ h _,lieDeriv_zero]
    rfl

private lemma bracket (f : W) (S : Submodule ℂ W) (i j : J)
    (h : ∀ a b, partialD a (partialD b f) ∈ S) :
    partialD i (partialD i (partialD j f)) - partialD j (partialD i (partialD i f)) ∈ S := by
  have rel (g : W) : partialD i (partialD j g) - partialD j (partialD i g) =
      action (lieDeriv (X i * X j)) g - action (lieDeriv (X j * X i)) g := by
    funext y
    change D i (D j (g y)) - D j (D i (g y)) =
      lieDeriv (X i * X j) (g y) - lieDeriv (X j * X i) (g y)
    rw [← LinearMap.sub_apply, ← lieDeriv_sub,lieDeriv_bracket]
    rfl
  have pair (a b : J) : partialD i (action (lieDeriv (X a * X b)) f) ∈ S ∧
      action (lieDeriv (X a * X b)) (partialD i f) ∈ S := by
    rcases product_case a b with h0 | ⟨k,hk⟩
    · rw [h0,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
      exact ⟨S.zero_mem,S.zero_mem⟩
    · rw [hk]; exact ⟨h _ _,h _ _⟩
  rw [← sub_add_sub_cancel _ (partialD i (partialD j (partialD i f))), ← map_sub,
    rel, rel, map_sub]
  exact S.add_mem (S.sub_mem (pair i j).1 (pair j i).1) (S.sub_mem (pair i j).2 (pair j i).2)

lemma comm (f : W) (S : Submodule ℂ W) (j : J)
    (h : ∀ a b, partialD a (partialD b f) ∈ S) (ht : partialD j (lap n f) ∈ S) :
    lap n (partialD j f) ∈ S := by
  have hh : lap n (partialD j f) - partialD j (lap n f) ∈ S := by
    rw [lap_expansion,lap_expansion,map_sum,← Finset.sum_sub_distrib]
    exact S.sum_mem fun i _ => bracket f S i j h
  simpa using S.add_mem hh ht

variable (L : Ladder n) (w : smoothGL (Fin n)) (z : GL (Fin n) ℝ → GL (Fin n) ℝ)

/-- A family of translated functions with a common cutoff. -/
def term (k : ℕ) (f : W) : W := fun y => weight w k (f y) (z y)

def weighted (a : ℕ) : W →ₗ[ℂ] (G → G → ℂ) where
  toFun f y x := (term w z a f y).val x
  map_add' := by intro f g; funext y x; simp [term,weight,mul_add]
  map_smul' := by intro c f; funext y x; simp [term,weight,mul_left_comm]

def level (a : ℕ) : Submodule ℂ W := (L.dom a).comap (weighted w z a)

lemma inc {i j : ℕ} (h : i ≤ j) : level L w z i ≤ level L w z j := by
  intro f hf
  have hb := L.coeff j (fun x => w.val x ^ (j-i)) ((cont w).pow _)
    (L.dom_mono h (show (fun y x => (term w z i f y).val x) ∈ L.dom i from hf))
  simp only [term,weight,← mul_assoc,← pow_add, Nat.sub_add_cancel h] at hb
  exact hb

lemma derivative {k : ℕ} {f : W} (h : f ∈ level L w z k)
    (ht : term w z (k+1) f ∈ L.terms k) (i : J) :
    partialD i f ∈ level L w z (k+1) := by
  have h1 := L.gamma_dom ht i
  have h2 := L.coeff k (fun x => ((k:ℂ)+1) * (D i w).val x)
    (continuous_const.mul (cont _))
    (show (fun y x => (term w z k f y).val x) ∈ L.dom k from h)
  have hh := (L.dom (k+1)).sub_mem h1 (L.dom_mono (Nat.le_succ k) h2)
  have he : (fun y x => (D i (term w z (k+1) f y)).val x) -
       (fun y x => ((k:ℂ)+1) * (D i w).val x * (term w z k f y).val x) =
       (fun y x => (term w z (k+1) (partialD i f) y).val x) := by
    funext y x
    simp only [Pi.sub_apply,term,d_weight,add_sub_cancel_left]
    rfl
  rw [he] at hh
  exact hh

lemma balance {k : ℕ} {f : W} (h : f ∈ level L w z k)
    (ht : term w z (k+1) f ∈ L.terms k) (hd : lap n f ∈ level L w z (k+2)) :
    L.Balanced k (term w z (k+1) f) := by
  apply L.balanced_of_cutoff w (u := fun y x => (term w z k f y).val x)
    (by intro y x; simp only [term,weight,pow_succ]; ring) h
  let a (i : J) (x : G) := ((k:ℂ)+1) * w.val x * (D i (D i w)).val x +
      ((k:ℂ)+1) * k * (D i w).val x ^ 2
  let b (i : J) (x : G) := 2 * ((k:ℂ)+1) * (D i w).val x
  let R (i : J) (y x : G) := a i x * (term w z k f y).val x +
    b i x * (term w z (k+1) (partialD i f) y).val x
  have hr (i) : R i ∈ L.dom (k+2) := by
    have ha : Continuous (a i) :=
      ((continuous_const.mul (cont w)).mul (cont _)).add (continuous_const.mul ((cont _).pow 2))
    have hb : Continuous (b i) := continuous_const.mul (cont _)
    exact (L.dom _).add_mem
      (L.coeff _ _ ha (L.dom_mono (by omega : k ≤ k+2)
        (show (fun y x => (term w z k f y).val x) ∈ L.dom k from h)))
      (L.coeff _ _ hb (L.dom_mono (by omega : k+1 ≤ k+2)
        (show (fun y x => (term w z (k+1) (partialD i f) y).val x) ∈ L.dom (k+1) from
          derivative L w z h ht i)))
  have he : (fun y x => w.val x * (laplace n (term w z (k+1) f y)).val x) =
      ∑ i, R i + (fun y x => (term w z (k+2) (lap n f) y).val x) := by
    funext y x
    simp only [term,Pi.add_apply,Finset.sum_apply,lap_val,Finset.mul_sum,dd_weight,
      Finset.sum_add_distrib]
    simp only [R,a,b,term,weight,lap,action,partialD,LinearMap.coe_mk,AddHom.coe_mk,
      lap_val,Finset.mul_sum,Finset.sum_add_distrib]
  rw [he]
  exact (L.dom _).add_mem ((L.dom _).sum_mem fun i _ => hr i) hd

variable [Fintype ι]

def tower (c : Cutoff n) (p : G → G) (f : ι → W) : Ladder n where
  K := c.K
  compact := c.compact
  one := c.one
  base := fun y x => ∑ i, sq (f i y) (p y * x)
  pos := fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  terms := fun k =>
    if k = 0 then Finset.univ.image fun i => term c.w p 1 (f i)
    else if k = 1 then Finset.univ.image fun ij : ι × J =>
      term c.w p 2 (partialD ij.2 (f ij.1))
    else ∅
  supp := by
    intro k u hu y x hx
    split_ifs at hu
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      simp [term,weight,c.vanish _ hx]
    · obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp hu
      simp [term,weight,c.vanish _ hx]
    · exact False.elim (Finset.notMem_empty _ hu)

lemma tower_terms (c : Cutoff n) (p : G → G) (f : ι → W) (i : ι) (j : J) :
    term c.w p 1 (f i) ∈ (tower c p f).terms 0 ∧
    term c.w p 2 (partialD j (f i)) ∈ (tower c p f).terms 1 := by
  constructor
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

lemma tower_step (c : Cutoff n) (p : G → G) (f : ι → W) (A : Matrix ι ι ℂ)
    (h : ∀ i, lap n (f i) = ∑ j, A i j • f j) :
    ∀ k ≤ 1, (tower c p f).Step k := by
  let T := tower c p f
  have h0 (i) : f i ∈ level T c.w p 0 := by
    change (fun y x => (term c.w p 0 (f i) y).val x) ∈ T.dom 0
    refine ⟨1,one_pos,fun y x _ => ?_⟩
    simp only [term,weight,pow_zero,one_mul]
    exact Finset.single_le_sum (f := fun l => sq (f l y) (p y*x))
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h1 (i) (j : J) : partialD j (f i) ∈ level T c.w p 1 :=
    derivative _ _ _ (h0 i) (tower_terms c p f i j).1 j
  have h2 (i) (j r : J) : partialD r (partialD j (f i)) ∈ level T c.w p 2 :=
    derivative _ _ _ (h1 i j) (tower_terms c p f i j).2 r
  intro k hk
  apply Ladder.step
  intro u hu
  have hmem := hu
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
  · change u ∈ Finset.univ.image (fun i => term c.w p 1 (f i)) at hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    apply balance _ _ _ (h0 i) hmem
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (inc T c.w p (by decide : 0 ≤ 2) (h0 j))
  · change u ∈ Finset.univ.image (fun ij : ι × J =>
      term c.w p 2 (partialD ij.2 (f ij.1))) at hu
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hu
    refine balance _ _ _ (h1 i j) hmem (comm (f i) _ j ?_ ?_)
    · exact fun a b => inc T c.w p (by decide : 2 ≤ 3) (h2 i b a)
    rw [h,map_sum]
    exact Submodule.sum_mem _ fun l _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (inc T c.w p (by decide : 1 ≤ 3) (h1 l j))

lemma family_estimate (c : Cutoff n) (p : G → G) (f : ι → W) (A : Matrix ι ι ℂ)
    (h : ∀ i, lap n (f i) = ∑ j, A i j • f j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : G) (B : ℝ), 0 ≤ B →
      (∀ i, ∀ x ∈ c.K, ‖(f i y).val (p y*x)‖ ≤ B) →
      ∀ i, ∀ j : J, ‖(D j (f i y)).val (p y)‖ ≤ C * B := by
  obtain ⟨T,hT,ht⟩ := (tower c p f).estimate 1 (tower_step c p f A h) (by simp [tower])
  let m := (Fintype.card ι : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨Real.sqrt (T*m),Real.sqrt_nonneg _,fun y B hB hb i j => ?_⟩
  have hq (x : G) (hx : x ∈ c.K) : (tower c p f).base y x ≤ m * B^2 := by
    have he := Finset.sum_le_card_nsmul Finset.univ (fun l => sq (f l y) (p y*x)) (B^2)
      (fun l _ => pow_le_pow_left₀ (norm_nonneg _) (hb l x hx) _)
    rw [Finset.card_univ,nsmul_eq_mul] at he
    exact he
  have hh := ht y _ hq 1 le_rfl _ (tower_terms c p f i j).2
  simp only [size,Bernstein.sq,term,weight,c.unit,one_pow,one_mul,mul_one] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hT.le hm),mul_assoc]
  exact hh

end System

/-- Uniform interior gradient estimate for systems. If a uniform bound
failed we could choose one bad solution and centre at each integer
threshold. Injecting that sequence into the parameter set of a single
two-level ladder would contradict its common bound. -/
theorem uniform_gradient [Fintype ι] [Infinite G] (F : E →ₗ[ℂ] (ι → V))
    (A : Matrix ι ι ℂ) (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j) (c : Cutoff n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e y B, 0 ≤ B →
      (∀ i, ∀ x ∈ c.K, ‖(F e i).val (y*x)‖ ≤ B) →
      ∀ i, ∀ j : J, ‖(D j (F e i)).val y‖ ≤ C * B := by
  by_contra! hbad
  have fail (m : ℕ) := hbad (m : ℝ) (Nat.cast_nonneg _)
  choose e p B hB hb i j hj using fail
  let u := Infinite.natEmbedding G
  let z : G → G := Function.extend u p (fun _ => 1)
  let e' : G → E := Function.extend u e (fun _ => 0)
  let f (l : ι) (x : G) := F (e' x) l
  have he (l) : System.lap n (f l) = ∑ r, A l r • f r := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact h _ _
  obtain ⟨C,hC,hc⟩ := System.family_estimate c z f A he
  obtain ⟨m,hm⟩ := exists_nat_gt C
  have hh := hc (u m) (B m) (hB m)
  simp only [z,f,e',u.injective.extend_apply] at hh
  exact not_lt_of_ge ((hh (hb m) (i m) (j m)).trans
    (mul_le_mul_of_nonneg_right hm.le (hB m))) (hj m)

/-! ## From left invariant derivatives to a local Lipschitz estimate -/

local notation "M" => Matrix (Fin n) (Fin n) ℝ

def component (i : J) : M →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v i.1 i.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma decompose (v : M) : v = ∑ i : J, component i v • X i := by
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [Matrix.matrix_eq_sum_single v]
  simp only [X,Matrix.smul_single,smul_eq_mul,mul_one]
  rfl

def cost (n : ℕ) := ∑ i : Fin n × Fin n, ‖component i‖

lemma cost_nonneg : 0 ≤ cost n := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma fderiv_bound (f : V) (y : G) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j : J, ‖(D j f).val y‖ ≤ B) :
    ‖fderiv ℝ (extendGL f.val) y.val‖ ≤ cost n * ‖y⁻¹.val‖ * B := by
  let T : M →ₗ[ℝ] ℂ :=
    (fderiv ℝ (extendGL f.val) y.val).toLinearMap.comp (LinearMap.mulLeft ℝ y.val)
  have ht (i : J) : ‖T (X i)‖ ≤ B := by
    have hi := h i
    rw [D,coe_lieDeriv,lieDerivFun_eq_fderiv f.property] at hi
    exact hi
  apply (fderiv ℝ (extendGL f.val) y.val).opNorm_le_bound (mul_nonneg
    (mul_nonneg cost_nonneg (norm_nonneg _)) hB)
  intro v
  have he : T (y⁻¹.val * v) = fderiv ℝ (extendGL f.val) y.val v := by
    change fderiv ℝ _ y.val (y.val * (y⁻¹.val * v)) = _
    rw [← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
  rw [← he,decompose (y⁻¹.val * v), map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hb (i : J) : ‖T (component i (y⁻¹.val * v) • X i)‖ ≤
      ‖component i‖ * (‖y⁻¹.val‖ * ‖v‖) * B := by
    rw [map_smul,norm_smul]
    exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)))
      (ht i) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul]
  unfold cost
  exact le_of_eq (by ring)

lemma local_oscillation (f : V) (y : G) {r C : ℝ} (hr : 0 < r)
    (h : ∀ m ∈ Metric.ball y.val r, ∃ z : G, z.val = m ∧
      ‖fderiv ℝ (extendGL f.val) z.val‖ ≤ C)
    {x : G} (hx : x.val ∈ Metric.ball y.val r) :
    ‖f.val x - f.val y‖ ≤ C * ‖x.val - y.val‖ := by
  rw [← extendGL_coe f.property x,← extendGL_coe f.property y]
  refine (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    ?_ ?_ (Metric.mem_ball_self hr) hx
  · intro m hm
    obtain ⟨z,rfl,_⟩ := h _ hm
    exact (contDiffAt_extendGL f.property z).differentiableAt (by simp)
  · intro m hm
    obtain ⟨z,rfl,hz⟩ := h _ hm
    exact hz

/-- One sufficiently large compact already suffices to control the modulus
of continuity on a smaller compact. -/
theorem uniform_fderiv [Fintype ι] [Infinite G] (F : E →ₗ[ℂ] (ι → V))
    (A : Matrix ι ι ℂ) (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j)
    (L : Set G) (hL : IsCompact L) :
    ∃ (S : Set G) (D₀ : ℝ), IsCompact S ∧ 0 ≤ D₀ ∧ ∀ e B, 0 ≤ B →
      (∀ i, ∀ x ∈ S, ‖(F e i).val x‖ ≤ B) →
      ∀ i, ∀ y ∈ L, ‖fderiv ℝ (extendGL (F e i).val) y.val‖ ≤ D₀ * B := by
  obtain ⟨c⟩ := exists_cutoff n
  obtain ⟨C,hC,hc⟩ := uniform_gradient F A h c
  obtain ⟨T,hT⟩ := hL.exists_bound_of_continuousOn
    (f := fun x : G => x⁻¹.val) (Units.continuous_val.comp continuous_inv).continuousOn
  refine ⟨L*c.K, cost n * |T| * C, hL.mul c.compact,
    mul_nonneg (mul_nonneg cost_nonneg (abs_nonneg _)) hC, ?_⟩
  intro e B hB hb i y hy
  have hg := hc e y B hB (fun a x hx => hb a _ (Set.mul_mem_mul hy hx)) i
  refine (fderiv_bound _ _ (mul_nonneg hC hB) hg).trans ?_
  rw [mul_assoc (cost n * |T|)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((hT _ hy).trans (le_abs_self _)) cost_nonneg) (mul_nonneg hC hB)

variable [Fintype ι]

/-- The bound on the larger compact gives a finite covering of the smaller
one by areas on which every component varies by at most B/2. -/
theorem compact_oscillation [Infinite G] (F : E →ₗ[ℂ] (ι → V)) (A : Matrix ι ι ℂ)
    (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j)
    (K : Set G) (hK : IsCompact K) :
    ∃ S : Set G, IsCompact S ∧ K ⊆ interior S ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ T : Finset G, (↑T : Set G) ⊆ K ∧ ∀ x ∈ K, ∃ y ∈ T,
        ∀ e B, 0 ≤ B → (∀ i, ∀ z ∈ S, ‖(F e i).val z‖ ≤ C * B) →
        ∀ i, ‖(F e i).val x - (F e i).val y‖ ≤ B / 2 := by
  obtain ⟨L,hL,hKL⟩ := exists_compact_superset hK
  obtain ⟨S,D₀,hS,hD₀,hD⟩ := uniform_fderiv F A h L hL
  refine ⟨L ∪ S,hL.union hS,hKL.trans (interior_mono Set.subset_union_left),fun C hC => ?_⟩
  let d := (D₀*C+1)*2
  have hd : 0 < d := by unfold d; positivity
  let U (y : G) := {x : G | ∀ e B, 0 ≤ B →
    (∀ i, ∀ z ∈ L ∪ S, ‖(F e i).val z‖ ≤ C * B) →
    ∀ i, ‖(F e i).val x - (F e i).val y‖ ≤ B / 2}
  have hU (y : G) (hy : y ∈ K) : U y ∈ 𝓝 y := by
    have ho : IsOpen (Units.val '' interior L) :=
      Units.isOpenEmbedding_val.isOpenMap _ isOpen_interior
    obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho y.val ⟨y,hKL hy,rfl⟩
    have hp : 0 < min r (1/d) := by positivity
    filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds (x := y)
      (Metric.ball_mem_nhds y.val hp)] with x hx
    have hx' := Metric.mem_ball.mp (show x.val ∈ Metric.ball y.val (min r (1/d)) from hx)
    obtain ⟨hxr,hxd⟩ := lt_min_iff.mp hx'
    have hd' : D₀*C*‖x.val - y.val‖ ≤ 1/2 := by
      rw [dist_eq_norm,lt_div_iff₀ hd] at hxd
      unfold d at hxd
      linarith [norm_nonneg (x.val-y.val)]
    intro e B hB hb i
    have he := hD e (C*B) (mul_nonneg hC hB) (fun j z hz => hb j z (Or.inr hz)) i
    have hl (m) (hm : m ∈ Metric.ball y.val r) :
        ∃ z : G, z.val = m ∧ ‖fderiv ℝ (extendGL (F e i).val) z.val‖ ≤ D₀ * (C*B) := by
      obtain ⟨z,hz,e'⟩ := hr' hm
      exact ⟨z,e',he z (interior_subset hz)⟩
    refine (local_oscillation (F e i) y hr hl (Metric.mem_ball.mpr hxr)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hd' hB]
  obtain ⟨T,hT,ht⟩ := hK.elim_nhds_subcover U hU
  refine ⟨T,fun _ h => hT _ h,fun x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact ⟨y,hy,he⟩

private theorem peak (f : ι → V) (a : ι) (K : Set G) (hK : IsCompact K) (h : K.Nonempty) :
    ∃ i, ∃ x ∈ K, ∀ j, ∀ z ∈ K, ‖(f j).val z‖ ≤ ‖(f i).val x‖ := by
  have he (i : ι) := hK.exists_isMaxOn h (cont (f i)).norm.continuousOn
  choose p hp hm using he
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => ‖(f j).val (p j)‖)
    ⟨a,Finset.mem_univ _⟩
  exact ⟨i,p i,hp i,fun j z hz => (hm j hz).trans (hi j (Finset.mem_univ _))⟩

/-- Finite samples recover a compact supremum to within a factor of two
for every solution obeying the same local comparison of suprema. -/
theorem compact_sampling (F : E →ₗ[ℂ] (ι → V)) (A : Matrix ι ι ℂ)
    (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j)
    (K : Set G) (hK : IsCompact K) :
    ∃ S : Set G, IsCompact S ∧ K ⊆ interior S ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ T : Finset G, (↑T : Set G) ⊆ K ∧
      ∀ e, (∀ B, 0 ≤ B → (∀ i, ∀ x ∈ K, ‖(F e i).val x‖ ≤ B) →
        ∀ i, ∀ x ∈ S, ‖(F e i).val x‖ ≤ C * B) →
      ∀ B, 0 ≤ B → (∀ i, ∀ x ∈ T, ‖(F e i).val x‖ ≤ B) →
        ∀ i, ∀ x ∈ K, ‖(F e i).val x‖ ≤ 2 * B := by
  rcases finite_or_infinite G with hf | hi
  · have hfin : K.Finite := Set.toFinite _
    refine ⟨Set.univ, Set.finite_univ.isCompact, by simp, fun _ _ =>
      ⟨hfin.toFinset,by simp, fun e _ B hB hb i x hx => ?_⟩⟩
    exact (hb i x (hfin.mem_toFinset.mpr hx)).trans (by linarith)
  obtain ⟨S,hS,hKS,ho⟩ := compact_oscillation F A h K hK
  refine ⟨S,hS,hKS,fun C hC => ?_⟩
  obtain ⟨T,hT,ht⟩ := ho C hC
  refine ⟨T,hT,fun e he B hB hb i x hx => ?_⟩
  obtain ⟨j,z,hz,hm⟩ := peak (F e) i K hK ⟨x,hx⟩
  obtain ⟨y,hy,ha⟩ := ht z hz
  have h₁ := ha e _ (norm_nonneg _) (he _ (norm_nonneg _) hm) j
  have h₂ := norm_sub_norm_le ((F e j).val z) ((F e j).val y)
  exact (hm i x hx).trans (by linarith only [h₁,h₂,hb j y hy])

/-- Existence of a finite determining set for the family. -/
theorem determining_set (F : E →ₗ[ℂ] (ι → V)) (A : Matrix ι ι ℂ)
    (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j)
    (hc : CompactControl F) :
    ∃ T : Finset G, ∀ e, (∀ i, ∀ x ∈ T, (F e i).val x = 0) → e = 0 := by
  obtain ⟨K,hK,hsep,hb⟩ := hc
  obtain ⟨S,hS,_,ht⟩ := compact_sampling F A h K hK
  obtain ⟨C,hC,ha⟩ := hb S hS
  obtain ⟨T,_,hT⟩ := ht C hC
  refine ⟨T,fun e he => hsep e (fun i x hx => ?_)⟩
  have hh := hT e (ha e) 0 le_rfl (fun j z hz => by simp [he j z hz]) i x hx
  rw [mul_zero] at hh
  exact norm_le_zero_iff.mp hh

theorem finite_of_control (F : E →ₗ[ℂ] (ι → V)) (A : Matrix ι ι ℂ)
    (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j)
    (hc : CompactControl F) : FiniteDimensional ℂ E := by
  obtain ⟨T,hT⟩ := determining_set F A h hc
  let ev : E →ₗ[ℂ] (ι → ↥T → ℂ) :=
    { toFun := fun e i x => (F e i).val x.val
      map_add' := by intro a b; rw [map_add]; rfl
      map_smul' := by intro c a; rw [map_smul]; rfl }
  apply FiniteDimensional.of_injective ev
  exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun e he =>
    hT e (fun i x hx => congrFun (congrFun he i) (⟨x,hx⟩ : T)))

end GlnChallenge.Draft.JointCenter.Sampling
end
end

#print axioms GlnChallenge.Draft.JointCenter.Sampling.uniform_gradient
#print axioms GlnChallenge.Draft.JointCenter.Sampling.compact_sampling
#print axioms GlnChallenge.Draft.JointCenter.Sampling.control_of_injective
#print axioms GlnChallenge.Draft.JointCenter.Sampling.finite_of_control
