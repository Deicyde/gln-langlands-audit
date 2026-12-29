module
public import BoundarySystem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Canonical averages at the maximal parabolics

On a finite orbit of integral left translates, a single positive power
of every integral matrix acts trivially. For rectangular unipotent
matrices this makes every coordinate periodic with the same period.

Average over a product of circles, choosing representatives in a compact
box. Translation by any element of the real radical adds a fixed torus
element, up to an integral shift times the common period. Haar invariance
therefore makes the average left invariant under the entire radical.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup Sampling MeasureTheory AutomorphicForm
open scoped Classical Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E]
local notation "G" => GL (Fin n) ℝ
local notation "Z" => GL (Fin n) ℤ
local notation "ιℤ" => GeneralLinearGroup.map (Int.castRingHom ℝ)
local notation "J" => Fin n × Fin n
local notation "W" => J → ℝ
local notation "Torus" => J → UnitAddCircle
namespace RadicalAverage

variable (F : E →ₗ[ℂ] (ι → smoothGL (Fin n)))

private lemma shift_mul {a b : Z} (h : shift F a = shift F b) (u : Z) :
    shift F (a*u) = shift F (b*u) := by
  funext e i x
  simp only [shift,map_mul,mul_assoc]
  exact congrFun (congrFun (congrFun h e) i) (ιℤ u * x)

/-- Every integral matrix has a common positive power acting trivially
on the finite orbit of left translates. -/
lemma common_period (ha : Arithmetic F) : ∃ d : ℕ, 0 < d ∧
    ∀ γ u : Z, shift F (γ*u^d) = shift F γ := by
  let S := Set.range (shift F)
  let : Fintype S := ha.fintype
  let N := Fintype.card S
  refine ⟨N.factorial, Nat.factorial_pos _, fun γ u => ?_⟩
  let f (i : Fin (N+1)) : S := ⟨shift F (γ*u^i.val),_,rfl⟩
  obtain ⟨i,j,hij,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨a,b,hab,hb,he⟩ : ∃ a b : ℕ, a < b ∧ b ≤ N ∧ shift F (γ*u^b) = shift F (γ*u^a) := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i.val,j.val,h,by omega,congrArg Subtype.val hf.symm⟩
    · exact ⟨j.val,i.val,h,by omega,congrArg Subtype.val hf⟩
  have hper : shift F (γ*u^(b-a)) = shift F γ := by
    have hs := shift_mul F he (u^a)⁻¹
    rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at hs
    rwa [pow_sub _ hab.le]
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (show 0 < b-a by omega) (by omega : b-a ≤ N)
  rw [hk, pow_mul]
  clear hk
  induction k with
  | zero => rw [pow_zero,mul_one]
  | succ k ih =>
    rw [pow_succ',← mul_assoc]
    exact (shift_mul F hper _).trans ih

section Unipotent
variable {A : Type} [CommRing A]

/-- Projection onto the rectangular block. Redundant coordinates keep
the ambient parameter space independent of the position of the split. -/
def block (r : ℕ) (x : J → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => if i.val < r ∧ r ≤ j.val then x (i,j) else 0

lemma square_zero (r : ℕ) (x y : J → A) : block r x * block r y = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [block,Matrix.of_apply]
  split_ifs <;> first | simp | omega

def uni (r : ℕ) (x : J → A) : GL (Fin n) A :=
  ⟨1 + block r x, 1 - block r x,
   by rw [add_mul,one_mul,mul_sub,mul_one,square_zero,sub_zero,sub_add_cancel],
   by rw [sub_mul,one_mul,mul_add,mul_one,square_zero,add_zero,add_sub_cancel_right]⟩

lemma uni_add (r : ℕ) (x y : J → A) : uni r (x+y) = uni r x * uni r y := by
  have e : block r (x+y) = block r x + block r y := by
    ext i j
    simp only [block,Matrix.of_apply,Matrix.add_apply,Pi.add_apply]
    split <;> simp
  apply Units.ext
  change 1 + block r (x+y) = (1 + block r x) * (1 + block r y)
  rw [add_mul, one_mul, mul_add, mul_one, square_zero, add_zero, e, add_assoc, add_comm (block r x)]

lemma uni_nsmul (r : ℕ) (d : ℕ) (x : J → A) : uni r (d • x) = uni r x ^ d := by
  induction d with
  | zero =>
    rw [zero_smul,pow_zero]
    apply Units.ext
    ext i j
    simp [uni,block]
  | succ d ih => rw [succ_nsmul, uni_add, ih,pow_succ]

lemma uni_map (r : ℕ) (z : J → ℤ) :
    ιℤ (uni r z) = uni r (fun i => (z i : ℝ)) := by
  apply Units.ext
  ext i j
  change Int.castRingHom ℝ ((1 + block r z) i j) = (1 + block r (fun p => (z p : ℝ))) i j
  simp only [Matrix.add_apply, Matrix.one_apply, block, Matrix.of_apply]
  split_ifs <;> simp

lemma uni_radical (r : ℕ) (x : W) : Radical r (uni r x) := by
  intro i j hij
  change (1 + block r x) i j = _
  simp [block,hij]

lemma uni_surj {r : ℕ} {v : G} (hv : Radical r v) : ∃ x : W, uni r x = v := by
  refine ⟨fun p => (v.val - 1) p.1 p.2, ?_⟩
  apply Units.ext
  ext i j
  change (1 + block r (fun p => (v.val - 1) p.1 p.2)) i j = _
  simp only [Matrix.add_apply,block,Matrix.of_apply,Matrix.sub_apply]
  split
  · rw [add_sub_cancel]
  · next h => rw [add_zero,hv _ _ h]

lemma continuous_uni (r : ℕ) : Continuous (uni (n := n) (A := ℝ) r) := by
  have h : Continuous (block (n := n) (A := ℝ) r) := by
    apply continuous_matrix
    intro i j
    simp only [block,Matrix.of_apply]
    split <;> fun_prop
  exact Units.continuous_iff.mpr ⟨continuous_const.add h,continuous_const.sub h⟩

end Unipotent

def rep (t : Torus) : W := fun p => (AddCircle.equivIco 1 0 (t p)).val

lemma measurable_rep : Measurable (rep (n := n)) := by
  apply Measurable.of_eval
  intro p
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply p))

lemma rep_mem (t : Torus) : rep t ∈ Set.Icc (0 : W) 1 := by
  have h (p : J) := (AddCircle.equivIco 1 0 (t p)).property
  exact ⟨fun p => (h p).1, fun p => (h p).2.le.trans (zero_add _).le⟩

lemma rep_add (t : Torus) (x : W) :
    ∃ z : J → ℤ, rep t + x = (fun p => (z p : ℝ)) + rep (t + fun p => (x p : UnitAddCircle)) := by
  let s := t + fun p => (x p : UnitAddCircle)
  have h (p : J) : ∃ a : ℤ, a • (1 : ℝ) = rep t p + x p - rep s p := by
    apply (AddCircle.coe_eq_zero_iff _).mp
    rw [AddCircle.coe_sub, AddCircle.coe_add]
    simp only [rep, AddCircle.coe_equivIco, s, Pi.add_apply, sub_self]
  choose z hz using h
  refine ⟨z,?_⟩
  funext p
  have he := hz p
  rw [zsmul_eq_mul,mul_one] at he
  exact (sub_eq_iff_eq_add.mp he.symm)

/-- A compact box contains all chosen representatives. -/
def normalized (r d : ℕ) (x : W) : G := uni r (d • x)

lemma continuous_normalized (r d : ℕ) : Continuous (normalized (n := n) r d) :=
  (continuous_uni r).comp (continuous_id.const_smul d)

lemma translate (r d : ℕ) (hd : 0 < d) {v : G} (hv : Radical r v) :
    ∃ s : Torus, ∀ t : Torus, ∃ δ : Z, normalized r d (rep t) * v =
      ιℤ (δ^d) * normalized r d (rep (t+s)) := by
  obtain ⟨y,rfl⟩ := uni_surj hv
  let x : W := fun p => y p / d
  have hy : d • x = y := by
    ext p
    rw [Pi.smul_apply,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (by positivity)
  refine ⟨fun p => (x p : UnitAddCircle), fun t => ?_⟩
  obtain ⟨z,hz⟩ := rep_add t x
  refine ⟨uni r z,?_⟩
  unfold normalized
  rw [← hy,← uni_add,← smul_add,hz,smul_add,uni_add,map_pow,uni_map,uni_nsmul]

def sample (r d : ℕ) (γ : Z) (e : E) (i : ι) (y : G) (t : Torus) : ℂ :=
  (F e i).val (ιℤ γ * (normalized r d (rep t) * y))

lemma integrable (r d : ℕ) (γ : Z) (e : E) (i : ι) (y : G) :
    Integrable (sample F r d γ e i y) Measure.addHaar := by
  let f (x : W) := (F e i).val (ιℤ γ * (normalized r d x * y))
  have hf : Continuous f := (Bernstein.cont (F e i)).comp
    (continuous_const.mul ((continuous_normalized r d).mul continuous_const))
  obtain ⟨C,hC⟩ := (show IsCompact (Set.Icc (0 : W) 1) from isCompact_Icc).exists_bound_of_continuousOn
    hf.continuousOn
  exact (integrable_const C).mono' (hf.measurable.comp measurable_rep).aestronglyMeasurable
    (.of_forall fun t => hC _ (rep_mem t))

/-- Average over the product of unit circles, using the specified period. -/
def average (r d : ℕ) (γ : Z) : E →ₗ[ℂ] (ι → G → ℂ) where
  toFun e i y := ∫ t, sample F r d γ e i y t ∂Measure.addHaar
  map_add' e f := by
    funext i y
    have h : sample F r d γ (e+f) i y = sample F r d γ e i y + sample F r d γ f i y := by
      funext t
      simp [sample]
    rw [h]
    exact integral_add (integrable F r d γ e i y) (integrable F r d γ f i y)
  map_smul' a e := by
    funext i y
    change (∫ t, sample F r d γ (a • e) i y t ∂Measure.addHaar) = _
    have h : sample F r d γ (a • e) i y = a • sample F r d γ e i y := by
      funext t
      simp [sample]
    rw [h]
    exact integral_smul a (sample F r d γ e i y)

lemma mean (r d : ℕ) (γ : Z) :
    ∃ N : Set G, IsCompact N ∧ Mean F (ιℤ γ) r N (average F r d γ) := by
  refine ⟨normalized r d '' Set.Icc (0 : W) 1,
    isCompact_Icc.image (continuous_normalized r d), Torus, inferInstance, Measure.addHaar,
    fun t => normalized r d (rep t), inferInstance, measureReal_univ_pos, ?_, ?_⟩
  · exact .of_forall fun t => ⟨⟨_,rep_mem t,rfl⟩,uni_radical _ _⟩
  · exact fun e i y => ⟨integrable F _ _ _ _ _ _, rfl⟩

lemma invariant (r d : ℕ) (hd : 0 < d) (γ : Z)
    (hp : ∀ u : Z, shift F (γ*u^d) = shift F γ) (v : G) (hv : Radical r v)
    (e : E) (i : ι) (g : G) :
    average F r d γ e i (v*g) = average F r d γ e i g := by
  obtain ⟨s,hs⟩ := translate r d hd hv
  have he : sample F r d γ e i (v*g) = fun t => sample F r d γ e i g (t+s) := by
    funext t
    obtain ⟨δ,hδ⟩ := hs t
    have he := congrFun (congrFun (congrFun (hp δ) e) i) (normalized r d (rep (t+s)) * g)
    unfold sample
    rw [← mul_assoc _ v, hδ]
    simp only [shift,map_mul,mul_assoc] at he ⊢
    exact he
  change (∫ t, sample F r d γ e i (v*g) t ∂Measure.addHaar) = _
  rw [he]
  exact integral_add_right_eq_self (sample F r d γ e i g) s

end RadicalAverage

/-- Finite arithmetic orbit gives a bounded positive average, invariant
under the full real unipotent radical at any integral translate. -/
theorem canonicalMean (F : E →ₗ[ℂ] (ι → smoothGL (Fin n))) (ha : Arithmetic F)
    (γ : GL (Fin n) ℤ) (r : ℕ) :
    ∃ N : Set G, IsCompact N ∧ ∃ T : E →ₗ[ℂ] (ι → G → ℂ),
      Mean F (ιℤ γ) r N T ∧ ∀ v : G, Radical r v → ∀ e i g, T e i (v*g) = T e i g := by
  obtain ⟨d,hd,hp⟩ := RadicalAverage.common_period F ha
  obtain ⟨N,hN,hm⟩ := RadicalAverage.mean F r d γ
  exact ⟨N,hN,_,hm,RadicalAverage.invariant F r d hd γ (hp γ)⟩

end GlnChallenge.Draft.JointCenter.System
end
end

#print axioms GlnChallenge.Draft.JointCenter.System.canonicalMean
