module
public import SiegelData

/-!
# Finite sampling on the noncompact part of Siegel sets

In logarithmic coordinates a trace-zero ordered diagonal lies in a bounded
region or exhibits a large gap across some maximal parabolic. In the latter
case conjugation contracts bounded parts of the corresponding radical into
an arbitrarily small identity neighbourhood. This holds uniformly over the
bounded factors on the two sides of the diagonal.

For a family of solutions to a fixed system of Laplace equations, vanishing
averages along these radicals give the shrinking cancellation condition of
`CuspSampling`. Thus moderate growth, a weighted Siegel cover, and radical
cancellation imply finite dimension.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.Sampling
open Matrix Matrix.GeneralLinearGroup Filter
open scoped Classical Matrix.Norms.Frobenius Topology Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {ι E : Type} [AddCommGroup E] [Module ℂ E]
local notation "G" => GL (Fin n) ℝ
local notation "V" => smoothGL (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "J" => Fin n × Fin n

private lemma sub_one_conj (u v : G) :
    (u⁻¹*v*u).val - 1 = (u⁻¹).val * (v.val - 1) * u.val := by
  rw [mul_sub, mul_one, sub_mul, ← Units.val_mul u⁻¹ u, inv_mul_cancel, Units.val_one]
  rfl

/-- Upper triangular conjugation preserves each rectangular radical. -/
lemma Radical.conj {u v : G} {r : ℕ} (hv : Radical r v)
    (hu : u.val.BlockTriangular id) : Radical r (u⁻¹*v*u) := by
  have hu' : (u⁻¹).val.BlockTriangular id := by
    let _ : Invertible u.val := u.invertible
    rw [GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hu
  intro i j hij
  apply sub_eq_zero.mp
  rw [← Matrix.sub_apply, sub_one_conj, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : j < t
  · rw [hu (show id j < id t from ht), mul_zero]
  suffices ((u⁻¹).val * (v.val-1)) i t = 0 by rw [this, zero_mul]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s < i
  · rw [hu' (show id s < id i from hs), zero_mul]
  rw [Matrix.sub_apply, hv s t (by omega), sub_self, mul_zero]

lemma continuous_diagExp : Continuous (diagExp (n := n)) := by
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun a : Fin n → ℝ => diagonal (fun i => Real.exp (a i)))
    apply Continuous.matrix_diagonal
    fun_prop
  · change Continuous (fun a : Fin n → ℝ => diagonal (fun i => Real.exp (-(a i))))
    apply Continuous.matrix_diagonal
    fun_prop

/-- A bounded logarithmic chamber modulo scalars, unless some maximal
parabolic has a uniformly large gap across its split. -/
lemma chamber_gap (T b : ℝ) : ∃ D : ℝ, ∀ a : Fin n → ℝ, (∑ i, a i) = 0 →
    (∀ i j, i < j → a j ≤ a i + b) →
    a ∈ Set.Icc (fun _ => -D) (fun _ => D) ∨
      ∃ r : ℕ, 0 < r ∧ r < n ∧ ∀ i j : Fin n, i.val < r → r ≤ j.val → T < a i - a j := by
  let s := |T| + 2 * |b|
  have hs : 0 ≤ s := by unfold s; positivity
  let D := (n:ℝ)*s + |b|
  refine ⟨D, fun a ha hord => ?_⟩
  by_cases gap : ∃ r : ℕ, 0 < r ∧ r < n ∧ ∀ i j : Fin n,
      i.val < r → r ≤ j.val → T < a i - a j
  · exact .inr gap
  push Not at gap
  left
  have ord : ∀ i j, i ≤ j → a j ≤ a i + |b| := by
    intro i j hij
    rcases hij.eq_or_lt with h|h
    · rw [h]; linarith [abs_nonneg b]
    · linarith [hord i j h, le_abs_self b]
  have adj : ∀ i j : Fin n, i.val+1 = j.val → a i - a j ≤ s := by
    intro i j hij
    obtain ⟨p,q,hp,hq,h⟩ := gap j.val (by omega) j.isLt
    unfold s
    linarith [ord p i (by omega), ord j q (by omega), le_abs_self T]
  have step : ∀ i j, i ≤ j → a i - a j ≤ (j.val:ℝ)*s := by
    intro i j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hij
      rcases hij.eq_or_lt with h|h
      · rw [h,sub_self]; positivity
      let k : Fin n := ⟨j.val-1,by omega⟩
      have hkj : k.val+1 = j.val := by dsimp only [k]; omega
      have hc : (k.val:ℝ)+1 = j.val := by exact_mod_cast hkj
      linarith [ih k (by omega) (by omega), adj k j hkj, congrArg (· * s) hc]
  have diff : ∀ i j, a i - a j ≤ D := by
    intro i j
    unfold D
    rcases le_total i j with h|h
    · linarith [step i j h, mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ) |>.mpr j.isLt.le) hs, abs_nonneg b]
    · linarith [ord j i h, show 0 ≤ (n:ℝ)*s by positivity]
  constructor
  · intro i
    change -D ≤ a i
    by_contra! hi
    have hneg : ∑ j, a j < 0 := Finset.sum_neg (fun j _ => by linarith [diff j i])
      ⟨i,Finset.mem_univ _⟩
    linarith
  · intro i
    change a i ≤ D
    by_contra! hi
    have hpos : 0 < ∑ j, a j := Finset.sum_pos (fun j _ => by linarith [diff i j])
      ⟨i,Finset.mem_univ _⟩
    linarith

/-- Uniform contraction of bounded sets in a radical, after conjugating
by a diagonal with a large gap and a bounded right factor. -/
lemma contraction {L H : Set G} (hL : IsCompact L) (hH : IsCompact H) (U : Set G)
    (hU : U ∈ 𝓝 (1 : G)) : ∃ T : ℝ, ∀ r : ℕ, ∀ a : Fin n → ℝ,
    (∀ i j : Fin n, i.val < r → r ≤ j.val → T < a i - a j) →
    ∀ v ∈ L, Radical r v → ∀ k ∈ H, k⁻¹ * ((diagExp a)⁻¹ * v * diagExp a) * k ∈ U := by
  let W := Units.val '' interior U
  have ho : IsOpen W := Units.isOpenEmbedding_val.isOpenMap _ isOpen_interior
  have hone : (1 : M) ∈ W := ⟨1, mem_interior_iff_mem_nhds.mpr hU, rfl⟩
  let Φ (t : (J → ℝ) × (G × G)) : M :=
    (t.2.2⁻¹).val * (1 + Matrix.of (fun i j => t.1 (i,j) * (t.2.1.val - 1) i j)) * t.2.2.val
  have hc : Continuous Φ := by
    have hm : Continuous (fun t : (J → ℝ) × (G × G) =>
        Matrix.of (fun i j => t.1 (i,j) * (t.2.1.val - 1) i j)) := by
      apply continuous_matrix
      intro i j
      simp only [Matrix.of_apply,Matrix.sub_apply]
      fun_prop
    unfold Φ
    exact ((show Continuous (fun t : (J → ℝ) × (G × G) => (t.2.2⁻¹).val) by fun_prop).mul
      (continuous_const.add hm)).mul (by fun_prop)
  have hsub : ({0} : Set (J → ℝ)) ×ˢ (L ×ˢ H) ⊆ Φ ⁻¹' W := by
    rintro ⟨t,v,k⟩ ⟨ht,_⟩
    obtain rfl : t = 0 := ht
    change Φ (0,v,k) ∈ W
    have h0 : Matrix.of (fun i j => (0 : J → ℝ) (i,j) * (v.val - 1) i j) = (0 : M) := by
      ext; simp
    unfold Φ
    dsimp only
    rw [h0, add_zero, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    exact hone
  obtain ⟨A,B,hA,_,hzero,hs,hAB⟩ := generalized_tube_lemma isCompact_singleton
    (hL.prod hH) (ho.preimage hc) hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hA 0 (hzero rfl)
  refine ⟨-Real.log δ, fun r a hg v hv hvr k hk => ?_⟩
  let d (p : J) := if p.1.val < r ∧ r ≤ p.2.val then Real.exp (a p.2 - a p.1) else 0
  have hd : d ∈ A := by
    apply hball
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hδ]
    rintro ⟨i,j⟩
    dsimp only [d]
    split
    · next h =>
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact (Real.exp_lt_exp.mpr (show a j - a i < Real.log δ by
            linarith [hg i j h.1 h.2])).trans_eq (Real.exp_log hδ)
    · rwa [norm_zero]
  have eq : ((diagExp a)⁻¹ * v * diagExp a).val =
      1 + Matrix.of (fun i j => d (i,j) * (v.val - 1) i j) := by
    apply sub_eq_iff_eq_add'.mp
    rw [sub_one_conj]
    ext i j
    change (diagonal (fun i => Real.exp (-(a i))) * (v.val-1) *
      diagonal (fun i => Real.exp (a i))) i j = _
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply]
    by_cases h : i.val < r ∧ r ≤ j.val
    · dsimp only [d]
      rw [ite_eq_left h, sub_eq_add_neg (a j) (a i), Real.exp_add]
      ring
    · rw [Matrix.sub_apply, hvr _ _ h, sub_self, mul_zero, zero_mul, mul_zero]
  obtain ⟨q,hq,hval⟩ : Φ (d,v,k) ∈ W := hAB (show (d,v,k) ∈ A ×ˢ B from ⟨hd,hs ⟨hv,hk⟩⟩)
  have heq : q = k⁻¹ * ((diagExp a)⁻¹ * v * diagExp a) * k := by
    apply Units.ext
    change q.val = (k⁻¹).val * ((diagExp a)⁻¹ * v * diagExp a).val * k.val
    rw [eq]
    exact hval
  exact heq ▸ interior_subset hq

/-- On a Siegel cover the noncompact part has arbitrarily small right
translates on which cancellation holds. The same compact and neighbourhood
work simultaneously for every vector and every component. -/
theorem shrinking_of_siegel (F : E →ₗ[ℂ] (ι → V)) (w : G → ℝ)
    (hw : ∀ x, 1 ≤ w x) (P : Set G) (hp : IsCompact P)
    (hcov : SiegelCover F w P) (hcan : RadicalCancellation F P) : Shrinking F w := by
  intro U hU
  obtain ⟨B,H,b,hB,hH,hcov⟩ := hcov
  obtain ⟨N,hN,hcan⟩ := hcan
  obtain ⟨T,hT⟩ := contraction ((hB.inv.mul hN).mul hB) hH U hU
  obtain ⟨D,hD⟩ := chamber_gap (n := n) T b
  let A := Set.Icc (fun _ : Fin n => -D) (fun _ => D)
  have hA : IsCompact A := isCompact_Icc
  refine ⟨P * (B * (diagExp '' A) * H),
    hp.mul ((hB.mul (hA.image continuous_diagExp)).mul hH), fun e i y => ?_⟩
  obtain ⟨p,hp',u,hu,k,hk,a,htri,ha,hord,c,hc,hwc,hf⟩ := hcov y
  have h1 := hf e i 1
  rw [mul_one,mul_one] at h1
  rcases hD a ha hord with hb|⟨r,hr,hr',hg⟩
  · left
    refine ⟨i,p*(u*diagExp a*k),Set.mul_mem_mul hp'
      (Set.mul_mem_mul (Set.mul_mem_mul hu ⟨a,hb,rfl⟩) hk), ?_⟩
    rw [h1, norm_mul, div_le_div_iff₀ (lt_of_lt_of_le zero_lt_one (hw _))
      (lt_of_lt_of_le zero_lt_one (hw _))]
    linarith only [mul_le_mul_of_nonneg_left hwc (norm_nonneg ((F e i).val y))]
  right
  let g := u*diagExp a*k
  intro R hR hosc
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← norm_mul, ← h1]
  apply hcan p hp' r hr hr' e i g _ (mul_nonneg hc.le hR)
  intro v hv hvr
  have hmem : g⁻¹ * v * g ∈ U := by
    have h := hT r a hg (u⁻¹*v*u)
      (Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr hu) hv) hu)
      (hvr.conj htri) k hk
    rw [show g⁻¹ * v * g = k⁻¹ * ((diagExp a)⁻¹ * (u⁻¹*v*u) * diagExp a) * k by
      unfold g; group]
    exact h
  have he : (F e i).val (p*g*(g⁻¹*v*g)) = c * (F e i).val (y*(g⁻¹*v*g)) := hf e i _
  rw [show p*g*(g⁻¹*v*g) = p*(v*g) by group] at he
  change (F e i).val (p*g) = c * (F e i).val y at h1
  rw [he, h1, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hosc _ hmem) hc.le

open MeasureTheory

/-- Vanishing averages over bounded parts of the radicals suffice for
radical cancellation. The averaging spaces, measures and parametrizations
may vary with the parabolic, the function and the translate. -/
theorem radicalCancellation_of_integrals (F : E →ₗ[ℂ] (ι → V)) (P N : Set G) (hN : IsCompact N)
    (hvan : ∀ p ∈ P, ∀ r : ℕ, 0 < r → r < n → ∀ e i y,
      ∃ (β : Type) (_ : MeasurableSpace β) (μ : Measure β) (_ : IsFiniteMeasure μ) (u : β → G),
        0 < μ.real Set.univ ∧ (∀ᵐ t ∂μ, u t ∈ N ∧ Radical r (u t)) ∧
        Integrable (fun t => (F e i).val (p * (u t * y))) μ ∧
        ∫ t, (F e i).val (p * (u t * y)) ∂μ = 0) : RadicalCancellation F P := by
  refine ⟨N,hN,fun p hp r hr hr' e i y D _ hosc => ?_⟩
  obtain ⟨β,_,μ,_,u,hpμ,hs,hi,hz⟩ := hvan p hp r hr hr' e i y
  have h : ∀ᵐ t ∂μ, ‖(F e i).val (p * (u t * y)) - (F e i).val (p*y)‖ ≤ D := by
    filter_upwards [hs] with t ht using hosc (u t) ht.1 ht.2
  have hm := norm_integral_le_of_norm_le_const h
  rw [integral_sub hi (integrable_const _),hz,zero_sub,norm_neg,integral_const,
    norm_smul,Real.norm_eq_abs,abs_of_pos hpμ] at hm
  exact (mul_le_mul_iff_right₀ hpμ).mp (by simpa only [mul_comm D] using hm)

open Bernstein

/-- Finite dimension for a system with a weighted Siegel cover and
cancellation along each maximal parabolic. -/
theorem finite_of_siegel [Fintype ι] (F : E →ₗ[ℂ] (ι → V))
    (A : Matrix ι ι ℂ) (h : ∀ e i, laplace n (F e i) = ∑ j, A i j • F e j)
    (hF : Function.Injective F)
    (hg : ∀ e i, IsSlowlyIncreasing (F e i).val)
    (w : G → ℝ) (hw : Continuous w) (hw1 : ∀ x, 1 ≤ w x)
    (hm : ∀ x y, w (x*y) ≤ w x * w y) (P : Set G) (hp : IsCompact P)
    (hcov : SiegelCover F w P) (hcan : RadicalCancellation F P) : FiniteDimensional ℂ E :=
  finite_of_shrinking F A h hF hg w hw hw1 hm (shrinking_of_siegel F w hw1 P hp hcov hcan)

end GlnChallenge.Draft.JointCenter.Sampling
end
end

#print axioms GlnChallenge.Draft.JointCenter.Sampling.shrinking_of_siegel
#print axioms GlnChallenge.Draft.JointCenter.Sampling.radicalCancellation_of_integrals
#print axioms GlnChallenge.Draft.JointCenter.Sampling.finite_of_siegel
