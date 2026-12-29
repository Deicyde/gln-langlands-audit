module
public import ArithmeticCover

/-! # Bounded triangular bases give a Siegel set -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup Sampling
open scoped Classical Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "G" => GL (Fin n) ℝ
local notation "Z" => GL (Fin n) ℤ
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "ιℤ" => GeneralLinearGroup.map (Int.castRingHom ℝ)

def box (n : ℕ) : Set (GL (Fin n) ℝ) :=
  {g | |g.val.det| = 1 ∧ ∀ i j, |g.val i j| ≤ 1}

variable (n) in
theorem compact_box : IsCompact (box n) := by
  let S : Set (Fin n → Fin n → ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1) 1
  have hc : IsCompact S := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hM : IsCompact (Matrix.of '' S : Set M) :=
    hc.image (by apply continuous_matrix; intro i j; exact (_root_.continuous_apply j).comp (_root_.continuous_apply i))
  rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
  have he : Units.val '' box n = (Matrix.of '' S : Set M) ∩ {x | |x.det| = 1} := by
    ext x
    constructor
    · rintro ⟨g,⟨hd,hg⟩,rfl⟩
      exact ⟨⟨fun i j => g.val i j,Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j =>
        abs_le.mp (hg i j),rfl⟩,hd⟩
    rintro ⟨⟨f,hf,rfl⟩,hd⟩
    change |(Matrix.of f).det| = 1 at hd
    have hn : (Matrix.of f).det ≠ 0 := abs_ne_zero.mp (by rw [hd]; norm_num)
    refine ⟨mkOfDetNeZero _ hn,⟨hd,fun i j => abs_le.mpr ?_⟩,rfl⟩
    exact Set.mem_univ_pi.mp (Set.mem_univ_pi.mp hf i) j
  rw [he]
  exact hM.inter_right (isClosed_eq continuous_id.matrix_det.abs continuous_const)


lemma det_unit (x : G) (ht : time x = 0) : |x.val.det| = 1 := by
  by_cases h : n = 0
  · subst n
    simp
  have hh := (div_eq_zero_iff.mp ht).resolve_right (Nat.cast_ne_zero.mpr h)
  rcases Real.log_eq_zero.mp hh with e|e|e
  · exact (abs_ne_zero.mpr x.det_ne_zero e).elim
  · exact e
  · linarith [abs_nonneg x.val.det]

lemma triangular_split (T : M) (ht : T.BlockTriangular id)
    (hd : ∀ i, 0 < T i i) (hs : ∀ i j, i < j → |T i j| ≤ T j j / 2) :
    ∃ U ∈ box n, U.val.BlockTriangular id ∧
      T = U.val * (diagExp (fun i => Real.log (T i i))).val := by
  let B := Matrix.of fun i j => T i j / T j j
  have hb : B.BlockTriangular id := by
    intro i j h
    simp only [B,of_apply,ht h,zero_div]
  have h1 (i) : B i i = 1 := div_self (hd i).ne'
  have he : B.det = 1 := by rw [det_of_isUpperTriangular hb]; simp [h1]
  refine ⟨mkOfDetNeZero B (by rw [he]; exact one_ne_zero),⟨by change |B.det| = 1; rw [he, abs_one],?_⟩,hb,?_⟩
  · intro i j
    change |B i j| ≤ 1
    rcases lt_trichotomy i j with h|rfl|h
    · rw [show B i j = T i j / T j j from rfl, abs_div, abs_of_pos (hd j),
        div_le_iff₀ (hd j)]
      linarith [hs i j h,hd j]
    · rw [h1,abs_one]
    · rw [hb h,abs_zero]; exact zero_le_one
  ext i j
  change T i j = (B * Matrix.diagonal (fun i => Real.exp (Real.log (T i i)))) i j
  rw [Matrix.mul_diagonal,Real.exp_log (hd j)]
  exact (div_mul_cancel₀ _ (hd j).ne').symm

theorem reduction_of_rough (h : ∀ x : M, x.det ≠ 0 →
    ∃ (γ : Z) (T H : M), (Int.castRingHom ℝ).mapMatrix γ.val * x = T * H ∧
      T.BlockTriangular id ∧ (∀ i, 0 < T i i) ∧
      (∀ i j, i < j → |T i j| ≤ T j j / 2) ∧
      (∀ i j, i ≤ j → T j j ≤ (2 : ℝ)^n * T i i) ∧
      |H.det| = 1 ∧ ∀ i j, |H i j| ≤ 1) : Reduction n := by
  refine ⟨box n,box n,Real.log ((2 : ℝ)^n),compact_box _,compact_box _,?_⟩
  intro y hy
  obtain ⟨γ,T,H,he,ht,hd,hs,hb,hh,hH⟩ := h y.val y.det_ne_zero
  change (ιℤ γ).val * y.val = T * H at he
  obtain ⟨u,hu,htri,hu'⟩ := triangular_split T ht hd hs
  let k := mkOfDetNeZero H (abs_ne_zero.mp (by rw [hh]; norm_num))
  refine ⟨γ⁻¹,u,hu,k,⟨hh,hH⟩,fun i => Real.log (T i i),htri,?_,?_,?_⟩
  · have h1 := congrArg (fun x => |Matrix.det x|) he
    simp only [Matrix.det_mul,abs_mul,det_unit _ (time_int _),det_unit _ hy,hh,
      mul_one,det_of_isUpperTriangular ht] at h1
    rw [abs_of_pos (Finset.prod_pos fun i _ => hd i)] at h1
    rw [← Real.log_prod (fun i _ => (hd i).ne'),← h1,Real.log_one]
  · intro i j hij
    rw [add_comm,← Real.log_mul (by positivity) (hd i).ne']
    exact Real.log_le_log (hd j) (hb i j hij.le)
  · rw [map_inv, eq_inv_mul_iff_mul_eq]
    apply Units.ext
    rw [Units.val_mul,he,Units.val_mul,Units.val_mul,← hu']
    rfl

end GlnChallenge.Draft.JointCenter.System
end
end -- section

#print axioms GlnChallenge.Draft.JointCenter.System.reduction_of_rough
