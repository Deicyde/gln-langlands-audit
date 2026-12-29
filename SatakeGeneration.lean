import SatakeSpan

/-!
# Generation of unramified principal series by a single vector

Use one section supported on the upper triangular group times an open
subgroup of the maximal compact group. Conjugating by powers of a
diagonal matrix cuts out progressively smaller neighborhoods on the
flag variety. Compactness lets us express any smooth section as a
finite sum of translates.
-/
noncomputable section
namespace GlnChallenge.Draft
open NumberField Matrix
open RamanujanSelberg (Pl Unif KO blockScalarDiagonal)
open LocalCorrespondence (lf Irr Ind)
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace PrincipalGeneration

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V]

variable {n : ℕ} {v : Pl ℚ}

def lower (v : Pl ℚ) (n : ℕ) : Subgroup ((lf v).G n) where
  carrier := {g | g.val.BlockTriangular OrderDual.toDual}
  one_mem' := by
    intro i j h
    exact Matrix.one_apply_ne (show i ≠ j from (show i < j from h).ne)
  mul_mem' h h' := Matrix.BlockTriangular.mul h h'
  inv_mem' := by
    intro p hp
    let _ : Invertible p.val := p.invertible
    change (p⁻¹).val.BlockTriangular OrderDual.toDual
    rw [GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hp

private theorem openK (v : Pl ℚ) : IsOpen (KO v n : Set ((lf v).G n)) := by
  let U := (v.adicCompletionIntegers ℚ).toSubring
  have ho : IsOpen (U : Set (lf v).K) := Valued.isOpen_valuationSubring _
  let W : Set (Matrix (Fin n) (Fin n) (lf v).K) := {M | ∀ i j, M i j ∈ U}
  have hW : IsOpen W := by
    simp only [W, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      ho.preimage (continuous_id.matrix_elem i j)
  have h : (KO v n : Set ((lf v).G n)) = Units.val ⁻¹' W ∩ (fun g => (g⁻¹).val) ⁻¹' W := by
    ext g
    rw [SetLike.mem_coe,integral]
    simp_rw [← valUnit]
    rfl
  rw [h]
  exact (hW.preimage Units.continuous_val).inter (hW.preimage Units.continuous_coe_inv)

private theorem compactK (v : Pl ℚ) :
    IsCompact (KO v n : Set ((lf v).G n)) := by
  let U := (v.adicCompletionIntegers ℚ).toSubring
  let φ : GL (Fin n) U →* GL (Fin n) (v.adicCompletion ℚ) := GeneralLinearGroup.map U.subtype
  have hU : CompactSpace U := by
    have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    let _ : Algebra ℤ ↥(v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
    exact (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toHomeomorph.symm.compactSpace
  have hR : IsTopologicalRing U := by unfold U; infer_instance
  have hm : CompactSpace (Matrix (Fin n) (Fin n) U) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → U))
  have ht : T1Space (Matrix (Fin n) (Fin n) U) :=
    inferInstanceAs (T1Space (Fin n → Fin n → U))
  have hcont : Continuous φ := by
    apply Continuous.of_coeHom_comp
    exact continuous_matrix fun i j => continuous_subtype_val.comp (Units.continuous_val.matrix_elem i j)
  exact isCompact_range hcont

/-- Diagonal powers with exponents 0, m, 2m, ... . -/
def dilate (z : (lf v).Kˣ) (m : ℕ) : (lf v).G n :=
  ⟨Matrix.diagonal (fun i => (z.val ^ i.val) ^ m),
    Matrix.diagonal (fun i => ((z.val ^ i.val) ^ m)⁻¹),
    by rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]; congr; ext; simp,
    by rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]; congr; ext; simp⟩

private theorem dUpper (z : (lf v).Kˣ) (m : ℕ) :
    dilate (v := v) z m ∈ upper v n := by
  intro i j h
  exact Matrix.diagonal_apply_ne _ (show i ≠ j from (show j < i from h).ne')

private theorem dSucc (z : (lf v).Kˣ) (m : ℕ) :
    dilate (v := v) (n := n) z (m+1) = dilate z m * dilate z 1 := by
  apply Units.ext
  rw [Units.val_mul]
  simp [dilate,Matrix.diagonal_mul_diagonal,pow_succ]

private def scaled (z : (lf v).Kˣ) (m : ℕ) : (lf v).G n →* (lf v).G n :=
  (MulAut.conj (dilate z m)⁻¹).toMonoidHom

/-- Conjugation rescales each entry by a geometric progression. -/
private theorem sVal (z : (lf v).Kˣ) (m : ℕ) (g : (lf v).G n) (i j : Fin n) :
    ‖(scaled z m g).val i j‖ = (‖z.val‖^j.val / ‖z.val‖^i.val)^m * ‖g.val i j‖ := by
  change ‖((dilate z m)⁻¹ * g * ((dilate z m)⁻¹)⁻¹).val i j‖ = _
  rw [inv_inv,Units.val_mul,Units.val_mul]
  change ‖(Matrix.diagonal (fun i : Fin n => ((z.val ^ i.val) ^ m)⁻¹) * g.val *
    Matrix.diagonal (fun i : Fin n => (z.val ^ i.val)^m)) i j‖ = _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [norm_mul,norm_inv,norm_pow,div_eq_mul_inv]
  ring

/-- Intersection of K with its conjugate by a diagonal power.
Entries below the diagonal shrink with increasing m. -/
def layer (z : (lf v).Kˣ) (m : ℕ) : Subgroup ((lf v).G n) :=
  KO v n ⊓ (KO v n).comap (scaled z (m+1))

private theorem layerOpen (z : (lf v).Kˣ) (m : ℕ) :
    IsOpen (layer (n := n) z m : Set ((lf v).G n)) := by
  have hs : Continuous (scaled (v := v) (n := n) z (m+1)) :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact (openK v).inter ((openK v).preimage hs)

/-- Each entry norm is monotone or antitone, according to its position.
Integrality at two endpoints thus implies integrality between them. -/
private theorem sAnti (z : (lf v).Kˣ) (g : (lf v).G n) (hg : g ∈ KO v n)
    {m k : ℕ} (h : m ≤ k) (hs : scaled z k g ∈ KO v n) :
    scaled z m g ∈ KO v n := by
  have H (g : (lf v).G n) (hg : g ∈ KO v n) (hs : scaled z k g ∈ KO v n) (i j : Fin n) :
      ‖(scaled z m g).val i j‖ ≤ 1 := by
    rw [sVal]
    let r := ‖z.val‖^j.val / ‖z.val‖^i.val
    rcases le_total r 1 with h'|h'
    · exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) h'))
        (((integral _).mp hg).1 i j)
    have e := ((integral _).mp hs).1 i j
    rw [sVal] at e
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h' h) (norm_nonneg _)) e
  apply (integral _).mpr
  refine ⟨H _ hg hs,?_⟩
  rw [← map_inv]
  exact H _ ((KO v n).inv_mem hg) (by rw [map_inv];exact (KO v n).inv_mem hs)

private theorem upperScaled (z : (lf v).Kˣ) (hz : ‖z.val‖ < 1)
    (g : (lf v).G n) (hg : g ∈ KO v n) (hb : g ∈ upper v n) (m : ℕ) :
    scaled z m g ∈ KO v n := by
  have H (g : (lf v).G n) (hg : g ∈ KO v n) (hb : g ∈ upper v n) (i j : Fin n) :
      ‖(scaled z m g).val i j‖ ≤ 1 := by
    rw [sVal]
    rcases le_or_gt i j with hij|hij
    · refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (((integral _).mp hg).1 i j)
      refine pow_le_one₀ (by positivity) ?_
      exact (div_le_one₀ (pow_pos (norm_pos_iff.mpr z.ne_zero) _)).mpr
        (pow_le_pow_of_le_one (norm_nonneg _) hz.le hij)
    rw [show g.val i j = 0 from hb hij,norm_zero,mul_zero]
    exact zero_le_one
  apply (integral _).mpr
  refine ⟨H _ hg hb,?_⟩
  rw [← map_inv]
  exact H _ ((KO v n).inv_mem hg) ((upper v n).inv_mem hb)

private theorem ratio (z : (lf v).Kˣ) (hz : ‖z.val‖ < 1) (i j : Fin n) (h : j < i) :
    1 < ‖z.val‖^j.val / ‖z.val‖^i.val := by
  have hp := norm_pos_iff.mpr z.ne_zero
  exact (one_lt_div₀ (pow_pos hp _)).mpr (pow_right_strictAnti₀ hp hz h)

private theorem lowerScaled (z : (lf v).Kˣ) (hz : ‖z.val‖ < 1)
    (g : (lf v).G n) (hg : g ∈ KO v n) (hb : g ∈ lower v n) (m : ℕ) :
    dilate z m * g * (dilate z m)⁻¹ ∈ KO v n := by
  have H (g : (lf v).G n) (hg : g ∈ KO v n) (hb : g ∈ lower v n) (i j : Fin n) :
      ‖(dilate z m * g * (dilate z m)⁻¹).val i j‖ ≤ 1 := by
    let x := dilate z m * g * (dilate z m)⁻¹
    have he : scaled z m x = g := by
      change (dilate z m)⁻¹ * x * ((dilate z m)⁻¹)⁻¹ = _
      unfold x
      group
    have e := sVal z m x i j
    rw [he] at e
    rcases lt_or_ge i j with hij | hij
    · rw [show g.val i j = 0 from hb hij,norm_zero] at e
      have h0 : (‖z.val‖^j.val / ‖z.val‖^i.val)^m ≠ 0 :=
        pow_ne_zero _ (div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr z.ne_zero))
          (pow_ne_zero _ (norm_ne_zero_iff.mpr z.ne_zero)))
      exact ((mul_eq_zero.mp e.symm).resolve_left h0).le.trans zero_le_one
    · have hr := (one_le_div₀ (pow_pos (norm_pos_iff.mpr z.ne_zero) i.val)).mpr
        ((pow_right_strictAnti₀ (norm_pos_iff.mpr z.ne_zero) hz).antitone hij)
      exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hr)).trans
        (e.symm.le.trans (((integral _).mp hg).1 i j))
  apply (integral _).mpr
  refine ⟨H _ hg hb,?_⟩
  rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc]
  exact H _ ((KO v n).inv_mem hg) ((lower v n).inv_mem hb)

private theorem layerLimit (z : (lf v).Kˣ) (hz : ‖z.val‖ < 1)
    (g : (lf v).G n) (hg : ∀ m, g ∈ layer z m) : g ∈ upper v n := by
  intro i j hij
  by_contra h
  have hpos := norm_pos_iff.mpr h
  have hr := ratio z hz i j hij
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1 / ‖g.val i j‖) hr
  have he := ((integral (scaled z (m+1) g)).mp (hg m).2).1 i j
  rw [sVal] at he
  exact (not_lt.mpr he) ((div_lt_iff₀ hpos).mp
    (hm.trans_le (pow_le_pow_right₀ hr.le (Nat.le_succ _))))

/-- In the first layer both g and its inverse are upper triangular modulo
the maximal ideal. The diagonal of their product forces each pivot to be a unit. -/
private theorem layerDiag (z : (lf v).Kˣ) (hz : ‖z.val‖ < 1)
    (g : (lf v).G n) (hg : g ∈ layer z 0) (i : Fin n) : ‖g.val i i‖ = 1 := by
  have hlt (x : (lf v).G n) (hx : x ∈ layer z 0) (i j : Fin n) (hij : j < i) :
      ‖x.val i j‖ < 1 := by
    have he := ((integral (scaled z 1 x)).mp hx.2).1 i j
    rw [sVal,pow_one] at he
    by_contra! hh
    exact (ratio z hz i j hij).not_ge
      ((le_mul_of_one_le_right (by positivity) hh).trans he)
  have h1 := (integral g).mp hg.1
  obtain ⟨j,_,hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.univ_nonempty_iff.mpr ⟨i⟩) (fun k => g.val i k * (g⁻¹).val k i)
  rw [← Matrix.mul_apply,← Units.val_mul,mul_inv_cancel,Units.val_one,
    Matrix.one_apply_eq,norm_one,norm_mul] at hj
  have ha := hj.trans (mul_le_of_le_one_right (norm_nonneg _) (h1.2 _ _))
  have hb := hj.trans (mul_le_of_le_one_left (norm_nonneg _) (h1.1 _ _))
  rcases lt_trichotomy j i with e|e|e
  · exact ((hlt g hg _ _ e).not_ge ha).elim
  · exact le_antisymm (h1.1 _ _) (e ▸ ha)
  · exact ((hlt g⁻¹ ((layer z 0).inv_mem hg) _ _ e).not_ge hb).elim

private theorem rowClear (g : (lf v).G n) (hg : g ∈ KO v n)
    (p : Fin n) (hp : ‖g.val p p‖ = 1) :
    ∃ T ∈ upper v n, T ∈ KO v n ∧ ∀ i j,
      (T*g).val i j = g.val i j -
        (if i < p then (g.val i p / g.val p p) * g.val p j else 0) := by
  let x := fun i => if i < p then g.val i p / g.val p p else 0
  let P : Matrix (Fin n) (Fin n) (lf v).K := Matrix.of fun i j => if j = p then x i else 0
  have hP : P * P = 0 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases e : k = p
    · subst k
      rw [show P p j = 0 from by simp [P,x],mul_zero]
    · rw [show P i k = 0 from by simp [P,e],zero_mul]
  let T : (lf v).G n := ⟨1-P,1+P,by simp [mul_add,sub_mul,hP],by simp [mul_sub,add_mul,hP]⟩
  have h0 (i j : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (lf v).K) i j‖ ≤ 1 := by
    by_cases e : i = j <;> simp [Matrix.one_apply,e]
  have h1 (i j : Fin n) : ‖P i j‖ ≤ 1 := by
    simp only [P,Matrix.of_apply,x]
    split_ifs <;> simp [norm_div,hp,((integral g).mp hg).1 i p]
  refine ⟨T,?_,(integral _).mpr ⟨?_,?_⟩,?_⟩
  · intro i j hij
    change j < i at hij
    change (1-P) i j = 0
    by_cases e : j = p
    · subst j
      simp [P,x,not_lt.mpr hij.le,hij.ne']
    · simp [P,e,hij.ne']
  · intro i j
    change ‖(1-P) i j‖ ≤ 1
    rw [Matrix.sub_apply,sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg]; exact max_le (h0 i j) (h1 i j))
  · intro i j
    change ‖(1+P) i j‖ ≤ 1
    rw [Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h0 i j) (h1 i j))
  · intro i j
    change ((1-P)*g.val) i j = _
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,Matrix.mul_apply]
    simp [P,x,ite_mul]

/-- Eliminate entries above the diagonal from right to left. All
pivots have norm one, so the row operations stay integral. -/
private theorem lowerRows (z : (lf v).Kˣ) (hz : ‖z.val‖ < 1)
    (g : (lf v).G n) (hg : g ∈ layer z 0) (m : ℕ) (hm : m ≤ n) :
    ∃ u ∈ upper v n, u ∈ KO v n ∧
      ∀ i j : Fin n, n ≤ j.val + m → i < j → (u*g).val i j = 0 := by
  induction m with
  | zero =>
    refine ⟨1,(upper v n).one_mem,(KO v n).one_mem,?_⟩
    intro i j h
    omega
  | succ m ih =>
    obtain ⟨u,hu,huk,h⟩ := ih (by omega)
    let p : Fin n := ⟨n-(m+1),by omega⟩
    have hv : p.val = n-(m+1) := rfl
    have hmem : u ∈ layer z 0 := ⟨huk,upperScaled z hz u huk hu 1⟩
    have hx := (layer z 0).mul_mem hmem hg
    have hp := layerDiag z hz (u*g) hx p
    obtain ⟨T,hT,hTK,he⟩ := rowClear (u*g) hx.1 p hp
    refine ⟨T*u,(upper v n).mul_mem hT hu,(KO v n).mul_mem hTK huk,?_⟩
    intro i j hj hij
    rw [mul_assoc,he]
    by_cases e : j = p
    · subst j
      have hne : (u*g).val p p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
      rw [ite_eq_left hij,div_mul_cancel₀ _ hne,sub_self]
    · have hlt : p < j := by omega
      have hle : n ≤ j.val + m := by omega
      rw [h i j hle hij,h p j hle hlt]
      simp

omit [IsTopologicalGroup G] in
/-- A group-theoretic criterion for the cell identities. For the converse
in the support test, write a member of the first layer as an integral
upper triangular factor times an element contracting in the other direction. -/
private theorem cellCriterion {B K : Subgroup G} (a : ℕ → G) (H : ℕ → Subgroup G)
    (c : ℕ → G →* G) (hc : ∀ m g, c m g = (a m)⁻¹ * g * a m)
    (succ : ∀ m, a (m+1) = a m * a 1)
    (ha : ∀ m, a m ∈ B)
    (mem : ∀ m g, g ∈ H m ↔ g ∈ K ∧ c (m+1) g ∈ K)
    (op : ∀ m, IsOpen (H m : Set G))
    (lim : ∀ g, (∀ m, g ∈ H m) → g ∈ B)
    (anti : ∀ g ∈ K, ∀ {i j : ℕ}, i ≤ j → c j g ∈ K → c i g ∈ K)
    (up : ∀ g ∈ K, g ∈ B → ∀ m, c m g ∈ K)
    (lo : ∀ x ∈ H 0, ∃ u ∈ B, u ∈ K ∧ ∀ m, a m * (u*x) * (a m)⁻¹ ∈ K) :
    Nonempty (Cells B K) := by
  have eq (m : ℕ) (g : G) : c (m+1) g = c 1 (c m g) := by
    rw [hc, hc, hc, succ, _root_.mul_inv_rev]
    simp only [mul_assoc]
  have incl (m) : H m ≤ K := fun g hg => ((mem m g).mp hg).1
  have upper_mem (g : G) (hg : g ∈ K) (hb : g ∈ B) (m) : g ∈ H m :=
    (mem _ _).mpr ⟨hg,up g hg hb _⟩
  refine ⟨⟨H,a,incl,?_,op,lim,?_,?_⟩⟩
  · intro m k h g hg
    obtain ⟨h1,h2⟩ := (mem k g).mp hg
    exact (mem m g).mpr ⟨h1,anti g h1 (Nat.add_le_add_right h 1) h2⟩
  · intro m k hk
    obtain ⟨h1,h2⟩ := (mem m k).mp hk
    rw [← hc]
    exact ⟨ha m,(mem _ _).mpr ⟨anti k h1 (Nat.le_succ _) h2, (eq m k) ▸ h2⟩⟩
  · rintro m k hk ⟨b,hb,hx⟩
    let x := b⁻¹ * (k*a m)
    obtain ⟨u,hu,huk,hl⟩ := lo x hx
    have hux := (H 0).mul_mem (upper_mem u huk hu 0) hx
    let y := a m * (u*x) * (a m)⁻¹
    have hy : y ∈ H m := by
      apply (mem _ _).mpr
      refine ⟨hl m, ?_⟩
      have ey : c m y = u*x := by
        rw [hc]
        unfold y
        group
      rw [eq,ey]
      exact ((mem _ _).mp hux).2
    have ht : k*y⁻¹ ∈ B := by
      have e : k*y⁻¹ = b*u⁻¹*(a m)⁻¹ := by
        unfold y x
        group
      rw [e]
      exact B.mul_mem (B.mul_mem hb (B.inv_mem hu)) (B.inv_mem (ha m))
    have htK := K.mul_mem hk (K.inv_mem (incl m hy))
    simpa using (H m).mul_mem (upper_mem _ htK ht m) hy

private theorem concreteCells (v : Pl ℚ) (n : ℕ)
    (z : (lf v).Kˣ) (hz : ‖z.val‖ < 1) :
    Nonempty (Cells (upper v n) (KO v n)) := by
  refine cellCriterion (dilate z) (layer z) (scaled z) ?_ (dSucc z) (dUpper z)
    (fun _ _ => Iff.rfl) (layerOpen z) (layerLimit z hz) (fun g hg => sAnti z g hg)
    (upperScaled z hz) ?_
  · intro m g
    change (dilate z m)⁻¹ * g * ((dilate z m)⁻¹)⁻¹ = _
    rw [inv_inv]
  · intro x hx
    obtain ⟨u,hu,huk,hl⟩ := lowerRows z hz x hx n le_rfl
    exact ⟨u,hu,huk,lowerScaled z hz _ ((KO v n).mul_mem huk hx.1)
      (fun i j h => hl i j (by omega) h)⟩

private theorem smallUnit (v : Pl ℚ) : ∃ z : (lf v).Kˣ, ‖z.val‖ < 1 := by
  obtain ⟨π,hπ⟩ := v.valuation_exists_uniformizer ℚ
  let x : (lf v).K := NumberField.FinitePlace.embedding v π
  have h : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have he : ‖x‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
    unfold x
    rw [NumberField.FinitePlace.norm_embedding',hπ,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    simp
  have hp : 0 < ‖x‖ := by rw [he]; exact inv_pos.mpr (zero_lt_one.trans h)
  exact ⟨Units.mk0 x (norm_pos_iff.mp hp),he.trans_lt (inv_lt_one_of_one_lt₀ h)⟩

/-- Every smooth induction from an unramified one-dimensional character
of the upper triangular subgroup is nonzero and finitely generated. -/
theorem principalGenerated (v : Pl ℚ) (n : ℕ) (χ : (lf v).G n → ℂ)
    (h : Law (upper v n) (KO v n) χ) (l : V ≃ₗ[ℂ] ℂ) :
    Generated (space (V := V) (upper v n) χ : Set ((lf v).G n → V)) := by
  obtain ⟨z,hz⟩ := smallUnit v
  obtain ⟨c⟩ := concreteCells v n z hz
  refine generated (compactK v) c ?_ h l
  intro g
  obtain ⟨b,k,hb,hk,he⟩ := localTriangularization g
  exact ⟨b,hb,k,hk,he⟩

end PrincipalGeneration

open PrincipalGeneration

/-- Apply the geometric generation argument to tensor products of power
characters, after identifying their induction with the section space. -/
theorem powerGenerationOfLine
    (h : ∀ {n : ℕ} (v : Pl ℚ) (t : Fin n → ℂ),
      ∃ (e : (Σ _ : Fin n, Fin 1) ≃ Fin n) (χ : (lf v).G n → ℂ),
        Monotone (fun a => (e.symm a).1) ∧ Law (upper v n) (KO v n) χ ∧
        Ind e (fun i => powerLine v (t i)) 0 = (space (V := ⨂[ℂ] i, (powerLine v (t i)).V) (upper v n) χ : Set _)) :
    PowerGeneration := by
  intro n _ v t _
  obtain ⟨e,χ,he,hχ,hind⟩ := h v t
  refine ⟨e,he,?_⟩
  rw [hind]
  exact principalGenerated v n χ hχ (PiTensorProduct.constantBaseRingEquiv (Fin n) ℂ).toLinearEquiv

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.PrincipalGeneration.principalGenerated
#print axioms GlnChallenge.Draft.powerGenerationOfLine
