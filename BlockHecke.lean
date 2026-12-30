import CuspidalSpan
import KernelHecke
import LeviBlocks
import HeckeCells

/-!
# Two-block formula for a minuscule Hecke operator over ℚ

Choose simultaneous lifts of residue pivots in all ranks. Splitting
the echelon pattern at r leaves two independent echelon patterns and
a rectangle of unconstrained coefficients in the upper right.
Invariance under the unipotent radical removes that rectangle from
the summand, leaving its cardinality as the multiplicity.
-/

noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents
open NumberField Matrix
open RamanujanSelberg (G Ad Pl Unif KO uni blk finitePlaceEmbedding hecke blockScalarDiagonal q)
open JointCenter.System (blocksOver blocksOver_val blocksOver_mul blocksOver_inv map_blocksOver)
open KTypes (Space)
open Residue (Slots)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

namespace BlockHecke
variable {n r s : ℕ} {F k : Type} [Field F] {R : Subring F}

private def shear (τ : k → R) {J : Finset (Fin n)} (a : Slots J → k) :
    Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
  if h : i ∈ J ∧ j ∉ J ∧ i < j then τ (a ⟨(i,j),h⟩) else 0

private theorem square (τ : k → R) {J : Finset (Fin n)} (a : Slots J → k) :
    shear τ a * shear τ a = 0 := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t ∈ J <;> simp [shear,ht]

private def lift (τ : k → R) {J : Finset (Fin n)} (a : Slots J → k) : GL (Fin n) R :=
  ⟨1 + shear τ a, 1 - shear τ a,
    by rw [mul_sub,mul_one,add_mul,one_mul,square,add_zero,add_sub_cancel_right],
    by rw [sub_mul,one_mul,mul_add,mul_one,square,add_zero,add_sub_cancel_right]⟩

private def rep (τ : k → R) (z : Fˣ) {J : Finset (Fin n)} (a : Slots J → k) : GL (Fin n) F :=
  Lattice.inc R (lift τ a) * Lattice.d J z

private theorem rep_val (τ : k → R) (z : Fˣ) {J : Finset (Fin n)} (a : Slots J → k)
    (i j : Fin n) :
    (rep τ z a).val i j = ((↑((1 + shear τ a) i j) : F) *
      if j ∈ J then z.val else 1) := by
  rw [rep,Units.val_mul]
  exact Matrix.mul_diagonal (fun j => if j ∈ J then z.val else 1) _ i j

private theorem plane [Field k] {ρ : R →+* k} {τ : k → R} (hτ : Function.RightInverse τ ρ)
    {J : Finset (Fin n)} (a : Slots J → k) :
    Lattice.plane J (GeneralLinearGroup.map ρ (lift τ a)) = Residue.graph a := by
  ext x
  rw [Lattice.mem, Residue.mem_graph, ← map_inv]
  let Y : Matrix (Fin n) (Fin n) k := Matrix.of (Residue.entry a)
  have he (i j : Fin n) : ρ (shear τ a i j) = Residue.entry a i j := by
    simp only [shear,Matrix.of_apply,Residue.entry]
    split
    · exact hτ _
    · exact map_zero _
  have hy : (GeneralLinearGroup.map ρ (lift τ a)⁻¹).val = 1 - Y := by
    ext i j
    change ρ ((1 - shear τ a) i j) = _
    rw [Matrix.sub_apply,map_sub,he]
    simp [Y,Matrix.one_apply]
  rw [hy, Matrix.sub_mulVec,Matrix.one_mulVec]
  simp only [Pi.sub_apply,sub_eq_zero]
  rfl

private theorem first_card {i : ℕ} (hi : i ≤ n) :
    (Finset.univ.filter fun j : Fin n => j.val < i).card = i := by
  rcases hi.eq_or_lt with rfl|h
  · simp
  · have e : (Finset.univ.filter fun j : Fin n => j.val < i) = Finset.Iio (⟨i,h⟩ : Fin n) := by
      ext j
      rw [Finset.mem_filter,Finset.mem_Iio,and_iff_right (Finset.mem_univ _)]
      rfl
    rw [e,Fin.card_Iio]

private theorem expansion [Field k] [Fintype k] {z : Fˣ} (hz : z.val ∈ R) {ρ : R →+* k}
    (test : ∀ a : R, z⁻¹.val * (a : F) ∈ R ↔ ρ a = 0)
    {τ : k → R} (hτ : Function.RightInverse τ ρ)
    {i : ℕ} (hi : i ≤ n) (f : GL (Fin n) F → ℂ)
    (hf : ∀ x ∈ Lattice.compact R n, ∀ y, f (y * x) = f y)
    (hfin : (MulAction.orbit (Lattice.compact R n)
      (QuotientGroup.mk (blockScalarDiagonal (n:=n) i z) : _ ⧸ Lattice.compact R n)).Finite) :
    ∑ b ∈ hfin.toFinset, f b.out =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard i, ∑ a : Slots J → k, f (rep τ z a) := by
  let I := Finset.univ.filter fun j : Fin n => j.val < i
  have hc : I.card = i := first_card hi
  have he : blockScalarDiagonal (n := n) i z = Lattice.d I z := by
    apply Units.ext
    change Matrix.diagonal (fun j : Fin n => if j.val < i then z.val else 1) =
      Matrix.diagonal (fun j : Fin n => if j ∈ I then z.val else 1)
    simp [I]
  have rank : Module.finrank k (Lattice.coord I k) = n-i := by
    have e : Lattice.coord I k = Residue.graph (J := I) (fun _ => (0 : k)) := by
      ext x
      rw [Residue.mem_graph]
      change (∀ i ∈ I, x i = 0) ↔ _
      simp [Residue.entry]
    rw [e,Residue.graph_rank,hc]
  obtain ⟨U,hinj,hr,ha⟩ := Lattice.classify hz test I
  have mem (b) : b ∈ hfin.toFinset ↔ b ∈ Lattice.orbit R I z := by
    rw [Set.Finite.mem_toFinset,he]; rfl
  have locate (J : Finset (Fin n)) (hJ : J.card = i) (a : Slots J → k) :
      Lattice.point J z (lift τ a) ∈ Lattice.orbit R I z ∧
        U (Lattice.point J z (lift τ a)) = Residue.graph a :=
    (ha J (hc.trans hJ.symm) (lift τ a)).imp_right fun e => e.trans (plane hτ a)
  symm
  rw [Finset.sum_sigma' (σ := fun J : Finset (Fin n) => Slots J → k)]
  refine Finset.sum_bij (fun p _ => Lattice.point p.1 z (lift τ p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨J,a⟩ h
    exact (mem _).mpr (locate J (Finset.mem_powersetCard_univ.mp (Finset.mem_sigma.mp h).1) a).1
  · rintro ⟨J,a⟩ h ⟨L,b⟩ h' e
    have eq := ((locate J (Finset.mem_powersetCard_univ.mp (Finset.mem_sigma.mp h).1) a).2.symm.trans
       (congrArg U e)).trans (locate L (Finset.mem_powersetCard_univ.mp (Finset.mem_sigma.mp h').1) b).2
    obtain rfl := Residue.graph_unique a b eq
    obtain rfl := Residue.graph_inj eq
    rfl
  · intro b hb
    have hb' := (mem b).mp hb
    obtain ⟨J,hJ,a,e⟩ := Residue.graph_onto hi (U b) ((hr _ hb').trans rank)
    obtain ⟨hg,hg'⟩ := locate J hJ a
    exact ⟨⟨J,a⟩,Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard_univ.mpr hJ,Finset.mem_univ _⟩,
      hinj hg hb' (hg'.trans e.symm)⟩
  · rintro ⟨J,a⟩ _
    let x := rep τ z a
    let b : _ ⧸ Lattice.compact R n := QuotientGroup.mk x
    have hm : x⁻¹ * b.out ∈ Lattice.compact R n := QuotientGroup.eq.mp (QuotientGroup.out_eq' b).symm
    have e := hf _ hm x
    rw [mul_inv_cancel_left] at e
    exact e.symm

/- Split the diagonal subsets. -/
private def join (J : Finset (Fin r)) (T : Finset (Fin s)) : Finset (Fin (r+s)) :=
  (J.disjSum T).map finSumFinEquiv.toEmbedding

private theorem card_join (J : Finset (Fin r)) (T : Finset (Fin s)) :
    (join J T).card = J.card + T.card := by simp [join]

private theorem mem_left {J : Finset (Fin r)} {T : Finset (Fin s)} {i : Fin r} :
    i.castAdd s ∈ join J T ↔ i ∈ J := by
  change finSumFinEquiv (Sum.inl i) ∈ (J.disjSum T).map finSumFinEquiv.toEmbedding ↔ i ∈ J
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply,Finset.inl_mem_disjSum]

private theorem mem_right {J : Finset (Fin r)} {T : Finset (Fin s)} {i : Fin s} :
    i.natAdd r ∈ join J T ↔ i ∈ T := by
  change finSumFinEquiv (Sum.inr i) ∈ (J.disjSum T).map finSumFinEquiv.toEmbedding ↔ i ∈ T
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply,Finset.inr_mem_disjSum]

private theorem sum_join (i : ℕ) (f : Finset (Fin (r+s)) → ℂ) :
    ∑ I ∈ (Finset.univ : Finset (Fin (r+s))).powersetCard i, f I =
    ∑ jk ∈ (Finset.HasAntidiagonal.antidiagonal i).filter (fun p => p.1 ≤ r ∧ p.2 ≤ s),
      ∑ J ∈ (Finset.univ : Finset (Fin r)).powersetCard jk.1,
        ∑ T ∈ (Finset.univ : Finset (Fin s)).powersetCard jk.2, f (join J T) := by
  symm
  simp_rw [← Finset.sum_product']
  rw [Finset.sum_sigma' (σ := fun _ => Finset (Fin r) × Finset (Fin s))]
  refine Finset.sum_bij (fun p _ => join p.2.1 p.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨j,k⟩,J,T⟩ h
    simp only [Finset.mem_sigma,Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal,Finset.mem_product,
      Finset.mem_powersetCard_univ] at h
    exact Finset.mem_powersetCard_univ.mpr (by rw [card_join,h.2.1,h.2.2,h.1.1])
  · rintro ⟨⟨j,k⟩,J,T⟩ h ⟨⟨l,m⟩,L,M⟩ h' e
    change join J T = join L M at e
    have ej : J = L := Finset.ext fun x => mem_left.symm.trans
      ((congrArg (x.castAdd s ∈ ·) e).to_iff.trans mem_left)
    have et : T = M := Finset.ext fun x => mem_right.symm.trans
      ((congrArg (x.natAdd r ∈ ·) e).to_iff.trans mem_right)
    subst L M
    simp only [Finset.mem_sigma,Finset.mem_product,Finset.mem_powersetCard_univ] at h h'
    rw [← h.2.1,← h.2.2,← h'.2.1,← h'.2.2]
  · intro I h
    let P := I.map (finSumFinEquiv (m:=r) (n:=s)).symm.toEmbedding
    have e : join P.toLeft P.toRight = I := by
      rw [join,Finset.toLeft_disjSum_toRight]
      ext x
      simp only [P,Finset.mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
    refine ⟨⟨(P.toLeft.card,P.toRight.card),P.toLeft,P.toRight⟩,?_,e⟩
    simp only [Finset.mem_sigma,Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal,Finset.mem_product,
      Finset.mem_powersetCard_univ]
    refine ⟨⟨?_,by simpa using Finset.card_le_univ P.toLeft,by simpa using Finset.card_le_univ P.toRight⟩,
      trivial,trivial⟩
    rw [← card_join,e,Finset.mem_powersetCard_univ.mp h]

/- The free positions of the large pattern split into two triangles
and a rectangle. -/
private abbrev Box (J : Finset (Fin r)) (T : Finset (Fin s)) := (↥J × ↥(Tᶜ))

private def left (J : Finset (Fin r)) (T : Finset (Fin s)) (p : Slots J) : Slots (join J T) :=
  ⟨(p.val.1.castAdd s,p.val.2.castAdd s),mem_left.mpr p.property.1,
    fun h => p.property.2.1 (mem_left.mp h),p.property.2.2⟩

private def right (J : Finset (Fin r)) (T : Finset (Fin s)) (p : Slots T) : Slots (join J T) :=
  ⟨(p.val.1.natAdd r,p.val.2.natAdd r),mem_right.mpr p.property.1,
    fun h => p.property.2.1 (mem_right.mp h),Nat.add_lt_add_left p.property.2.2 r⟩

private def cross (J : Finset (Fin r)) (T : Finset (Fin s)) (p : Box J T) : Slots (join J T) :=
  ⟨(p.1.val.castAdd s,p.2.val.natAdd r),mem_left.mpr p.1.property,
    fun h => Finset.mem_compl.mp p.2.property (mem_right.mp h),Nat.lt_of_lt_of_le p.1.val.isLt (Nat.le_add_right _ _)⟩

private def slotEquiv (J : Finset (Fin r)) (T : Finset (Fin s)) :
    (Slots J ⊕ Slots T ⊕ Box J T) ≃ Slots (join J T) := by
  refine Equiv.ofBijective (Sum.elim (left J T) (Sum.elim (right J T) (cross J T))) ⟨?_,?_⟩
  · rintro (a|b|c) (x|y|z) e <;>
      simp only [Sum.elim_inl,Sum.elim_inr,left,right,cross,Subtype.mk.injEq,Prod.mk.injEq,
        Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at e ⊢
    · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · omega
    · omega
    · omega
    · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · omega
    · omega
    · omega
    · exact Prod.ext (Subtype.ext (Fin.ext (by omega))) (Subtype.ext (Fin.ext (by omega)))
  · rintro ⟨⟨i,j⟩,hi,hj,hij⟩
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> cases j <;>
      simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,mem_left,mem_right,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at hi hj hij
    · exact ⟨Sum.inl ⟨(_, _),hi,hj,hij⟩,rfl⟩
    · exact ⟨Sum.inr (Sum.inr (⟨_,hi⟩,⟨_,Finset.mem_compl.mpr hj⟩)),rfl⟩
    · omega
    · exact ⟨Sum.inr (Sum.inl ⟨(_, _),hi,hj,Nat.lt_of_add_lt_add_left hij⟩),rfl⟩

private theorem sum_slots [Fintype k] (J : Finset (Fin r)) (T : Finset (Fin s))
    (f : (Slots J → k) → (Slots T → k) → ℂ) :
    (∑ a : Slots (join J T) → k, f (a ∘ left J T) (a ∘ right J T)) =
      (Fintype.card k : ℂ) ^ (J.card * (s - T.card)) * ∑ b : Slots J → k, ∑ c : Slots T → k, f b c := by
  let e : (Slots (join J T) → k) ≃ (Slots J → k) × (Slots T → k) × (Box J T → k) :=
    ((Equiv.arrowCongr (slotEquiv J T).symm (Equiv.refl k)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))
  refine (Fintype.sum_equiv e _ (fun p => f p.1 p.2.1) (fun _ => rfl)).trans ?_
  have hc : Fintype.card (Box J T → k) = Fintype.card k ^ (J.card * (s - T.card)) := by
    simp [Box]
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,hc,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow,smul_eq_mul,Finset.mul_sum]

/- The diagonal blocks of a representative use the same lift in the
two smaller ranks. The lower left block is zero. -/
private theorem rep_left (τ : k → R) (z : Fˣ) {J : Finset (Fin r)} {T : Finset (Fin s)}
    (a : Slots (join J T) → k) (i j : Fin r) :
    (rep τ z a).val (i.castAdd s) (j.castAdd s) =
      (rep τ z (a ∘ left J T)).val i j := by
  rw [rep_val,rep_val]
  have hx : shear τ a (i.castAdd s) (j.castAdd s) = shear τ (a ∘ left J T) i j := by
    simp only [shear,Matrix.of_apply]
    split_ifs with h h' h'
    · rfl
    · exact (h' ⟨mem_left.mp h.1,fun h' => h.2.1 (mem_left.mpr h'),h.2.2⟩).elim
    · exact (h ⟨mem_left.mpr h'.1,fun h => h'.2.1 (mem_left.mp h),h'.2.2⟩).elim
    · rfl
  simp only [Matrix.add_apply,hx,Matrix.one_apply,(Fin.castAdd_injective r s).eq_iff,mem_left]

private theorem rep_right (τ : k → R) (z : Fˣ) {J : Finset (Fin r)} {T : Finset (Fin s)}
    (a : Slots (join J T) → k) (i j : Fin s) :
    (rep τ z a).val (i.natAdd r) (j.natAdd r) =
      (rep τ z (a ∘ right J T)).val i j := by
  rw [rep_val,rep_val]
  have hx : shear τ a (i.natAdd r) (j.natAdd r) = shear τ (a ∘ right J T) i j := by
    simp only [shear,Matrix.of_apply]
    split_ifs with h h' h'
    · rfl
    · exact (h' ⟨mem_right.mp h.1,fun h' => h.2.1 (mem_right.mpr h'),
        (Fin.natAdd_lt_natAdd_iff r).mp h.2.2⟩).elim
    · exact (h ⟨mem_right.mpr h'.1,fun h => h'.2.1 (mem_right.mp h),
        (Fin.natAdd_lt_natAdd_iff r).mpr h'.2.2⟩).elim
    · rfl
  simp only [Matrix.add_apply,hx,Matrix.one_apply,(Fin.natAdd_injective s r).eq_iff,mem_right]

private theorem rep_zero (τ : k → R) (z : Fˣ) {J : Finset (Fin r)} {T : Finset (Fin s)}
    (a : Slots (join J T) → k) (i : Fin s) (j : Fin r) :
    (rep τ z a).val (i.natAdd r) (j.castAdd s) = 0 := by
  have h : j.castAdd s < i.natAdd r := Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)
  rw [rep_val]
  simp [h.ne',shear,not_lt.mpr h.le]

private def upper {S : Type} [CommRing S] (a : GL (Fin r) S) (b : GL (Fin s) S)
    (x : Matrix (Fin r) (Fin s) S) : Matrix (Fin (r+s)) (Fin (r+s)) S :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks a.val x 0 b.val)

private theorem rep_upper (τ : k → R) (z : Fˣ) {J : Finset (Fin r)} {T : Finset (Fin s)}
    (a : Slots (join J T) → k) :
    ∃ X, (rep τ z a).val = upper (rep τ z (a ∘ left J T)) (rep τ z (a ∘ right J T)) X := by
  refine ⟨(rep τ z a).val.submatrix (Fin.castAdd s) (Fin.natAdd r),?_⟩
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rw [upper, Matrix.reindex_apply, Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases i <;> cases j
  · exact rep_left _ _ _ _ _
  · rfl
  · exact rep_zero _ _ _ _ _
  · exact rep_right _ _ _ _ _

variable {v : Pl ℚ}
local notation "L" => v.adicCompletion ℚ

private theorem upper_emb {h : GL (Fin (r+s)) L} {a : GL (Fin r) L} {b : GL (Fin s) L}
    {X : Matrix (Fin r) (Fin s) L} (e : h.val = upper a b X) :
    (finitePlaceEmbedding v h).val = upper (finitePlaceEmbedding v a) (finitePlaceEmbedding v b)
      (X.map (fun x => ((0 : InfiniteAdeleRing ℚ), singleEntry v x))) := by
  let ι : L → Ad ℚ := fun x => (0,singleEntry v x)
  change 1 + (h.val - 1).map ι =
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 + (a.val - 1).map ι) (X.map ι) 0 (1 + (b.val - 1).map ι))
  have hz : ι 0 = 0 := Prod.ext rfl (map_zero _)
  rw [e,upper]
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.add_apply,Matrix.map_apply,
    Matrix.sub_apply,Equiv.symm_apply_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]
  cases i <;> cases j <;> simp [hz,Matrix.one_apply]

theorem emb_blocks (v : Pl ℚ) (a : GL (Fin r) (v.adicCompletion ℚ))
    (b : GL (Fin s) (v.adicCompletion ℚ)) :
    finitePlaceEmbedding v (blocksOver a b) =
      blocksOver (finitePlaceEmbedding v a) (finitePlaceEmbedding v b) := by
  apply Units.ext
  rw [upper_emb (show (blocksOver a b).val = upper a b 0 from rfl)]
  have eq : (0 : Matrix (Fin r) (Fin s) (v.adicCompletion ℚ)).map
      (fun x => ((0 : InfiniteAdeleRing ℚ), singleEntry v x)) = 0 := by
    apply Matrix.ext
    intro i j
    exact Prod.ext rfl (map_zero _)
  rw [eq]
  rfl

private theorem upper_one (X : Matrix (Fin r) (Fin s) (Ad ℚ)) :
    ∃ x : Domain (r+s) r, (uni x).val = upper 1 1 X := by
  let f : Domain (r+s) r := fun p =>
    X ⟨p.val.1.val,p.property.1⟩ ⟨p.val.2.val-r,by have := p.property.2; omega⟩
  refine ⟨f,?_⟩
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rw [upper,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  change (1 + blk f) _ _ = _
  simp only [Matrix.add_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]
  cases i <;> cases j <;> simp [blk,Matrix.one_apply,f]

private theorem drop (a : G ℚ r) (b : G ℚ s) {g : Space (r+s)}
    (hu : ∀ (x : Domain (r+s) r) y, g (uni x * y) = g y)
    {h : G ℚ (r+s)} {m : G ℚ r} {n : G ℚ s}
    {X : Matrix (Fin r) (Fin s) (Ad ℚ)} (he : h.val = upper m n X) :
    g (blocksOver a b * h) = g (blocksOver (a*m) (b*n)) := by
  obtain ⟨u,hu'⟩ := upper_one (a.val * X * (b*n)⁻¹.val)
  have eq : blocksOver a b * h = uni u * blocksOver (a*m) (b*n) := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,he,hu']
    let e : Fin r ⊕ Fin s ≃ Fin (r+s) := finSumFinEquiv
    let E := Matrix.reindexRingEquiv (Ad ℚ) e
    change E (Matrix.fromBlocks a.val 0 0 b.val) * E (Matrix.fromBlocks m.val X 0 n.val) =
      E (Matrix.fromBlocks 1 (a.val * X * (b*n)⁻¹.val) 0 1) *
        E (Matrix.fromBlocks (a*m).val 0 0 (b*n).val)
    rw [← map_mul,← map_mul,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,one_mul,
      Matrix.mul_assoc (a.val * X),Units.inv_mul,Matrix.mul_one]
    rfl
  rw [eq,hu]

theorem compact_blocks {a : GL (Fin r) L} {b : GL (Fin s) L} (ha : a ∈ KO v r)
    (hb : b ∈ KO v s) : blocksOver a b ∈ KO v (r+s) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨blocksOver x y,map_blocksOver _ x y⟩

theorem fixed_left {g : Space (r+s)} (hf : KTypes.Fixed v g) (b : G ℚ s) :
    KTypes.Fixed v (fun a : G ℚ r => g (blocksOver a b)) := by
  intro h hh
  funext a
  have e := congrFun (hf _ (compact_blocks hh ((KO v s).one_mem))) (blocksOver a b)
  change g (blocksOver a b * finitePlaceEmbedding v (blocksOver h 1)) = _ at e
  rw [emb_blocks,← blocksOver_mul,map_one,mul_one] at e
  exact e

theorem fixed_right {g : Space (r+s)} (hf : KTypes.Fixed v g) (a : G ℚ r) :
    KTypes.Fixed v (fun b : G ℚ s => g (blocksOver a b)) := by
  intro h hh
  funext b
  have e := congrFun (hf _ (compact_blocks ((KO v r).one_mem) hh)) (blocksOver a b)
  change g (blocksOver a b * finitePlaceEmbedding v (blocksOver 1 h)) = _ at e
  rw [emb_blocks,← blocksOver_mul,map_one,mul_one] at e
  exact e

private theorem fixed_after {g : Space (r+s)} (hf : KTypes.Fixed v g) (b : G ℚ s)
    (w : GL (Fin s) L) :
    KTypes.Fixed v (fun x : G ℚ r => hecke v w (fun y => g (blocksOver x y)) b) := by
  intro h hh
  funext x
  have e : (fun y => g (blocksOver (x * finitePlaceEmbedding v h) y)) =
      (fun y : G ℚ s => g (blocksOver x y)) := funext fun y => congrFun (fixed_left hf y h hh) x
  exact congrArg (fun f => hecke v w f b) e

private abbrev ringOf (v : Pl ℚ) := (v.adicCompletionIntegers ℚ).toSubring
local notation "O" => ringOf v

private theorem expand [Field k] [Fintype k] {z : Lˣ} (hz : z.val ∈ O) {ρ : O →+* k}
    (test : ∀ a : O, z⁻¹.val * (a : L) ∈ O ↔ ρ a = 0)
    {τ : k → O} (hτ : Function.RightInverse τ ρ)
    {g : Space n} (hf : KTypes.Fixed v g) (x : G ℚ n) {i : ℕ} (hi : i ≤ n) :
    hecke v (blockScalarDiagonal i z) g x =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        ∑ a : Slots J → k, g (x * finitePlaceEmbedding v (rep τ z a)) := by
  rw [hecke_sum,Finset.sum_apply]
  refine expansion hz test hτ hi (fun y => g (x * finitePlaceEmbedding v y)) ?_ _
  intro y hy a
  rw [map_mul,← mul_assoc]
  exact congrFun (hf y hy) _

private theorem double [Field k] [Fintype k] {z : Lˣ} (hz : z.val ∈ O) {ρ : O →+* k}
    (test : ∀ a : O, z⁻¹.val * (a : L) ∈ O ↔ ρ a = 0)
    {τ : k → O} (hτ : Function.RightInverse τ ρ)
    {g : Space (r+s)} (hf : KTypes.Fixed v g) (a : G ℚ r) (b : G ℚ s)
    {j l : ℕ} (hj : j ≤ r) (hl : l ≤ s) :
    hecke v (blockScalarDiagonal j z)
      (fun x => hecke v (blockScalarDiagonal l z) (fun y => g (blocksOver x y)) b) a =
      ∑ J ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
        ∑ T ∈ (Finset.univ : Finset (Fin s)).powersetCard l,
          ∑ c : Slots J → k, ∑ d : Slots T → k,
            g (blocksOver (a * finitePlaceEmbedding v (rep τ z c))
              (b * finitePlaceEmbedding v (rep τ z d))) := by
  rw [expand hz test hτ (fixed_after hf b _) a hj]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s)).powersetCard l)]
  exact Finset.sum_congr rfl fun c _ => expand hz test hτ (fixed_right hf _) b hl

end BlockHecke

open BlockHecke

/-- Restrict the minuscule operator to the two-block diagonal Levi.
Each pair of smaller operators contributes with the cardinality of
the free rectangle of residue entries above the second block. -/
theorem block_hecke {r s : ℕ} [NeZero r] [NeZero s] {v : Pl ℚ}
    {z : (v.adicCompletion ℚ)ˣ} (hz : Unif v z) {g : Space (r+s)}
    (hf : KTypes.Fixed v g) (hu : ∀ (x : Domain (r+s) r) y, g (uni x * y) = g y)
    (a : G ℚ r) (b : G ℚ s) (i : ℕ) (hi : i ≤ r+s) :
    hecke v (blockScalarDiagonal i z) g (blocksOver a b) =
    ∑ jk ∈ (Finset.HasAntidiagonal.antidiagonal i).filter (fun p => p.1 ≤ r ∧ p.2 ≤ s),
      (q v : ℂ) ^ (jk.1 * (s - jk.2)) * hecke v (blockScalarDiagonal jk.1 z)
        (fun x => hecke v (blockScalarDiagonal jk.2 z) (fun y => g (blocksOver x y)) b) a := by
  obtain ⟨hz',k,hk,hfin,ρ,hq,hr,test⟩ := Lattice.residueMap hz
  obtain ⟨τ,hτ⟩ := hr.hasRightInverse
  have hq' : (q v : ℂ) = (Fintype.card k : ℂ) := by rw [q,hq]; norm_cast
  rw [expand hz' test hτ hf _ hi,sum_join]
  refine Finset.sum_congr rfl fun jk hjk => ?_
  obtain ⟨hj,hl⟩ := (Finset.mem_filter.mp hjk).2
  rw [double hz' test hτ hf a b hj hl,hq',Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [← Finset.mem_powersetCard_univ.mp hJ,← Finset.mem_powersetCard_univ.mp hT,
    ← sum_slots]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨X,hX⟩ := rep_upper τ z c
  exact BlockHecke.drop a b hu (upper_emb hX)

end GlnChallenge.Draft.Rational.Constituents
end

#print axioms GlnChallenge.Draft.Rational.Constituents.block_hecke
