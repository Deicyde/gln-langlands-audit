module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# Schubert cells in the residue Grassmannian

For a subspace of functions on `Fin n`, take as pivots the highest nonzero
indices of its nonzero vectors. The complement J is intrinsic. Normalize
each pivot column and successively eliminate the lower pivots. Its only
free coefficients are then at (i,j) with i ∈ J, j ∉ J and i < j.
Conversely every such array gives a subspace, with uniqueness of the
array and the predicted cardinality over a finite field.

`enumerate` transfers this count to any orbit with an injective map to
the Grassmannian and a representative for each reduced array.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Residue
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {J : Finset (Fin n)} {k : Type} [Field k]

/-- The entries above the diagonal connecting the pivot columns to rows
without a pivot. -/
abbrev Slots (J : Finset (Fin n)) := {p : Fin n × Fin n // p.1 ∈ J ∧ p.2 ∉ J ∧ p.1 < p.2}

def entry (a : Slots J → k) (i j : Fin n) : k :=
  if h : i ∈ J ∧ j ∉ J ∧ i < j then a ⟨(i,j),h⟩ else 0

def graph (a : Slots J → k) : Submodule k (Fin n → k) where
  carrier := {x | ∀ i ∈ J, x i = ∑ j, entry a i j * x j}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hx i hi,hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp only [Pi.smul_apply,smul_eq_mul,hx i hi,Finset.mul_sum,mul_left_comm c]

lemma mem_graph (a : Slots J → k) (x : Fin n → k) :
    x ∈ graph a ↔ ∀ i ∈ J, x i = ∑ j, entry a i j * x j := Iff.rfl

/-- Inserting the pivot entries in the free coordinates. -/
def column (a : Slots J → k) (j i : Fin n) : k :=
  if i ∈ J then entry a i j else if i = j then 1 else 0

lemma sum_congr_nonpivot (a : Slots J → k) (x y : Fin n → k)
    (h : ∀ j ∉ J, x j = y j) (i : Fin n) :
    ∑ j, entry a i j * x j = ∑ j, entry a i j * y j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J
  · simp [entry,hj]
  · rw [h _ hj]

lemma column_sum (a : Slots J → k) (i j : Fin n) :
    ∑ r, entry a i r * column a j r = entry a i j := by
  rw [sum_congr_nonpivot a _ (fun r => if r = j then 1 else 0)
    (fun r hr => by simp [column,hr])]
  simp

lemma column_mem (a : Slots J → k) (j : Fin n) : column a j ∈ graph a := by
  intro i hi
  rw [column_sum]
  simp [column,hi]

lemma graph_rank (a : Slots J → k) :
    Module.finrank k (graph a) = n - J.card := by
  let L : graph a →ₗ[k] (↥(Jᶜ) → k) :=
    { toFun := fun x i => x.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective L := by
    intro x y h
    have he (j) (hj : j ∉ J) : x.val j = y.val j :=
      congrFun h ⟨j,Finset.mem_compl.mpr hj⟩
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · rw [(mem_graph _ _).mp x.property i hi,(mem_graph _ _).mp y.property i hi]
      exact sum_congr_nonpivot a _ _ he i
    · exact he _ hi
  have hsur : Function.Surjective L := by
    intro u
    let z (j : Fin n) := if h : j ∈ Jᶜ then u ⟨j,h⟩ else 0
    let x (i : Fin n) := if i ∈ J then ∑ j, entry a i j * z j else z i
    have hx (j) (hj : j ∉ J) : x j = z j := by simp [x,hj]
    have hm : x ∈ graph a := by
      intro i hi
      rw [sum_congr_nonpivot a x z hx]
      simp [x,hi]
    refine ⟨⟨x,hm⟩,funext fun i => ?_⟩
    change x i.val = u i
    rw [hx _ (Finset.mem_compl.mp i.property)]
    simp only [z,dite_eq_left i.property]
  rw [(LinearEquiv.ofBijective L ⟨hinj,hsur⟩).finrank_eq,
    Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]

/-- A row belongs to the complementary pattern if vanishing on all higher
coordinates forces it to vanish as well. -/
def pattern (U : Submodule k (Fin n → k)) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ x ∈ U, (∀ j, i < j → x j = 0) → x i = 0

lemma mem_pattern (U : Submodule k (Fin n → k)) (i : Fin n) :
    i ∈ pattern U ↔ ∀ x ∈ U, (∀ j, i < j → x j = 0) → x i = 0 := by
  simp [pattern]

lemma graph_pattern (a : Slots J → k) : pattern (graph a) = J := by
  ext i
  rw [mem_pattern]
  constructor
  · intro h
    by_contra hi
    have he := h (column a i) (column_mem a i) (fun j hj => by
      simp [column,entry,hj.ne',not_lt.mpr hj.le])
    simp [column,hi] at he
  · intro hi x hx hz
    rw [(mem_graph _ _).mp hx i hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : i < j
    · simp [hz _ h]
    · simp [entry,h]

lemma graph_unique {T : Finset (Fin n)} (a : Slots J → k) (b : Slots T → k)
    (h : graph a = graph b) : J = T :=
  (graph_pattern a).symm.trans ((congrArg pattern h).trans (graph_pattern b))

lemma graph_inj : Function.Injective (graph (k := k) (J := J)) := by
  intro a b hab
  funext p
  obtain ⟨⟨i,j⟩,hi,hj,hij⟩ := p
  have hm : column a j ∈ graph b := hab ▸ column_mem a j
  have he := (mem_graph _ _).mp hm i hi
  rw [sum_congr_nonpivot b _ (column b j) (fun r hr => by simp [column,hr]),
    column_sum] at he
  simpa [column,hi,entry,hj,hij] using he

/-- Eliminate lower pivot coordinates by induction. Each pivot column
has a 1 on its diagonal, is zero at the other pivot rows and above its
last nonzero index vanishes identically. -/
private theorem pivot_column (U : Submodule k (Fin n → k)) (j : Fin n) (hj : j ∉ pattern U) :
    ∃ x ∈ U, (∀ i, j < i → x i = 0) ∧
      ∀ i ∉ pattern U, x i = if i = j then 1 else 0 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [mem_pattern] at hj
    push Not at hj
    obtain ⟨x,hx,hz,hj⟩ := hj
    let B := Finset.univ.filter fun r => r < j ∧ r ∉ pattern U
    have ex (r : Fin n) : ∃ b ∈ U, (∀ i, j < i → b i = 0) ∧
        (∀ i ∉ pattern U, r ∈ B → b i = if i = r then 1 else 0) := by
      by_cases hr : r ∈ B
      · obtain ⟨hr',hm⟩ := (Finset.mem_filter.mp hr).2
        obtain ⟨b,hb,hb',hbm⟩ := ih r hr' hm
        exact ⟨b,hb,fun i hi => hb' i (hr'.trans hi), fun i h _ => hbm i h⟩
      · exact ⟨0,U.zero_mem,fun _ _ => rfl,fun _ _ h => (hr h).elim⟩
    let b := fun r => (ex r).choose
    let y := x - ∑ r ∈ B, x r • b r
    have hy : y ∈ U := U.sub_mem hx (U.sum_mem fun r _ => U.smul_mem _ (ex r).choose_spec.1)
    refine ⟨(x j)⁻¹ • y,U.smul_mem _ hy,?_,?_⟩
    · intro i hi
      have he (r) : b r i = 0 := (ex r).choose_spec.2.1 i hi
      simp only [y,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul,hz i hi,he,
        mul_zero,Finset.sum_const_zero,sub_zero]
    intro i hi
    have he (r) (hr : r ∈ B) : x r * b r i = x r * (if i = r then 1 else 0) :=
      congrArg (x r * ·) ((ex r).choose_spec.2.2 i hi hr)
    simp only [y,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul,
      Finset.sum_congr (s₁ := B) rfl he]
    rcases lt_trichotomy i j with h|h|h
    · have hm : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hi⟩
      simp [mul_ite,hm,h.ne]
    · subst i
      have hm : j ∉ B := by simp [B]
      simp [mul_ite,hm,hj]
    · have hm : i ∉ B := by simp [B,not_lt.mpr h.le]
      simp [mul_ite,hm,h.ne',hz _ h]

private lemma eq_pivots (U : Submodule k (Fin n → k)) {x y : Fin n → k} (hx : x ∈ U)
    (hy : y ∈ U) (he : ∀ i ∉ pattern U, x i = y i) : x = y := by
  have hz : ∀ i, (x-y) i = 0 := by
    intro i
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      by_cases hi : i ∈ pattern U
      · exact (mem_pattern _ _).mp hi _ (U.sub_mem hx hy) ih
      · exact sub_eq_zero.mpr (he _ hi)
  exact funext fun i => sub_eq_zero.mp (hz i)

/-- Every subspace admits a reduced column-echelon presentation with
its own intrinsic pivot set. -/
theorem graph_exists (U : Submodule k (Fin n → k)) :
    ∃ a : Slots (pattern U) → k, U = graph a := by
  let J := pattern U
  have ex (j : Fin n) : ∃ b ∈ U, (∀ i, j < i → b i = 0) ∧
      (∀ i ∉ J, b i = if i = j then 1 else 0) ∧ (j ∈ J → b = 0) := by
    by_cases hj : j ∈ J
    · refine ⟨0,U.zero_mem,fun _ _ => rfl,?_,fun _ => rfl⟩
      intro i hi
      have e : i ≠ j := by rintro rfl; contradiction
      simp [e]
    · obtain ⟨b,hb,h₁,h₂⟩ := pivot_column U j hj
      exact ⟨b,hb,h₁,h₂,fun h => (hj h).elim⟩
  let b := fun j => (ex j).choose
  let a : Slots J → k := fun p => b p.val.2 p.val.1
  have he (i : Fin n) (hi : i ∈ J) (j : Fin n) : entry a i j = b j i := by
    by_cases hj : j ∈ J
    · have hz : b j = 0 := (ex j).choose_spec.2.2.2 hj
      simp [entry,hj,hz]
    by_cases h : i < j
    · simp [entry,hi,hj,h,a]
    have h' : j < i := lt_of_le_of_ne (not_lt.mp h) (by rintro rfl; contradiction)
    have hz : b j i = 0 := (ex j).choose_spec.2.1 i h'
    simp [entry,h,hz]
  refine ⟨a,?_⟩
  ext x
  let y := ∑ j, x j • b j
  have hy : y ∈ U := U.sum_mem fun j _ => U.smul_mem _ (ex j).choose_spec.1
  have h₁ (i) (hi : i ∉ J) : y i = x i := by
    have hb (j) : b j i = if i = j then 1 else 0 := (ex j).choose_spec.2.2.1 i hi
    simp [y,hb,mul_ite]
  have h₂ (i) (hi : i ∈ J) : y i = ∑ j, entry a i j * x j := by
    simp only [y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he i hi,mul_comm]
  constructor
  · intro hx
    have e := eq_pivots U hy hx h₁
    exact fun i hi => (congrFun e i).symm.trans (h₂ i hi)
  · intro hx
    have e : y = x := by
      funext i
      by_cases hi : i ∈ J
      · exact (h₂ i hi).trans (((mem_graph _ _).mp hx) i hi).symm
      · exact h₁ i hi
    rwa [← e]

lemma graph_onto {i : ℕ} (hi : i ≤ n) (U : Submodule k (Fin n → k))
    (h : Module.finrank k U = n-i) :
    ∃ (J : Finset (Fin n)) (_ : J.card = i) (a : Slots J → k), U = graph a := by
  obtain ⟨a,ha⟩ := graph_exists U
  refine ⟨pattern U,?_,a,ha⟩
  have hc := Finset.card_le_univ (pattern U)
  rw [Fintype.card_fin] at hc
  have he := (congrArg (fun S : Submodule k (Fin n → k) => Module.finrank k S) ha).trans (graph_rank a)
  change Module.finrank k U = _ at he
  omega

lemma slots_card (J : Finset (Fin n)) :
    Fintype.card (Slots J) = ∑ i ∈ J, ∑ j ∈ Jᶜ, if i < j then 1 else 0 := by
  unfold Slots
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ∈ J ∧ p.2 ∉ J ∧ p.1 < p.2)) =
      (J ×ˢ Jᶜ).filter (fun p => p.1 < p.2) := by
    ext p; simp [and_assoc]
  rw [he,Finset.card_filter,Finset.sum_product]

/-- Count a set of points that injects into the Grassmannian and contains a
representative of every graph. No choice of coordinates enters the map
assigning the diagonal pattern to a point. -/
theorem enumerate [Fintype k] {α : Type} {i : ℕ} (hi : i ≤ n)
    (B₀ : Set α) (U : α → Submodule k (Fin n → k)) (inj : Set.InjOn U B₀)
    (rank : ∀ b ∈ B₀, Module.finrank k (U b) = n-i)
    (lift : ∀ J : Finset (Fin n), J.card = i → ∀ a : Slots J → k, ∃ b ∈ B₀, U b = graph a) :
    ∃ (B : Finset α) (t : α → Finset (Fin n)),
      (B : Set α) = B₀ ∧
      (∀ b ∈ B, (t b).card = i ∧ ∃ a : Slots (t b) → k, U b = graph a) ∧
      ∀ J : Finset (Fin n), J.card = i →
        (B.filter fun b => t b = J).card =
          Fintype.card k ^ (∑ i ∈ J, ∑ j ∈ Jᶜ, if i < j then 1 else 0) := by
  have hfin : B₀.Finite := by
    let F (p : Σ J : Finset (Fin n), Slots J → k) := graph p.2
    refine Set.Finite.of_injOn ?_ inj (Set.finite_range F)
    intro b _
    obtain ⟨a,ha⟩ := graph_exists (U b)
    exact ⟨⟨pattern (U b),a⟩,ha.symm⟩
  refine ⟨hfin.toFinset,fun b => pattern (U b),hfin.coe_toFinset,?_,?_⟩
  · intro b hb
    obtain ⟨J,hJ,a,ha⟩ := graph_onto hi (U b) (rank b (hfin.mem_toFinset.mp hb))
    refine ⟨?_,graph_exists _⟩
    simp only [ha,graph_pattern,hJ]
  intro J hJ
  let p (a : Slots J → k) := (lift J hJ a).choose
  have hp (a : Slots J → k) : p a ∈ B₀ := (lift J hJ a).choose_spec.1
  have hu (a : Slots J → k) : U (p a) = graph a := (lift J hJ a).choose_spec.2
  rw [← slots_card,← Fintype.card_fun,← Finset.card_univ]
  symm
  refine Finset.card_bij (fun a _ => p a) ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (hp a),by simp only [hu,graph_pattern]⟩
  · intro a _ b _ he
    exact graph_inj ((hu a).symm.trans ((congrArg U he).trans (hu b)))
  intro b hb
  obtain ⟨hb,he⟩ := Finset.mem_filter.mp hb
  have hg := graph_exists (U b)
  change pattern (U b) = J at he
  rw [he] at hg
  obtain ⟨a,ha⟩ := hg
  exact ⟨a,Finset.mem_univ _,inj (hp a) (hfin.mem_toFinset.mp hb) ((hu a).trans ha.symm)⟩


/-- All the normal form columns together, including the zero columns at
the complementary indices, span the graph. -/
lemma span_column (a : Slots J → k) : Submodule.span k (Set.range (column a)) = graph a := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (column_mem a))
  intro x hx
  have he : x = ∑ j, x j • column a j := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hi : i ∈ J
    · rw [(mem_graph _ _).mp hx i hi]
      simp only [column,hi,↓reduceIte,mul_comm]
    · simp [column,hi,mul_ite]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨j,rfl⟩)

lemma column_eq (a : Slots J → k) (j i : Fin n) :
    column a j i = (if i = j then if j ∈ J then 0 else 1 else 0) + entry a i j := by
  by_cases h : i = j
  · subst i; simp [column,entry]
  by_cases hi : i ∈ J <;> simp [column,h,hi,entry]

end GlnChallenge.Draft.Residue
end
end

#print axioms GlnChallenge.Draft.Residue.graph_onto
#print axioms GlnChallenge.Draft.Residue.enumerate
#print axioms GlnChallenge.Draft.Residue.span_column
