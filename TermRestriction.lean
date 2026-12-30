import SliceRank

/-!
# A nonvanishing adelic restriction with the same unramified equations

Choose a nonzero value of the constant term and factor its real argument
as a radical element, a pair of blocks, and an orthogonal matrix.
Radical invariance eliminates the first factor. Moving the last factor
and the finite component into the vector preserves regularity. At each
prime where the finite component is integral, its local part fixes a
spherical vector and the remaining translation commutes with the entire
local group.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents
open NumberField Matrix Matrix.GeneralLinearGroup Filter IsDedekindDomain
open AutomorphicRepresentation (Rep rt finiteAdelicInclusion)
open RamanujanSelberg (G Ad Pl uni capelli finitePlaceEmbedding KO emb hecke)
open KTypes (Space coord LocalGL compose)
open JointCenter.System (blocksOver blocksOver_val map_blocksOver parabolic levi_blocks)
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
variable {n r s : ℕ}
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "D" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))

namespace TermRestriction

private theorem integral (a : GL (Fin n) AF) :
    ∀ᶠ v : Pl ℚ in cofinite, coord v a ∈ KO v n := by
  have h : ∀ᶠ v : Pl ℚ in cofinite, ∀ i j : Fin n,
      a.val i j v ∈ v.adicCompletionIntegers ℚ ∧
      a⁻¹.val i j v ∈ v.adicCompletionIntegers ℚ :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (a.val i j).property.and (a⁻¹.val i j).property
  filter_upwards [h] with v hv
  apply (KTypes.integral_iff (v.adicCompletionIntegers ℚ).toSubring _).mpr
  intro i j
  rw [← map_inv]
  exact hv i j

private theorem spherical {φ : Space n} (v : Pl ℚ) {α : Multiset ℂ}
    (hs : SphericalAt φ v α) (k : GL (Fin n) ℝ) (a : GL (Fin n) AF) (ha : coord v a ∈ KO v n) :
    SphericalAt (rt (arch n k * finiteAdelicInclusion a) φ) v α := by
  let u := coord v a
  let b := a * (emb (singleEntry v) u)⁻¹
  have hb : coord v b = 1 := by
    unfold b
    rw [map_mul,map_inv,KTypes.coord_one,Function.update_self]
    exact mul_inv_cancel u
  let w := arch n k * finiteAdelicInclusion b
  have he : arch n k * finiteAdelicInclusion a = w * finitePlaceEmbedding v u := by
    unfold w
    rw [← singleEmb,mul_assoc,← map_mul]
    unfold b
    rw [inv_mul_cancel_right]
  have hc (g : LocalGL n v) : w * finitePlaceEmbedding v g = finitePlaceEmbedding v g * w := by
    unfold w
    rw [← singleEmb,mul_assoc,← map_mul,KTypes.commutes_away v b hb g,map_mul,
      ← mul_assoc,← CuspBound.comm_finite,mul_assoc]
  have hr (g : LocalGL n v) :
      rt (finitePlaceEmbedding v g) (rt w φ) = rt w (rt (finitePlaceEmbedding v g) φ) := by
    rw [compose,compose,hc]
  rw [he,← compose,hs.2.1 u ha]
  refine ⟨hs.1,fun k hk => by rw [hr,hs.2.1 _ hk],?_⟩
  intro ϖ hϖ i hi
  have h (g : LocalGL n v) : hecke v g (rt w φ) = rt w (hecke v g φ) := by
    change _ = KTypes.right w (hecke v g φ)
    rw [hecke_sum,hecke_sum,map_sum]
    exact Finset.sum_congr rfl fun t _ => hr t.out
  rw [h,hs.2.2 ϖ hϖ i hi]
  rfl

private theorem separated (γ : GL (Fin r) ℚ) (δ : GL (Fin s) ℚ) :
    ∀ i j : Fin (r+s), ¬(i.val < r ↔ j.val < r) → (blocksOver γ δ).val i j = 0 := by
  intro i j hij
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rw [blocksOver_val,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases i <;> cases j
  · simp at hij
  · rfl
  · rfl
  · simp at hij

end TermRestriction

theorem termRestriction [NeZero r] [NeZero s] (π : Rep ℚ (r+s))
    {f : Space (r+s)} (hf : f ∈ π.V)
    {c : ℂ → ℂ} (hc : ∀ t, capelli (arch (r+s)) t f = c t • f)
    {α : Nat.Primes → Multiset ℂ}
    (hs : ∀ᶠ p in cofinite, SphericalAt (term (canonical (r+s) r) f) (rationalPlace p) (α p))
    (h0 : term (canonical (r+s) r) f ≠ 0) :
    ∃ g : Space (r+s), TermRegular c g ∧
      (∀ (γ : GL (Fin r) ℚ) (δ : GL (Fin s) ℚ) y, g (blocksOver (D γ) (D δ) * y) = g y) ∧
      (∀ (x : Domain (r+s) r) y, g (uni x * y) = g y) ∧
      (∀ᶠ p in cofinite, SphericalAt g (rationalPlace p) (α p)) ∧
      (fun b : G ℚ s => fun a : G ℚ r => g (blocksOver a b)) ≠ 0 := by
  let n := r+s
  let φ := term (canonical (r+s) r) f
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h0
  let p := groupEquiv n z
  let a := (matrixEquiv finEquiv n).symm p.1
  obtain ⟨v,hv,m,hm,k,hk,he⟩ := parabolic r p.2
  obtain ⟨x,hx⟩ := SliceRank.arch_radical hv
  obtain ⟨l,d,hd⟩ := levi_blocks (r := r) (s := s) hm
  let w := arch n k * finiteAdelicInclusion a
  have eq : z = uni x * (blocksOver (arch r l) (arch s d) * w) := by
    have e : z = arch n p.2 * finiteAdelicInclusion a := by
      apply (groupEquiv n).injective
      rw [map_mul,arch_map,finite_group_map]
      apply Prod.ext <;> simp [a,p]
    rw [e,he,hd,← SliceRank.arch_blocks,map_mul,map_mul,hx,mul_assoc,mul_assoc]
    rfl
  have hu := term_left (canonical (r+s) r) f (π.aut _ hf)
  refine ⟨rt w φ,?_,?_,?_,?_,?_⟩
  · unfold w
    rw [← compose]
    exact (termRegular_rt π r hf hc a).rt_K ⟨arch n k,Restriction.orthogonal hk⟩
  · intro γ δ y
    unfold rt φ
    rw [mul_assoc,← map_blocksOver]
    exact term_levi _ _ (π.aut _ hf) _ (TermRestriction.separated γ δ) _
  · intro x y
    unfold rt φ
    rw [mul_assoc,hu]
  · filter_upwards [hs,rationalPlace.injective.tendsto_cofinite.eventually
        (TermRestriction.integral a)] with p h h'
    exact TermRestriction.spherical _ h k a h'
  · intro h
    apply hz
    rw [eq,hu]
    exact congrFun (congrFun h (arch s d)) (arch r l)

end GlnChallenge.Draft.Rational.Constituents
end

#print axioms GlnChallenge.Draft.Rational.Constituents.termRestriction
