import BlockHecke

/-!
# A normalized generating series for the two-block Hecke identity

The series uses all minuscule operators at a fixed place. Taking opposite
half-rank twists absorbs the cardinality of the free rectangle. Conversely,
simultaneous eigenvectors for this series outside a finite exceptional set
are eigenvectors for each coefficient. Matching products with multiplicities
then recovers the two multisets of Satake parameters, including zero entries.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents
open NumberField Matrix Filter
open RamanujanSelberg (G Pl Unif KO uni finitePlaceEmbedding hecke blockScalarDiagonal q)
open JointCenter.System (blocksOver)
open KTypes (Space)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

variable {n r s : ℕ} {v : Pl ℚ} {α : Multiset ℂ}

def series (v : Pl ℚ) (u : (v.adicCompletion ℚ)ˣ) (t : ℝ) (z : ℂ) : Module.End ℂ (Space n) :=
  ∑ i ∈ Finset.range (n+1), ((z * ((q v)^(-t) : ℝ))^i / (√(q v) : ℂ)^(i*(n-i))) •
    heckeLinear v (blockScalarDiagonal i u)

def factor (α : Multiset ℂ) (z : ℂ) : ℂ := (α.map (fun x => 1 + z*x)).prod

theorem factor_ne (α : Multiset ℂ) : ∀ᶠ z in cofinite, factor α z ≠ 0 := by
  induction α using Multiset.induction_on with
  | empty => simp [factor]
  | @cons x α ih =>
    filter_upwards [ih,eventually_cofinite_ne (-1 / x)] with z hz hx
    rw [factor,Multiset.map_cons,Multiset.prod_cons]
    refine mul_ne_zero ?_ hz
    intro h
    by_cases e : x = 0
    · simp [e] at h
    exact hx ((eq_div_iff e).mpr (by linear_combination h))

namespace HeckeSeries

private theorem q_pos (v : Pl ℚ) : 0 < q v := by
  have hp : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (by
    simpa only [ne_eq,Ideal.absNorm_eq_zero_iff] using v.ne_bot)
  unfold q
  exact_mod_cast hp

private theorem sqrt_ne (v : Pl ℚ) : (√(q v) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (q_pos v)).ne'

open Polynomial in
private theorem factor_eq (α : Multiset ℂ) (z : ℂ) :
    factor α z = ∑ i ∈ Finset.range (α.card+1), z^i * α.esymm i := by
  have h := congrArg (Polynomial.eval 1)
    (Multiset.prod_X_add_C_eq_sum_esymm (α.map (z * ·)))
  simp only [eval_multiset_prod,Multiset.map_map,Function.comp_def,eval_add,eval_X,eval_C,
    eval_finsetSum,eval_mul,eval_pow,one_pow,mul_one,Multiset.card_map] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (Multiset.pow_smul_esymm z i α).symm

open Polynomial in
private theorem coefficients (n : ℕ) (a b : ℕ → ℂ)
    (h : ∀ᶠ z : ℂ in cofinite, ∑ i ∈ Finset.range (n+1), z^i * a i =
      ∑ i ∈ Finset.range (n+1), z^i * b i) (i : ℕ) (hi : i ≤ n) : a i = b i := by
  let P := fun f : ℕ → ℂ => ∑ i ∈ Finset.range (n+1), C (f i) * X^i
  have he : P a = P b := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply frequently_cofinite_iff_infinite.mp
    apply Eventually.frequently
    filter_upwards [h] with z hz
    simpa only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_comm] using hz
  have hc (f : ℕ → ℂ) : (P f).coeff i = f i := by
    unfold P
    rw [finsetSum_coeff,
      Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
    · simp
    · intro j _ hji
      simp [hji.symm]
  exact (hc a).symm.trans ((congrArg (fun p : ℂ[X] => p.coeff i) he).trans (hc b))

private theorem factor_inj {β : Multiset ℂ} (ha : α.card = n) (hb : β.card = n)
    (h : ∀ᶠ z in cofinite, factor α z = factor β z) : α = β := by
  simp only [factor_eq,ha,hb] at h
  have e : eigenvalues n 1 α = eigenvalues n 1 β := by
    funext i
    rw [eigenvalues,eigenvalues,coefficients n α.esymm β.esymm h i.val (Nat.le_of_lt_succ i.isLt)]
  exact (roots_eigenvalues (p := 1) one_pos ha).symm.trans
    ((congrArg (analyticRoots 1) e).trans (roots_eigenvalues one_pos hb))

private def w (v : Pl ℚ) (n : ℕ) (t : ℝ) (z : ℂ) (i : ℕ) :=
  (z * ((q v)^(-t) : ℝ))^i / (√(q v) : ℂ)^(i*(n-i))

private theorem apply_series (u : (v.adicCompletion ℚ)ˣ) (t : ℝ) (z : ℂ)
    (f : Space n) (x : G ℚ n) :
    series v u t z f x =
      ∑ i ∈ Finset.range (n+1), w v n t z i * hecke v (blockScalarDiagonal i u) f x := by
  rw [series,LinearMap.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem scalar {f : Space n} (hf : SphericalAt f v α)
    (u : (v.adicCompletion ℚ)ˣ) (hu : Unif v u) (t : ℝ) (z : ℂ) (x : G ℚ n) :
    series v u t z f x = factor α (z * ((q v)^(-t) : ℝ)) * f x := by
  rw [apply_series,factor_eq,hf.1,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hf.2.2 u hu i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),Pi.smul_apply,smul_eq_mul,w]
  have h := sqrt_ne v
  field_simp

private theorem sum_pairs (r s : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ i ∈ Finset.range (r+s+1),
      ∑ jk ∈ (Finset.HasAntidiagonal.antidiagonal i).filter (fun p => p.1 ≤ r ∧ p.2 ≤ s),
        f jk.1 jk.2) =
    ∑ j ∈ Finset.range (r+1), ∑ k ∈ Finset.range (s+1), f j k := by
  rw [Finset.sum_sigma' (σ := fun _ => ℕ × ℕ),← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j,k⟩ hp
    obtain ⟨hj,hk⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩
  · rintro ⟨i,p⟩ hp ⟨l,p'⟩ hp' e
    change p = p' at e
    subst p'
    simp only [Finset.mem_sigma,Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal] at hp hp'
    rw [← hp.2.1,← hp'.2.1]
  · rintro ⟨j,k⟩ h
    simp only [Finset.mem_product,Finset.mem_range] at h
    refine ⟨⟨j+k,j,k⟩,?_,rfl⟩
    simp only [Finset.mem_sigma,Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_range]
    exact ⟨by omega,trivial,by omega,by omega⟩

private theorem weight (v : Pl ℚ) (z : ℂ) {j k : ℕ} (hj : j ≤ r) (hk : k ≤ s) :
    w v r (-(s:ℝ)/2) z j * w v s ((r:ℝ)/2) z k =
      w v (r+s) 0 z (j+k) * (q v : ℂ) ^ (j*(s-k)) := by
  let R := (√(q v) : ℂ)
  have hr : R ≠ 0 := sqrt_ne v
  have hs (n : ℕ) : ((q v ^ ((n:ℝ)/2) : ℝ) : ℂ) = R ^ n := by
    rw [show (n:ℝ)/2 = (1/2:ℝ) * n by ring,Real.rpow_mul_natCast (q_pos v).le,
      ← Real.sqrt_eq_rpow,Complex.ofReal_pow]
  have hq : (q v : ℂ) = R ^ 2 := by
    unfold R
    rw [← Complex.ofReal_pow,Real.sq_sqrt (q_pos v).le]
  have h : (R ^ s)^j * R ^ ((j+k) * (r+s-(j+k))) =
      (R ^ 2)^(j*(s-k)) * (R^(j*(r-j)) * ((R^r)^k * R^(k*(s-k)))) := by
    simp only [← pow_mul,← pow_add]
    congr 1
    zify [hj,hk,Nat.add_le_add hj hk]
    ring
  unfold w
  rw [neg_div,neg_neg,hs,Real.rpow_neg (q_pos v).le,Complex.ofReal_inv,hs,
    neg_zero,Real.rpow_zero,Complex.ofReal_one,mul_one,hq]
  rw [mul_pow,mul_pow,inv_pow,← div_eq_mul_inv (z^k),div_div,
    div_mul_div_comm,div_mul_eq_mul_div,div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hr)
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hr)) (pow_ne_zero _ hr))) (pow_ne_zero _ hr),
    pow_add]
  unfold R at *
  linear_combination z^j * z^k * h

private theorem commute (u : (v.adicCompletion ℚ)ˣ) (x : G ℚ r) (y : G ℚ s)
    (g : Space (r+s)) (j k : ℕ) :
    hecke v (blockScalarDiagonal k u)
      (fun b => hecke v (blockScalarDiagonal j u) (fun a => g (blocksOver a b)) x) y =
    hecke v (blockScalarDiagonal j u)
      (fun a => hecke v (blockScalarDiagonal k u) (fun b => g (blocksOver a b)) y) x := by
  simp only [hecke_sum,Finset.sum_apply,AutomorphicRepresentation.rt]
  rw [Finset.sum_comm]

end HeckeSeries
open HeckeSeries

/-- Restriction of the eigen-equation as a product of normalized operators. -/
theorem series_blocks [NeZero r] [NeZero s] {g : Space (r+s)} (hg : SphericalAt g v α)
    (hu : ∀ (x : Domain (r+s) r) y, g (uni x * y) = g y)
    (u : (v.adicCompletion ℚ)ˣ) (hv : Unif v u) (z : ℂ) (x : G ℚ r) (y : G ℚ s) :
    series v u ((r:ℝ)/2) z (fun b => series v u (-(s:ℝ)/2) z (fun a => g (blocksOver a b)) x) y =
      factor α z * g (blocksOver x y) := by
  let F := fun j k => hecke v (blockScalarDiagonal (n:=r) j u)
    (fun a => hecke v (blockScalarDiagonal k u) (fun b => g (blocksOver a b)) y) x
  let I := fun j k => (w v r (-(s:ℝ)/2) z j * w v s ((r:ℝ)/2) z k) * F j k
  let A := fun j b => hecke v (blockScalarDiagonal (n:=r) j u) (fun a => g (blocksOver a b)) x
  have eq : (fun b => series v u (-(s:ℝ)/2) z (fun a => g (blocksOver a b)) x) =
      ∑ j ∈ Finset.range (r+1), w v r (-(s:ℝ)/2) z j • A j := by
    funext b
    rw [apply_series,Finset.sum_apply]
    rfl
  have e := scalar hg u hv 0 z (blocksOver x y)
  rw [neg_zero,Real.rpow_zero,Complex.ofReal_one,mul_one] at e
  rw [eq,map_sum,Finset.sum_apply,← e]
  trans ∑ j ∈ Finset.range (r+1), ∑ k ∈ Finset.range (s+1), I j k
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,Pi.smul_apply,smul_eq_mul,apply_series,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]
    exact congrArg (_ * ·) (HeckeSeries.commute u x y g j k)
  rw [← sum_pairs,apply_series]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [block_hecke hv hg.2.1 hu x y i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun jk hjk => ?_
  obtain ⟨hs,hj,hk⟩ := Finset.mem_filter.mp hjk
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hs
  unfold I
  rw [weight v z hj hk,hs,mul_assoc]

namespace HeckeSeries

private theorem raw_scalar {f : Space n} (nf : f ≠ 0) (u : (v.adicCompletion ℚ)ˣ)
    (t : ℝ) (h : ∀ᶠ z in cofinite, ∃ l : ℂ, series v u t z f = l • f) :
    ∃ a : Fin (n+1) → ℂ, ∀ i, hecke v (blockScalarDiagonal i.val u) f = a i • f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nf
  change f x ≠ 0 at hx
  let D := fun i => ((q v ^ (-t) : ℝ) : ℂ)^i / (√(q v) : ℂ)^(i*(n-i))
  have hn (i) : D i ≠ 0 := div_ne_zero
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (q_pos v) _).ne'))
    (pow_ne_zero _ (sqrt_ne v))
  let T := fun i => hecke v (blockScalarDiagonal i u) f
  have eval (y y' : G ℚ n) (z : ℂ) :
      series v u t z f y * f y' =
        ∑ i ∈ Finset.range (n+1), z^i * (D i * (T i y * f y')) := by
    rw [apply_series,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [D,T,w,mul_pow,div_eq_mul_inv,mul_assoc]
  refine ⟨fun i => T i.val x / f x,fun i => ?_⟩
  funext y
  change T i.val y = T i.val x / f x * f y
  have he : ∀ᶠ z in cofinite, series v u t z f y * f x = series v u t z f x * f y := by
    filter_upwards [h] with z hz
    obtain ⟨l,hl⟩ := hz
    rw [hl,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  simp only [eval] at he
  rw [div_mul_eq_mul_div,eq_div_iff hx]
  exact mul_left_cancel₀ (hn i.val) (coefficients n _ _ he i.val (Nat.le_of_lt_succ i.isLt))

private theorem identity {f : Space n} (hf : KTypes.Fixed v f) (u : (v.adicCompletion ℚ)ˣ) :
    hecke v (blockScalarDiagonal 0 u) f = f := by
  have eq : blockScalarDiagonal (n:=n) 0 u = 1 := by
    apply Units.ext
    simp [blockScalarDiagonal]
  let a := (QuotientGroup.mk 1 : _ ⧸ KO v n)
  have hs : MulAction.orbit (KO v n) a = {a} := by
    ext b
    constructor
    · rintro ⟨k,rfl⟩
      change (QuotientGroup.mk (k.val * 1) : _ ⧸ KO v n) = QuotientGroup.mk 1
      rw [mul_one,QuotientGroup.eq,mul_one]
      exact (KO v n).inv_mem k.2
    · rintro (rfl : b = a)
      exact MulAction.mem_orbit_self _
  have hm : a.out ∈ KO v n := by
    have e : (QuotientGroup.mk 1 : _ ⧸ KO v n) = QuotientGroup.mk a.out :=
      (QuotientGroup.out_eq' a).symm
    simpa using QuotientGroup.eq.mp e
  funext z
  rw [eq,hecke,hs,finsum_mem_singleton]
  exact congrFun (hf _ hm) z

private theorem vector_spherical {f : Space n} (nf : f ≠ 0) (hf : KTypes.Fixed v f)
    (u : (v.adicCompletion ℚ)ˣ) (hu : Unif v u)
    (t : ℝ) (h : ∀ᶠ z in cofinite, ∃ l : ℂ, series v u t z f = l • f) :
    ∃ β, SphericalAt f v β := by
  obtain ⟨a,ha⟩ := raw_scalar nf u t h
  have h0 : a 0 = 1 := smul_left_injective ℂ nf
    ((ha 0).symm.trans ((identity hf u).trans (one_smul ℂ f).symm))
  have hp : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (by
    simpa only [ne_eq,Ideal.absNorm_eq_zero_iff] using v.ne_bot)
  obtain ⟨hc,he⟩ := (analyticRoots_eq_iff hp h0 _).mp rfl
  refine ⟨_,hc,hf,?_⟩
  intro w hw i hi
  have e : hecke v (blockScalarDiagonal i w) f = hecke v (blockScalarDiagonal i u) f := by
    funext x
    rw [hecke,hecke,sameCoset (n:=n) v i hw hu]
  rw [e,ha ⟨i,Nat.lt_succ_of_le hi⟩,congrFun he ⟨i,Nat.lt_succ_of_le hi⟩]
  rfl

private theorem scale {f : Space n} (nf : f ≠ 0) (hf : SphericalAt f v α)
    {u : (v.adicCompletion ℚ)ˣ} (hu : Unif v u)
    {t : ℝ} {z c : ℂ} (e : series v u t z f = c • f) :
    factor (α.map (fun x : ℂ => ((q v)^(-t) : ℝ) * x)) z = c := by
  apply smul_left_injective ℂ nf
  dsimp only
  rw [← e]
  funext x
  rw [Pi.smul_apply,smul_eq_mul,scalar hf u hu]
  simp [factor,Multiset.map_map,mul_assoc]

end HeckeSeries

/-- Two nonzero fixed vectors solving the series equations away from
the zeros of the product give genuine Satake multisets at this place. -/
theorem spherical_blocks [NeZero r] [NeZero s] (ha : α.card = r+s)
    {f : Space r} {h : Space s} (nf : f ≠ 0) (nh : h ≠ 0)
    (hf : KTypes.Fixed v f) (hh : KTypes.Fixed v h)
    (he : ∀ u, Unif v u → ∀ z, factor α z ≠ 0 → ∃ l m : ℂ,
      series v u (-(s:ℝ)/2) z f = l • f ∧ series v u ((r:ℝ)/2) z h = m • h ∧
        l*m = factor α z) :
    ∃ β γ, SphericalAt f v β ∧ SphericalAt h v γ ∧
      α = β.map (fun x : ℂ => ((q v)^((s:ℝ)/2) : ℝ) * x) +
        γ.map (fun x : ℂ => ((q v)^(-((r:ℝ)/2)) : ℝ) * x) := by
  obtain ⟨u,hu⟩ := uniformizerExists v
  obtain ⟨β,hβ⟩ := vector_spherical nf hf u hu (-(s:ℝ)/2) (by
    filter_upwards [factor_ne α] with z hz
    obtain ⟨l,_,hl,_⟩ := he u hu z hz
    exact ⟨l,hl⟩)
  obtain ⟨γ,hγ⟩ := vector_spherical nh hh u hu ((r:ℝ)/2) (by
    filter_upwards [factor_ne α] with z hz
    obtain ⟨_,m,_,hm,_⟩ := he u hu z hz
    exact ⟨m,hm⟩)
  refine ⟨β,γ,hβ,hγ,factor_inj ha (by simp [hβ.1,hγ.1]) ?_⟩
  filter_upwards [factor_ne α] with z hz
  obtain ⟨l,m,hl,hm,e⟩ := he u hu z hz
  have el := HeckeSeries.scale nf hβ hu hl
  rw [neg_div,neg_neg] at el
  rw [← e,← el,← HeckeSeries.scale nh hγ hu hm]
  simp only [factor,Multiset.map_add,Multiset.prod_add]

end GlnChallenge.Draft.Rational.Constituents
end
#print axioms GlnChallenge.Draft.Rational.Constituents.series_blocks
#print axioms GlnChallenge.Draft.Rational.Constituents.spherical_blocks
