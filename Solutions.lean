import Mathlib.Topology.Algebra.Group.Units
import NewChallenge
import Cyclotomic
import DirichletBoundary
import ZetaEuler
import Universe
import Normalization
import Challenge

/-!
# Conditional solutions
The upstream file is a specification. All substantive inputs are quantified
in the theorem statements. Nothing here invokes a placeholder proof.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open scoped Classical

noncomputable section
namespace SemanticAudit
open NumberField IsDedekindDomain Filter Topology Matrix ModelCorollaries.Statement
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
/-- Empty input gives the partial Dedekind Euler product without any automorphic witnesses. -/
theorem dedekind (H : LanglandsRiemannHypothesis K) (S : Finset Pl) :
    ∃ L : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → HasProd
        (fun v : {v : Pl // v ∉ S} => (1 - (v.1.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) (L s)) ∧
      Meromorphic L ∧ (∀ s : ℂ, 0 < s.re → 0 < meromorphicOrderAt L s → s.re = 1 / 2) := by
  obtain ⟨L, h⟩ := H 0 1 (fun i => Fin.elim0 i) 1 S (fun _ i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun _ _ i => Fin.elim0 i)
  refine ⟨L, ?_, h.meromorphic, h.zeros⟩
  intro s hs
  simpa [det_fin_one] using h.hasProd s hs

/-- No freedom to adjust the continuation, even at isolated values.
We use the identity theorem on ℂ minus 1 and compare punctured germs. -/
theorem zerosTransfer {L f : ℂ → ℂ} (hm : Meromorphic L)
    (hz : ∀ s : ℂ, 0 < s.re → 0 < meromorphicOrderAt L s → s.re = 1 / 2)
    (hf : ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ f s)
    (he : ∀ s : ℂ, 1 < s.re → L s = f s) (z : ℂ) (hpos : 0 < z.re)
    (hne : z ≠ 1) (hzero : f z = 0) : z.re = 1 / 2 := by
  let V : Set ℂ := {1}ᶜ
  have hV : IsPreconnected V :=
    ((Set.finite_singleton (1 : ℂ)).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hd : MeromorphicOn (fun t => L t - f t) V :=
    fun t ht => (hm t).sub (hf t ht).meromorphicAt
  have ht : meromorphicOrderAt (fun t => L t - f t) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have ha : {t : ℂ | 1 < t.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds ha] with t h
    exact sub_eq_zero.mpr (he t h)
  have ho := hd.meromorphicOrderAt_eq_top_of_isPreconnected hV
    (show (2 : ℂ) ∈ V by simp [V]) (show z ∈ V from hne) ht
  have hg : ∀ᶠ t in 𝓝[≠] z, L t = f t :=
    (meromorphicOrderAt_eq_top_iff.mp ho).mono fun _ h => sub_eq_zero.mp h
  apply hz z hpos
  rw [← tendsto_zero_iff_meromorphicOrderAt_pos (hm z)]
  rw [← hzero]
  exact ((hf z hne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hg.mono fun _ h => h.symm)

/-- Only finite local identities remain as arithmetic inputs. For K = ℚ(ζ_m),
omit places above m. The fibers of p label the places above each rational prime,
and d gives the residue degree. The polynomial identity is the factorization
of the regular action of a rational prime on (ℤ/mℤ)ˣ. -/
theorem dirichletGRH_of_splitting (H : LanglandsRiemannHypothesis K)
    {m : ℕ} [NeZero m] (S : Finset Pl)
    (p : {v : Pl // v ∉ S} → Nat.Primes) (d : {v : Pl // v ∉ S} → ℕ)
    [fib : ∀ q : Nat.Primes, Fintype {v // p v = q}]
    (norms : ∀ v, v.val.asIdeal.absNorm = (p v : ℕ) ^ d v)
    (split : ∀ (q : Nat.Primes) (X : ℂ),
      (∏ v : {v // p v = q}, (1 - X ^ d v.val)) =
      ∏ χ : DirichletCharacter ℂ m, (1 - χ q * X))
    (χ : DirichletCharacter ℂ m) (z : ℂ) (hpos : 0 < z.re) (hlt : z.re < 1)
    (hz : χ.LFunction z = 0) : z.re = 1 / 2 := by
  obtain ⟨L, hp, hm, hzeros⟩ := dedekind H S
  let f : ℂ → ℂ := fun t => ∏ ψ : DirichletCharacter ℂ m, ψ.LFunction t
  refine zerosTransfer (f := f) hm hzeros ?_ ?_ z hpos ?_ ?_
  · intro t ht
    have hd : DifferentiableOn ℂ f {1}ᶜ :=
      DifferentiableOn.fun_finsetProd (f := fun ψ : DirichletCharacter ℂ m => ψ.LFunction)
        fun ψ _ u hu => (ψ.differentiableAt_LFunction u (Or.inl hu)).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds ht)
  · intro t ht
    let g := fun (ψ : DirichletCharacter ℂ m) (q : Nat.Primes) =>
      (1 - ψ q * (q : ℂ) ^ (-t))⁻¹
    have he : HasProd (fun q => ∏ ψ, g ψ q) (f t) := by
      apply hasProd_prod (a := fun ψ : DirichletCharacter ℂ m => ψ.LFunction t) (f := g)
      intro ψ _
      rw [ψ.LFunction_eq_LSeries ht]
      exact ψ.LSeries_eulerProduct_hasProd ht
    have hu := (Equiv.sigmaFiberEquiv p).hasProd_iff.mpr (hp t ht)
    refine HasProd.unique (hu.sigma ?_) he
    intro q
    let h := fun v : {v // p v = q} => (1 - (v.val.val.asIdeal.absNorm : ℂ) ^ (-t))⁻¹
    change HasProd h (∏ ψ, g ψ q)
    have eq : (∏ ψ, g ψ q) = ∏ v, h v := by
      simp only [g, h, Finset.prod_inv_distrib, ← split]
      congr 1
      apply Finset.prod_congr rfl
      intro v _
      rw [norms v.val, v.property, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
        Complex.cpow_nat_mul]
    rw [eq]
    exact hasProd_fintype h
  · intro e
    rw [e, Complex.one_re] at hlt
    exact (lt_irrefl _ hlt)
  · exact Finset.prod_eq_zero (Finset.mem_univ χ) hz

/-- The only hypothesis is the universal Corollary E in the challenge.
The conclusion uses Mathlib's own L-function for every positive modulus. -/
theorem dirichletGRH
    (H : ∀ (K : Type) [Field K] [NumberField K], LanglandsRiemannHypothesis K)
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (z : ℂ)
    (hpos : 0 < z.re) (hlt : z.re < 1) (hz : χ.LFunction z = 0) :
    z.re = 1 / 2 := by
  obtain ⟨S, p, fib, hn, hc⟩ :=
    CyclotomicSplit.finite_splitting (m := m) (K := CyclotomicField m ℚ)
  let : ∀ q : Nat.Primes, Fintype {v // p v = q} := fib
  refine dirichletGRH_of_splitting (H (CyclotomicField m ℚ)) S p
    (fun v => orderOf ((p v : ℕ) : ZMod m)) hn ?_ χ z hpos hlt hz
  intro q X
  rw [CyclotomicCharacters.prime_factor, ← hc q]
  have e : ∀ v : {v // p v = q}, p v.val = q := fun v => v.property
  simp only [e, Finset.prod_const, Finset.card_univ]

/-- The full primitive-character statement, including the region outside the strip. -/
theorem fullGRH (H : ∀ (K : Type) [Field K] [NumberField K], LanglandsRiemannHypothesis K) :
    DirichletBoundary.FullGRH :=
  DirichletBoundary.strip_iff_full.mp (fun {_} _ χ z => dirichletGRH H χ z)

/-- RH follows from Corollary E alone by taking the character of conductor one. -/
theorem ordinaryRH (H : ∀ (K : Type) [Field K] [NumberField K], LanglandsRiemannHypothesis K) :
    _root_.RiemannHypothesis := by
  intro z hz hnt _
  apply fullGRH H 1 1 DirichletCharacter.isPrimitive_one_level_one z
  · simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
  · rw [DirichletBoundary.trivialZeros, ite_eq_left rfl]
    rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    apply hnt
    exact ⟨n, by push_cast; ring⟩

/-- Descend the number field to Type 0, then compare Euler products on Re s > 1. -/
theorem extendedRH (H : ∀ (K : Type) [Field K] [NumberField K], LanglandsRiemannHypothesis K)
    (F : Type*) [Field F] [NumberField F] : GlnChallenge.ExtendedRiemannHypothesis F := by
  obtain ⟨K₀, _, _, he⟩ := ZetaEuler.smallModel F
  obtain ⟨L, hp, hm, hz⟩ := dedekind (H K₀) ∅
  intro Z hZ s hpos hlt hzero
  refine zerosTransfer hm hz (f := Z) ?_ ?_ s hpos ?_ hzero
  · exact fun z h => hZ.1.analyticAt (isOpen_compl_singleton.mem_nhds h)
  · intro z h
    rw [hZ.2 z h, he z h]
    apply (hp z h).unique
    let e : {v : HeightOneSpectrum (𝓞 K₀) // v ∉ (∅ : Finset _)} ≃ HeightOneSpectrum (𝓞 K₀) :=
      ⟨Subtype.val, fun v => ⟨v, by simp⟩, fun _ => rfl, fun _ => rfl⟩
    exact e.hasProd_iff.mpr (ZetaEuler.Product.eulerZ K₀ z h)
  · exact fun e => hlt.ne (by rw [e, Complex.one_re])

open RamanujanBound.Statement in
/-- A good prime always has an invertible representative, using just the
central Hecke equation and the nonzero cusp vector. -/
theorem satakeExists (π : CuspFormAnyRank K) (v : Pl) (hv : v ∉ π.form.S) :
    ∃ c : GL (Fin π.n) ℂ, c.val = diagonal (π.form.α v) := by
  obtain ⟨a, ha⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (-1 : ℤ))
  have hane : a ≠ 0 := by
    intro e
    rw [e, map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  let ϖ := Units.mk0 a hane
  let H := maximalCompact π.n v
  let t : GL (Fin π.n) (v.adicCompletion K) := heckeMatrix ϖ π.n
  have ht : t.val = Matrix.scalar (Fin π.n) a := by
    change diagonal (fun i : Fin π.n => ((if i.val < π.n then ϖ else 1) : (v.adicCompletion K)ˣ).val) = _
    simp [Matrix.scalar_apply, ϖ]
  have horb : MulAction.orbit H (QuotientGroup.mk t : _ ⧸ H) = {QuotientGroup.mk t} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨MulAction.mem_orbit_self _, ?_⟩
    intro x hx
    obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.mp hx
    have hcomm : u.val * t = t * u.val := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, ht]
      exact (Matrix.scalar_commute _ (Commute.all _) _).symm.eq
    change (QuotientGroup.mk (u.val * t) : _ ⧸ H) = _
    rw [hcomm]
    exact QuotientGroup.mk_mul_of_mem _ u.property
  have hn : (∏ i, π.form.α v i) ≠ 0 := by
    intro hz
    apply π.form.cusp.ne_zero
    funext g
    let x : _ ⧸ H := QuotientGroup.mk t
    have h := (π.form.satake v hv).hecke ϖ ha π.n π.pos le_rfl
      (g * (matrixAt v x.out)⁻¹)
    have hp : (Finset.univ : Finset (Fin π.n)).powersetCard π.n = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin π.n))
    rw [horb, finsum_mem_singleton, hp, Finset.sum_singleton, hz, mul_zero, zero_mul] at h
    change π.form.φ (g * (matrixAt v x.out)⁻¹ * matrixAt v x.out) = 0 at h
    rwa [inv_mul_cancel_right] at h
  have hu : IsUnit (diagonal (π.form.α v)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr hn
  exact ⟨hu.unit, rfl⟩

open GlnChallenge

/-- Use exactly the exceptional set where the new Hecke predicate fails. -/
def pack {n : ℕ} (f : Cusp K n) : CuspFormAnyRank K := by
  have hb := eventually_cofinite.mp f.good
  refine ⟨n, f.pos, f.vector, hb.toFinset, f.roots,
    ⟨f.cuspidal.ne_zero, f.cuspidal.continuous, f.cuspidal.bounded,
      f.cuspidal.left, f.cuspidal.cuspidal⟩, ?_⟩
  intro v hv
  have h : HasSatake v f.vector (f.roots v) := by
    by_contra hn
    exact hv (hb.mem_toFinset.mpr hn)
  exact ⟨h.unramified, h.hecke⟩

theorem outside (π : CuspFormAnyRank K) : ∀ᶠ v in cofinite, v ∉ π.form.S := by
  rw [eventually_cofinite]
  exact π.form.S.finite_toSet.subset (fun _ h => not_not.mp h)

/-- Forget the supplied finite set of bad places. -/
def unpack (π : CuspFormAnyRank K) : Constituent K := by
  refine ⟨π.n, π.pos, π.form.φ,
    ⟨π.form.cusp.ne_zero, π.form.cusp.continuous, π.form.cusp.bounded,
      π.form.cusp.left, π.form.cusp.cuspidal⟩, π.form.α, ?_⟩
  filter_upwards [outside π] with v hv
  have h := π.form.satake v hv
  exact ⟨h.unramified, h.hecke⟩

/-- The quantifier over representatives in D is inhabited at almost every place. -/
theorem weak (H : WeakFunctoriality K) : WeakTransfer K := by
  intro k N n π r
  let M := fun i => pack (π i)
  obtain ⟨l, hl, he⟩ := H k N M r
  refine ⟨l.map unpack, ?_, ?_⟩
  · unfold totalRank
    rw [Multiset.map_map]
    exact hl
  have hall : ∀ᶠ v in cofinite, ∀ i, v ∉ (M i).form.S :=
    eventually_all.mpr fun i => outside (M i)
  filter_upwards [he, hall] with v h hv
  choose c hc using fun i => satakeExists (M i) v (hv i)
  refine ⟨c, hc, ?_⟩
  have h' := h c (fun i => by
    unfold CuspFormAnyRank.IsSatake
    rw [hc i])
  unfold parameters
  rw [Multiset.bind_map]
  exact h'.symm

open MainClauses.ArithmeticGeometry.FunctorialOperations

/-- Regular coordinate functions on GL are continuous, including the inverse coordinates. -/
theorem regularContinuous {n m : ℕ} (r : GL (Fin n) ℂ →* GL (Fin m) ℂ)
    (hr : IsAlgebraic r) : Continuous r := by
  let C : Subalgebra ℂ (GL (Fin n) ℂ → ℂ) :=
    { carrier := {f | Continuous f}
      add_mem' := fun ha hb => Continuous.add ha hb
      mul_mem' := fun ha hb => Continuous.mul ha hb
      zero_mem' := continuous_const
      one_mem' := continuous_const
      algebraMap_mem' := fun _ => continuous_const }
  have sub : MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.regularFunctionsGL (Fin n) ≤ C := by
    apply Algebra.adjoin_le
    rintro _ (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Units.continuous_val.matrix_elem i j
    · exact Units.continuous_coe_inv.matrix_elem i j
  have hval : Continuous fun g => (r g).val := continuous_matrix fun i j => sub (hr i j)
  apply Units.continuous_iff.mpr
  refine ⟨hval, ?_⟩
  simpa only [Function.comp_def, map_inv] using hval.comp continuous_inv

/-- Specialize the product formulation to one algebraic representation. -/
theorem along (H : WeakTransfer K) {n m : ℕ} (f : Cusp K n)
    (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (hr : IsAlgebraic r) :
    ∃ L : Multiset (Constituent K), totalRank L = m ∧
      ∀ᶠ v in cofinite, ∃ g : GL (Fin n) ℂ,
        g.val.charpoly.roots = Finset.univ.val.map (f.roots v) ∧
        parameters L v = (r g).val.charpoly.roots := by
  let R : (Fin 1 → GL (Fin n) ℂ) →ₜ* GL (Fin m) ℂ :=
    { toFun := fun a => r (a 0)
      map_one' := r.map_one
      map_mul' := fun a b => r.map_mul (a 0) (b 0)
      continuous_toFun := (regularContinuous r hr).comp (continuous_apply 0) }
  obtain ⟨l, hl, h⟩ := H 1 m (fun _ => n) (fun _ => f) R
  refine ⟨l, hl, ?_⟩
  filter_upwards [h] with v hv
  obtain ⟨c, hc, he⟩ := hv
  refine ⟨c 0, ?_, he⟩
  rw [hc 0, Matrix.charpoly_diagonal]
  have hroots := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map (f.roots v))
  rw [Multiset.map_map] at hroots
  exact hroots

theorem symmetric (H : WeakTransfer K) (A : Examples) (B : Eigenvalues) :
    SymmetricPowerTransfer K := by
  intro n k f
  have ex := (A n k).1
  obtain ⟨r, hr⟩ := ex.1
  obtain ⟨l, hl, h⟩ := along H f r (ex.2 _ r hr).2.1
  refine ⟨l, hl.trans (Nat.multichoose_eq n k), ?_⟩
  filter_upwards [h] with v hv
  obtain ⟨g, hg, he⟩ := hv
  exact he.trans ((B n _ k r g (f.roots v) hg).1 hr)

theorem exterior (H : WeakTransfer K) (A : Examples) (B : Eigenvalues) :
    ExteriorPowerTransfer K := by
  intro n k f
  have ex := (A n k).2.1
  obtain ⟨r, hr⟩ := ex.1
  obtain ⟨l, hl, h⟩ := along H f r (ex.2 _ r hr).2.1
  refine ⟨l, hl, ?_⟩
  filter_upwards [h] with v hv
  obtain ⟨g, hg, he⟩ := hv
  exact he.trans ((B n _ k r g (f.roots v) hg).2.1 hr)

theorem adjoint (H : WeakTransfer K) (A : Examples) (B : Eigenvalues) :
    AdjointTransfer K := by
  intro n f
  have ex := (A n 0).2.2
  obtain ⟨r, hr⟩ := ex.1
  obtain ⟨l, hl, h⟩ := along H f r (ex.2 _ r hr).2.1
  refine ⟨l, hl, ?_⟩
  filter_upwards [h] with v hv
  obtain ⟨g, hg, he⟩ := hv
  rw [he]
  exact (B n _ 0 r g (f.roots v) hg).2.2 hr f.pos

/-- Main conditional result, using only the five relevant hypotheses. -/
theorem solve.{u}
    (D : ∀ (F : Type) [Field F] [NumberField F], WeakFunctoriality F)
    (E : ∀ (F : Type) [Field F] [NumberField F], LanglandsRiemannHypothesis F)
    (existence : ∀ (F : Type) [Field F] [NumberField F], ∀ n ≥ 1,
      Nonempty (FormsOfAllRanks.Statement.Eigenform n F))
    (A : Examples) (B : Eigenvalues) : GlnChallenge.Targets.{u} where
  rh := ordinaryRH E
  grh := fullGRH E
  allCharacters := fun {_} _ χ z => dirichletGRH E χ z
  erh := fun F _ _ => extendedRH E F
  everyRank := by
    intro F _ _ n hn
    obtain ⟨f⟩ := existence F n hn
    exact ⟨(unpack (K := F) ⟨n, hn, f⟩).2⟩
  weak := fun F _ _ => weak (D F)
  symmetric := fun F _ _ => symmetric (weak (D F)) A B
  exterior := fun F _ _ => exterior (weak (D F)) A B
  adjoint := fun F _ _ => adjoint (weak (D F)) A B

#print axioms GlnChallenge.Targets
#print axioms ordinaryRH
#print axioms fullGRH
#print axioms extendedRH
#print axioms satakeExists
#print axioms weak
#print axioms solve

-- Top-level projections. The large upstream proposition types themselves
-- mention declarations with placeholder proofs. Audit this separately below.

/-- Take the exact three upstream theorem types as assumptions. Project the
five ingredients of solve, without applying any upstream theorem as a proof. -/
theorem fromOriginal.{u}
    (h : type_of% Results.cusp_forms_equiv_irreducible_representations)
    (f : type_of% Results.functoriality_all_representations)
    (c : type_of% Results.cusp_forms_are_covers) : GlnChallenge.Targets.{u} := by
  have ops := f.2.1.1
  exact solve
    (fun F _ _ => (h.2.2.2.2 F).2.1.corollaryD)
    (fun F _ _ => (h.2.2.2.2 F).2.1.corollaryE)
    (fun F _ _ => (c.2.1.2.2.2.1 F).2.1)
    ops.2.1.2.2.2.1
    ops.2.2.2.1

def originalTypes : Prop :=
  (type_of% Results.cusp_forms_equiv_irreducible_representations) ∧
  (type_of% Results.functoriality_all_representations) ∧
  (type_of% Results.cusp_forms_are_covers)

#print axioms originalTypes
#print axioms fromOriginal

end SemanticAudit
end
