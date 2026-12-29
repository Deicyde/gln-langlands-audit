import RationalCoordinates
import FiniteTopology
import Capelli
import DerivativeGrowth

/-!
# The rational change of coordinates preserves automorphy conditions

The rational diagonal and the whole finite adelic group are identified
explicitly. The same open subgroup fixes every archimedean derivative of an
FC form. In particular, level and rational invariance do not require a
growth estimate on the derivatives.
-/

noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup IsDedekindDomain
open AutomorphicRepresentation (finiteAdelicInclusion rt jArch InfiniteAdeleSpace)
open RamanujanSelberg (G Ad)
open AutomorphicForm JointCenter Transport
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

theorem diagonal_map (γ : GL (Fin n) ℚ) :
    groupEquiv n (GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ)) γ) =
      diagonalEmbedding (Fin n) γ := by
  apply Prod.ext <;> apply Units.ext <;> apply Matrix.ext <;> intro i j
  · exact DFunLike.congr_fun (RingHom.ext_rat
      (finEquiv.toRingHom.comp (algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ]))
      (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ])) (γ.val i j)
  · exact infty_algebraMap (γ.val i j)

theorem finite_group_map (M : GL (Fin n) 𝔸ᶠ[𝓞 ℚ, ℚ]) :
    groupEquiv n (finiteAdelicInclusion M) = (matrixEquiv finEquiv n M, 1) := by
  have entry (i j : Fin n) : (finiteAdelicInclusion M).val i j =
      ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ)) i j, M.val i j) := by
    change (1 + (M.val - 1).map (fun x => ((0 : InfiniteAdeleRing ℚ), x))) i j = _
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply]
    apply Prod.ext <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]
  apply Prod.ext <;> apply Units.ext <;> apply Matrix.ext <;> intro i j
  · change finEquiv ((finiteAdelicInclusion M).val i j).2 = finEquiv (M.val i j)
    rw [entry]
  · change infty ((finiteAdelicInclusion M).val i j).1 = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [entry]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem derivative_inv (f : automorphicForms (Fin n)) (u : universalEnveloping (Fin n))
    (γ : GL (Fin n) ℚ) (g : G ℚ n) :
    realize (groupEquiv n) (act u (archSlices f))
      (GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ)) γ * g) =
    realize (groupEquiv n) (act u (archSlices f)) g := by
  unfold realize
  rw [Function.comp_apply, map_mul, diagonal_map]
  let d := diagonalEmbedding (Fin n) γ
  let x := groupEquiv n g
  exact left_action u d.2 (archSlices f (d.1 * x.1)) (archSlices f x.1)
    (fun y => f.property.left_invariant d ⟨γ, rfl⟩ (x.1, y)) x.2

/-- One open subgroup works for all differential operators. -/
theorem common_level (f : automorphicForms (Fin n)) :
    ∃ U : Subgroup (GL (Fin n) 𝔸ᶠ[𝓞 ℚ, ℚ]), IsOpen (U : Set (GL (Fin n) 𝔸ᶠ[𝓞 ℚ, ℚ])) ∧
      ∀ h ∈ U, ∀ u : universalEnveloping (Fin n),
        rt (finiteAdelicInclusion h) (realize (groupEquiv n) (act u (archSlices f))) =
          realize (groupEquiv n) (act u (archSlices f)) := by
  obtain ⟨V, ho, _, hv⟩ := f.property.right_invariant
  refine ⟨V.comap (matrixEquiv finEquiv n).toMonoidHom,
    ho.preimage (matrixEquiv_continuous _ finEquiv_continuous n), ?_⟩
  intro h hh u
  funext g
  have eq (x : GL (Fin n) 𝔸ᶠ[ℤ, ℚ]) :
      archSlices f (x * matrixEquiv finEquiv n h) = archSlices f x :=
    Subtype.ext (funext fun y => hv (matrixEquiv finEquiv n h) hh (x, y))
  let x := groupEquiv n g
  unfold rt realize
  rw [Function.comp_apply, map_mul, finite_group_map]
  change (envelopingAction u (archSlices f (x.1 * matrixEquiv finEquiv n h))).val (x.2 * 1) =
    (envelopingAction u (archSlices f x.1)).val x.2
  rw [eq, mul_one]

theorem derivative_level (f : automorphicForms (Fin n)) (u : universalEnveloping (Fin n)) :
    IsOpen {k | rt (finiteAdelicInclusion k) (realize (groupEquiv n) (act u (archSlices f))) =
      realize (groupEquiv n) (act u (archSlices f))} := by
  obtain ⟨U, ho, hu⟩ := common_level f
  rw [isOpen_iff_mem_nhds]
  intro k hk
  filter_upwards [(ho.preimage (continuous_const.mul continuous_id :
    Continuous (fun l => k⁻¹ * l))).mem_nhds (x := k)
      (show k⁻¹ * k ∈ U by simp)] with l hl
  let φ := realize (groupEquiv n) (act u (archSlices f))
  change rt (finiteAdelicInclusion k) φ = φ at hk
  change rt (finiteAdelicInclusion l) φ = φ
  have h := hu (k⁻¹ * l) hl u
  funext g
  calc
    φ (g * finiteAdelicInclusion l) =
      φ (g * finiteAdelicInclusion k * finiteAdelicInclusion (k⁻¹ * l)) := by
        rw [mul_assoc, ← map_mul, mul_inv_cancel_left]
    _ = φ (g * finiteAdelicInclusion k) := congrFun h _
    _ = φ g := congrFun hk g

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.derivative_level
#print axioms GlnChallenge.Draft.Rational.derivative_inv

/-!
# Smoothness, compact finiteness and growth on the rational adelic group
-/

noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup IsDedekindDomain
open AutomorphicRepresentation (rt jArch InfiniteAdeleSpace UnitaryMatrices AdelicFunction
  SmFin height IsAut AtInf)
open RamanujanSelberg (G Ad capelli)
open AutomorphicForm JointCenter Transport
open scoped Classical IsDedekindDomain.FiniteAdeleRing ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "H" => GL (Fin n) (InfiniteAdeleSpace ℚ)

/-- The gln archimedean inclusion is projection onto the unique real component
in FC coordinates. -/
theorem mixed_map (h : H) : groupEquiv n (jArch h) = (1, mixedGL h) := by
  have entry (i j : Fin n) : (jArch h).val i j =
      ((InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).symm (h.val i j),
       (1 : Matrix (Fin n) (Fin n) 𝔸ᶠ[𝓞 ℚ, ℚ]) i j) := by
    change (1 + (h.val - 1).map
      (fun x => ((InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).symm x,
        (0 : 𝔸ᶠ[𝓞 ℚ, ℚ])))) i j = _
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply]
    have hom (e : InfiniteAdeleSpace ℚ ≃+* InfiniteAdeleRing ℚ) (a : InfiniteAdeleSpace ℚ) :
        (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ)) i j +
          e (a - (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace ℚ)) i j) = e a := by
      rw [map_sub]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    apply Prod.ext
    · have eq : ((1 : Matrix (Fin n) (Fin n) (Ad ℚ)) i j).1 =
          (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ)) i j := by
        by_cases e : i = j <;> simp [Matrix.one_apply, e]
      rw [Prod.fst_add, eq]
      exact hom (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).symm (h.val i j)
    · by_cases e : i = j <;> simp [Matrix.one_apply, e]
  apply Prod.ext <;> apply Units.ext <;> apply Matrix.ext <;> intro i j
  · change finEquiv ((jArch h).val i j).2 = (1 : Matrix (Fin n) (Fin n) 𝔸ᶠ[ℤ, ℚ]) i j
    rw [entry]
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
  · change infty ((jArch h).val i j).1 = evalMixed (h.val i j)
    rw [entry]
    exact evalMixed_infty _

theorem mixed_apply (Y : Slices n) (g : G ℚ n) (h : H) :
    realize (groupEquiv n) Y (g * jArch h) =
      (Y (groupEquiv n g).1).val ((groupEquiv n g).2 * mixedGL h) := by
  unfold realize
  rw [Function.comp_apply, map_mul, mixed_map]
  change (Y ((groupEquiv n g).1 * 1)).val ((groupEquiv n g).2 * mixedGL h) = _
  rw [mul_one]

theorem mixed_compact {Y : Slices n} (hf : IsKFinite
    ((⊥ : Subgroup (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])).prod (orthogonalSubgroup (Fin n)))
      ℂ (flatten n Y)) :
    FiniteDimensional ℂ (Submodule.span ℂ
      {ψ | ∃ k ∈ UnitaryMatrices n (InfiniteAdeleSpace ℚ),
        ψ = rt (jArch k) (realize (groupEquiv n) Y)}) := by
  let K := (⊥ : Subgroup (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])).prod (orthogonalSubgroup (Fin n))
  let V := rightTranslateSpan K ℂ (flatten n Y)
  let T := LinearMap.funLeft ℂ ℂ (groupEquiv n)
  have : FiniteDimensional ℂ V := hf
  apply Submodule.finiteDimensional_of_le (S₂ := V.map T)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, hk, rfl⟩
  let m : K := ⟨(1, mixedGL k), Subgroup.mem_prod.mpr
    ⟨Subgroup.one_mem _, mixedGL_orthogonal k hk⟩⟩
  refine ⟨fun x => flatten n Y (x * m.val), Submodule.subset_span ⟨m, rfl⟩, ?_⟩
  funext g
  change flatten n Y (groupEquiv n g * (1, mixedGL k)) =
    flatten n Y (groupEquiv n (g * jArch k))
  rw [map_mul, mixed_map]

/-- The full smoothness and compact finiteness condition from gln, allowing
arbitrary elements of the universal enveloping algebra. -/
theorem derivative_smfin (f : automorphicForms (Fin n)) (u : universalEnveloping (Fin n)) :
    SmFin (realize (groupEquiv n) (act u (archSlices f))) where
  level := derivative_level f u
  smooth g := by
    let Y := act u (archSlices f)
    obtain ⟨Φ, hΦ, hv⟩ := smooth_mixed (Y (groupEquiv n g).1) (groupEquiv n g).2
    exact ⟨Φ, hΦ, fun h => (mixed_apply Y g h).trans (hv h)⟩
  compactFinite := mixed_compact (kFinite_enveloping u (archSlices f) f.property.kFinite)

/-- Growth for an arbitrary family of slowly increasing real slices. -/
theorem transported_growth (Y : Slices n) (hy : ∀ x, IsSlowlyIncreasing (Y x).val)
    (g : G ℚ n) :
    ∃ (C : ℝ) (N : ℕ), ∀ h, ‖realize (groupEquiv n) Y (g * jArch h)‖ ≤ C * height h ^ N := by
  obtain ⟨C, N, hC⟩ := growth_mixed (hy (groupEquiv n g).1) (groupEquiv n g).2
  exact ⟨C, N, fun h => by rw [mixed_apply]; exact hC h⟩

/-- In particular, no growth hypothesis is needed beyond that of the original FC form. -/
theorem form_growth (f : automorphicForms (Fin n)) (g : G ℚ n) :
    ∃ (C : ℝ) (N : ℕ), ∀ h,
      ‖realize (groupEquiv n) (archSlices f) (g * jArch h)‖ ≤ C * height h ^ N :=
  transported_growth (archSlices f) f.property.slowlyIncreasing g

/-- For every archimedean derivative, the remaining two gln conditions are
the Capelli orbit bound and growth of that derivative. -/
theorem derivative_isAut (f : automorphicForms (Fin n)) (u : universalEnveloping (Fin n))
    (hc : ∃ U : Submodule ℂ (AdelicFunction ℚ n), FiniteDimensional ℂ U ∧
      realize (groupEquiv n) (act u (archSlices f)) ∈ U ∧
      AtInf fun _ _ j => ∀ v, ∀ ψ ∈ U, capelli j v ψ ∈ U)
    (hg : ∀ x, IsSlowlyIncreasing (act u (archSlices f) x).val) :
    IsAut (realize (groupEquiv n) (act u (archSlices f))) :=
  ⟨derivative_smfin f u, derivative_inv f u, hc, transported_growth _ hg⟩

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.derivative_smfin
#print axioms GlnChallenge.Draft.Rational.form_growth
#print axioms GlnChallenge.Draft.Rational.derivative_isAut


/-!
# Conditional analytic closure on the rational adelic group

The remaining hypothesis is a scalar growth estimate for first derivatives
in the FC model. The gln Capelli operator is the action of the shifted column
determinant, whose centrality is proved in Capelli.lean.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup IsDedekindDomain
open AutomorphicRepresentation (rt jArch AdelicFunction SmFin IsAut AtInf finiteAdelicInclusion)
open RamanujanSelberg (G Ad capelli lie elementaryLieDerivative)
open AutomorphicForm JointCenter Transport
open scoped Classical IsDedekindDomain.FiniteAdeleRing ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔤" => Matrix (Fin n) (Fin n) ℂ
local notation "𝒰" => universalEnveloping (Fin n)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)

/-- Over ℚ all the archimedean tests reduce to the specified real embedding. -/
lemma infinity_test {P : ∀ (K : Type) [RCLike K], (GL (Fin n) K →* G ℚ n) → Prop}
    (h : P ℝ (arch n)) : AtInf P := by
  intro w
  obtain rfl : w = default := Subsingleton.elim _ _
  let e₀ := InfinitePlace.Completion.ringEquivRealOfIsReal
    (v := (default : InfinitePlace ℚ)) Rat.isReal_infinitePlace
  constructor
  · intro e
    have eq : e = e₀ := by
      ext x
      simpa only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] using Real.ringHom_apply (e₀.symm.trans e) (e₀ x)
    rw [eq]
    exact h
  · intro e _
    let t := e.symm.trans e₀
    have hm := congrArg t Complex.I_sq
    rw [map_pow, map_neg, map_one] at hm
    exact False.elim (by nlinarith [sq_nonneg (t Complex.I)])

lemma real_lie (X : Matrix (Fin n) (Fin n) ℝ) (Y : Slices n) :
    lie (arch n) X (realize (groupEquiv n) Y) =
      realize (groupEquiv n) (fun x => lieDeriv X (Y x)) := by
  funext g
  change deriv (fun t : ℝ => flatten n Y (groupEquiv n (g * arch n (expGL (t • X))))) 0 =
    (lieDeriv X (Y (groupEquiv n g).1)).val (groupEquiv n g).2
  rw [coe_lieDeriv, lieDerivFun]
  simp only [map_mul, arch_map, flatten, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul,
    Prod.snd_mul, mul_one]

private lemma elementary (i j : Fin n) (Y : Slices n) :
    elementaryLieDerivative (arch n) i j (realize (groupEquiv n) Y) =
      realize (groupEquiv n) (act (HC.E i j) Y) := by
  have hz : lie (arch n) (single i j RCLike.I) (realize (groupEquiv n) Y) = 0 := by
    rw [real_lie, show (RCLike.I : ℝ) = 0 from rfl, Matrix.single_zero, lieDeriv_zero]
    rfl
  have he : HC.E i j = ι ((single i j (1 : ℝ)).map Complex.ofReal) := by
    have e : (single i j (1 : ℝ)).map Complex.ofReal = single i j 1 := by
      ext; simp [single, of_apply, apply_ite Complex.ofReal]
    rw [e]
    rfl
  funext g
  simp only [elementaryLieDerivative, hz, Pi.zero_apply, mul_zero, sub_zero,
    Module.finrank_self, Nat.cast_one, div_one, real_lie]
  rw [he]
  unfold act envelopingAction
  simp only [UniversalEnvelopingAlgebra.lift_ι_apply,
    show ∀ X : 𝔤, lieDerivHom X = lieDerivC X from fun _ => rfl, complex_direction]

def capelliWord (v : ℂ) (σ : Equiv.Perm (Fin n)) (bs : List (Fin n)) : 𝒰 :=
  bs.foldr (fun b a => HC.E (σ b) b * a +
    if σ b = b then (v + ((n : ℂ) - 1) / 2 - b.val) • a else 0) 1

def capelliElement (n : ℕ) (v : ℂ) : universalEnveloping (Fin n) :=
  ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) • capelliWord v σ (List.finRange n)

lemma capelli_central (n : ℕ) (v : ℂ) : capelliElement n v ∈ centerUniversalEnveloping (Fin n) := by
  have hw (σ : Equiv.Perm (Fin n)) (bs : List (Fin n)) :
      capelliWord v σ bs = HC.Capelli.word v σ id bs := by
    induction bs with
    | nil => rfl
    | cons i t ih =>
      have eq : capelliWord v σ (i :: t) = HC.E (σ i) i * capelliWord v σ t +
          if σ i = i then (v + ((n : ℂ) - 1) / 2 - i.val) • capelliWord v σ t else 0 := rfl
      rw [eq, ih]
      change _ = HC.Capelli.op (HC.Capelli.shift v i) (σ i) i * HC.Capelli.word v σ id t
      by_cases h : σ i = i <;>
        simp [HC.Capelli.op, HC.Capelli.shift, h, add_mul, Algebra.smul_def]
  simpa only [capelliElement, hw, HC.Capelli.det] using HC.Capelli.central n v

private lemma word_action (v : ℂ) (σ : Equiv.Perm (Fin n)) (bs : List (Fin n)) (Y : Slices n) :
    bs.foldr (fun b f x => elementaryLieDerivative (arch n) (σ b) b f x +
      if σ b = b then (v + ((n : ℂ) - 1) / 2 - b.val) * f x else 0)
      (realize (groupEquiv n) Y) =
    realize (groupEquiv n) (act (capelliWord v σ bs) Y) := by
  induction bs with
  | nil =>
    unfold act
    simp only [capelliWord, List.foldr_nil, map_one, Module.End.one_apply]
  | cons b bs ih =>
    rw [List.foldr_cons, ih, elementary]
    funext g
    have eq : capelliWord v σ (b :: bs) = HC.E (σ b) b * capelliWord v σ bs +
        if σ b = b then (v + ((n : ℂ) - 1) / 2 - b.val) • capelliWord v σ bs else 0 := rfl
    rw [eq]
    by_cases h : σ b = b <;>
      simp only [h, ↓reduceIte, realize, act, flatten, LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_apply, map_add, map_mul, map_smul, add_zero, Module.End.mul_apply,
        LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, SetLike.val_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]

theorem capelli_action (v : ℂ) (Y : Slices n) :
    capelli (arch n) v (realize (groupEquiv n) Y) =
      realize (groupEquiv n) (act (capelliElement n v) Y) := by
  funext g
  simp only [capelli, word_action]
  simp only [capelliElement, realize, act, flatten, LinearMap.coe_mk,
    AddHom.coe_mk, Function.comp_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private def realization (n : ℕ) : Slices n →ₗ[ℂ] AdelicFunction ℚ n where
  toFun := realize (groupEquiv n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A finite-dimensional central orbit in the FC model supplies the orbit
required by gln. -/
lemma finite_capelli (Y : Slices n) (hy : IsZFinite ℂ (Center n) Y) :
    ∃ U : Submodule ℂ (AdelicFunction ℚ n), FiniteDimensional ℂ U ∧
      realize (groupEquiv n) Y ∈ U ∧ AtInf fun _ _ j => ∀ v, ∀ ψ ∈ U, capelli j v ψ ∈ U := by
  have := orbit_finite hy
  refine ⟨(orbit (Center n) Y).map (realization n), inferInstance,
    ⟨Y, self_mem_orbit _, rfl⟩, infinity_test ?_⟩
  rintro v _ ⟨X, hX, rfl⟩
  change capelli (arch n) v (realize (groupEquiv n) X) ∈ _
  rw [capelli_action]
  exact ⟨_, orbit_le hX (mem_orbit.mpr ⟨⟨_, capelli_central n v⟩, rfl⟩), rfl⟩

private def fcMap (n : ℕ) : automorphicForms (Fin n) →ₗ[ℂ] AdelicFunction ℚ n where
  toFun f := realize (groupEquiv n) (archSlices f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma form_isAut (f : automorphicForms (Fin n)) :
    IsAut (realize (groupEquiv n) (archSlices f)) := by
  have e : act (1 : 𝒰) (archSlices f) = archSlices f := by
    funext x
    rw [act, map_one, Module.End.one_apply]
  have hs := derivative_smfin f 1
  have hi := derivative_inv f 1
  rw [e] at hs hi
  exact ⟨hs, hi, finite_capelli _ f.property.zFinite, form_growth f⟩

/-- The FC space transported to gln is stable if its first derivatives have
moderate growth. -/
lemma stable_fc [NeZero n] (hg : FirstGrowth) :
    AutomorphicRepresentation.Stable (fcMap n).range := by
  rintro _ ⟨f, rfl⟩
  refine ⟨infinity_test ?_, ?_, ?_⟩
  · intro X
    change lie (arch n) X (realize (groupEquiv n) (archSlices f)) ∈ _
    rw [real_lie]
    let u : 𝒰 := ι (X.map Complex.ofReal)
    have e : act u (archSlices f) = fun x => lieDeriv X (archSlices f x) := by
      funext x
      rw [act, envelopingAction, show u = ι (X.map Complex.ofReal) from rfl, UniversalEnvelopingAlgebra.lift_ι_apply]
      rw [← complex_direction X]; rfl
    rw [← e]
    exact ⟨⟨_, all_derivatives hg u f⟩, rfl⟩
  · intro k hk
    refine ⟨⟨_, compact_translate f (mixedGL k) (mixedGL_orthogonal k hk)⟩, ?_⟩
    funext g
    change f.val (groupEquiv n g * (1, mixedGL k)) = f.val (groupEquiv n (g * jArch k))
    rw [map_mul, mixed_map]
  · intro t
    refine ⟨⟨_, f.property.rightTranslate (matrixEquiv finEquiv n t)⟩, ?_⟩
    funext g
    change f.val ((groupEquiv n g).1 * matrixEquiv finEquiv n t, (groupEquiv n g).2) =
      f.val (groupEquiv n (g * finiteAdelicInclusion t))
    rw [map_mul, finite_group_map]
    change _ = f.val ((groupEquiv n g).1 * matrixEquiv finEquiv n t, (groupEquiv n g).2 * 1)
    rw [mul_one]

theorem regular (hg : FirstGrowth) : Regular coordinates := by
  intro n _ f z
  refine ⟨(fcMap n).range, stable_fc hg, ?_, ⟨⟨_, all_derivatives hg z.val f⟩, rfl⟩⟩
  rintro _ ⟨x, rfl⟩
  exact form_isAut x

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.capelli_action
#print axioms GlnChallenge.Draft.Rational.form_isAut
#print axioms GlnChallenge.Draft.Rational.regular
