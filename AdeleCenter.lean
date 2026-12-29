/- Central eigenvalues of adelic forms with trivial positive real central action. -/
module
public import FormalConjecturesForMathlib.NumberTheory.Hecke.AdelicAction
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft

open Matrix Matrix.GeneralLinearGroup
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Rat.HeightOneSpectrum
open scoped IsDedekindDomain.FiniteAdeleRing

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

private theorem compactPower {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K U : Subgroup G) (hK : IsCompact (K : Set G))
    (hU : IsOpen (U : Set G)) (g : G) (hg : g ∈ K) :
    ∃ n : ℕ, 0 < n ∧ g ^ n ∈ U := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfin := (U.subgroupOf K).quotient_finite_of_isOpen (K.subgroupOf_isOpen U hU)
  have hi : U.relIndex K ≠ 0 :=
    Subgroup.finiteIndex_iff.mp (Subgroup.finiteIndex_iff_finite_quotient.mpr hfin)
  obtain ⟨n, hn, _, hn'⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hi hg
  exact ⟨n, hn, hn'.1⟩

private theorem invIntegral (p : Nat.Primes) (w : HeightOneSpectrum ℤ)
    (hw : w ≠ placeOfPrime p) :
    ((p.val : w.adicCompletion ℚ)⁻¹) ∈ w.adicCompletionIntegers ℚ := by
  let q := primesEquiv w
  have hq : q.val ≠ p.val := by
    intro he
    apply hw
    exact primesEquiv.eq_symm_apply.mpr (Subtype.ext he)
  have h := Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes q.2 p.2).mpr hq)
  have hm : (adicCompletion.padicEquiv w) ((p.val : w.adicCompletion ℚ)⁻¹) ∈
      PadicInt.subring q := by
    change ‖(adicCompletion.padicEquiv w) _‖ ≤ 1
    rw [map_inv₀, map_natCast, norm_inv, h, inv_one]
  obtain ⟨x, hx, he⟩ := (adicCompletion.padicEquiv_bijOn w).surjOn hm
  exact (adicCompletion.padicEquiv w).injective he ▸ hx

private def ratUnit (p : Nat.Primes) : ℚˣ :=
  Units.mk0 p.val (Nat.cast_ne_zero.mpr p.2.ne_zero)

private def rationalFinite (p : Nat.Primes) : 𝔸ᶠ[ℤ, ℚ]ˣ :=
  Units.map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]) (ratUnit p)

private theorem natNe (p : Nat.Primes) (w : HeightOneSpectrum ℤ) :
    (p.val : w.adicCompletion ℚ) ≠ 0 := by
  have hn : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  simpa only [map_natCast] using (map_ne_zero (algebraMap ℚ (w.adicCompletion ℚ))).mpr hn

private def localUnit (p : Nat.Primes) : 𝔸ᶠ[ℤ, ℚ]ˣ := by
  let v := placeOfPrime p
  let a := (p.val : v.adicCompletion ℚ)
  have ha : a ≠ 0 := natNe p v
  refine ⟨singleAt v a 1, singleAt v a⁻¹ 1, ?_, ?_⟩ <;>
    ext w <;> rcases eq_or_ne w v with rfl | h <;> simp [*, singleAt_apply_of_ne]

variable {m : ℕ}
private theorem localScalar (p : Nat.Primes) :
    padicToFiniteAdeles p (GeneralLinearGroup.scalar (Fin m) (padicUnit p)) =
      GeneralLinearGroup.scalar (Fin m) (localUnit p) := by
  rw [padicToFiniteAdeles, MonoidHom.comp_apply, GeneralLinearGroup.map_scalar]
  apply Units.ext
  rw [coe_localGL, coe_scalar, coe_scalar]
  ext i j w
  rcases eq_or_ne w (placeOfPrime p) with rfl | hw
  · rw [localMatrix_apply_self, Matrix.scalar_apply]
    by_cases he : i = j <;> simp [he, Matrix.scalar_apply, localUnit]
  · rw [localMatrix_apply_of_ne hw]
    by_cases he : i = j <;> simp [he, Matrix.scalar_apply, localUnit, singleAt_apply_of_ne hw,
      Matrix.one_apply]

private theorem integralAway (p : Nat.Primes) :
    GeneralLinearGroup.scalar (Fin m) (localUnit p * (rationalFinite p)⁻¹) ∈
      integralAdelicSubgroup (Fin m) := by
  have hp : ∀ w : HeightOneSpectrum ℤ, (p.val : w.adicCompletion ℚ) ≠ 0 :=
    natNe p
  have hpos (w : HeightOneSpectrum ℤ) : algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] (p.val : ℚ) w =
      (p.val : w.adicCompletion ℚ) :=
    map_natCast ((evalRingHom ℤ ℚ w).comp (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ])) _
  have hneg (w : HeightOneSpectrum ℤ) : algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] (p.val : ℚ)⁻¹ w =
      (p.val : w.adicCompletion ℚ)⁻¹ :=
    (map_inv₀ ((evalRingHom ℤ ℚ w).comp (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ])) (p.val : ℚ)).trans
       (congrArg Inv.inv (hpos w))
  constructor
  · intro i j
    rw [coe_scalar, Matrix.scalar_apply]
    rcases eq_or_ne i j with rfl | h
    · rw [diagonal_apply_eq]
      intro w
      change (singleAt (K := ℚ) (placeOfPrime p) (p.val : (placeOfPrime p).adicCompletion ℚ) 1 * algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]
        (p.val : ℚ)⁻¹) w ∈ _
      rw [FiniteAdeleRing.mul_apply, hneg]
      rcases eq_or_ne w (placeOfPrime p) with rfl | hw
      · rw [singleAt_apply_self, mul_inv_cancel₀ (hp _)]
        exact one_mem _
      · rw [singleAt_apply_of_ne hw, map_one, one_mul]
        exact invIntegral p w hw
    · rw [diagonal_apply_ne _ h]
      exact zero_mem _
  · intro i j
    rw [← map_inv, _root_.mul_inv_rev, inv_inv, coe_scalar, Matrix.scalar_apply]
    rcases eq_or_ne i j with rfl | h
    · rw [diagonal_apply_eq]
      intro w
      change (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] (p.val : ℚ) *
        singleAt (K := ℚ) (placeOfPrime p) (p.val : (placeOfPrime p).adicCompletion ℚ)⁻¹ 1) w ∈ _
      rw [FiniteAdeleRing.mul_apply, hpos]
      rcases eq_or_ne w (placeOfPrime p) with rfl | hw
      · rw [singleAt_apply_self, mul_inv_cancel₀ (hp _)]
        exact one_mem _
      · rw [singleAt_apply_of_ne hw, map_one, mul_one]
        exact natCast_mem _ _
    · rw [diagonal_apply_ne _ h]
      exact zero_mem _

section Forms

/-- Translating by the rational scalar p at every finite place is trivial
if the positive real center fixes the form. -/
private theorem rationalAction (p : Nat.Primes) (f : automorphicForms (Fin m))
    (hinv : ∀ x : GL (Fin m) 𝔸ᶠ[ℤ, ℚ], ∀ y w : GL (Fin m) ℝ, ∀ t : ℝ,
      0 < t → w.val = t • y.val → f.val (x,w) = f.val (x,y)) :
    rightTranslation (Fin m) (GeneralLinearGroup.scalar (Fin m) (rationalFinite p)) f = f := by
  let a := GeneralLinearGroup.scalar (Fin m) (rationalFinite p)
  let b : GL (Fin m) ℝ := GeneralLinearGroup.scalar (Fin m) (Units.map (algebraMap ℚ ℝ).toMonoidHom (ratUnit p))
  have hd : (a, b) ∈ ratDiagonal (Fin m) := by
    refine ⟨GeneralLinearGroup.scalar (Fin m) (ratUnit p), ?_⟩
    exact Prod.ext (GeneralLinearGroup.map_scalar _ _) (GeneralLinearGroup.map_scalar _ _)
  apply Subtype.ext
  funext ⟨x, y⟩
  change f.val (x * a, y) = f.val (x, y)
  have ha : a * x = x * a := GeneralLinearGroup.scalar_commute _ _
  rw [← ha]
  refine (hinv (a * x) y (b * y) (p.val : ℝ) (by exact_mod_cast p.2.pos) ?_).symm.trans
    (f.property.left_invariant (a, b) hd (x, y))
  rw [Units.val_mul, coe_scalar, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  change (algebraMap ℚ ℝ (p.val : ℚ)) • y.val = _
  rw [map_natCast]

/-- A central Hecke eigenvalue is a root of unity if the real positive center
acts trivially. The p-local scalar divided by the global rational scalar is
integral with integral inverse everywhere. Compactness puts a positive power
of this element in the open subgroup fixing the form. -/
theorem centralPower (p : Nat.Primes) (f : automorphicForms (Fin m)) (z : ℂ)
    (hne : f ≠ 0)
    (hinv : ∀ x : GL (Fin m) 𝔸ᶠ[ℤ, ℚ], ∀ y w : GL (Fin m) ℝ, ∀ t : ℝ,
      0 < t → w.val = t • y.val → f.val (x,w) = f.val (x,y))
    (heig : localRepresentation p (GeneralLinearGroup.scalar (Fin m) (padicUnit p)) f =
      z • f) : ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  let a := GeneralLinearGroup.scalar (Fin m) (rationalFinite p)
  let u := GeneralLinearGroup.scalar (Fin m) (localUnit p * (rationalFinite p)⁻¹)
  let T := rightTranslation (Fin m)
  have ha : T a f = f := rationalAction p f hinv
  have hu : T u f = z • f := by
    change T (padicToFiniteAdeles p (GeneralLinearGroup.scalar (Fin m) (padicUnit p))) f =
      z • f at heig
    have he : u * a = GeneralLinearGroup.scalar (Fin m) (localUnit p) := by
      unfold u a
      rw [← map_mul, inv_mul_cancel_right]
    rw [localScalar, ← he, map_mul, Module.End.mul_apply, ha] at heig
    exact heig
  obtain ⟨U, hU, _, hfix⟩ := f.property.right_invariant
  obtain ⟨n, hn, hun⟩ := compactPower (integralAdelicSubgroup (Fin m)) U
    isCompact_integralAdelicSubgroup hU u (integralAway p)
  have hpow : ∀ j : ℕ, T (u ^ j) f = z ^ j • f := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, map_mul, Module.End.mul_apply, hu, map_smul, ih, smul_smul,
        ← pow_succ']
  have hfixed : T (u ^ n) f = f :=
    Subtype.ext (funext (hfix (u ^ n) hun))
  refine ⟨n, hn, smul_left_injective ℂ hne ?_⟩
  change z ^ n • f = (1 : ℂ) • f
  rw [← hpow, hfixed, one_smul]

end Forms
end GlnChallenge.Draft
end
end

#print axioms GlnChallenge.Draft.centralPower
