module
public import CenterGrowth
public import CentralConjugation
public import MixedReal
public import TraceTransport

/-! # Reduction of stability to growth of first derivatives

Central finiteness of a fixed derivative follows by commuting the same
annihilating ideal through the operator. The other algebraic conditions are
likewise preserved. Thus a first-order estimate for FC forms suffices for all
orders. A similar argument isolates the central action in compact translates.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter
open Matrix Matrix.GeneralLinearGroup AutomorphicForm Transport
open scoped IsDedekindDomain.FiniteAdeleRing Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "H" => GL (Fin n) 𝔸ᶠ[ℤ, ℚ]
local notation "G" => GL (Fin n) ℝ
local notation "𝔤" => Matrix (Fin n) (Fin n) ℂ

lemma derivative_zFinite (f : automorphicForms (Fin n)) (u : universalEnveloping (Fin n)) :
    IsZFinite ℂ (Center n) (act u (archSlices f)) := by
  obtain ⟨I, hI, hann⟩ := (show IsZFinite ℂ (Center n) (archSlices f) from f.property.zFinite)
  refine ⟨I, hI, fun z hz => ?_⟩
  funext x
  have h : envelopingAction z.val (archSlices f x) = 0 := congrFun (hann z hz) x
  change envelopingAction z.val (envelopingAction u (archSlices f x)) = 0
  rw [← Module.End.mul_apply, ← map_mul, ← Subalgebra.mem_center_iff.mp z.property u,
    map_mul, Module.End.mul_apply, h, map_zero]

lemma derivative_iff_growth (f : automorphicForms (Fin n)) (u : universalEnveloping (Fin n)) :
    IsAutomorphicForm (flatten n (act u (archSlices f))) ↔
      ∀ x, IsSlowlyIncreasing (act u (archSlices f) x).val := by
  refine ⟨fun h => h.slowlyIncreasing, fun hg => ?_⟩
  obtain ⟨U, ho, hc, hU⟩ := f.property.right_invariant
  have hfix (v : H) (hv : v ∈ U) (x : H) :
      act u (archSlices f) (x * v) = act u (archSlices f) x := by
    have eq : archSlices f (x * v) = archSlices f x :=
      Subtype.ext (funext fun y => hU v hv (x, y))
    simp only [act, eq]
  refine ⟨smooth_of_level _ U ho hfix, ?_, ⟨U, ho, hc, ?_⟩, ?_, derivative_zFinite f u, hg⟩
  · intro γ hγ x
    exact left_action u γ.2 (archSlices f (γ.1 * x.1)) (archSlices f x.1)
      (fun y => f.property.left_invariant γ hγ (x.1, y)) x.2
  · intro v hv x
    exact congrArg (fun φ : smoothGL (Fin n) => φ.val x.2) (hfix v hv x.1)
  · exact kFinite_enveloping u (archSlices f) f.property.kFinite

/-- A separate bound for each real first derivative of each FC slice. -/
def FirstGrowth : Prop :=
  ∀ (n : ℕ) [NeZero n] (f : automorphicForms (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ)
    (x : GL (Fin n) 𝔸ᶠ[ℤ, ℚ]), IsSlowlyIncreasing (lieDeriv X (archSlices f x)).val

lemma all_derivatives [NeZero n] (hg : FirstGrowth) (u : universalEnveloping (Fin n)) :
    ∀ f : automorphicForms (Fin n), IsAutomorphicForm (flatten n (act u (archSlices f))) := by
  obtain ⟨t, rfl⟩ := (show Function.Surjective
    (UniversalEnvelopingAlgebra.mkAlgHom ℂ 𝔤) from RingCon.mkₐ_surjective _) u
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    intro f
    unfold act
    simp only [AlgHom.commutes, Module.algebraMap_end_apply]
    exact f.property.const_smul c
  | ι X =>
    intro f
    apply (derivative_iff_growth f _).mpr
    intro x
    simp only [act, envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply']
    exact (hg n f (X.map Complex.re) x).add
      ((hg n f (X.map Complex.im) x).const_mul Complex.I)
  | mul a b ha hb =>
    intro f
    unfold act
    simp only [map_mul, Module.End.mul_apply]
    exact ha ⟨_, hb f⟩
  | add a b ha hb =>
    intro f
    unfold act
    simp only [map_add, LinearMap.add_apply]
    exact (ha f).add (hb f)

/-- Growth is unchanged in kind by real right translation. -/
lemma growth_translate {φ : G → ℂ} (hφ : IsSlowlyIncreasing φ) (g : G) :
    IsSlowlyIncreasing (fun y => φ (y * g)) := by
  obtain ⟨c, N, hc⟩ := hφ
  refine ⟨|c| * ((n : ℝ) * gnorm g) ^ N, N, fun y => ?_⟩
  have hle := Rational.gnorm_product y g
  rw [mul_right_comm] at hle
  rw [mul_assoc, ← mul_pow]
  exact (hc _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (gnorm_nonneg _) hle _)
    (pow_nonneg (gnorm_nonneg _) _) (abs_nonneg _))

/-- The only condition to check for a compact right translation is central finiteness. -/
lemma translate_iff_zFinite (f : automorphicForms (Fin n))
    (k : G) (hk : k ∈ orthogonalSubgroup (Fin n)) :
    IsAutomorphicForm (flatten n (translate (archSlices f) (1, k))) ↔
      IsZFinite ℂ (Center n) (translate (archSlices f) (1, k)) := by
  refine ⟨fun h => h.zFinite, fun hz => ?_⟩
  obtain ⟨U, ho, hc, hU⟩ := f.property.right_invariant
  have eq (x : H) (y : G) :
      (translate (archSlices f) (1, k) x).val y = f.val (x, y * k) := by
    simp only [translate, mul_one, archSlices_apply_apply]
  have hfix (v : H) (hv : v ∈ U) (x : H) :
      translate (archSlices f) (1, k) (x * v) = translate (archSlices f) (1, k) x := by
    apply Subtype.ext
    funext y
    rw [eq, eq]
    exact hU v hv (x, y * k)
  refine ⟨smooth_of_level _ U ho hfix, ?_, ⟨U, ho, hc, ?_⟩, ?_, hz, ?_⟩
  · intro γ hγ x
    change f.val ((γ * x) * (1, k)) = f.val (x * (1, k))
    rw [mul_assoc]
    exact f.property.left_invariant γ hγ _
  · intro v hv x
    exact congrArg (fun φ : smoothGL (Fin n) => φ.val x.2) (hfix v hv x.1)
  · let K := (⊥ : Subgroup H).prod (orthogonalSubgroup (Fin n))
    let t : K := ⟨(1, k), Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _, hk⟩⟩
    have : FiniteDimensional ℂ (rightTranslateSpan K ℂ f.val) := f.property.kFinite
    apply Submodule.finiteDimensional_of_le (S₂ := rightTranslateSpan K ℂ f.val)
    apply Submodule.span_le.mpr
    apply Set.range_subset_iff.mpr
    intro v
    exact Submodule.subset_span ⟨v * t, funext fun x => congrArg f.val (mul_assoc x v.val t.val).symm⟩
  · intro x
    exact growth_translate (f.property.slowlyIncreasing (x * 1)) k

private def atRight (k : G) (φ : smoothGL (Fin n)) : smoothGL (Fin n) :=
  ⟨fun y => φ.val (y * k), smooth_translate φ k⟩

private abbrev cpx (k : G) : GL (Fin n) ℂ := GeneralLinearGroup.map Complex.ofRealHom k

local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)

private lemma real_adj (k : G) (X : Matrix (Fin n) (Fin n) ℝ)
    (φ : smoothGL (Fin n)) :
    envelopingAction (HC.adj (cpx k) (ι (X.map Complex.ofReal))) (atRight k φ) =
      atRight k (envelopingAction (ι (X.map Complex.ofReal)) φ) := by
  have he : (cpx k).val * X.map Complex.ofReal * (cpx k)⁻¹.val =
      (k.val * X * k⁻¹.val).map Complex.ofReal := by
    change Complex.ofRealHom.mapMatrix k.val * Complex.ofRealHom.mapMatrix X *
      Complex.ofRealHom.mapMatrix k⁻¹.val = Complex.ofRealHom.mapMatrix _
    rw [map_mul, map_mul]
  rw [HC.adj_ι, he, envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply]
  change lieDerivC _ (atRight k φ) = atRight k (lieDerivC _ φ)
  rw [complex_direction, complex_direction]
  apply Subtype.ext
  funext y
  change (lieDeriv _ (atRight k φ)).val y = (lieDeriv X φ).val (y * k)
  rw [coe_lieDeriv, coe_lieDeriv, lieDerivFun, lieDerivFun]
  simp only [atRight, mul_assoc y, exp_conjugate]

private lemma enveloping_adj (k : G) (u : universalEnveloping (Fin n)) :
    ∀ φ : smoothGL (Fin n), envelopingAction (HC.adj (cpx k) u) (atRight k φ) =
      atRight k (envelopingAction u φ) := by
  obtain ⟨t, rfl⟩ := (show Function.Surjective
    (UniversalEnvelopingAlgebra.mkAlgHom ℂ 𝔤) from RingCon.mkₐ_surjective _) u
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    intro φ
    simp only [AlgHom.commutes, Module.algebraMap_end_apply]
    rfl
  | «ι» X =>
    intro φ
    change envelopingAction (HC.adj (cpx k) (ι X)) (atRight k φ) =
      atRight k (envelopingAction (ι X) φ)
    have he : X = (X.map Complex.re).map Complex.ofReal +
        Complex.I • (X.map Complex.im).map Complex.ofReal := by
      ext i j
      simp [mul_comm Complex.I, Complex.re_add_im]
    rw [he, map_add, map_smul, map_add, map_smul, map_add, map_smul,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, real_adj, real_adj]
    rfl
  | mul a b ha hb =>
    intro φ
    simp only [map_mul, Module.End.mul_apply, hb, ha]
  | add a b ha hb =>
    intro φ
    simp only [map_add, LinearMap.add_apply, hb, ha]
    rfl

/-- Right translation by an orthogonal matrix preserves the FC form space. -/
theorem compact_translate (f : automorphicForms (Fin n))
    (k : G) (hk : k ∈ orthogonalSubgroup (Fin n)) :
    IsAutomorphicForm (flatten n (translate (archSlices f) (1, k))) := by
  apply (translate_iff_zFinite f k hk).mpr
  obtain ⟨I, hI, hann⟩ := (show IsZFinite ℂ (Center n) (archSlices f) from f.property.zFinite)
  refine ⟨I, hI, fun z hz => ?_⟩
  funext x
  have h : envelopingAction z.val (archSlices f (x * 1)) = 0 := congrFun (hann z hz) _
  have eq := enveloping_adj k z.val (archSlices f (x * 1))
  rw [HC.adj_central, h] at eq
  exact eq

end GlnChallenge.Draft.JointCenter
end
end
#print axioms GlnChallenge.Draft.JointCenter.derivative_iff_growth
#print axioms GlnChallenge.Draft.JointCenter.all_derivatives
#print axioms GlnChallenge.Draft.JointCenter.translate_iff_zFinite

#print axioms GlnChallenge.Draft.JointCenter.compact_translate
