import CyclicCenter
import RationalDecomposition

/-!
# Arithmetic translates of real restrictions

Intertwiners on the compact orbit are determined by the image of the
generating vector. Restrict their values to the real group. These
restrictions detect the generating image by rational reduction. Their
left translates under integral matrices form a finite set because the
finite compact action has finite image on the whole compact type.
-/

noncomputable section
namespace GlnChallenge.Draft.Rational.KTypes
open NumberField Matrix IsDedekindDomain
open RamanujanSelberg (G Ad)
open AutomorphicRepresentation (IsAut rt finiteAdelicInclusion jArch InfiniteAdeleSpace)
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "D" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))
local notation "Z" => GL (Fin n) ℤ
local notation "L" => GL (Fin n) ℝ
local notation "F" => GL (Fin n) AF
local notation "I" => GeneralLinearGroup.map (Int.castRingHom AF)
local notation "Q" => GeneralLinearGroup.map (Int.castRingHom ℚ)
local notation "R" => GeneralLinearGroup.map (Int.castRingHom ℝ)

theorem orbit_induction {φ : Space n} {C : orbit φ → Prop} (v : orbit φ)
    (hk : ∀ k : K n, C (act φ k ⟨φ,orbit_mem φ⟩))
    (hz : C 0) (ha : ∀ a b, C a → C b → C (a+b))
    (hs : ∀ (c : ℂ) a, C a → C (c • a)) : C v := by
  obtain ⟨v,hv⟩ := v
  change v ∈ Submodule.span ℂ (Set.range fun k : K n => rt k.val φ) at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,rfl⟩ := hx
    exact hk k
  | zero => exact hz
  | add x y hx hy h1 h2 => exact ha _ _ h1 h2
  | smul c x hx h => exact hs c _ h

/-- The unique compact intertwiner with the prescribed image of φ,
when the given vector lies in the range of evaluation. -/
def transfer (φ : Space n) (U : Part n) (u : U) : orbit φ →ₗ[ℂ] Space n :=
  (show maps (act φ) ⊤ from (evaluate φ ⊤).leftInverse u.val).val

def restrictFamily (φ : Space n) (U : Part n) (y : orbit φ) (u : U) (x : L) : ℂ :=
  transfer φ U u y (arch n x)

theorem transfer_act (φ : Space n) (U : Part n) (u : U) (k : K n) (y : orbit φ) :
    transfer φ U u (act φ k y) = rt k.val (transfer φ U u y) := by
  let T : maps (act φ) ⊤ := (evaluate φ ⊤).leftInverse u.val
  exact (T.property y).2 k

variable {φ : Space n} {U : Part n}

theorem transfer_eval (hU : U ≤ LinearMap.range (evaluate φ ⊤)) (u : U) :
    transfer φ U u ⟨φ,orbit_mem φ⟩ = u.val := by
  obtain ⟨T,hT⟩ := hU u.property
  change evaluate φ ⊤ ((evaluate φ ⊤).leftInverse u.val) = u.val
  rw [← hT, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (CentralOrbit.evaluate_injective _ _))]

theorem transfer_rt (hU : U ≤ LinearMap.range (evaluate φ ⊤)) (u : U) (k : K n) :
    transfer φ U u (act φ k ⟨φ,orbit_mem φ⟩) = rt k.val u.val := by
  rw [transfer_act, transfer_eval hU]

theorem transfer_inv (hU : U ≤ LinearMap.range (evaluate φ ⊤)) (hu : ∀ f ∈ U, IsAut f)
    (u : U) (y : orbit φ) (γ : GL (Fin n) ℚ) (x : G ℚ n) :
    transfer φ U u y (D γ * x) = transfer φ U u y x := by
  induction y using orbit_induction with
  | hk k =>
    rw [transfer_rt hU]
    change u.val (D γ * x * k.val) = u.val (x * k.val)
    rw [mul_assoc, (hu u.val u.property).inv]
  | hz => rw [map_zero]; rfl
  | ha a b h₁ h₂ => rw [map_add,Pi.add_apply,Pi.add_apply,h₁,h₂]
  | hs c a h => rw [map_smul,Pi.smul_apply,Pi.smul_apply,h]

def finK (a : integerGL n) : K n :=
  ⟨finiteAdelicInclusion a.val, Subgroup.subset_closure
    ⟨1,(unitaryGroup (Fin n) (InfiniteAdeleSpace ℚ)).one_mem, a.val,
      by rw [map_one,one_mul], (atFinite _).mp a.property⟩⟩

theorem restrictInjective (hU : U ≤ LinearMap.range (evaluate φ ⊤)) (hu : ∀ f ∈ U, IsAut f) :
    ∀ u : U, (∀ y x, restrictFamily φ U y u x = 0) → u = 0 := by
  intro u h
  apply Subtype.ext
  funext x
  obtain ⟨γ,a,y,ha,hx⟩ := finite_real x
  let k := finK ⟨a,ha⟩
  have e := h (act φ k ⟨φ,orbit_mem φ⟩) y
  unfold restrictFamily at e
  rw [transfer_rt hU] at e
  change u.val x = 0
  rw [← (hu u.val u.property).inv γ x,hx]
  exact e

/-- On every vector in the compact orbit, the purely finite integral
translations have finite image. -/
private lemma finite_at (hφ : IsAut φ) (y : orbit φ) :
    (Set.range fun a : integerGL n => (act φ (finK a) y).val).Finite := by
  induction y using orbit_induction with
  | hk k =>
    obtain ⟨r,_,b,hb,he⟩ := decompose k
    refine ((finite_right hφ).image (rt (jArch r))).subset ?_
    rintro _ ⟨a,rfl⟩
    refine ⟨_,⟨a.val*b,(integerGL n).mul_mem a.property hb,rfl⟩,?_⟩
    change rt (jArch r) (rt (finiteAdelicInclusion (a.val*b)) φ) =
      rt (finiteAdelicInclusion a.val) (rt k.val φ)
    rw [compose,compose,map_mul,he,← mul_assoc,commute,mul_assoc]
  | hz =>
    simp only [map_zero,ZeroMemClass.coe_zero]
    exact Set.finite_range_const
  | ha x y hx hy =>
    refine (Set.Finite.image2 (· + ·) hx hy).subset ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,_,⟨a,rfl⟩,congrArg Subtype.val (map_add (act φ (finK a)) x y).symm⟩
  | hs c x hx =>
    refine (hx.image (c • ·)).subset ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,congrArg Subtype.val (map_smul (act φ (finK a)) c x).symm⟩

theorem finite_actions (hφ : IsAut φ) :
    (Set.range fun a : integerGL n => act φ (finK a)).Finite := by
  have : FiniteDimensional ℂ (orbit φ) := orbit_finite hφ
  let b := Module.finBasis ℂ (orbit φ)
  let T := fun f : Module.End ℂ (orbit φ) => fun i => (f (b i)).val
  have hi : Function.Injective T := by
    intro f g e
    exact b.ext fun i => Subtype.ext (congrFun e i)
  refine Set.Finite.of_injOn (f := T) ?_ hi.injOn
    (Set.Finite.pi' fun i => finite_at hφ (b i))
  rintro _ ⟨a,rfl⟩ i
  exact ⟨a,rfl⟩

private lemma integral_map (γ : Z) : I γ ∈ integerGL n := by
  apply (atFinite _).mpr
  intro i j v
  let f := (FiniteAdeleRing.evalRingHom (𝓞 ℚ) ℚ v).comp (Int.castRingHom AF)
  have hv (z : ℤ) : f z ∈ v.adicCompletionIntegers ℚ := by
    rw [show f z = (z : v.adicCompletion ℚ) by simpa only [Int.cast_id] using map_intCast f z]
    exact intCast_mem (v.adicCompletionIntegers ℚ).toSubring z
  rw [← map_inv]
  exact ⟨hv (γ.val i j), hv (γ⁻¹.val i j)⟩

private lemma diag (γ : Z) : groupEquiv n (D (Q γ)) =
    (matrixEquiv finEquiv n (I γ), R γ) := by
  rw [diagonal_map]
  apply Prod.ext <;> apply Units.ext <;> apply Matrix.ext <;> intro i j
  · change algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] ((γ.val i j : ℤ) : ℚ) =
      finEquiv ((γ.val i j : ℤ) : AF)
    rw [map_intCast,map_intCast]
  · change algebraMap ℚ ℝ ((γ.val i j : ℤ) : ℚ) = ((γ.val i j : ℤ) : ℝ)
    rw [map_intCast]

private lemma move (γ : Z) (x : L) :
    D (Q γ) * (arch n x * finiteAdelicInclusion ((I γ)⁻¹)) = arch n (R γ * x) := by
  apply (groupEquiv n).injective
  rw [map_mul,diag,map_mul _ (arch _ _),arch_map,arch_map,finite_group_map,map_inv]
  apply Prod.ext <;> simp

/-- The integer group permutes the real restrictions through the action of
its inverse on the finite compact factor. -/
theorem restrict_translate (hU : U ≤ LinearMap.range (evaluate φ ⊤))
    (hu : ∀ f ∈ U, IsAut f) (γ : Z) (y : orbit φ) (u : U) (x : L) :
    restrictFamily φ U y u (R γ * x) =
      restrictFamily φ U (act φ (finK ⟨(I γ)⁻¹,(integerGL n).inv_mem (integral_map γ)⟩) y) u x := by
  unfold restrictFamily
  rw [← move, transfer_inv hU hu,transfer_act]
  rfl

theorem restrictFinite (hφ : IsAut φ) (hU : U ≤ LinearMap.range (evaluate φ ⊤))
    (hu : ∀ f ∈ U, IsAut f) :
    (Set.range fun γ : Z => fun y u x => restrictFamily φ U y u (R γ * x)).Finite := by
  let f := fun T : Module.End ℂ (orbit φ) => fun y => restrictFamily φ U (T y)
  refine ((finite_actions hφ).image f).subset ?_
  rintro _ ⟨γ,rfl⟩
  exact ⟨_, ⟨⟨(I γ)⁻¹,(integerGL n).inv_mem (integral_map γ)⟩,rfl⟩,
    funext fun y => funext fun u => funext fun x => (restrict_translate hU hu γ y u x).symm⟩

end GlnChallenge.Draft.Rational.KTypes
end
#print axioms GlnChallenge.Draft.Rational.KTypes.transfer_rt
#print axioms GlnChallenge.Draft.Rational.KTypes.restrictInjective
#print axioms GlnChallenge.Draft.Rational.KTypes.restrictFinite
