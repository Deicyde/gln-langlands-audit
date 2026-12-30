import SupportComparison

/-!
# Finite central averaging on a cyclic space

The finite integral part of the centre has finite orbit on one generator.
Two representatives acting equally on the generator act equally on its
whole cyclic space. Averaging over these representatives makes the
matrix coefficient invariant even when several central characters occur.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents.Average
open Matrix NumberField
open AutomorphicRepresentation (Rep IsAut rt Stable finiteAdelicInclusion FiniteAdeleRingOf)
open RamanujanSelberg (Ad G RationalTimesCentre lie)
open KTypes (Space Part integerGL)
open JointCenter.System (scale time)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "A" => G ℚ n
local notation "J" => GL (Fin n) (FiniteAdeleRingOf ℚ)
local notation "D" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ)) (n := Fin n)

private def same (u v : A) : Part n where
  carrier := {f | ∀ g, f (u*g) = f (v*g)}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro f g hf hg x
    exact congrArg₂ (· + ·) (hf x) (hg x)
  smul_mem' := fun a f hf x => congrArg (a • ·) (hf x)

private theorem same_stable (u v : A) : Stable (same u v) := by
  intro f hf
  change ∀ x, f (u*x) = f (v*x) at hf
  have h (g : A) : rt g f ∈ same u v := by
    intro x
    simp only [rt,mul_assoc,hf]
  refine ⟨infinity_test ?_,fun _ _ => h _,fun _ => h _⟩
  intro X g
  simp only [lie,mul_assoc,hf]

def units (n : ℕ) : Subgroup (G ℚ n) :=
  Subgroup.center _ ⊓ (integerGL n).map finiteAdelicInclusion

lemma comm {u : A} (hu : u ∈ units n) (g : A) : u*g = g*u :=
  ((Subgroup.mem_center_iff.mp hu.1) g).symm

theorem representatives {φ : Space n} (hφ : IsAut φ) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → A), (∃ i, u i = 1) ∧
      (∀ i, u i ∈ units n) ∧ ∀ z ∈ units n, ∃ p : Equiv.Perm ι,
        ∀ i, ∀ f ∈ generated φ, ∀ g, f (u i * (z*g)) = f (u (p i) * g) := by
  let S := Set.range (fun z : units n => rt z.val φ)
  have hs : S.Finite := by
    apply (KTypes.finite_right hφ).subset
    rintro _ ⟨z,rfl⟩
    obtain ⟨a,ha,he⟩ := z.property.2
    exact ⟨a,ha,by rw [he]⟩
  have one : rt (1 : A) φ = φ := by funext x; simp [rt]
  have : Fintype S := hs.fintype
  have rep (i : S) : ∃ z : units n, rt z.val φ = i.val ∧ (i.val = φ → z.val = 1) := by
    by_cases h : i.val = φ
    · exact ⟨1,one.trans h.symm,fun _ => rfl⟩
    obtain ⟨z,hz⟩ := i.property
    exact ⟨z,hz,fun e => (h e).elim⟩
  choose u hu hu1 using rep
  refine ⟨S,inferInstance,fun i => (u i).val,⟨⟨φ,1,one⟩,hu1 ⟨φ,1,one⟩ rfl⟩,fun i => (u i).property,?_⟩
  intro z hz
  have mem (i : S) : rt z i.val ∈ S := by
    rw [← hu i,KTypes.compose]
    exact ⟨⟨z*(u i).val,(units n).mul_mem hz (u i).property⟩,rfl⟩
  let t : S → S := fun i => ⟨_,mem i⟩
  have inj : Function.Injective t := by
    intro i j h
    have e : rt z i.val = rt z j.val := congrArg Subtype.val h
    apply Subtype.ext
    funext g
    simpa [rt] using congrFun e (g*z⁻¹)
  let p := Equiv.ofBijective t (Finite.injective_iff_bijective.mp inj)
  refine ⟨p,fun i => ?_⟩
  have eq : rt (u (p i)).val φ = rt z i.val := hu (p i)
  have h : φ ∈ same ((u i).val*z) (u (p i)).val := by
    intro g
    rw [comm ((units n).mul_mem (u i).property hz),comm (u (p i)).property]
    change rt ((u i).val*z) φ g = rt (u (p i)).val φ g
    rw [eq,← hu i,KTypes.compose,comm (u i).property z]
  have le : generated φ ≤ same ((u i).val*z) (u (p i)).val :=
    sInf_le (show same ((u i).val*z) (u (p i)).val ∈ {B : Part n | Stable B ∧ φ ∈ B} from
      ⟨same_stable _ _,h⟩)
  intro f hf g
  rw [← mul_assoc]
  exact le hf g

abbrev weight {ι : Type} [Fintype ι] (u : ι → A) (d : A →* ℝ)
    (f h : Space n) (g : A) : ℂ :=
  ∑ i, (d g : ℂ) * f (u i * g) * star (h (u i * g))

structure Twist (c : ℂ) (d : A →* ℝ) : Prop where
  rational (γ : GL (Fin n) ℚ) : d (D γ) = 1
  real (y : GL (Fin n) ℝ) : d (arch n y) = (‖Complex.exp (c * time y)‖ ^ 2)⁻¹
  integral (a : J) : a ∈ integerGL n → d (finiteAdelicInclusion a) = 1

def CentralSplit (n : ℕ) : Prop :=
  ∀ z : (Ad ℚ)ˣ, ∃ (γ : GL (Fin n) ℚ) (t : ℝ) (a : GL (Fin n) (FiniteAdeleRingOf ℚ)),
    a ∈ integerGL n ∧ (∀ x : G ℚ n, finiteAdelicInclusion a * x = x * finiteAdelicInclusion a) ∧
    GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ)) γ * GeneralLinearGroup.scalar (Fin n) z =
      arch n (scale n t) * finiteAdelicInclusion a

variable {ι : Type} [Fintype ι] {c : ℂ} {u : ι → G ℚ n} {d : G ℚ n →* ℝ}

lemma Twist.one (hd : Twist c d) {z : A} (hz : z ∈ units n) : d z = 1 := by
  obtain ⟨a,ha,rfl⟩ := hz.2
  exact hd.integral _ ha

private def stabilizer (F : Space n) : Subgroup A where
  carrier := {x | ∀ g, F (x*g) = F g}
  one_mem' := fun g => by rw [one_mul]
  mul_mem' := by
    intro x y hx hy g
    rw [mul_assoc,hx,hy]
  inv_mem' := by
    intro x hx g
    exact (hx (x⁻¹*g)).symm.trans (by rw [mul_inv_cancel_left])

lemma scale_central (t : ℝ) (g : A) :
    arch n (scale n t) * g = g * arch n (scale n t) := by
  apply (groupEquiv n).injective
  rw [map_mul,map_mul,arch_map]
  exact Prod.ext ((one_mul _).trans (mul_one _).symm) (JointCenter.System.commute_scale _ _)

private theorem cancel (z a b m : ℂ) (hz : z ≠ 0) :
    (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * m * (z*a) * star (z*b) = m * a * star b := by
  have h : (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (z * star z) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)),
        Complex.ofReal_one]
  rw [star_mul,← one_mul (m * a * star b),← h]
  ring

def Homogeneous (c : ℂ) (f : Space n) : Prop :=
  ∀ g : A, ∀ t : ℝ, f (g * arch n (scale n t)) = Complex.exp (c * t) * f g

theorem invariant [NeZero n] {φ f h : Space n} (hf : f ∈ generated φ) (hh : h ∈ generated φ)
    (af : IsAut f) (ah : IsAut h) (cf : Homogeneous c f) (ch : Homogeneous c h)
    (hd : Twist c d) (split : CentralSplit n) (hu : ∀ i, u i ∈ units n)
    (hp : ∀ z ∈ units n, ∃ p : Equiv.Perm ι,
      ∀ i, ∀ x ∈ generated φ, ∀ g, x (u i * (z*g)) = x (u (p i) * g)) :
    ∀ z ∈ RationalTimesCentre ℚ n, ∀ g, weight u d f h (z*g) = weight u d f h g := by
  let H := stabilizer (weight u d f h)
  have rat (γ : GL (Fin n) ℚ) : D γ ∈ H := by
    intro g
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,hd.rational,one_mul,← mul_assoc,comm (hu i),mul_assoc (D γ),af.inv,ah.inv]
  have pos (t : ℝ) : arch n (scale n t) ∈ H := by
    intro g
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,hd.real,JointCenter.System.time_scale,Complex.ofReal_mul,
      scale_central,← mul_assoc,cf,ch]
    exact cancel _ _ _ _ (Complex.exp_ne_zero _)
  have unit (z : A) (hz : z ∈ units n) : z ∈ H := by
    obtain ⟨p,he⟩ := hp z hz
    intro g
    unfold weight
    rw [map_mul,hd.one hz,one_mul]
    simp_rw [fun i => he i f hf g,fun i => he i h hh g]
    exact Equiv.sum_comp p (fun i => (d g : ℂ) * f (u i * g) * star (h (u i * g)))
  suffices RationalTimesCentre ℚ n ≤ H from fun _ hz => this hz
  apply sup_le
  · rintro _ ⟨γ,rfl⟩
    exact rat γ
  rintro _ ⟨z,rfl⟩
  obtain ⟨γ,t,a,ha,hz,e⟩ := split z
  have hm : finiteAdelicInclusion a ∈ units n :=
    ⟨Subgroup.mem_center_iff.mpr (fun x => (hz x).symm),a,ha,rfl⟩
  exact (H.mul_mem_cancel_left (rat γ)).mp (e.symm ▸ H.mul_mem (pos t) (unit _ hm))

def Controlled (c : ℂ) (f : Space n) (B : ℝ) : Prop :=
  ∀ y : GL (Fin n) ℝ, ∀ a : integerGL n,
    ‖f (arch n y * finiteAdelicInclusion a.val)‖ ≤ B * ‖Complex.exp (c * time y)‖

private theorem product_bound {f h : Space n} (af : IsAut f) (ah : IsAut h)
    {B C : ℝ} (bf : Controlled c f B) (bh : Controlled c h C) (hd : Twist c d) (g : A) :
    ‖(d g : ℂ) * f g * star (h g)‖ ≤ B*C := by
  obtain ⟨γ,a,y,ha,e⟩ := finite_real g
  have eq : d g = (‖Complex.exp (c * time y)‖ ^ 2)⁻¹ := by
    have he := congrArg d e
    rw [map_mul,map_mul,hd.rational,one_mul,hd.real,hd.integral a ha,mul_one] at he
    exact he
  have hf := bf y ⟨a,ha⟩
  have hh := bh y ⟨a,ha⟩
  change ‖f (arch n y * finiteAdelicInclusion a)‖ ≤ _ at hf
  change ‖h (arch n y * finiteAdelicInclusion a)‖ ≤ _ at hh
  rw [← e,af.inv] at hf
  rw [← e,ah.inv] at hh
  rw [norm_mul,norm_mul,norm_star,eq,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hf hh (norm_nonneg _) ((norm_nonneg _).trans hf)) (by positivity)).trans ?_
  rw [show B * ‖Complex.exp (c * time y)‖ * (C * ‖Complex.exp (c * time y)‖) =
      ‖Complex.exp (c * time y)‖ ^ 2 * (B*C) by ring,inv_mul_cancel_left₀]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))

theorem bounded {f h : Space n} (af : IsAut f) (ah : IsAut h)
    {B C : ℝ} (bf : Controlled c f B) (bh : Controlled c h C) (hd : Twist c d)
    (hu : ∀ i, u i ∈ units n) :
    ∃ b : ℝ, ∀ g, ‖weight u d f h g‖ ≤ b := by
  refine ⟨∑ _ : ι, B*C,fun g => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have e := product_bound af ah bf bh hd (u i * g)
  rwa [map_mul,hd.one (hu i),one_mul] at e

end GlnChallenge.Draft.Rational.Constituents.Average
end
#print axioms GlnChallenge.Draft.Rational.Constituents.Average.representatives
#print axioms GlnChallenge.Draft.Rational.Constituents.Average.invariant
#print axioms GlnChallenge.Draft.Rational.Constituents.Average.bounded
