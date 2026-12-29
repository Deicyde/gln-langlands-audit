import CompactSystem
import LineMultiplicity
import ArithmeticRestriction

/-! # Restricting gln Capelli eigenvectors to the real group -/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Matrix Matrix.GeneralLinearGroup AutomorphicForm
open AutomorphicRepresentation (IsAut rt jArch finiteAdelicInclusion)
open RamanujanSelberg (G capelli)
open JointCenter Transport
open KTypes (Space Part K evaluate)
open Smooth (ev)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "V" => smoothGL (Fin n)
local notation "R" => GL (Fin n) ℝ

theorem capelli_eq_det (n : ℕ) (v : ℂ) : capelliElement n v = HC.Capelli.det n v := by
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
  simp only [capelliElement, hw, HC.Capelli.det]

namespace Restriction

def realPart (c : ℂ → ℂ) (f : Space n) : Prop :=
  ∃ v : V, (∀ x, v.val x = f (arch n x)) ∧ IsSlowlyIncreasing v.val ∧
    ∀ t, envelopingAction (HC.Capelli.det n t) v = c t • v

variable [NeZero n] {c : ℂ → ℂ} {φ : Space n}

lemma translate_real {f : Space n} (ha : IsAut f)
    (hc : ∀ t, capelli (arch n) t f = c t • f) (g : G ℚ n) : realPart c (rt g f) := by
  obtain ⟨Y,rfl⟩ := slices_of_aut ha
  let p := groupEquiv n g
  refine ⟨JointCenter.translate Y p 1,?_,?_,?_⟩
  · intro x
    change _ = flatten n Y (groupEquiv n (arch n x * g))
    rw [map_mul, arch_map]
    rfl
  · exact growth_translate (return_growth (groupEquiv n) jArch mixed_map Y ha.growth _) _
  intro t
  have he : CentralOrbit.gen n t • Y = c t • Y := by
    apply Smooth.ev_inj (groupEquiv n)
    rw [map_smul _ (c t)]
    exact (CentralOrbit.action t Y).symm.trans (hc t)
  rw [← capelli_eq_det]
  change (CentralOrbit.gen n t • JointCenter.translate Y p) 1 = _
  rw [Smooth.translate_central, he]
  rfl

lemma all_real {f : Space n} (ha : IsAut f)
    (hc : ∀ t, capelli (arch n) t f = c t • f)
    (T : KTypes.orbit φ →ₗ[ℂ] Space n)
    (hT : ∀ k : K n, T (KTypes.act φ k ⟨φ,KTypes.orbit_mem φ⟩) = rt k.val f)
    (y : KTypes.orbit φ) : realPart c (T y) := by
  induction y using KTypes.orbit_induction with
  | hk k =>
    rw [hT]
    exact translate_real ha hc _
  | hz =>
    rw [map_zero]
    exact ⟨0,fun _ => rfl,isSlowlyIncreasing_const _,fun _ => by rw [map_zero,smul_zero]⟩
  | ha x y ix iy =>
    obtain ⟨u,hu,gu,eu⟩ := ix
    obtain ⟨v,hv,gv,ev⟩ := iy
    rw [map_add]
    exact ⟨u+v, fun t => congrArg₂ (· + ·) (hu t) (hv t),gu.add gv,
      fun _ => by rw [map_add,eu,ev,smul_add]⟩
  | hs a x ix =>
    obtain ⟨u,hu,gu,eu⟩ := ix
    rw [map_smul]
    exact ⟨a • u,fun t => congrArg (a • ·) (hu t),gu.const_mul a,
      fun _ => by rw [map_smul,eu,smul_comm]⟩

omit [NeZero n] in
lemma orthogonal {k : R} (hk : k ∈ orthogonalSubgroup (Fin n)) : arch n k ∈ K n := by
  have he : arch n k = jArch (liftReal k) := by
    apply (groupEquiv n).injective
    rw [arch_map, mixed_map, mixed_lift]
  exact Subgroup.subset_closure
    ⟨liftReal k, lift_unitary hk, 1, by rw [map_one,mul_one]; exact he,
      (KTypes.atFinite _).mp (KTypes.integerGL n).one_mem⟩

theorem family {U : Part n} (hU : U ≤ LinearMap.range (evaluate φ ⊤))
    (hu : ∀ f ∈ U, IsAut f ∧ ∀ t, capelli (arch n) t f = c t • f) :
    ∃ F : KTypes.orbit φ →ₗ[ℂ] (U → V),
      (∀ y u x, (F y u).val x = KTypes.restrictFamily φ U y u x) ∧
      System.CompactStable F ∧ System.Eigen F ∧
      ∀ y u, IsSlowlyIncreasing (F y u).val := by
  choose v hv hg he using fun (y : KTypes.orbit φ) (u : U) =>
    all_real (hu _ u.property).1 (hu _ u.property).2 (KTypes.transfer φ U u)
      (KTypes.transfer_rt hU u) y
  let F : KTypes.orbit φ →ₗ[ℂ] (U → V) :=
    { toFun := v
      map_add' := fun y z => by
        funext u
        apply Subtype.ext
        funext x
        change (v (y + z) u).val x = (v y u).val x + (v z u).val x
        rw [hv,hv,hv,map_add,Pi.add_apply]
      map_smul' := fun a y => by
        funext u
        apply Subtype.ext
        funext x
        change (v (a • y) u).val x = a • (v y u).val x
        rw [hv,hv,map_smul,Pi.smul_apply] }
  refine ⟨F,hv,?_,fun t => ⟨c t,fun y u => he y u t⟩,hg⟩
  intro k hk y
  let l : K n := ⟨arch n k,orthogonal hk⟩
  refine ⟨KTypes.act φ l y,fun u x => ?_⟩
  change (v _ u).val x = (v y u).val (x*k)
  rw [hv,hv,KTypes.transfer_act,map_mul]
  rfl

variable {U : Part n} {ι : Type}

omit [NeZero n] in
theorem bundle (F : KTypes.orbit φ →ₗ[ℂ] (U → V))
    (hf : ∀ y u x, (F y u).val x = KTypes.restrictFamily φ U y u x)
    (b : Module.Basis ι ℂ (KTypes.orbit φ)) :
    ∃ B : U →ₗ[ℂ] (ι → V), ∀ u i, B u i = F (b i) u := by
  let P : Space n →ₗ[ℂ] KTypes.maps (KTypes.act φ) ⊤ :=
    @LinearMap.leftInverse ℂ ↥(KTypes.maps (KTypes.act φ) ⊤) (Space n) _ _ _ _ _ (evaluate φ ⊤)
  have lin (u : U) (i : ι) (x : R) : (F (b i) u).val x = (P u.val).val (b i) (arch n x) :=
    hf _ _ _
  refine ⟨{ toFun := fun u i => F (b i) u
            map_add' := ?_
            map_smul' := ?_ },fun _ _ => rfl⟩
  · intro u w
    funext i
    apply Subtype.ext
    funext x
    change (F (b i) (u+w)).val x = (F (b i) u).val x + (F (b i) w).val x
    rw [lin,lin,lin,Submodule.coe_add,map_add]
    rfl
  · intro a u
    funext i
    apply Subtype.ext
    funext x
    change (F (b i) (a • u)).val x = a • (F (b i) u).val x
    rw [lin,lin,Submodule.coe_smul_of_tower,map_smul]
    rfl

omit [NeZero n] in
theorem expansion [Fintype ι] (F : KTypes.orbit φ →ₗ[ℂ] (U → V))
    (b : Module.Basis ι ℂ (KTypes.orbit φ)) (y : KTypes.orbit φ) (u : U) (x : R) :
    (F y u).val x = ∑ i, b.repr y i * (F (b i) u).val x := by
  conv => lhs; rw [← b.sum_repr y]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,smul_eq_mul]

omit [NeZero n] in
theorem faithful [Fintype ι] (F : KTypes.orbit φ →ₗ[ℂ] (U → V))
    (b : Module.Basis ι ℂ (KTypes.orbit φ))
    {B : U →ₗ[ℂ] (ι → V)} (hB : ∀ u i, B u i = F (b i) u)
    (hi : ∀ u : U, (∀ y x, (F y u).val x = 0) → u = 0) : Function.Injective B := by
  apply (injective_iff_map_eq_zero B).mpr
  intro u hu
  apply hi
  intro y x
  rw [expansion F b]
  simp only [← hB,hu,Pi.zero_apply,Submodule.coe_zero,mul_zero,Finset.sum_const_zero]

omit [NeZero n] in
theorem compact_type [Fintype ι] (F : KTypes.orbit φ →ₗ[ℂ] (U → V))
    (b : Module.Basis ι ℂ (KTypes.orbit φ)) (hk : System.CompactStable F)
    (k : R) (h : k ∈ orthogonalSubgroup (Fin n)) :
    ∃ A : Matrix ι ι ℂ, ∀ (u : U) i (x : R),
      (F (b i) u).val (x*k) = ∑ j, A i j * (F (b j) u).val x := by
  choose z hz using fun i => hk k h (b i)
  exact ⟨Matrix.of fun i j => b.repr (z i) j, fun u i x =>
    (hz i u x).symm.trans (expansion F b (z i) u x)⟩

end Restriction
end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.Restriction.family
#print axioms GlnChallenge.Draft.Rational.Restriction.bundle
