import CuspBound

/-!
# Finiteness for the full center on a Capelli eigenfunction

Take a basis of the compact translates and apply the full center to the
tuple of real restrictions. Left invariance of differential operators
preserves the arithmetic periods. Centrality preserves the compact type.
Real compact multiplicity therefore bounds the orbit of this tuple. A
rational decomposition detects the annihilator on the entire adelic group.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Matrix Matrix.GeneralLinearGroup AutomorphicForm IsDedekindDomain
open AutomorphicRepresentation (IsAut rt finiteAdelicInclusion jArch)
open RamanujanSelberg (G Ad capelli)
open JointCenter System Transport Constituents.CuspBound
open KTypes (Space integerGL finK)
open Smooth (ev)
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false

namespace ExactCenter
variable {n : ℕ} {ι : Type} [Fintype ι]
local notation "V" => smoothGL (Fin n)
local notation "R" => GL (Fin n) ℝ
local notation "Z" => GL (Fin n) ℤ
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "zF" => GeneralLinearGroup.map (Int.castRingHom AF)
local notation "zR" => GeneralLinearGroup.map (Int.castRingHom ℝ)
local notation "dQ" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))

theorem finite [NeZero n] (F : ι → V)
    (hg : ∀ z : Center n, ∀ i, IsSlowlyIncreasing (z • F i : V).val)
    (ha : (Set.range fun γ : Z => fun i x => (F i).val (zR γ * x)).Finite)
    (hk : ∀ k ∈ orthogonalSubgroup (Fin n), ∃ A : Matrix ι ι ℂ, ∀ i x,
      (F i).val (x*k) = ∑ j, A i j * (F j).val x)
    (he : ∀ t, ∃ c : ℂ, ∀ i, envelopingAction (HC.Capelli.det n t) (F i) = c • F i) :
    IsZFinite ℂ (Center n) F := by
  let B := orbit (Center n) F
  have hd : System.Data (E := ↥B) B.subtype := by
    refine ⟨?_,?_,?_,?_⟩
    · let T := Set.range (fun γ : Z => fun i x => (F i).val (zR γ * x))
      have : Finite T := ha.to_subtype
      choose δ hδ using fun t : T => t.property
      refine (Set.finite_range fun t : T => System.shift (E := ↥B) B.subtype (δ t)).subset ?_
      rintro _ ⟨γ,rfl⟩
      let t : T := ⟨_,γ,rfl⟩
      refine ⟨t,?_⟩
      funext f i x
      obtain ⟨_,z,rfl⟩ := f
      let g := zR (δ t)
      let h := zR γ
      have eq (y : R) : (F i).val (g*h⁻¹*y) = (F i).val y := by
        rw [mul_assoc, show (F i).val (g * (h⁻¹*y)) = (F i).val (h * (h⁻¹*y)) from
          congrFun (congrFun (hδ t) i) _,mul_inv_cancel_left]
      have d := left_action z.val (g*h⁻¹) (F i) (F i) eq (h*x)
      rw [mul_assoc,inv_mul_cancel_left] at d
      exact d
    · rintro ⟨_,z,rfl⟩ i
      exact hg z i
    · intro k h
      obtain ⟨A,hA⟩ := hk k h
      refine ⟨A,?_⟩
      rintro ⟨_,z,rfl⟩ i x
      have cov : Smooth.right k (F i) = ∑ j, A i j • F j := by
        apply Subtype.ext
        funext y
        change (F i).val (y*k) = _
        simp only [hA,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
          Pi.smul_apply,smul_eq_mul]
      have h := Smooth.right_enveloping k z.val (F i)
      rw [HC.adj_central,cov,map_sum] at h
      change (Smooth.right k (envelopingAction z.val (F i))).val x =
        ∑ j, A i j * (envelopingAction z.val (F j)).val x
      simp only [← h,map_smul,Submodule.coe_sum,Finset.sum_apply,
        Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
    · intro t
      obtain ⟨c,hc⟩ := he t
      refine ⟨c,?_⟩
      rintro ⟨_,z,rfl⟩ i
      change envelopingAction _ (envelopingAction z.val (F i)) = c • envelopingAction z.val (F i)
      rw [← Module.End.mul_apply, ← map_mul, Subalgebra.mem_center_iff.mp z.property,
        map_mul,Module.End.mul_apply,hc,map_smul]
  have : FiniteDimensional ℂ B := finite_all _ hd B.subtype_injective
  let T := LinearMap.toSpanSingleton (Center n) (ι → V) F
  let I : Ideal (Center n) := T.ker
  have : FiniteDimensional ℂ (LinearMap.range T) := inferInstanceAs (FiniteDimensional ℂ B)
  exact ⟨I, LinearEquiv.finiteDimensional («V» := ↥T.range) (T.quotKerEquivRange.restrictScalars ℂ).symm, fun _ h => h⟩

variable {φ : Space n} {c : ℂ → ℂ}

lemma invariant (hφ : IsAut φ) (y : KTypes.orbit φ) (γ : GL (Fin n) ℚ) (g : G ℚ n) :
    y.val (dQ γ * g) = y.val g := by
  induction y using KTypes.orbit_induction with
  | hk k =>
    change φ (dQ γ * g * k.val) = φ (g * k.val)
    rw [mul_assoc,hφ.inv]
  | hz => rfl
  | ha x y hx hy => exact congrArg₂ (· + ·) hx hy
  | hs a y h => exact congrArg (a * ·) h

lemma vanish (Y : Slices n) (hφ : IsAut (ev (groupEquiv n) Y)) (z : Center n)
    (h : ∀ a : integerGL n,
      z • (JointCenter.translate Y (groupEquiv n (finiteAdelicInclusion a.val)) 1) = 0) :
    z • Y = 0 := by
  apply Smooth.ev_inj (groupEquiv n)
  rw [map_zero]
  funext g
  obtain ⟨γ,a,x,ha,eg⟩ := finite_real g
  let e := groupEquiv n
  let d := e (dQ γ)
  let p := e g
  have hinv (y : R) : (Y (d.1*p.1)).val (d.2*y) = (Y p.1).val y := by
    obtain ⟨w,hw⟩ := e.surjective (p.1,y)
    have eq := hφ.inv γ w
    change flatten n Y (e (_ * _)) = flatten n Y (e w) at eq
    rw [map_mul,hw] at eq
    exact eq
  have hm : ev e (z • Y) (dQ γ * g) = ev e (z • Y) g := by
    change flatten n _ (e (_ * _)) = _
    rw [map_mul]
    exact left_action z.val d.2 _ _ hinv p.2
  rw [← hm,eg]
  change flatten n (z • Y) (groupEquiv n (_ * _)) = 0
  rw [map_mul,arch_map]
  let u := e (finiteAdelicInclusion a)
  change (JointCenter.translate (z • Y) u 1).val x = _
  rw [← Smooth.translate_central]
  exact congrFun (congrArg Subtype.val (h ⟨a,ha⟩)) x

theorem full [NeZero n] (Y : Slices n) (hφ : IsAut (ev (groupEquiv n) Y))
    (hc : ∀ t, capelli (arch n) t (ev (groupEquiv n) Y) = c t • ev (groupEquiv n) Y) :
    IsZFinite ℂ (Center n) Y := by
  let φ := ev (groupEquiv n) Y
  let W := KTypes.orbit φ
  have : FiniteDimensional ℂ W := KTypes.orbit_finite hφ
  choose v hv hg he using fun y : W =>
    Restriction.all_real hφ hc W.subtype (fun _ => rfl) y
  let A : W →ₗ[ℂ] (Unit → V) :=
    { toFun := fun y _ => v y
      map_add' := fun y z => funext fun _ => Subtype.ext (funext fun x => by
        change (v (y+z)).val x = (v y).val x + (v z).val x
        rw [hv,hv,hv,map_add,Pi.add_apply])
      map_smul' := fun a y => funext fun _ => Subtype.ext (funext fun x => by
        change (v (a • y)).val x = a • (v y).val x
        rw [hv,hv,map_smul,Pi.smul_apply]) }
  have hk : CompactStable A := by
    intro k hk y
    refine ⟨KTypes.act φ ⟨arch n k,Restriction.orthogonal hk⟩ y,fun _ x => ?_⟩
    change (v _).val x = (v y).val (x*k)
    rw [hv,hv,map_mul]
    rfl
  have hz : Eigen A := fun t => ⟨c t,fun y _ => he y t⟩
  let b := Module.finBasis ℂ W
  let F := fun i => v (b i)
  have hF : IsZFinite ℂ (Center n) F := by
    refine finite F (fun z i => Growth.preserves z.val A hk hz (b i) () (hg _)) ?_ ?_
      (fun t => ⟨c t,fun i => he (b i) t⟩)
    · let pick := fun T : Module.End ℂ W => fun i x => (T (b i)).val (arch n x)
      apply ((KTypes.finite_actions hφ).image pick).subset
      rintro _ ⟨γ,rfl⟩
      refine ⟨_,⟨⟨(zF γ)⁻¹,(integerGL n).inv_mem (integral_map γ)⟩,rfl⟩,?_⟩
      funext i x
      change _ = (v (b i)).val (zR γ * x)
      rw [hv,← move]
      exact (invariant hφ (b i) _ _).symm
    intro k h
    choose w hw using fun i => hk k h (b i)
    refine ⟨Matrix.of fun i j => b.repr (w i) j,?_⟩
    intro i x
    change (A (b i) ()).val (x*k) = _
    rw [← hw,← b.sum_repr (w i)]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Submodule.coe_sum,
      Submodule.coe_smul_of_tower,smul_eq_mul,Matrix.of_apply]
    rfl
  obtain ⟨I,hI,hkill⟩ := hF
  refine ⟨I,hI,fun z h => vanish Y hφ z ?_⟩
  have kill (y : W) : envelopingAction z.val (A y ()) = 0 := by
    have e (i) : envelopingAction z.val (A (b i) ()) = 0 := congrFun (hkill z h) i
    rw [← b.sum_repr y]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,e,smul_zero,Finset.sum_const_zero]
  intro a
  let y := KTypes.act φ (finK a) ⟨φ,KTypes.orbit_mem φ⟩
  suffices JointCenter.translate Y (groupEquiv n (finiteAdelicInclusion a.val)) 1 = v y by
    rw [this]
    exact kill y
  apply Subtype.ext
  funext x
  rw [hv]
  change _ = flatten n Y (groupEquiv n (arch n x * finiteAdelicInclusion a.val))
  rw [map_mul,arch_map]
  rfl

end ExactCenter

theorem toFC_of_exact {n : ℕ} [NeZero n] {f : Space n} {c : ℂ → ℂ}
    (ha : IsAut f) (hc : ∀ t, capelli (arch n) t f = c t • f) :
    ∃ x : automorphicForms (Fin n), evalForm (groupEquiv n) x = f := by
  obtain ⟨Y,rfl⟩ := slices_of_aut ha
  exact toFC_of_Z ha Y rfl (ExactCenter.full Y ha hc)
end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.toFC_of_exact
