module
public import HCTrace
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Conjugation acts trivially on the center of the enveloping algebra

Differentiate the adjoint action along the line from the identity matrix to
an arbitrary invertible complex matrix. The singular parameters form a finite
set, so the domain is connected. Testing against all linear functionals
avoids putting a topology on the enveloping algebra.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC
open Matrix Matrix.GeneralLinearGroup Filter
open scoped Matrix.Norms.Frobenius Topology Classical
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}
local notation "𝔤" => Matrix (Fin m) (Fin m) ℂ
local notation "𝒰" => universalEnveloping (Fin m)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)

def adjLie (g : GL (Fin m) ℂ) : 𝔤 →ₗ⁅ℂ⁆ 𝔤 where
  toFun X := g.val * X * g⁻¹.val
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by rw [mul_smul_comm, smul_mul_assoc]; rfl
  map_lie' {X Y} := by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc g⁻¹.val g.val,
      Units.inv_mul, one_mul]

def adj (g : GL (Fin m) ℂ) : 𝒰 →ₐ[ℂ] 𝒰 :=
  UniversalEnvelopingAlgebra.lift ℂ ((ι).comp (adjLie g))

theorem adj_ι (g : GL (Fin m) ℂ) (X : 𝔤) :
    adj g (ι X) = ι (g.val * X * g⁻¹.val) := by
  rw [adj, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private def curve (M : 𝔤) (t : ℂ) := 1 + t • M
private def curveGL (M : 𝔤) (t : ℂ) : GL (Fin m) ℂ :=
  if h : IsUnit (curve M t) then h.unit else 1

private lemma curve_diff (M : 𝔤) (t : ℂ) :
    HasDerivAt (curve M) M t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const M).const_add (1 : 𝔤)

private lemma curve_open (M : 𝔤) : IsOpen {t | IsUnit (curve M t)} :=
  Units.isOpen.preimage (continuous_iff_continuousAt.mpr fun t => (curve_diff M t).continuousAt)

private lemma curve_entry (M X : 𝔤) (t : ℂ) (h : IsUnit (curve M t)) :
    HasDerivAt (fun s => adjLie (curveGL M s) X)
      ⁅M * Ring.inverse (curve M t), adjLie (curveGL M t) X⁆ t := by
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℂ) h.unit).comp_hasDerivAt t (curve_diff M t)
  have hi' : HasDerivAt (fun s => Ring.inverse (curve M s))
      (-(Ring.inverse (curve M t) * M * Ring.inverse (curve M t))) t := by
    change HasDerivAt _ (-(Ring.inverse h.unit.val * M * Ring.inverse h.unit.val)) _
    rw [Ring.inverse_unit]
    exact hi
  have d := ((curve_diff M t).mul_const X).mul hi'
  have hg (s : ℂ) (hs : IsUnit (curve M s)) :
      adjLie (curveGL M s) X = curve M s * X * Ring.inverse (curve M s) := by
    rw [curveGL, dite_eq_left hs]
    change _ = _ * Ring.inverse hs.unit.val
    rw [Ring.inverse_unit]
    rfl
  rw [hg t h, Ring.lie_def, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc M _ (curve M t),
    Ring.inverse_mul_cancel _ h, mul_one]
  convert! d.congr_of_eventuallyEq (show (fun s => adjLie (curveGL M s) X) =ᶠ[𝓝 t]
      (fun s => curve M s * X * Ring.inverse (curve M s)) from
    (curve_open M |>.eventually_mem h).mono fun s hs => hg s hs) using 1
  noncomm_ring

section
variable {A : Type} [Ring A] [Algebra ℂ A]
private def Test (t : ℂ) (f : ℂ → A) (v : A) : Prop :=
  ∀ (L : ℂ → A →ₗ[ℂ] ℂ) (D : A →ₗ[ℂ] ℂ),
    (∀ x, HasDerivAt (fun s => L s x) (D x) t) →
    HasDerivAt (fun s => L s (f s)) (D (f t) + L t v) t

private lemma test_const (a : A) (t : ℂ) : Test t (fun _ => a) 0 := by
  intro L D h
  simpa only [map_zero, add_zero] using h a

private lemma test_add {f g : ℂ → A} {a b : A} {t : ℂ}
    (hf : Test t f a) (hg : Test t g b) : Test t (fun s => f s + g s) (a + b) := by
  intro L D h
  simp only [map_add]
  rw [add_add_add_comm]
  exact (hf L D h).add (hg L D h)

private lemma test_mul {f g : ℂ → A} {a b : A} {t : ℂ}
    (hf : Test t f a) (hg : Test t g b) :
    Test t (fun s => f s * g s) (a * g t + f t * b) := by
  intro L D h
  let L' (s : ℂ) := (L s).comp (LinearMap.mulLeft ℂ (f s))
  let D' := D.comp (LinearMap.mulLeft ℂ (f t)) + (L t).comp (LinearMap.mulLeft ℂ a)
  have hl (x : A) : HasDerivAt (fun s => L' s x) (D' x) t :=
    hf (fun s => (L s).comp (LinearMap.mulRight ℂ x)) (D.comp (LinearMap.mulRight ℂ x))
      fun y => h (y * x)
  rw [map_add, ← add_assoc]
  exact hg L' D' hl

private lemma test_smul {f : ℂ → ℂ} {a t : ℂ} (x : A) (hf : HasDerivAt f a t) :
    Test t (fun s => f s • x) (a • x) := by
  intro L D h
  simp only [map_smul, smul_eq_mul]
  rw [add_comm]
  exact hf.fun_mul (h x)

private lemma test_sum {Ix : Type} (s : Finset Ix) {f : Ix → ℂ → A} {a : Ix → A} {t : ℂ}
    (hf : ∀ i, Test t (f i) (a i)) : Test t (fun u => ∑ i ∈ s, f i u) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact test_const _ _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact test_add (hf i) ih
end

private lemma test_ι {f : ℂ → 𝔤} {Y : 𝔤} {t : ℂ} (h : HasDerivAt f Y t) :
    Test t (fun s => ι (f s)) (ι Y) := by
  have eq (X : 𝔤) : ι X = ∑ i, ∑ j, X i j • E i j := by
    conv => lhs; rw [matrix_eq_sum_single X]
    simp only [map_sum, E, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [eq]
  apply test_sum
  intro i
  apply test_sum
  intro j
  let L : 𝔤 →ₗ[ℂ] ℂ := { toFun := fun X => X i j, map_add' := fun _ _ => rfl,
                            map_smul' := fun _ _ => rfl }
  exact test_smul (E i j) ((LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t h)

private lemma adj_diff (M : 𝔤) (t : ℂ) (h : IsUnit (curve M t)) (x : 𝒰) :
    Test t (fun s => adj (curveGL M s) x)
      (adj (curveGL M t) ⁅ι (Ring.inverse (curve M t) * M), x⁆) := by
  obtain ⟨u, rfl⟩ := (show Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ 𝔤)
    from RingCon.mkₐ_surjective _) x
  induction u using TensorAlgebra.induction with
  | algebraMap c =>
    simp only [AlgHom.commutes, Ring.lie_def, Algebra.commutes, sub_self, map_zero]
    exact test_const _ _
  | «ι» X =>
    change Test t (fun s => adj (curveGL M s) (ι X))
      (adj (curveGL M t) ⁅ι (Ring.inverse (curve M t) * M), ι X⁆)
    have he : adjLie (curveGL M t) (Ring.inverse (curve M t) * M) =
        M * Ring.inverse (curve M t) := by
      rw [curveGL, dite_eq_left h]
      change curve M t * (Ring.inverse (curve M t) * M) * h.unit⁻¹.val = _
      rw [← mul_assoc, Ring.mul_inverse_cancel _ h, one_mul]
      exact congrArg (M * ·) (Ring.inverse_unit h.unit).symm
    have map (u : ℂ) (A : 𝔤) : adj (curveGL M u) (ι A) = ι (adjLie (curveGL M u) A) :=
      adj_ι _ _
    rw [← LieHom.map_lie, map, LieHom.map_lie, he]
    simp only [map]
    exact test_ι (curve_entry M X t h)
  | add x y hx hy =>
    simp only [map_add, lie_add]
    exact test_add hx hy
  | mul x y hx hy =>
    have comm (a b c : 𝒰) : ⁅a,b*c⁆ = ⁅a,b⁆ * c + b * ⁅a,c⁆ := by
      simp only [Ring.lie_def]
      noncomm_ring
    simp only [map_mul, comm, map_add]
    exact test_mul hx hy

private lemma curve_connected (M : 𝔤) : IsPreconnected {t | IsUnit (curve M t)} := by
  have hc : {t | IsUnit (curve M t)}ᶜ.Countable := by
    apply ((Matrix.finite_spectrum (-M)).countable.preimage (show Function.Injective (fun x : ℂ => x⁻¹) from inv_injective)).mono
    intro t ht
    change ¬ IsUnit (curve M t) at ht
    have ht0 : t ≠ 0 := by rintro rfl; simp [curve] at ht
    change t⁻¹ ∈ spectrum ℂ (-M)
    apply spectrum.mem_iff.mpr
    intro h
    apply ht
    have hu := ((isUnit_iff_ne_zero.mpr ht0).map (algebraMap ℂ 𝔤)).mul h
    rwa [sub_neg_eq_add, mul_add, ← map_mul, mul_inv_cancel₀ ht0, map_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hu
  simpa only [compl_compl] using
    (hc.isConnected_compl_of_one_lt_rank (by simp)).2

theorem adj_central (g : GL (Fin m) ℂ) (z : ↥(centerUniversalEnveloping (Fin m))) :
    adj g z.val = z.val := by
  let M := g.val - 1
  have h1 : curve M 1 = g.val := by simp [curve, M]
  have h0 : curve M 0 = 1 := by simp [curve]
  have h1' : IsUnit (curve M 1) := h1.symm ▸ g.isUnit
  have h0' : IsUnit (curve M 0) := by rw [h0]; exact isUnit_one
  have ha : adj (1 : GL (Fin m) ℂ) = AlgHom.id ℂ 𝒰 := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext X
    change adj 1 (ι X) = ι X
    rw [adj_ι]; simp
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  let f := fun s => L (adj (curveGL M s) z.val)
  have hd (t : ℂ) (ht : IsUnit (curve M t)) : HasDerivAt f 0 t := by
    have h := adj_diff M t ht z.val (fun _ => L) 0 (fun x => hasDerivAt_const t (L x))
    rw [Ring.lie_def, Subalgebra.mem_center_iff.mp z.property, sub_self, map_zero,
      map_zero, LinearMap.zero_apply, add_zero] at h
    exact h
  have eq : f 1 = f 0 := (curve_open M).is_const_of_deriv_eq_zero (curve_connected M)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) h1' h0'
  have e1 : curveGL M 1 = g := by rw [curveGL, dite_eq_left h1']; exact Units.ext h1
  have e0 : curveGL M 0 = 1 := by rw [curveGL, dite_eq_left h0']; exact Units.ext h0
  rw [map_sub, sub_eq_zero]
  simpa only [f, e1, e0, ha, AlgHom.id_apply] using eq

end GlnChallenge.Draft.HC
end
end
#print axioms GlnChallenge.Draft.HC.adj_central
