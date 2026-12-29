module
public import HCRight
public import CentralConjugation
public import KFiniteLie
public import Mathlib.Data.Fin.Rev

/-!
# Infinitesimal character of a normalized real principal series

It suffices to know the transformation law along elementary upper
unipotents and positive diagonal one-parameter groups. Evaluation at
an arbitrary point, with the order of the basis reversed, is a right
weight functional on the enveloping algebra.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.HC
open Matrix Matrix.GeneralLinearGroup AutomorphicForm
open scoped Matrix.Norms.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}
local notation "𝔤" => Matrix (Fin m) (Fin m) ℂ
local notation "𝔯" => Matrix (Fin m) (Fin m) ℝ
local notation "𝒰" => universalEnveloping (Fin m)
local notation "G" => GL (Fin m) ℝ
local notation "V" => smoothGL (Fin m)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)

lemma equivariant (b : G) (c : ℂ) (x : 𝒰) (f : V)
    (h : ∀ g, f.val (b * g) = c * f.val g) :
    ∀ g, (envelopingAction x f).val (b * g) = c * (envelopingAction x f).val g := by
  obtain ⟨u, rfl⟩ := (show Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ 𝔤)
    from RingCon.mkₐ_surjective _) x
  induction u using TensorAlgebra.induction generalizing f with
  | algebraMap a =>
    intro g
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
    change a * f.val _ = _ * (a * _)
    rw [h, mul_left_comm]
  | «ι» X =>
    intro g
    have he (A : 𝔯) : (lieDeriv A f).val (b*g) = c * (lieDeriv A f).val g := by
      rw [coe_lieDeriv, lieDerivFun, lieDerivFun]
      simp only [mul_assoc b, h]
      exact deriv_const_mul _ (hasDerivAt_lieDerivFun f.property A g).differentiableAt
    change (envelopingAction (ι X) f).val _ = c * (envelopingAction (ι X) f).val g
    simp only [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
    change (lieDerivC X f).val _ = c * (lieDerivC X f).val g
    rw [lieDerivC, LinearMap.add_apply, LinearMap.smul_apply]
    change (lieDeriv _ f).val _ + Complex.I * (lieDeriv _ f).val _ =
      c * ((lieDeriv _ f).val _ + Complex.I * (lieDeriv _ f).val _)
    rw [he, he, mul_add, mul_left_comm Complex.I c]
  | mul x y hx hy =>
    rw [map_mul, map_mul, Module.End.mul_apply]
    exact hx _ (hy f h)
  | add x y hx hy =>
    intro g
    rw [map_add, map_add, LinearMap.add_apply]
    change (_ : V).val _ + (_ : V).val _ = c * ((_ : V).val _ + (_ : V).val _)
    rw [hx _ h, hy _ h, mul_add]

private def J : 𝔯 := of fun i j => if i.rev = j then 1 else 0

private lemma jm (X : 𝔯) (a b : Fin m) : ((J : 𝔯) * X) a b = X a.rev b := by
  simp [J, Matrix.mul_apply]

private lemma mj (X : 𝔯) (a b : Fin m) : (X * (J : 𝔯)) a b = X a b.rev := by
  simp [J, Matrix.mul_apply, Fin.rev_eq_iff]

private def revGL : G :=
  have h : (J : 𝔯) * J = 1 := Matrix.ext fun a b => by rw [jm]; simp [J, Matrix.one_apply]
  ⟨J,J,h,h⟩

private lemma rev_single (i j : Fin m) :
    revGL.val * (single i j (1 : ℝ)) * revGL⁻¹.val = single i.rev j.rev 1 := by
  change J * _ * J = _
  ext a b
  rw [mj, jm, single_apply, single_apply]
  simp only [Fin.rev_eq_iff]

private def complexGL (g : G) := GeneralLinearGroup.map Complex.ofRealHom g

private lemma adj_unit (g : G) (i j : Fin m) :
    adj (complexGL (g⁻¹ * revGL)) (E i j) =
      ι ((g⁻¹.val * single i.rev j.rev 1 * g.val).map Complex.ofReal) := by
  rw [E, adj_ι]
  have he : single i j (1 : ℂ) = Complex.ofRealHom.mapMatrix (single i j 1) := by
    ext a b
    simp [single_apply, apply_ite]
  rw [he]
  change ι (Complex.ofRealHom.mapMatrix (g⁻¹ * revGL).val * _ *
    Complex.ofRealHom.mapMatrix (g⁻¹ * revGL)⁻¹.val) = ι (Complex.ofRealHom.mapMatrix _)
  rw [← map_mul, ← map_mul, Units.val_mul, _root_.mul_inv_rev, inv_inv, Units.val_mul,
    ← rev_single i j]
  simp only [mul_assoc]

private def point (f : V) (g : G) : 𝒰 →ₗ[ℂ] ℂ where
  toFun x := (envelopingAction (adj (complexGL (g⁻¹ * revGL)) x) f).val g
  map_add' := by intros; rw [map_add, map_add, LinearMap.add_apply]; rfl
  map_smul' := by intros; rw [map_smul, map_smul, LinearMap.smul_apply]; rfl

private lemma point_apply (f : V) (g : G) (i j : Fin m) (x : 𝒰) :
    point f g (E i j * x) = deriv (fun t : ℝ =>
      (envelopingAction (adj (complexGL (g⁻¹ * revGL)) x) f).val
        (expGL (t • single i.rev j.rev 1) * g)) 0 := by
  change (envelopingAction (adj _ (_ * _)) f).val g = _
  rw [map_mul, map_mul, Module.End.mul_apply, adj_unit]
  let A : 𝔯 := single i.rev j.rev 1
  have hE : envelopingAction (ι ((g⁻¹.val * A * g.val).map Complex.ofReal)) =
      lieDeriv (g⁻¹.val * A * g.val) := by
    rw [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact JointCenter.complex_direction _
  rw [hE, coe_lieDeriv, lieDerivFun]
  have h (t : ℝ) : g * expGL (t • (g⁻¹.val * A * g.val)) = expGL (t • A) * g := by
    have e := JointCenter.exp_conjugate (g⁻¹.val * A * g.val) g t
    simpa only [← mul_assoc, Units.mul_inv, one_mul, mul_assoc A, mul_one] using e.symm
  simp_rw [h]; rfl


/-- Two one-parameter tests obtained from normalized Borel induction. -/
structure Induced (μ : Fin m → ℂ) (f : V) : Prop where
  unipotent : ∀ i j : Fin m, i < j → ∀ (t : ℝ) (g : G),
    f.val (expGL (t • single i j 1) * g) = f.val g
  torus : ∀ (i : Fin m) (t : ℝ) (g : G),
    f.val (expGL (t • single i i 1) * g) =
      Complex.exp ((t : ℂ) * (μ i + rho m i)) * f.val g

theorem Induced.central {μ : Fin m → ℂ} {f : V} (h : Induced μ f)
    (z : ↥(centerUniversalEnveloping (Fin m))) :
    envelopingAction z.val f = Character.character (μ - rho m) z • f := by
  apply Subtype.ext
  funext g
  let lam := μ ∘ Fin.revPerm - rho m
  have hl (i j : Fin m) (hji : j < i) (x : 𝒰) : point f g (E i j * x) = 0 := by
    rw [point_apply]
    have e (t : ℝ) :=
      equivariant (expGL (t • single i.rev j.rev 1)) 1 (adj (complexGL (g⁻¹ * revGL)) x) f
        (fun y => by rw [h.unipotent _ _ (Fin.rev_lt_rev.mpr hji), one_mul]) g
    simp_rw [e]
    exact deriv_const _ _
  have hd (i : Fin m) (x : 𝒰) : point f g (E i i * x) = lam i * point f g x := by
    rw [point_apply]
    have he : μ i.rev + rho m i.rev = lam i := by
      have hi : (i.rev.val : ℂ) + i.val + 1 = m := by
        exact_mod_cast (show i.rev.val + i.val + 1 = m by simp [Fin.rev]; omega)
      change _ = μ i.rev - rho m i
      unfold rho
      linear_combination -hi
    have e (t : ℝ) := equivariant (expGL (t • single i.rev i.rev 1))
        (Complex.exp ((t : ℂ) * lam i)) (adj (complexGL (g⁻¹ * revGL)) x) f
        (fun y => by rw [h.torus, he]) g
    simp_rw [e]
    have d := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (lam i)).cexp.mul_const (point f g x)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_zero, Complex.ofReal_one, zero_mul,
      one_mul, Complex.exp_zero] using! d.deriv
  have eq := right_central lam (point f g) hl hd z
  have hw : Character.character lam = Character.character (μ - rho m) := (permute _ μ).symm
  rw [hw] at eq
  simpa only [point, LinearMap.coe_mk, AddHom.coe_mk, adj_central, map_one,
    Module.End.one_apply] using! eq

end GlnChallenge.Draft.HC
end
end
#print axioms GlnChallenge.Draft.HC.Induced.central
