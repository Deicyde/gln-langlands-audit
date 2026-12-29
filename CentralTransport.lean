module
public import StableWindow
public import PrincipalCharacter

/-! # Central eigenvectors in a smooth subquotient

The locus where a given character acts by scalars modulo a lower space is
stable under translations preserving that space, and under Lie derivatives.
A nonzero class in the locus suffices for an irreducible quotient.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Smooth
open Matrix Matrix.GeneralLinearGroup AutomorphicForm JointCenter Transport
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] {n : ℕ}
local notation "𝔤" => Matrix (Fin n) (Fin n) ℂ
local notation "𝔯" => Matrix (Fin n) (Fin n) ℝ
local notation "𝒰" => universalEnveloping (Fin n)
local notation "R" => GL (Fin n) ℝ
local notation "V" => smoothGL (Fin n)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)

def right (g : R) : Module.End ℂ V where
  toFun f := ⟨fun y => f.val (y * g), smooth_translate f g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma translate_real (g : R) (X : 𝔯) (f : V) :
    lieDeriv (g.val * X * g⁻¹.val) (right g f) = right g (lieDeriv X f) := by
  apply Subtype.ext
  funext x
  change (lieDeriv _ _).val x = (lieDeriv X f).val (x*g)
  rw [coe_lieDeriv, coe_lieDeriv, lieDerivFun, lieDerivFun]
  simp only [right, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc x, exp_conjugate]

private lemma right_unit (g : R) (X : 𝔯) (f : V) :
    envelopingAction (HC.adj (GeneralLinearGroup.map Complex.ofRealHom g) (ι (X.map Complex.ofReal))) (right g f) =
      right g (envelopingAction (ι (X.map Complex.ofReal)) f) := by
  rw [HC.adj_ι]
  change envelopingAction (ι (Complex.ofRealHom.mapMatrix g.val *
    Complex.ofRealHom.mapMatrix X * Complex.ofRealHom.mapMatrix g⁻¹.val)) _ = _
  rw [← map_mul, ← map_mul, envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply]
  change lieDerivC ((g.val * X * g⁻¹.val).map Complex.ofReal) _ =
    right g (lieDerivC (X.map Complex.ofReal) _)
  rw [complex_direction, complex_direction, translate_real]

lemma right_enveloping (g : R) (u : 𝒰) (f : V) :
    envelopingAction (HC.adj (GeneralLinearGroup.map Complex.ofRealHom g) u) (right g f) =
      right g (envelopingAction u f) := by
  obtain ⟨x, rfl⟩ := (show Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ 𝔤)
    from RingCon.mkₐ_surjective _) u
  induction x using TensorAlgebra.induction generalizing f with
  | algebraMap c => simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | «ι» X =>
    have hx : X = (X.map Complex.re).map Complex.ofReal +
        Complex.I • (X.map Complex.im).map Complex.ofReal := by
      ext i j
      simp [mul_comm Complex.I]
    change envelopingAction (HC.adj _ (ι X)) _ = right g (envelopingAction (ι X) f)
    rw [hx]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, right_unit]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | mul x y hx hy => simp only [map_mul, Module.End.mul_apply, hy, hx]

lemma translate_central (u : Points n) (z : Center n) (Y : Slices n) :
    z • translate Y u = translate (z • Y) u := by
  funext x
  have h := right_enveloping u.2 z.val (Y (x * u.1))
  rw [HC.adj_central] at h
  exact h

variable (e : G ≃* Points n) (j : GL (Fin n) ℝ →* G) (he : ∀ a, e (j a) = (1,a))

def ev : Slices n →ₗ[ℂ] (G → ℂ) where
  toFun := realize e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ev_inj : Function.Injective (ev e) := by
  intro X Y h
  apply flatten_inj
  funext x
  obtain ⟨g, rfl⟩ := e.surjective x
  exact congrFun h g

def D (X : 𝔯) (Y : Slices n) : Slices n := fun x => lieDeriv X (Y x)

include he in
lemma eval_D (X : 𝔯) (Y : Slices n) : ev e (D X Y) = rightDerivative j X (ev e Y) := by
  funext g
  change (lieDeriv X (Y (e g).1)).val (e g).2 =
    deriv (fun t : ℝ => flatten _ Y (e (g * j (expGL (t • X))))) 0
  rw [coe_lieDeriv, lieDerivFun]
  simp only [map_mul, he, flatten, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul,
    Prod.snd_mul, mul_one]

lemma central_D (z : Center n) (X : 𝔯) (Y : Slices n) :
    z • D X Y = D X (z • Y) := by
  have he : lieDeriv X = envelopingAction (ι (X.map Complex.ofReal)) := by
    rw [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact (complex_direction X).symm
  funext x
  change envelopingAction z.val (lieDeriv X (Y x)) = lieDeriv X (envelopingAction z.val (Y x))
  rw [he, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    Subalgebra.mem_center_iff.mp z.property]


variable (W : Submodule ℂ (G → ℂ)) (χ : Center n →ₐ[ℂ] ℂ)

/-- All functions on which the center acts by χ modulo W. -/
def locus : Submodule ℂ (G → ℂ) where
  carrier := {φ | ∃ Y, ev e Y = φ ∧ ∀ z : Center n, ev e (z • Y - χ z • Y) ∈ W}
  zero_mem' := ⟨0, map_zero _, fun z => by simp⟩
  add_mem' := by
    rintro _ _ ⟨Y,rfl,hY⟩ ⟨X,rfl,hX⟩
    refine ⟨Y+X, map_add _ _ _, fun z => ?_⟩
    rw [smul_add, smul_add, ← sub_add_sub_comm, map_add]
    exact W.add_mem (hY z) (hX z)
  smul_mem' := by
    rintro c _ ⟨Y,rfl,hY⟩
    refine ⟨c • Y, map_smul _ _ _, fun z => ?_⟩
    rw [smul_comm z c, smul_comm (χ z) c, ← smul_sub c (z • Y) (χ z • Y), map_smul (ev e) c]
    exact W.smul_mem _ (hY z)

lemma locus_mem (Y : Slices n) (h : ev e Y ∈ locus e W χ) (z : Center n) :
    ev e (z • Y) - χ z • ev e Y ∈ W := by
  obtain ⟨X,hx,h'⟩ := h
  obtain rfl := ev_inj e hx
  simpa only [map_sub, map_smul] using h' z

variable (hd : ∀ f ∈ W, ∀ X, rightDerivative j X f ∈ W)
include hd he in
lemma lower (φ : G → ℂ) (h : φ ∈ W) (hs : ∃ Y, ev e Y = φ) : φ ∈ locus e W χ := by
  obtain ⟨Y,rfl⟩ := hs
  refine ⟨Y,rfl,fun z => ?_⟩
  rw [map_sub, map_smul (ev e) (χ z) Y]
  exact W.sub_mem (realize_act_mem e W j he hd z.val Y h) (W.smul_mem _ h)

include hd he in
lemma locus_lie (φ : G → ℂ) (h : φ ∈ locus e W χ) (X : 𝔯) :
    rightDerivative j X φ ∈ locus e W χ := by
  obtain ⟨Y,rfl,hy⟩ := h
  refine ⟨D X Y, eval_D e j he _ _, fun z => ?_⟩
  have ht := hd _ (hy z) X
  rw [← eval_D e j he] at ht
  rw [central_D]
  have hh : D X (z • Y - χ z • Y) = D X (z • Y) - χ z • D X Y := by
    funext x
    simp only [D, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul]
  rwa [hh] at ht

lemma locus_rt (g : G) (hw : ∀ f ∈ W, (fun x => f (x*g)) ∈ W)
    (φ : G → ℂ) (h : φ ∈ locus e W χ) : (fun x => φ (x*g)) ∈ locus e W χ := by
  obtain ⟨Y,rfl,hy⟩ := h
  have hh (U : Slices n) : ev e (translate U (e g)) = fun x => ev e U (x*g) := by
    funext x
    change _ = flatten n U (e (x*g))
    rw [map_mul]
    rfl
  refine ⟨translate Y (e g), hh _, fun z => ?_⟩
  rw [translate_central]
  have eq : translate (z • Y) (e g) - χ z • translate Y (e g) =
      translate (z • Y - χ z • Y) (e g) := rfl
  rw [eq, hh]
  exact hw _ (hy z)

end GlnChallenge.Draft.Smooth
end
end
#print axioms GlnChallenge.Draft.Smooth.locus_rt
#print axioms GlnChallenge.Draft.Smooth.locus_lie
