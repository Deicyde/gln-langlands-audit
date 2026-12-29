module
public import AdelicCommutation
public import WindowOrbit

/-!
# Stable spaces give FC windows

The FC Hecke operators commute without further assumptions. Stability of
the lower space under finite translations and real Lie derivatives gives
both kernel invariance conditions after transport.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Matrix Matrix.GeneralLinearGroup AutomorphicForm JointCenter Transport
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
variable {G : Type} [Group G] {n : ℕ} (e : G ≃* Points n) (W : Submodule ℂ (G → ℂ))

/-- Transport from FC forms to functions on the adelic group. -/
def evalForm : automorphicForms (Fin n) →ₗ[ℂ] (G → ℂ) where
  toFun x := realize e (archSlices x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalForm_hecke_mem
    (hw : ∀ f ∈ W, ∀ (p : Nat.Primes) (g : GL (Fin n) ℚ_[p]),
      (fun x => f (x * e.symm (padicToFiniteAdeles p g, 1))) ∈ W)
    {x : automorphicForms (Fin n)} (hx : evalForm e x ∈ W) (p : Nat.Primes) (i : ℕ) :
    evalForm e (heckeSum p i x) ∈ W := by
  rw [heckeSum, LinearMap.sum_apply, map_sum]
  refine W.sum_mem fun c _ => ?_
  have he : evalForm e (localRepresentation p c.out x) =
      fun y => evalForm e x (y * e.symm (padicToFiniteAdeles p c.out, 1)) := by
    funext y
    change _ = x.val (e (y * e.symm (padicToFiniteAdeles p c.out, 1)))
    rw [map_mul, e.apply_symm_apply]
    change _ = x.val ((e y).1 * padicToFiniteAdeles p c.out, (e y).2 * 1)
    rw [mul_one]
    rfl
  rw [he]
  exact hw _ hx p c.out

variable (j : GL (Fin n) ℝ →* G) (he : ∀ g, e (j g) = (1, g))
    (hd : ∀ f ∈ W, ∀ X, rightDerivative j X f ∈ W)
include he hd in
/-- The Lie derivative stability asserted on a gln lower space suffices
for the action of the entire complex universal enveloping algebra. -/
theorem realize_act_mem (u : universalEnveloping (Fin n)) :
    ∀ Y : Slices n, realize e Y ∈ W → realize e (act u Y) ∈ W := by
  let : LieRing (Matrix (Fin n) (Fin n) ℂ) := LieRing.ofAssociativeRing
  obtain ⟨t, rfl⟩ := (show Function.Surjective
    (UniversalEnvelopingAlgebra.mkAlgHom ℂ (Matrix (Fin n) (Fin n) ℂ))
    from RingCon.mkₐ_surjective _) u
  unfold act
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    intro Y hY
    simp only [AlgHom.commutes, Module.algebraMap_end_apply]
    exact W.smul_mem c hY
  | ι X =>
    intro Y hY
    have deriv_mem (A : Matrix (Fin n) (Fin n) ℝ) :
        realize e (fun x => lieDeriv A (Y x)) ∈ W := by
      have eq : rightDerivative j A (realize e Y) = realize e (fun x => lieDeriv A (Y x)) := by
        funext g
        change deriv (fun t : ℝ => flatten _ Y (e (g * j (expGL (t • A))))) 0 =
          (lieDeriv A (Y (e g).1)).val (e g).2
        rw [coe_lieDeriv, lieDerivFun]
        simp only [map_mul, he, flatten, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul,
          Prod.snd_mul, mul_one]
      rw [← eq]
      exact hd _ hY A
    simp only [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply']
    exact W.add_mem (deriv_mem (X.map Complex.re))
      (W.smul_mem Complex.I (deriv_mem (X.map Complex.im)))
  | mul a b ha hb =>
    intro Y hY
    simp only [map_mul, Module.End.mul_apply]
    exact ha _ (hb Y hY)
  | add a b ha hb =>
    intro Y hY
    simp only [map_add, LinearMap.add_apply]
    exact W.add_mem (ha Y hY) (hb Y hY)

variable (S : Finset Nat.Primes) (E : Submodule ℂ (automorphicForms (Fin n)))

private theorem lift_center
    (hz : ∀ (z : Center n) (x : E), ∃ y : E, archSlices y.val = z • archSlices x.val) :
    ∃ Z : Center n → Module.End ℂ E,
      ∀ z (x : E), archSlices (Z z x).val = z • archSlices x.val := by
  choose F hF using hz
  have inj {x y : E} (h : archSlices x.val = archSlices y.val) : x = y :=
    Subtype.ext (arch_injective h)
  refine ⟨fun z => { toFun := F z, map_add' := ?_, map_smul' := ?_ }, hF⟩
  · intro x y
    apply inj
    change archSlices (F z (x + y)).val = archSlices (F z x).val + archSlices (F z y).val
    rw [hF, hF, hF, ← smul_add]
    rfl
  · intro c x
    apply inj
    change archSlices (F z (c • x)).val = c • archSlices (F z x).val
    rw [hF, hF, smul_comm c z]
    rfl

include he hd in
/-- Construct a window from a finite-dimensional stable subspace, pulling
back the lower space under evaluation in the supplied coordinates. -/
theorem window_of_stable (v : E) (hfin : FiniteDimensional ℂ E)
    (hu : ∀ p ∉ S, ∀ x : E, IsUnramifiedAt p x.val)
    (ht : ∀ p, ∀ hp : p ∉ S, ∀ (i : Fin (n+1)) (x : E),
      (adelicHeckeT p i.val ⟨x.val, hu p hp x⟩).val ∈ E)
    (hz : ∀ (z : Center n) (x : E), ∃ y : E, archSlices y.val = z • archSlices x.val)
    (hw : ∀ f ∈ W, ∀ (p : Nat.Primes) (g : GL (Fin n) ℚ_[p]),
      (fun x => f (x * e.symm (padicToFiniteAdeles p g, 1))) ∈ W)
    (hv : realize e (archSlices v.val) ∉ W) :
    ∃ P : Window n, P.S = S ∧ P.evaluate e P.v = realize e (archSlices v.val) ∧
      ∀ x, x ∈ P.W ↔ P.evaluate e x ∈ W := by
  obtain ⟨Z, hZ⟩ := lift_center E hz
  have closed (t : FiniteTest n S) (x : E) : heckeSum t.1.val t.2.val x.val ∈ E := by
    rw [heckeSum_eq t.2.val (hu _ t.1.property x)]
    exact ht _ t.1.property t.2 x
  let T (t : FiniteTest n S) : Module.End ℂ E :=
    ((heckeSum t.1.val t.2.val).comp E.subtype).codRestrict E (closed t)
  let L := (evalForm e).comp E.subtype
  have commute (a b : FiniteTest n S) (x : E) : T a (T b x) = T b (T a x) :=
    Subtype.ext (hecke_commute a.2.val b.2.val (hu _ a.1.property x) (hu _ b.1.property x))
  have stabT (t : FiniteTest n S) (x : E) (h : x ∈ W.comap L) : T t x ∈ W.comap L :=
    evalForm_hecke_mem e W hw (x := x.val) h t.1.val t.2.val
  have stabZ (z : Center n) (x : E) (h : x ∈ W.comap L) : Z z x ∈ W.comap L := by
    change realize e (archSlices (Z z x).val) ∈ W
    rw [hZ]
    exact realize_act_mem e W j he hd z.val (archSlices x.val) h
  exact ⟨⟨S, E, hfin, hu, T, Z, fun t x => heckeSum_eq _ (hu _ t.1.property x),
    hZ, commute, W.comap L, stabT, stabZ, v, hv⟩, rfl, rfl, fun _ => Iff.rfl⟩

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.evalForm_hecke_mem
#print axioms GlnChallenge.Draft.realize_act_mem
#print axioms GlnChallenge.Draft.window_of_stable
