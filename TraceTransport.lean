module
public import KFiniteLie
public import HCTrace

/-! # Real power traces under a change of adelic coordinates -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Transport
open Matrix Matrix.GeneralLinearGroup AutomorphicForm JointCenter
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] {n : ℕ}
attribute [local instance 100] LieRing.ofAssociativeRing

def act (u : universalEnveloping (Fin n)) (Y : Slices n) : Slices n :=
  fun x => envelopingAction u (Y x)

private lemma act_sum (u : Fin n → universalEnveloping (Fin n)) (Y : Slices n) :
    act (∑ i, u i) Y = ∑ i, act (u i) Y := by
  funext x
  simp only [act, map_sum, LinearMap.sum_apply, Finset.sum_apply]

private lemma act_mul (u v : universalEnveloping (Fin n)) (Y : Slices n) :
    act (u * v) Y = act u (act v Y) := by
  funext x
  simp only [act, map_mul, Module.End.mul_apply]

def realize (e : G ≃* Points n) (Y : Slices n) : G → ℂ := flatten n Y ∘ e

theorem nonzero (e : G ≃* Points n) {Y : Slices n} (hy : Y ≠ 0) : realize e Y ≠ 0 := by
  intro h
  apply hy
  apply flatten_inj
  rw [map_zero]
  funext x
  obtain ⟨g, rfl⟩ := e.surjective x
  exact congrFun h g

def rightDerivative (j : GL (Fin n) ℝ →* G) (X : Matrix (Fin n) (Fin n) ℝ)
    (f : G → ℂ) (g : G) : ℂ :=
  deriv (fun t : ℝ => f (g * j (Matrix.isUnit_exp (t • X)).unit)) 0

def power (j : GL (Fin n) ℝ →* G) (f : G → ℂ) : ℕ → Fin n → Fin n → G → ℂ
  | 0, a, b => if a = b then f else 0
  | k+1, a, b => ∑ t, rightDerivative j (single a t 1) (power j f k t b)

def powerTrace (j : GL (Fin n) ℝ →* G) (k : ℕ) (f : G → ℂ) := ∑ i, power j f k i i

variable (e : G ≃* Points n) (j : GL (Fin n) ℝ →* G) (he : ∀ a, e (j a) = (1, a))
include he

private lemma derivative (a b : Fin n) (Y : Slices n) :
    rightDerivative j (single a b 1) (realize e Y) = realize e (act (HC.E a b) Y) := by
  funext g
  have hu (φ : smoothGL (Fin n)) :
      envelopingAction (HC.E a b) φ = lieDeriv (single a b 1) φ := by
    change (UniversalEnvelopingAlgebra.lift ℂ lieDerivHom
        (UniversalEnvelopingAlgebra.ι ℂ (single a b 1 : Matrix (Fin n) (Fin n) ℂ))) φ = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change lieDerivC (single a b 1) φ = _
    rw [← complex_direction]
    have eh : (single a b (1 : ℝ)).map Complex.ofReal = single a b 1 := by
      ext; simp [single, of_apply, apply_ite Complex.ofReal]
    rw [eh]
  change deriv (fun t : ℝ => flatten _ Y (e (g * j (expGL (t • single a b 1))))) 0 =
    (envelopingAction (HC.E a b) (Y (e g).1)).val (e g).2
  rw [hu, coe_lieDeriv, lieDerivFun]
  simp only [map_mul, he, flatten, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul,
    Prod.snd_mul, mul_one]

private lemma entry (Y : Slices n) (k : ℕ) (a b : Fin n) :
    power j (realize e Y) k a b = realize e (act (HC.entry k a b) Y) := by
  induction k generalizing a b with
  | zero =>
    rw [power, HC.entry]
    split
    · rw [show act 1 Y = Y from by funext x; simp [act]]
    · rw [show act 0 Y = 0 from by funext x; simp [act], realize, map_zero]
      rfl
  | succ k ih =>
    rw [power, HC.entry, act_sum]
    simp_rw [ih, derivative e j he, act_mul]
    funext g
    simp only [Finset.sum_apply, realize, Function.comp_apply, map_sum]

theorem trace_apply (Y : Slices n) (k : ℕ) :
    powerTrace j k (realize e Y) = realize e ((HC.traceCentral n k) • Y) := by
  change _ = realize e (act (∑ i : Fin n, HC.entry k i i) Y)
  rw [act_sum, powerTrace]
  simp_rw [entry e j he]
  funext g
  simp only [realize, Function.comp_apply, map_sum, Finset.sum_apply]

theorem trace (Y : Slices n) (χ : Center n →ₐ[ℂ] ℂ)
    (hχ : ∀ z : Center n, z • Y = χ z • Y) (k : ℕ) :
    powerTrace j k (realize e Y) = χ (HC.traceCentral n k) • realize e Y := by
  rw [trace_apply e j he, hχ]
  funext g
  simp only [realize, Function.comp_apply, map_smul, Pi.smul_apply]

end GlnChallenge.Draft.Transport
end
end
#print axioms GlnChallenge.Draft.Transport.trace
