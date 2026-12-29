/- A finite sum of the exponential characters on the universal cover of
the complex multiplicative group determines every pair of exponents. -/
module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- Repeated values are handled by matching each fiber separately. -/
theorem equiv_of_values_eq {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {f : ι → α} {g : κ → α}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : ι ≃ κ, ∀ i, g (e i) = f i := by
  classical
  have card (a : α) : Fintype.card {i // f i = a} = Fintype.card {j // g j = a} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hc := congrArg (Multiset.count a) h
    simpa only [Multiset.count_map, eq_comm (a := a), ← Finset.filter_val,
      Finset.card_val] using hc
  let e := fun a => Fintype.equivOfCardEq (card a)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

namespace ArchCharacters

def character (p : ℂ × ℂ) : Multiplicative ℂ →* ℂ where
  toFun z := Complex.exp (p.1 * z.toAdd + p.2 * star z.toAdd)
  map_one' := by simp
  map_mul' := by
    intro x y
    rw [← Complex.exp_add, show (x * y).toAdd = x.toAdd + y.toAdd from rfl, star_add]
    congr 1
    ring

private lemma exp_ray {a b : ℂ}
    (h : ∀ t : ℝ, Complex.exp (a * t) = Complex.exp (b * t)) : a = b := by
  have hd (c : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (c * t)) c 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul c).cexp)
  have ha := hd a
  rw [funext h] at ha
  exact ha.unique (hd b)

/-- The two real directions distinguish the holomorphic and antiholomorphic
coefficients, including when the exponentials themselves are periodic. -/
theorem character_injective : Function.Injective character := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have e (z : ℂ) :
      Complex.exp (a * z + b * star z) = Complex.exp (c * z + d * star z) :=
    DFunLike.congr_fun h (Multiplicative.ofAdd z)
  have he (z : ℂ) : a * z + b * star z = c * z + d * star z := by
    apply exp_ray
    intro t
    simpa only [Complex.star_def, map_mul, Complex.conj_ofReal, add_mul, mul_assoc] using
      e (z * (t : ℂ))
  have hs : a + b = c + d := by simpa using he 1
  have hd : a - b = c - d := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    simpa only [Complex.star_def, Complex.conj_I, mul_neg, sub_eq_add_neg, add_mul,
      neg_mul] using he Complex.I
  have ha : a = c := by
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    calc
      2 * a = a + b + (a - b) := by ring
      _ = c + d + (c - d) := by rw [hs, hd]
      _ = 2 * c := by ring
  exact Prod.ext ha (add_left_cancel (ha ▸ hs : c + b = c + d))

/-- Coefficient extraction from an arbitrary finite sum, with multiplicity. -/
lemma multiset_eq {α V : Type*} [AddCommGroup V] [Module ℂ V] {f : α → V}
    (li : LinearIndependent ℂ f) {s t : Multiset α}
    (h : (s.map f).sum = (t.map f).sum) : s = t := by
  classical
  let L := Finsupp.linearCombination ℂ f
  have he (a : α) : L.leftInverse (f a) = Finsupp.single a (1 : ℂ) := by
    have hh := LinearMap.leftInverse_apply_of_inj (linearIndependent_iff_ker.mp li)
      (Finsupp.single a (1 : ℂ))
    simpa only [Finsupp.linearCombination_single, one_smul] using hh
  have hm (a : α) (u : Multiset α) :
      L.leftInverse (u.map f).sum a = (u.count a : ℂ) := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons b u ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, map_add, Finsupp.add_apply, he,
        Finsupp.single_apply, ih, Multiset.count_cons, Nat.cast_add]
      by_cases ha : a = b <;> simp [ha, Ne.symm, add_comm]
  apply Multiset.ext.mpr
  intro a
  apply Nat.cast_injective (R := ℂ)
  rw [← hm, ← hm, h]

lemma eval_sum (s : Multiset (ℂ × ℂ)) (z : ℂ) :
    ((s.map fun p => (character p : Multiplicative ℂ → ℂ)).sum) (Multiplicative.ofAdd z) =
      (s.map fun p => Complex.exp (p.1 * z + p.2 * star z)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      Pi.add_apply, ih]
    rfl

end ArchCharacters
open ArchCharacters

/-- Dedekind independence of characters recovers the entire pair multiset
from the trace at all points. Multiplicities are arbitrary. -/
theorem archPairs_unique (s t : Multiset (ℂ × ℂ))
    (h : ∀ z : ℂ,
      (s.map fun p => Complex.exp (p.1 * z + p.2 * star z)).sum =
      (t.map fun p => Complex.exp (p.1 * z + p.2 * star z)).sum) : s = t := by
  apply multiset_eq ((linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp
    character character_injective)
  funext z
  exact (eval_sum s z.toAdd).trans ((h z.toAdd).trans (eval_sum t z.toAdd).symm)

end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.equiv_of_values_eq
#print axioms GlnChallenge.Draft.archPairs_unique
