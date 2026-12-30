import ExactSpectrum
import NormTwist

/-!
# Reassembling the two lower-rank systems

The opposite half-rank determinant powers account simultaneously for
the translation of the Capelli variables and the local powers of the
residue cardinality. After twisting, one can concatenate the two
isobaric multisets without any further change of parameters.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Equations
open NumberField Filter Matrix
open AutomorphicRepresentation (IsAut)
open RamanujanSelberg (capelli q)
open AutomorphicTensorProduct (Isob satI)
open LocalLanglandsTheory (isobaricInfinityType₂)
open MainClauses.ArithmeticGeometry
open KTypes (Space)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false

local instance : NumberField (↥base) where
  to_charZero := inferInstance
  to_finiteDimensional :=
    (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm.toLinearEquiv.finiteDimensional

private theorem eventual_pair {P : Nat.Primes → Multiset ℂ → Multiset ℂ → Prop}
    (h : ∀ᶠ p in cofinite, ∃ a b, P p a b) :
    ∃ A B : Nat.Primes → Multiset ℂ, ∀ᶠ p in cofinite, P p (A p) (B p) := by
  choose! A B hAB using fun p (hp : ∃ x y, P p x y) => hp
  exact ⟨A,B,h.mono fun p hp => hAB p hp⟩

theorem combine {r s : ℕ} [NeZero r] [NeZero s] (hr : Recognize r) (hs : Recognize s)
    {f : Space r} {g : Space s} (nf : f ≠ 0) (ng : g ≠ 0) (af : IsAut f) (ag : IsAut g)
    {χ ψ c : ℂ → ℂ} (ef : ∀ t, capelli (arch r) t f = χ t • f)
    (eg : ∀ t, capelli (arch s) t g = ψ t • g)
    (ec : ∀ t, χ (t + -(s:ℂ)/2) * ψ (t + (r:ℂ)/2) = c t)
    {α : Nat.Primes → Multiset ℂ}
    (hfin : ∀ᶠ p in cofinite, ∃ β γ, SphericalAt f (rationalPlace p) β ∧
      SphericalAt g (rationalPlace p) γ ∧
      α p = β.map (fun x : ℂ => ((q (rationalPlace p))^((s:ℝ)/2) : ℝ) * x) +
        γ.map (fun x : ℂ => ((q (rationalPlace p))^(-((r:ℝ)/2)) : ℝ) * x)) :
    Matches (r+s) c α := by
  obtain ⟨β,γ,h⟩ := eventual_pair hfin
  let B := fun p => (β p).map (fun x : ℂ => ((q (rationalPlace p))^((s:ℝ)/2) : ℝ) * x)
  let C := fun p => (γ p).map (fun x : ℂ => ((q (rationalPlace p))^(-((r:ℝ)/2)) : ℝ) * x)
  have hf : Vector (NormTwist.apply (-((s:ℝ)/2)) f) (fun t => χ (t + -(s:ℂ)/2)) B := by
    refine ⟨NormTwist.nonzero _ nf,NormTwist.aut _ af ef,?_,?_⟩
    · intro t
      rw [NormTwist.eigen _ af ef,
        show (↑(-((s:ℝ)/2)) : ℂ) = -(s:ℂ)/2 by push_cast; ring]
    filter_upwards [h] with p hp
    simpa only [neg_neg] using NormTwist.spherical (-((s:ℝ)/2)) hp.1
  have hg : Vector (NormTwist.apply ((r:ℝ)/2) g) (fun t => ψ (t + (r:ℂ)/2)) C := by
    refine ⟨NormTwist.nonzero _ ng,NormTwist.aut _ ag eg,?_,?_⟩
    · intro t
      rw [NormTwist.eigen _ ag eg,
        show (↑((r:ℝ)/2) : ℂ) = (r:ℂ)/2 by push_cast; rfl]
    filter_upwards [h] with p hp
    exact NormTwist.spherical ((r:ℝ)/2) hp.2.1
  obtain ⟨A₁,hr₁,hp₁,he₁⟩ := hr _ _ _ hf
  obtain ⟨A₂,hr₂,hp₂,he₂⟩ := hs _ _ _ hg
  refine ⟨A₁ + A₂,?_,?_,?_⟩
  · rw [AutomorphicTensorProduct.rank,Multiset.map_add,Multiset.sum_add]
    exact congrArg₂ (· + ·) hr₁ hr₂
  · filter_upwards [h,hp₁,hp₂] with p ha h₁ h₂
    exact ha.2.2.trans ((congrArg₂ (· + ·) h₁ h₂).trans (Multiset.add_bind _ _ _).symm)
  intro t
  refine (ec t).symm.trans ((congrArg₂ (· * ·) (he₁ t) (he₂ t)).trans ?_)
  simp only [isobaricInfinityType₂,Multiset.add_bind,Multiset.map_add,Multiset.prod_add]

end GlnChallenge.Draft.Rational.Equations
end
#print axioms GlnChallenge.Draft.Rational.Equations.combine
