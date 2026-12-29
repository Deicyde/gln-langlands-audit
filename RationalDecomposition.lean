import KernelLength
import AdelicReduction

/-! # Rational decomposition into finite integral and real factors -/

noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Matrix IsDedekindDomain Transport
open RamanujanSelberg (G Ad)
open scoped IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "D" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))
variable {n : ℕ}

theorem finite_decomposition (x : GL (Fin n) AF) :
    ∃ γ : GL (Fin n) ℚ,
      GeneralLinearGroup.map (algebraMap ℚ AF) γ * x ∈ KTypes.integerGL n := by
  obtain ⟨γ,hγ⟩ := Reduction.global x
  exact ⟨γ,(KTypes.atFinite _).mpr hγ⟩

theorem finite_part (x : G ℚ n) :
    ∃ (γ : GL (Fin n) ℚ) (a : GL (Fin n) AF), a ∈ KTypes.integerGL n ∧
      (groupEquiv n (D γ * x)).1 = matrixEquiv finEquiv n a := by
  let p := GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) AF) (n := Fin n)
  obtain ⟨γ,hγ⟩ := finite_decomposition (p x)
  refine ⟨γ,p (D γ * x),?_,rfl⟩
  rw [map_mul]
  exact hγ

/-- Evaluating the real slice and its finite compact translates suffices
to determine any left rational invariant function. -/
theorem finite_real (x : G ℚ n) :
    ∃ (γ : GL (Fin n) ℚ) (a : GL (Fin n) AF) (y : GL (Fin n) ℝ),
      a ∈ KTypes.integerGL n ∧
      D γ * x = arch n y * AutomorphicRepresentation.finiteAdelicInclusion a := by
  obtain ⟨γ,a,ha,he⟩ := finite_part x
  refine ⟨γ,a,(groupEquiv n (D γ * x)).2,ha,(groupEquiv n).injective ?_⟩
  rw [map_mul _ (arch _ _),arch_map,finite_group_map]
  apply Prod.ext <;> simp only [Prod.fst_mul,Prod.snd_mul,one_mul,mul_one]
  exact he

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.finite_decomposition
#print axioms GlnChallenge.Draft.Rational.finite_part
#print axioms GlnChallenge.Draft.Rational.finite_real
