import RationalCoordinates
import HeckeWindow

/-!
# The remaining window obligations over the rationals

Only the finite Hecke orbit in the original space of functions needs
a finiteness hypothesis. One other comparison is needed, namely that a
single gln automorphic function can be viewed as an FC form.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup
open AutomorphicRepresentation (AdelicFunction Rep IsAut Stable rt)
open RamanujanSelberg (G KO finitePlaceEmbedding hecke blockScalarDiagonal Unif)
open Transport
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open scoped Classical

variable {n : ℕ}
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- Stability under gln finite translations implies the FC local
translation condition in the lower and upper spaces alike. -/
theorem finiteStable {V : Submodule ℂ (AdelicFunction ℚ n)} (h : Stable V) :
    FiniteStable (groupEquiv n) V := by
  intro f hf p g
  obtain ⟨k,rfl⟩ := (localIso p n).surjective g
  have eq : (groupEquiv n).symm (padicToFiniteAdeles p (localIso p n k), 1) =
      finitePlaceEmbedding (rationalPlace p) k := by
    rw [← finite_map, MulEquiv.symm_apply_apply]
  rw [eq, ← singleEmb]
  exact (h f hf).2.2 _

theorem derivativeStable {V : Submodule ℂ (AdelicFunction ℚ n)} (h : Stable V) :
    ∀ f ∈ V, ∀ X, rightDerivative (arch n) X f ∈ V := by
  intro f hf X
  exact ((h f hf).1 default).1
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) X

/-- The initial representative has only finitely many ramified primes. -/
theorem unramifiedEventually (x : automorphicForms (Fin n))
    (hx : IsAut (evalForm (groupEquiv n) x)) :
    ∀ᶠ p in cofinite, IsUnramifiedAt p x := by
  filter_upwards [rationalPlace.injective.tendsto_cofinite.eventually
    (sphericalEventually hx.level)] with p hp
  exact (unramified_evalForm ((coordinates n).chart p) x).mpr hp

/-- A single-function comparison, without eigenvalues or quotient data. -/
def ToFC : Prop :=
  ∀ n, 0 < n → ∀ φ : AdelicFunction ℚ n, IsAut φ →
    ∃ x : automorphicForms (Fin n), evalForm (groupEquiv n) x = φ

/-- A finite-dimensional space containing the representative and closed
under the standard spherical operators outside some finite set.
The functions are kept before quotienting. Only one choice of
uniformizer is needed at each good prime. -/
def HeckeFinite : Prop :=
  ∀ n, 0 < n → ∀ π : Rep ℚ n, π.Admissible →
    ∀ φ ∈ π.V, φ ∉ π.W →
      ∃ U : Submodule ℂ (AdelicFunction ℚ n), FiniteDimensional ℂ U ∧ φ ∈ U ∧
        ∀ᶠ p : Nat.Primes in cofinite, ∃ u, Unif (rationalPlace p) u ∧
          ∀ i ≤ n, ∀ ψ ∈ U,
            (∀ k ∈ KO (rationalPlace p) n, rt (finitePlaceEmbedding (rationalPlace p) k) ψ = ψ) →
            hecke (rationalPlace p) (blockScalarDiagonal i u) ψ ∈ U

/-- For this construction the single-function comparison is only needed
on the upper spaces of admissible representations. -/
theorem finiteWindows_of_upper
    (lift : ∀ n, 0 < n → ∀ π : Rep ℚ n, π.Admissible →
      ∀ φ ∈ π.V, ∃ x : automorphicForms (Fin n), evalForm (groupEquiv n) x = φ)
    (hf : HeckeFinite) : FiniteWindows coordinates := by
  intro n hn π ha φ hφ hw S
  obtain ⟨U,hU,hu,hgood⟩ := hf n hn π ha φ hφ hw
  have hv := lift n hn π ha
  obtain ⟨x,rfl⟩ := hv φ hφ
  have hall := eventually_cofinite.mp
    (hgood.and (unramifiedEventually x (π.aut _ hφ)))
  let S' := S ∪ hall.toFinset
  have good (p) (hp : p ∉ S') := of_not_not
    (fun h => hp (Finset.mem_union_right _ (hall.mem_toFinset.mpr h)))
  have ht (p) (hp : p ∉ S') (i : Fin (n+1)) (y : automorphicForms (Fin n))
      (hy : IsUnramifiedAt p y) (hyU : evalForm (groupEquiv n) y ∈ U) :
      evalForm (groupEquiv n) (heckeSum p i.val y) ∈ U := by
    obtain ⟨u,hu',hT⟩ := (good p hp).1
    have eq : hecke (rationalPlace p) (blockScalarDiagonal i.val u)
        (evalForm (groupEquiv n) y) = evalForm (groupEquiv n) (heckeSum p i.val y) := by
      funext g
      exact evalForm_heckeSum ((coordinates n).chart p) _ i
        ((coordinates n).diagonal p u hu' i.val (Nat.le_of_lt_succ i.isLt)) y hy g
    rw [← eq]
    exact hT i.val (Nat.le_of_lt_succ i.isLt) _ hyU
      ((unramified_evalForm ((coordinates n).chart p) y).mp hy)
  obtain ⟨P,hS,he,hW⟩ := window_of_finite_hecke (groupEquiv n) (arch n) arch_map
    π.V π.W U (finiteStable π.irr.2.1) (finiteStable π.irr.1)
    (derivativeStable π.irr.2.1) (derivativeStable π.irr.1)
    hv S' hU ht x (fun p hp => (good p hp).2) hφ hu hw
  refine ⟨P, ?_, he, hW⟩
  rw [hS]
  exact Finset.subset_union_left

theorem finiteWindows (lift : ToFC) (hf : HeckeFinite) : FiniteWindows coordinates :=
  finiteWindows_of_upper (fun n hn π _ φ hφ => lift n hn φ (π.aut φ hφ)) hf

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.finiteWindows_of_upper
#print axioms GlnChallenge.Draft.Rational.finiteWindows
