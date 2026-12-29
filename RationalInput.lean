import GlnBridge
import ArchComparison
import AdelicQuotient
import Criteria
import FiniteTransport
import TraceTransport

/-!
# Input comparison over the rationals

Separate changes of coordinates and regularity from the question of
cuspidal support for general automorphic subquotients.
-/
noncomputable section
namespace GlnChallenge.Draft
open NumberField Filter Matrix Matrix.GeneralLinearGroup
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (AdelicFunction Rep Fam IsAut Stable)
open AutomorphicTensorProduct (Isob satI)
open AutomorphicRepresentationsGL (plE)
open MainClauses.ArithmeticGeometry
open RamanujanSelberg (G KO finitePlaceEmbedding blockScalarDiagonal Unif q)
open JointCenter (Points Slices)
open Transport
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open scoped Classical

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

def rationalPlace : Nat.Primes ≃ RamanujanSelberg.Pl ℚ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm

variable {k : Fld} [NumberField k] (σ : k ≃+* ℚ) (w : InfinitePlace k)

def indexing : Nat.Primes ↪ AutomorphicTensorProduct.Pl k :=
  (rationalPlace.trans (plE σ)).toEmbedding

/-- Coordinate requirements independent of all automorphic functions.
The diagonal is required only up to a right integral factor. -/
structure Coordinates (n : ℕ) where
  e : G ℚ n ≃* Points n
  j : GL (Fin n) ℝ →* G ℚ n
  real : ∀ a, e (j a) = (1, a)
  chart : ∀ p, LocalChart e p (finitePlaceEmbedding (rationalPlace p)) (KO (rationalPlace p) n)
  size : ∀ p, q (rationalPlace p) = p.val
  diagonal : ∀ p ϖ, Unif (rationalPlace p) ϖ → ∀ i ≤ n,
    (QuotientGroup.mk ((chart p).iso (blockScalarDiagonal i ϖ)) :
        GL (Fin n) ℚ_[p] ⧸ integralSubgroup (Fin n) ℤ_[p] ℚ_[p]) =
      QuotientGroup.mk (diagOn (padicUnit p) (initSeg n i))

theorem Coordinates.spherical {n : ℕ} (C : Coordinates n) {Y : Slices n} {χ s}
    (hp : Probe Y χ s) :
    ∀ᶠ p in cofinite, SphericalAt (realize C.e Y) (rationalPlace p) (s p) := by
  filter_upwards [hp.systems] with p h
  refine ⟨h.1, fun t ht => funext (invariant (C.chart p) h.2 t ht), ?_⟩
  intro ϖ hϖ i hi
  funext g
  rw [C.size]
  exact eigen (C.chart p) h.2 _ ⟨i, Nat.lt_succ_of_le hi⟩ (C.diagonal p ϖ hϖ i hi) g

/-- Analytic closure for the transported central orbit. It suffices to
place each vector in some stable space of gln automorphic functions. -/
def Regular (C : ∀ n, Coordinates n) : Prop :=
  ∀ (n : ℕ) [NeZero n] (f : automorphicForms (Fin n)) (z : JointCenter.Center n),
    ∃ B : Submodule ℂ (AdelicFunction ℚ n), Stable B ∧ (∀ φ ∈ B, IsAut φ) ∧
      realize (C n).e (z • archSlices f) ∈ B

/-- A spectral question on gln representations alone. Only the unramified
multisets and the scalar actions of explicit real differential operators
are compared. No assertion of isobaricity at the bad places is needed. -/
def WeakSupport (j : ∀ n, GL (Fin n) ℝ →* G ℚ n) : Prop :=
  ∀ (n : ℕ) [NeZero n] (π : Rep ℚ n), π.Admissible →
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
    ∀ ψ : Fam ℚ n, π.Rec rec ψ →
    (∃ c : FlathDecomposition.Components ℚ n, c.HasLocalComponents π ∧ c.Rec rec ψ) →
    ∀ φ ∈ π.V, φ ∉ π.W → ∀ (s : Nat.Primes → Multiset ℂ) (t : ℕ → ℂ),
      (∀ᶠ p in cofinite, π.HasSatakeParameters (rationalPlace p) (s p)) →
      (∀ i, powerTrace (j n) i φ - t i • φ ∈ π.W) →
      ∃ A : Isob k, AutomorphicTensorProduct.rank A = n ∧
        (∀ᶠ p in cofinite, s p = satI A (indexing σ p)) ∧
        ∃ μ : Fin n → ℂ, Finset.univ.val.map μ =
          LocalLanglandsTheory.isobaricInfinityType₂ A w.embedding ∧
          ∀ i, t i = ∑ b, HC.moment (HC.shift (μ - rho n)) i b

theorem recognition (h : type_of% Results.words) (C : ∀ n, Coordinates n)
    (reg : Regular C) (supp : WeakSupport σ w (fun n => (C n).j)) :
    (glnSpectrum (indexing σ) w).Recognizes := by
  apply Spectrum.recognizes_of_reads
  · intro n _ Y χ s hp
    obtain ⟨f, z, hz⟩ := hp.origin
    obtain ⟨B, hb, haut, hx⟩ := reg n f z
    rw [← hz] at hx
    obtain ⟨π, _, hv, hw, hadm, hs, a, ε, rec, hr, ψ, hψ, _, hc⟩ :=
      classifiedQuotient h hb haut hx (Transport.nonzero _ hp.nonzero)
    have hfin := ((C n).spherical hp).mono (fun _ hh => hs _ _ hh)
    have ht (i : ℕ) : powerTrace (C n).j i (realize (C n).e Y) -
        χ (HC.traceCentral n i) • realize (C n).e Y ∈ π.W := by
      rw [Transport.trace _ _ (C n).real Y χ hp.central i, sub_self]
      exact π.W.zero_mem
    obtain ⟨A, hn, he, μ, hm, htr⟩ := supp n π hadm a ε rec hr ψ hψ hc _ hv hw s
      (fun i => χ (HC.traceCentral n i)) hfin ht
    exact ⟨A, hn, he, μ, archMatch_iff.mpr hm, htr⟩
  · intro A m μ ν hμ he
    exact ArchMatch.reorder (show ArchMatch A w μ from hμ) he

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.Coordinates.spherical
#print axioms GlnChallenge.Draft.recognition
