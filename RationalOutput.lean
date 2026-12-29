import RationalInput
import ProductHecke
import HCWeyl
import WindowOrbit

/-!
# Output comparison for rational adelic forms

Two obligations are kept separate. One is a finiteness and stability
assertion with no prescribed eigenvalues. The other specifies local
parameters on a quotient, without asking for an FC eigenform.
-/
noncomputable section
namespace GlnChallenge.Draft
open NumberField Filter Matrix Matrix.GeneralLinearGroup
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (AdelicFunction Rep Fam IsAut)
open AutomorphicTensorProduct (Isob satI)
open MainClauses.ArithmeticGeometry
open RamanujanSelberg (G KO hecke finitePlaceEmbedding blockScalarDiagonal Unif q)
open JointCenter (Center)
open Transport
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open scoped Classical

variable {k : Fld} [NumberField k] (σ : k ≃+* ℚ) (w : InfinitePlace k)

/-- A finite-dimensional stable space containing a representative of the
given class. Its lower subspace is the pullback of the original kernel.
One may enlarge the finite set of excluded primes. -/
def FiniteWindows (C : ∀ n, Coordinates n) : Prop :=
  ∀ n, 0 < n → ∀ π : Rep ℚ n, π.Admissible →
    ∀ φ ∈ π.V, φ ∉ π.W → ∀ S : Finset Nat.Primes,
      ∃ P : Window n, S ⊆ P.S ∧ P.evaluate (C n).e P.v = φ ∧
        ∀ x, x ∈ P.W ↔ P.evaluate (C n).e x ∈ π.W

/-- Parameter identification in isobaric subquotients. At infinity it
suffices to check a single ordering of the exponents. -/
def AgreementAt (C : ∀ n, Coordinates n) (n : ℕ) (A : Isob k) : Prop :=
  ∀ μ : Fin n → ℂ,
    Finset.univ.val.map μ = LocalLanglandsTheory.isobaricInfinityType₂ A w.embedding →
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
    ∀ (ψ : Fam ℚ n) (π : Rep ℚ n), Model.Has σ ψ A → π.Rec rec ψ → π.Admissible →
      (∀ᶠ p in cofinite, ∀ s, π.HasSatakeParameters (rationalPlace p) s →
        s = satI A (indexing σ p)) ∧
      ∀ f : automorphicForms (Fin n), realize (C n).e (archSlices f) ∈ π.V →
        ∀ z : Center n, realize (C n).e (z • archSlices f) -
          HC.Character.character (μ - rho n) z • realize (C n).e (archSlices f) ∈ π.W

def LocalAgreement (C : ∀ n, Coordinates n) : Prop :=
  ∀ n, 0 < n → ∀ A, AgreementAt σ w C n A

theorem outputPacketAt (h : type_of% Results.words) (C : ∀ n, Coordinates n)
    (win : FiniteWindows C) (A : Isob k)
    (loc : AgreementAt σ w C (AutomorphicTensorProduct.rank A) A) (hn : 0 < AutomorphicTensorProduct.rank A) :
    ∃ μ : Fin (AutomorphicTensorProduct.rank A) → ℂ, ArchMatch A w μ ∧
      Nonempty (Packet (fun p => satI A (indexing σ p))
        (HC.Character.character (μ - rho _))) := by
  obtain ⟨μ, hμ, hh⟩ := archWitness h A w
  obtain ⟨a, ε, rec, hrec, ψ, π, _, hm, hπ, hadm, _⟩ := productModel h σ A
  obtain ⟨hf, hz⟩ := loc μ hh a ε rec hrec ψ π hm hπ hadm
  obtain ⟨φ, hv, hw, _, _, hφ⟩ := repSatake h π
  have hall := eventually_cofinite.mp (hf.and (rationalPlace.injective.tendsto_cofinite.eventually hφ))
  obtain ⟨P, hS, he, hW⟩ := win _ hn π hadm φ hv hw hall.toFinset
  let n := AutomorphicTensorProduct.rank A
  have pull (x : P.E) (b : ℂ) (h : P.evaluate (C n).e x - b • φ ∈ π.W) :
      x - b • P.v ∈ P.W := by
    apply (hW _).mpr
    change P.evaluate (C n).e x - b • P.evaluate (C n).e P.v ∈ π.W
    rwa [he]
  refine ⟨μ, hμ, ⟨⟨P, ?_, ?_⟩⟩⟩
  · rintro ⟨⟨p, hp⟩, i⟩
    have good := of_not_not (fun hbad => hp (hS (hall.mem_toFinset.mpr hbad)))
    obtain ⟨s, hs, _, heig⟩ := good.2
    have eq := good.1 s hs
    subst s
    obtain ⟨u, hu⟩ := uniformizerExists (rationalPlace p)
    have hlocal := heig u hu i.val (Nat.le_of_lt_succ i.isLt)
    have ht : P.evaluate (C n).e (P.T (⟨p, hp⟩, i) P.v) =
        hecke (rationalPlace p) (blockScalarDiagonal i.val u) φ := by
      rw [← he]
      funext g
      exact (P.orbit ((C n).chart p) hp _ i
        ((C n).diagonal p u hu i.val (Nat.le_of_lt_succ i.isLt)) P.v g).symm
    apply pull
    rw [ht]
    rw [(C n).size] at hlocal
    exact hlocal
  · intro z
    have hmem : realize (C n).e (archSlices P.v.val) ∈ π.V := by
      change P.evaluate (C n).e P.v ∈ π.V
      rwa [he]
    have ht : P.evaluate (C n).e (P.Z z P.v) =
        realize (C n).e (z • archSlices P.v.val) :=
      congrArg (realize (C n).e) (P.center z P.v)
    apply pull
    rw [ht, ← he]
    exact hz P.v.val hmem z

theorem outputPacket (h : type_of% Results.words) (C : ∀ n, Coordinates n)
    (win : FiniteWindows C) (loc : LocalAgreement σ w C)
    (A : Isob k) (hn : 0 < AutomorphicTensorProduct.rank A) :
    ∃ μ : Fin (AutomorphicTensorProduct.rank A) → ℂ, ArchMatch A w μ ∧
      Nonempty (Packet (fun p => satI A (indexing σ p))
        (HC.Character.character (μ - rho _))) :=
  outputPacketAt σ w h C win A (loc _ hn A) hn

/-- For the central character selected by one ordering, the FC and
gln parameter tests agree on every other tuple. -/
theorem parameterComparison {A : Isob k} {w : InfinitePlace k}
    {n : ℕ} {μ : Fin n → ℂ} (hμ : ArchMatch A w μ) (ν : Fin n → ℂ) :
    HasHarishChandraParameter (HC.Character.character (μ - rho n)) ν ↔
      ArchMatch A w ν := by
  have hm : HasHarishChandraParameter (HC.Character.character (μ - rho n)) μ :=
    HC.Character.character_weight _
  rw [HC.parameter_iff hm]
  exact ⟨hμ.reorder, hμ.unique⟩

theorem realization (h : type_of% Results.words) (C : ∀ n, Coordinates n)
    (win : FiniteWindows C) (loc : LocalAgreement σ w C) :
    (glnSpectrum (indexing σ) w).Realizes := by
  apply Spectrum.realizes_of_packets
  · intro A
    exact ((indexing σ).injective.tendsto_cofinite.eventually (finiteWitness h A)).mono
      (fun _ h => h.2.1)
  · intro n hn A hr
    change AutomorphicTensorProduct.rank A = n at hr
    subst n
    exact outputPacket σ w h C win loc A hn
  · intro A n μ ν hμ hν
    exact ArchMatch.unique (show ArchMatch A w μ from hμ) (show ArchMatch A w ν from hν)
  · intro n μ ν he
    have hm : HasHarishChandraParameter (HC.Character.character (μ - rho n)) μ :=
      HC.Character.character_weight _
    exact HC.Character.identifies _ (HC.weyl hm he)

/-- End-to-end implication. The additional hypotheses concern one rank
at a time. None assumes a transfer between two different ranks. -/
theorem correctedViaSubquotients
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (C : ∀ n, Coordinates n) (reg : Regular C)
    (supp : WeakSupport σ w (fun n => (C n).j))
    (win : FiniteWindows C) (loc : LocalAgreement σ w C) :
    Corrected :=
  correctedFromOriginal (indexing σ) w transfer
    (recognition σ w words C reg supp) (realization σ w words C win loc)

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.parameterComparison
#print axioms GlnChallenge.Draft.outputPacket
#print axioms GlnChallenge.Draft.realization
#print axioms GlnChallenge.Draft.correctedViaSubquotients

#print axioms GlnChallenge.Draft.outputPacketAt
