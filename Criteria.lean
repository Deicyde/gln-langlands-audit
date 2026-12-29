module
public import HCCharacter
public import PacketLift

/-!
# Criteria for comparing spectra

For input we need a test on joint eigenvectors only. Equality on the
power traces suffices at infinity. For output a character of a quotient
of a finite-dimensional space suffices.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft
open Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm JointCenter
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- The finite and central scalar data on a smooth slice vector in the
central orbit of a form. In particular we do not assume that differentiating
the form preserves moderate growth. -/
structure Probe {n : ℕ} (Y : Slices n) (χ : Center n →ₐ[ℂ] ℂ)
    (s : Nat.Primes → Multiset ℂ) : Prop where
  origin : ∃ (f : automorphicForms (Fin n)) (c : Center n), Y = c • archSlices f
  nonzero : Y ≠ 0
  central : ∀ z : Center n, z • Y = χ z • Y
  systems : ∀ᶠ p in cofinite, (s p).card = n ∧
    LocalSystem p (sliceRep n p) Y (eigenvalues n p.val (s p))

variable {n : ℕ}

/-- One sequence of finite multisets and one joint vector serve for
all parameters of the original form. -/
theorem probeOfForm {f : automorphicForms (Fin n)} (hf : IsAutomorphicEigenform f) :
    ∃ Y χ s, Probe (n := n) Y χ s ∧
      (∀ᶠ p in cofinite, ∀ a, HasHeckeEigensystemAt p f a → analyticRoots p.val a = s p) ∧
      ∀ ψ, HasInfinitesimalCharacter f ψ → ψ = χ := by
  classical
  obtain ⟨c, χ, hj, _⟩ := extract hf
  obtain ⟨S, hS⟩ := hf
  let a (p : Nat.Primes) : Fin (n+1) → ℂ := if h : p ∈ S then 0 else (hS p h).choose
  let s (p : Nat.Primes) := analyticRoots p.val (a p)
  have he : ∀ᶠ p in cofinite, HasHeckeEigensystemAt p f (a p) := by
    apply eventually_cofinite.mpr
    apply S.finite_toSet.subset
    intro p hp
    by_contra h
    exact hp (by simpa only [a, dite_eq_right (show p ∉ S from h)] using (hS p h).choose_spec)
  refine ⟨_, χ, s, ⟨⟨f, c, rfl⟩, hj.nonzero, hj.eigen, ?_⟩, ?_, ?_⟩
  · filter_upwards [he] with p h
    obtain ⟨hc, ha⟩ := (analyticRoots_eq_iff p.2.pos h.eigenvalue_zero (s p)).mp rfl
    exact ⟨hc, hj.finite p _ (ha ▸ h)⟩
  · filter_upwards [he] with p h
    intro b hb
    rw [hb.unique h]
  · intro ψ hψ
    ext z
    exact smul_left_injective ℂ hj.nonzero ((hj.retain ψ hψ z).symm.trans (hj.eigen z))

namespace Spectrum
variable {ι : Type} (D : Spectrum ι)

/-- A central comparison can be made on these explicit operators only.
No a priori Harish-Chandra parameter for the probe is required. -/
def Traces {m : ℕ} (χ : Center m →ₐ[ℂ] ℂ) (A : ι) : Prop :=
  ∃ μ : Fin m → ℂ, D.infinity A μ ∧ ∀ k, χ (HC.traceCentral m k) =
    ∑ i, HC.moment (HC.shift (μ - rho m)) k i

def Reads : Prop :=
  ∀ (m : ℕ) [NeZero m] (Y : Slices m) χ s, Probe Y χ s →
    ∃ A, D.rank A = m ∧ s =ᶠ[cofinite] D.finite A ∧ D.Traces χ A

theorem recognizes_of_reads (read : D.Reads)
    (reorder : ∀ (A : ι) (m : ℕ) (μ ν : Fin m → ℂ), D.infinity A μ →
      Finset.univ.val.map μ = Finset.univ.val.map ν → D.infinity A ν) :
    D.Recognizes := by
  intro m _ f hf
  obtain ⟨Y, χ, s, hp, hfin, hi⟩ := probeOfForm hf
  obtain ⟨A, hm, hs, μ, hμ, ht⟩ := read m Y χ s hp
  refine ⟨A, hm, ?_, ?_⟩
  · filter_upwards [hfin, hs] with p h h'
    exact fun a ha => (h a ha).trans h'
  · intro ψ ν hψ hν
    obtain rfl := hi ψ hψ
    apply reorder A m μ ν hμ
    have e := HC.recover (fun k => (ht k).symm.trans (HC.trace_value hν k))
    rw [HC.shift_rho, HC.shift_rho] at e
    apply Multiset.map_injective
      (show Function.Injective (fun z : ℂ => z + ((m : ℂ) - 1) / 2) from
        fun _ _ h => add_right_cancel h)
    rw [Multiset.map_map, Multiset.map_map]
    exact e

/-- One ordering of the output weights is enough if the central character
is invariant under permutation. -/
theorem realizes_of_packets
    (sizes : ∀ A, ∀ᶠ p in cofinite, (D.finite A p).card = D.rank A)
    (support : ∀ n, 0 < n → ∀ A, D.rank A = n →
      ∃ μ : Fin n → ℂ, D.infinity A μ ∧
        Nonempty (Packet (D.finite A) (HC.Character.character (μ - rho n))))
    (unique : ∀ A (n : ℕ) (μ ν : Fin n → ℂ), D.infinity A μ → D.infinity A ν →
      Finset.univ.val.map μ = Finset.univ.val.map ν)
    (weyl : ∀ (n : ℕ) (μ ν : Fin n → ℂ), Finset.univ.val.map μ = Finset.univ.val.map ν →
      HC.Character.character (μ - rho n) = HC.Character.character (ν - rho n)) :
    D.Realizes := by
  intro n hn A hA
  obtain ⟨μ, hμ, ⟨P⟩⟩ := support n hn A hA
  obtain ⟨g, hg, hfin, hinf⟩ := P.lift
  refine ⟨g, hg, ?_, ?_⟩
  · filter_upwards [hfin, sizes A] with p hp hc
    intro a ha
    rw [ha.unique hp]
    exact roots_eigenvalues p.2.pos (hc.trans hA)
  · intro ν hν
    refine ⟨_, hinf, ?_⟩
    rw [weyl n μ ν (unique A n μ ν hμ hν)]
    exact HC.Character.character_weight _

end Spectrum
end GlnChallenge.Draft
end
end
#print axioms GlnChallenge.Draft.probeOfForm
#print axioms GlnChallenge.Draft.Spectrum.recognizes_of_reads
#print axioms GlnChallenge.Draft.Spectrum.realizes_of_packets
