import ExactSpectrum
import TermRestriction

/-!
# Recognition by induction on rank

For a noncuspidal vector choose a nonzero maximal-parabolic constant
term. The same vector supplies the unramified equations after integration.
Ordered weights for the cyclic model identify its Capelli polynomial.
The two positive block ranks are both strictly smaller.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Equations
open NumberField Filter Matrix
open AutomorphicRepresentation (Rep HasVanishingConstantTerms)
open RamanujanSelberg (G Ad uni)
open KTypes (Space)
open JointCenter.System (blocksOver)
open Constituents
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
local notation "D" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))

def Split : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Recognize r → Recognize s →
    ∀ (g : Space (r+s)) (c : ℂ → ℂ) (α : Nat.Primes → Multiset ℂ),
      TermRegular c g →
      (∀ (γ : GL (Fin r) ℚ) (δ : GL (Fin s) ℚ) y,
        g (blocksOver (D γ) (D δ) * y) = g y) →
      (∀ (x : Domain (r+s) r) y, g (uni x * y) = g y) →
      (∀ᶠ p in cofinite, SphericalAt g (rationalPlace p) (α p)) →
      (fun b : G ℚ s => fun a : G ℚ r => g (blocksOver a b)) ≠ 0 →
      (∃ w : Multiset ℂ, ∀ t, c t = (w.map (t + ·)).prod) → Matches (r+s) c α

variable {n : ℕ} {f : Space n} {c : ℂ → ℂ} {α : Nat.Primes → Multiset ℂ}

private theorem term_spherical (vec : Vector f c α) (π : Rep ℚ n) (hf : f ∈ π.V) (r : ℕ) :
    ∀ᶠ p in cofinite, SphericalAt (term (canonical n r) f) (rationalPlace p) (α p) := by
  filter_upwards [vec.finite] with p hp
  refine ⟨hp.1,?_,?_⟩
  · intro k hk
    rw [← term_right,hp.2.1 k hk]
  · intro u hu i hi
    rw [← (term_hecke π _ _ _ f hf).2,hp.2.2 u hu i hi,term_smul]

private theorem factored (words : type_of% Results.words)
    (vec : Vector f c α) (π : Rep ℚ n) (hf : f ∈ π.V) (ho : Ordinary π) :
    ∃ w : Multiset ℂ, ∀ t, c t = (w.map (t + ·)).prod := by
  obtain ⟨a, ε, rec, hr⟩ := words.2.1.2.2.1
  obtain ⟨⟨ψ,hψ⟩,_⟩ := (words.2.2.2.2.2.2.1.2 ℚ).2 a ε rec hr n π
  obtain ⟨b,l,u,hb,_⟩ := orderedCentral π ψ hψ (algebraMap ℚ ℂ)
  let w := Finset.univ.val.map fun i => u i + (l i : ℂ)/2
  have hs : Exponents ψ w := ⟨b,l,u,hb,rfl⟩
  refine ⟨w,fun t => ?_⟩
  exact smul_left_injective ℂ vec.nonzero
    ((vec.real t).symm.trans (capelli_exact π hψ hs ho t f hf))

theorem induction (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (foundation : type_of% Results.cusp_forms_equiv_irreducible_representations)
    (split : Split) : ∀ n, 0 < n → Recognize n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn f c α vec
    have : NeZero n := ⟨hn.ne'⟩
    by_cases hv : HasVanishingConstantTerms f
    · exact cuspidal words transfer foundation vec hv
    rw [cuspidal_iff_canonical _ vec.aut] at hv
    push Not at hv
    obtain ⟨r,hr,hrn,hnz⟩ := hv
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hrn.le
    have hs : 0 < s := by omega
    have : NeZero r := ⟨hr.ne'⟩
    have : NeZero s := ⟨hs.ne'⟩
    obtain ⟨π,he,hf,_⟩ := cyclicModel vec
    obtain ⟨g,hg,hq,hu,hsp,hne⟩ :=
      termRestriction π hf vec.real (term_spherical vec π hf r) hnz
    exact split r s hr hs (ih r hrn hr) (ih s (by omega) hs) g c α hg hq hu hsp hne
      (factored words vec π hf (vec.ordinary π he.le))

end GlnChallenge.Draft.Rational.Equations
end

#print axioms GlnChallenge.Draft.Rational.Equations.induction
