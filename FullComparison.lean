import ExactInduction
import ExactPolynomial
import ExactSum
import JointSeries
import SliceAut
import SliceEquation

/-!
# The corrected symmetric-power statement from gln

Separate the two smaller ranks on the very same restriction, using the
finite Hecke series and the Capelli polynomial together. This produces
matching smaller eigenfunctions. The products of the real eigenvalues
agree also at the finitely many zeros of the original polynomial.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix
open RamanujanSelberg (G Pl capelli)
open KTypes (Space Fixed)
open JointCenter.System (blocksOver)
open Constituents Operators
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem Equations.split : Equations.Split := by
  intro r s hr hs ir is' g c α hg hq hu hp hn hw
  have : NeZero r := ⟨hr.ne'⟩
  have : NeZero s := ⟨hs.ne'⟩
  let H := fun b : G ℚ s => fun a : G ℚ r => g (blocksOver a b)
  let S := {v : Pl ℚ | Fixed v g}
  have hk : ∀ v ∈ S, ∀ b, Fixed v (H b) := fun _ hv => BlockHecke.fixed_left hv
  obtain ⟨f,hf,h,hh,nf,nh,pair⟩ :=
    Operators.extract S H hn (SliceRank.finite hg hq hu) hk
      (fun _ hx => SliceAut.slices_left hg hx)
  obtain ⟨w,he⟩ := hw
  obtain ⟨χ,ψ,hχ,hψ,hprod⟩ := Operators.product (a := -(s:ℂ)/2) (b := (r:ℂ)/2)
      (α := w) nf nh (by
    intro t ht
    apply pair _ _ _ (.inl ⟨_,rfl⟩) ht
    intro x y
    rw [neg_div,← sub_eq_add_neg]
    exact (capelli_blocks hg hq hu t x y).trans
      (congrArg (· * g (blocksOver x y)) (he t)))
  have ef : ∀ t, capelli (arch r) t f = χ t • f := by
    obtain ⟨Y,hY⟩ := SliceAut.slices_left hg hf
    intro t
    exact (show central r t f = capelli (arch r) t f by rw [← hY,Operators.real]).symm.trans (hχ t)
  have eh : ∀ t, capelli (arch s) t h = ψ t • h := by
    obtain ⟨Y,hY⟩ := SliceAut.slices_right hg hh
    intro t
    exact (show central s t h = capelli (arch s) t h by rw [← hY,Operators.real]).symm.trans (hψ t)
  refine Equations.combine ir is' nf nh (SliceAut.left hg hq hf ef)
    (SliceAut.right hg hq hh eh) ef eh (fun t => (hprod t).trans (he t).symm) ?_
  filter_upwards [hp] with p hg'
  have hv : rationalPlace p ∈ S := hg'.2.1
  have hf' := fixed_columns (hk _ hv) hf
  have hh' : Fixed (rationalPlace p) h :=
    fixed_columns (H := Separate.row H) (BlockHecke.fixed_right hg'.2.1) hh
  refine spherical_blocks hg'.1 nf nh hf' hh' ?_
  intro u hu' z hz
  exact pair _ _ _ (.inr ⟨_,hv,u,_,z,rfl⟩) hz (series_blocks hg' hu u hu' z)

theorem recognizeAll (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (foundation : type_of% Results.cusp_forms_equiv_irreducible_representations) :
    ∀ n, 0 < n → Equations.Recognize n :=
  Equations.induction words transfer foundation Equations.split

/-- No comparison hypotheses. The conclusion is the full FC quantification
with the analytic Satake normalization of DraftStatement. -/
theorem correctedFromChallenge (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (foundation : type_of% Results.cusp_forms_equiv_irreducible_representations) :
    GlnChallenge.Draft.Corrected :=
  Equations.corrected words transfer (recognizeAll words transfer foundation)

open Matrix.GeneralLinearGroup in
/-- Check the quantifiers and both rank-dependent divisors directly,
without using the local abbreviations for the corrected statement. -/
theorem correctedExplicit (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (foundation : type_of% Results.cusp_forms_equiv_irreducible_representations) :
    ∀ (k m : ℕ) [NeZero m] (f : automorphicForms (Fin m)), IsAutomorphicEigenform f →
    ∃ g : automorphicForms (Fin ((m + k - 1).choose k)), IsAutomorphicEigenform g ∧
      (∃ S : Finset Nat.Primes, ∀ p ∉ S, ∀ (a : Fin (m + 1) → ℂ)
        (b : Fin ((m + k - 1).choose k + 1) → ℂ),
        HasHeckeEigensystemAt p f a → HasHeckeEigensystemAt p g b →
          ∃ α : Fin m → ℂ,
            (Satake.satakeParameters (p : ℕ) a).map
              (fun z => z / (√(p : ℝ) : ℂ) ^ (m - 1)) = Finset.univ.val.map α ∧
              (Satake.satakeParameters (p : ℕ) b).map
                (fun z => z / (√(p : ℝ) : ℂ) ^ ((m + k - 1).choose k - 1)) =
                  Satake.symPowTransferFamily k α) ∧
      ∀ (χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ) (ν : Fin m → ℂ),
        HasInfinitesimalCharacter f χ → HasHarishChandraParameter χ ν →
          ∃ (χ' : ↥(centerUniversalEnveloping (Fin ((m + k - 1).choose k))) →ₐ[ℂ] ℂ)
            (ν' : Fin ((m + k - 1).choose k) → ℂ),
            HasInfinitesimalCharacter g χ' ∧ HasHarishChandraParameter χ' ν' ∧
              Finset.univ.val.map ν' = symPowWeightFamily k ν :=
  correctedFromChallenge words transfer foundation

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.Equations.split
#print axioms GlnChallenge.Draft.Rational.recognizeAll
#print axioms GlnChallenge.Draft.Rational.correctedFromChallenge
#print axioms GlnChallenge.Draft.Rational.correctedExplicit
