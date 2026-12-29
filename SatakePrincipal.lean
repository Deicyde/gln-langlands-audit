import SatakeFrobenius

/-!
# The finite comparison from ordered principal series

The rank-one central character equation and compatibility with Langlands
quotients determine the exact Frobenius polynomial, including repeated roots.
This leaves a question about spherical vectors and normalized induction on
the local general linear group. It involves no Weil group, reciprocity map,
or global automorphic representation.
-/

noncomputable section
namespace GlnChallenge.Draft
open NumberField Matrix
open RamanujanSelberg (Pl Unif)
open LocalCorrespondence (lf Irr WD IsQuotientOfInduced)
open LocalCorrespondence.LF (deg nrm)
open WeilDeligneDictionary (Spherical)
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

private theorem lineSubmodule (S : Submodule ℂ (Fin 1 → ℂ)) : S = ⊥ ∨ S = ⊤ := by
  by_cases h : S = ⊥
  · exact .inl h
  obtain ⟨a, ha, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h0 : a 0 ≠ 0 := by
    intro hz
    apply hn
    funext i
    rw [Subsingleton.elim i 0]
    exact hz
  right
  apply top_unique
  intro b _
  have e : (b 0 / a 0) • a = b := by
    funext i
    rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
  rw [← e]
  exact S.smul_mem _ ha

private theorem roots_of_lines {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n → Matrix (Fin n) (Fin 1) ℂ) (α : Fin n → ℂ)
    (hs : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤)
    (he : ∀ i a, (U * j i) a 0 = j i a 0 * α i) :
    U.charpoly.roots = Finset.univ.val.map α := by
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a i => j i a 0
  have hB : LinearMap.range B.mulVecLin = ⊤ := by
    apply top_unique
    rw [← hs]
    apply iSup_le
    intro i
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t 0]
    exact ⟨i,rfl⟩
  have hu : IsUnit B := Matrix.mulVec_surjective_iff_isUnit.mp
    (LinearMap.range_eq_top.mp hB)
  have hb : U * B = B * Matrix.diagonal α := by
    apply Matrix.ext
    intro a i
    rw [Matrix.mul_diagonal]
    exact he i a
  have hc := Matrix.charpoly_units_conj hu.unit (Matrix.diagonal α)
  change (B * Matrix.diagonal α * B⁻¹).charpoly = _ at hc
  rw [← hb, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp hu),
    Matrix.mul_one] at hc
  rw [hc, Matrix.charpoly_diagonal]
  have hr := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map α)
  rw [Multiset.map_map] at hr
  exact hr

private theorem lineDiscrete {v : Pl ℚ} (V : WD (lf v) 1) (t : ℝ)
    (hd : ∀ w, ‖(V.ρ w).det‖ = ((lf v).q : ℝ) ^ ((deg w : ℝ) * t)) :
    V.IsEssentiallyDiscreteParameter t := by
  refine ⟨⟨1, 0, V, ⟨one_pos, fun S _ => lineSubmodule S⟩, rfl, 1, ?_, ?_⟩, ?_⟩
  · apply top_unique
    refine le_trans ?_ (le_iSup (fun i : ℕ =>
      LinearMap.range (V.N ^ i * 1).mulVecLin) 0)
    intro y _
    exact ⟨y, by simp⟩
  · intro w
    simp [nrm]
  · intro w
    have hq : 0 < (lf v).q := Nat.pos_of_ne_zero (by
      simpa only [LocalCorrespondence.LF.q, ne_eq, Ideal.absNorm_eq_zero_iff] using v.ne_bot)
    rw [hd, nrm, Complex.norm_natCast_cpow_of_pos hq]
    simp

/-- A normalized standard module with rank-one factors. The exponents
describe absolute values of the central characters and determine their
Langlands order. -/
def PrincipalData {v : Pl ℚ} (τ : Irr (lf v) n)
    (σ : Fin n → Irr (lf v) 1) (ω : Fin n → (lf v).Kˣ →* ℂˣ) : Prop :=
  (∃ t : Fin n → ℝ, Antitone t ∧
    ∀ i, (σ i).IsCentralCharacter (ω i) ∧
      ∀ z, ‖(ω i z : ℂ)‖ = ‖z.val‖ ^ t i) ∧
    IsQuotientOfInduced σ 0 τ

/-- For every ordered principal quotient, the Frobenius roots are the
values of the inducing characters. No spherical hypothesis is needed. -/
theorem principalRoots (a ε rec)
    (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {v : Pl ℚ} (τ : Irr (lf v) n)
    (σ : Fin n → Irr (lf v) 1) (ω : Fin n → (lf v).Kˣ →* ℂˣ)
    (h : PrincipalData τ σ ω) (w : (lf v).W) :
    ((rec _ _ τ).ρ w).charpoly.roots =
      Finset.univ.val.map fun i => (ω i (a (lf v) w) : ℂ) := by
  obtain ⟨⟨t, ht, hω⟩, hi⟩ := h
  have hd (i : Fin n) : (rec _ _ (σ i)).IsEssentiallyDiscreteParameter (t i) := by
    apply lineDiscrete
    intro y
    rw [hr.2.2.cc _ _ _ _ (hω i).1 y, (hω i).2, (hr.1 (lf v)).2.1,
      Real.rpow_intCast_mul (Nat.cast_nonneg _)]
  obtain ⟨_, j, hs, hρ⟩ := hr.2.2.lang _ n n (fun _ => 1) σ t τ ht hd hi
  refine roots_of_lines _ j _ hs ?_
  intro i b
  have eq := (hρ i).2 w
  have hc := hr.2.2.cc _ _ _ _ (hω i).1 w
  rw [Matrix.det_fin_one] at hc
  rw [eq]
  simp [nrm, Matrix.mul_apply, hc]

private theorem artinUniformizer (a : LocalCorrespondence.ArtinMapFamily)
    (ha : LocalCorrespondence.IsArt a) (v : Pl ℚ) (Φ : (lf v).W) (hΦ : deg Φ = -1) :
    Unif v (a (lf v) Φ) := by
  have hz : ‖(a (lf v) Φ).val‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-1 : ℤ) := by
    rw [(ha (lf v)).2.1, hΦ]
    rfl
  rw [NumberField.FinitePlace.norm_def] at hz
  apply (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).injective
  apply NNReal.coe_injective
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simpa using hz

/-- The remaining spherical principal-series calculation, stated entirely
on the representation side of local Langlands. -/
def SphericalPrincipal : Prop :=
  ∀ n, 1 < n → ∀ (v : Pl ℚ) (τ : Irr (lf v) n), SphericalLine τ →
    ∀ s, Spherical τ s →
      ∃ σ ω, PrincipalData τ σ ω ∧
        ∀ z, Unif v z → s = Finset.univ.val.map fun i => (ω i z : ℂ)

/-- The local principal-series calculation suffices for the general
corrected transfer. It does not depend on the form or its archimedean type. -/
theorem intermediateOfPrincipal (h : type_of% Results.words)
    (principal : SphericalPrincipal) : IntermediateSatake := by
  intro n hn a ε rec hr v τ hline _ s hs
  obtain ⟨σ, ω, hp, he⟩ := principal n hn v τ hline s hs
  obtain ⟨Φ, hΦ⟩ := (h.2.1.2.1.1 (lf v)).2.2
  refine ⟨Φ, hΦ, fun i _ _ => ?_⟩
  rw [principalRoots a ε rec hr τ σ ω hp Φ,
    he _ (artinUniformizer a hr.1 v Φ hΦ)]

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.principalRoots
#print axioms GlnChallenge.Draft.intermediateOfPrincipal
