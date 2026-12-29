import SatakeAgreement

/-!
# The Frobenius formulation of the finite comparison

FunctorialLifts.Along identifies the multisets on the Weil–Deligne side.
The local and global representations are related by the product decomposition.
At every rank the determinant matches by the central character clause.
This proves finite agreement in rank one. For higher rank the remaining
local equations are the intermediate elementary symmetric functions.
The cuspidal dictionary also gives full agreement on single summands. For
L-algebraic sums we obtain full agreement via geometric reciprocity and
local compatibility.
-/

noncomputable section
namespace GlnChallenge.Draft
open NumberField Filter Matrix
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Rep Fam)
open AutomorphicTensorProduct (Isob satI)
open AutomorphicRepresentationsGL (plE)
open MainClauses.ArithmeticGeometry
open RamanujanSelberg (Pl KO blockScalarDiagonal)
open LocalCorrespondence (lf Irr WD)
open WeilDeligneDictionary (Spherical)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {k : Fld} [NumberField k] {n : ℕ}

/-- The spherical fixed vectors form a line. -/
def SphericalLine {v : Pl ℚ} (τ : Irr (lf v) n) : Prop :=
  ∃ y : τ.V, y ≠ 0 ∧ ∀ z : τ.V,
    (∀ g ∈ KO v n, τ.π g z = z) ↔ ∃ b : ℂ, z = b • y

/-- Transport unramifiedness and Frobenius polynomials through an isomorphism. -/
private theorem wdTransfer {v : Pl ℚ} {V U : WD (lf v) n} (e : V.Iso U) (hu : U.Unr) :
    V.Unr ∧ ∀ w, (V.ρ w).charpoly = (U.ρ w).charpoly := by
  obtain ⟨X, hN, hx⟩ := e
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply X.isUnit.isRegular.left
    change X.val * V.N = X.val * 0
    rw [← hN, hu.1, zero_mul, mul_zero]
  · apply top_unique
    intro y _
    rw [WD.inv, Submodule.mem_iInf]
    intro w
    rw [Submodule.mem_iInf]
    intro hw
    have h : X.val *ᵥ y ∈ U.inv := hu.2.symm ▸ Submodule.mem_top
    rw [WD.inv, Submodule.mem_iInf] at h
    have hh := (Submodule.mem_iInf _).mp (h w) hw
    change (U.ρ w - 1) *ᵥ (X.val *ᵥ y) = 0 at hh
    change (V.ρ w - 1) *ᵥ y = 0
    rw [sub_mulVec, one_mulVec, sub_eq_zero, mulVec_mulVec, hx, ← mulVec_mulVec] at hh
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    exact Matrix.mulVec_injective_of_isUnit X.isUnit hh
  · intro w
    rw [← Matrix.charpoly_units_conj X (V.ρ w), ← hx, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (X.val.isUnit_iff_isUnit_det.mp X.isUnit), Matrix.mul_one]

/-- The challenge hypotheses identify the roots on the Weil–Deligne side
and produce the spherical vectors on the same local factor. -/
theorem localPacketNearby (σ : k ≃+* ℚ) (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (C : ∀ n, Coordinates n) {n : ℕ} (A : Isob k) (a ε rec)
    (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (ψ ψ' : Fam ℚ n) (heq : ∀ᶠ v in cofinite, ψ.fin v = ψ'.fin v)
    (π : Rep ℚ n) (hm : Model.Has σ ψ' A) (hπ : π.Rec rec ψ) :
    ∀ᶠ p in cofinite, ∃ τ : Irr (lf (rationalPlace p)) n,
      SphericalLine τ ∧ (rec _ _ τ).Unr ∧
      (∀ Φ, LocalCorrespondence.LF.deg Φ = -1 →
        ((rec _ _ τ).ρ Φ).charpoly.roots = satI A (indexing σ p)) ∧
      ∀ s, π.HasSatakeParameters (rationalPlace p) s → Spherical τ s := by
  have fl := h.2.2.2.2.2.2.1.2 ℚ
  obtain ⟨_, ⟨c, hc⟩, hf⟩ := fl.1 n π
  have hrec := (((fl.2 a ε rec hr n π).2 ψ hπ).2.1 c).mp hc
  obtain ⟨⟨e, he⟩, ht, _⟩ := (hf c).2 hc
  obtain ⟨T, hT⟩ := ht e he
  have models := (transfer.2.2.1.1 a ε rec hr ℚ).2.2.2.2.2.1
  have hfrob : CompletedLFunctionResults.HasFrobeniusEigenvalues ψ'
      (fun v => satI A (plE σ v)) :=
    ((models k σ n ψ' A hm).frobenius _).mpr (.of_forall fun _ => rfl)
  filter_upwards [rationalPlace.injective.tendsto_cofinite.eventually hfrob,
    rationalPlace.injective.tendsto_cofinite.eventually he,
    rationalPlace.injective.tendsto_cofinite.eventually heq] with p hp hline heqv
  rw [← heqv] at hp
  let v := rationalPlace p
  have hw := wdTransfer (v := v) (hrec.1 v) hp.1
  refine ⟨c.fin v, ⟨e (.inl v), hline⟩, hw.1, ?_, sphericalFactor (C n) hT p⟩
  intro Φ hΦ
  rw [hw.2]
  exact hp.2 Φ hΦ

theorem localPacket (σ : k ≃+* ℚ) (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (C : ∀ n, Coordinates n) {n : ℕ} (A : Isob k) (a ε rec)
    (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (ψ : Fam ℚ n) (π : Rep ℚ n) (hm : Model.Has σ ψ A) (hπ : π.Rec rec ψ) :
    ∀ᶠ p in cofinite, ∃ τ : Irr (lf (rationalPlace p)) n,
      SphericalLine τ ∧ (rec _ _ τ).Unr ∧
      (∀ Φ, LocalCorrespondence.LF.deg Φ = -1 →
        ((rec _ _ τ).ρ Φ).charpoly.roots = satI A (indexing σ p)) ∧
      ∀ s, π.HasSatakeParameters (rationalPlace p) s → Spherical τ s :=
  localPacketNearby σ h transfer C A a ε rec hr ψ ψ (.of_forall fun _ => rfl) π hm hπ

/-- A purely local identity, independent of global automorphic data.
Only one geometric Frobenius element is needed. -/
def SphericalFrobenius : Prop :=
  ∀ n, 0 < n → ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
    ∀ (v : Pl ℚ) (τ : Irr (lf v) n), SphericalLine τ → (rec _ _ τ).Unr →
      ∀ s, Spherical τ s → ∃ Φ, LocalCorrespondence.LF.deg Φ = -1 ∧
        ((rec _ _ τ).ρ Φ).charpoly.roots = s

theorem finiteAgreementViaFrobenius (σ : k ≃+* ℚ) (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (C : ∀ n, Coordinates n) (loc : SphericalFrobenius)
    {n : ℕ} (hn : 0 < n) (A : Isob k) (a ε rec)
    (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (ψ : Fam ℚ n) (π : Rep ℚ n) (hm : Model.Has σ ψ A) (hπ : π.Rec rec ψ) :
    ∀ᶠ p in cofinite, ∀ s, π.HasSatakeParameters (rationalPlace p) s →
      s = satI A (indexing σ p) := by
  filter_upwards [localPacket σ h transfer C A a ε rec hr ψ π hm hπ] with p hp
  obtain ⟨τ, hline, hu, hfrob, hsph⟩ := hp
  intro s hs
  obtain ⟨Φ, hΦ, hroots⟩ := loc n hn a ε rec hr _ τ hline hu _ (hsph s hs)
  exact hroots.symm.trans (hfrob Φ hΦ)

private theorem centralSum {G Y : Type} [Group G] [AddCommGroup Y] [Module ℂ Y]
    (K : Subgroup G) (ρ : Representation ℂ G Y) (y : Y) (t : G)
    (hk : ∀ k ∈ K, ρ k y = y) (hc : ∀ k, k * t = t * k) :
    ∑ᶠ h ∈ MulAction.orbit K (t : G ⧸ K), ρ h.out y = ρ t y := by
  let a := (QuotientGroup.mk t : G ⧸ K)
  have hs : MulAction.orbit K a = {a} := by
    ext b
    constructor
    · rintro ⟨k, rfl⟩
      change (QuotientGroup.mk (k.val * t) : G ⧸ K) = QuotientGroup.mk t
      rw [hc, eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
      exact k.2
    · rintro (rfl : b = a)
      exact MulAction.mem_orbit_self _
  have hm : t⁻¹ * a.out ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' a).symm
  rw [hs, finsum_mem_singleton]
  have h := congrArg (ρ t) (hk _ hm)
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at h
  exact h

private theorem topCentral (v : Pl ℚ) (z : (v.adicCompletion ℚ)ˣ)
    (g : GL (Fin n) (v.adicCompletion ℚ)) :
    g * blockScalarDiagonal n z = blockScalarDiagonal n z * g := by
  apply Units.ext
  change g.val * diagonal (fun a : Fin n => if a.val < n then z.val else 1) =
    diagonal (fun a : Fin n => if a.val < n then z.val else 1) * g.val
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, ite_eq_left i.isLt, ite_eq_left j.isLt, mul_comm]

private theorem unifOfNorm (v : Pl ℚ) (z : (v.adicCompletion ℚ)ˣ)
    (hz : ‖z.val‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-1 : ℤ)) :
    RamanujanSelberg.Unif v z := by
  rw [NumberField.FinitePlace.norm_def] at hz
  apply (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).injective
  apply NNReal.coe_injective
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simpa using hz

private theorem lastCoefficient (s : Multiset ℂ) (hc : s.card = n) :
    s.esymm n = s.prod := by
  rw [← hc, Multiset.esymm, Multiset.powersetCard_self, Multiset.map_singleton,
    Multiset.sum_singleton]

private theorem degreeMinusOne (h : type_of% Results.words) (v : Pl ℚ) :
    ∃ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 :=
  (h.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 ℚ).1 v

/-- The top Hecke operator is a central translation. The Artin map sends
geometric Frobenius to a uniformizer and the central character computes its
eigenvalue. -/
theorem sphericalDeterminant (h : type_of% Results.words)
    (a ε rec) (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (v : Pl ℚ) (τ : Irr (lf v) n) (s : Multiset ℂ) (hs : Spherical τ s)
    (Φ : (lf v).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    ((rec _ _ τ).ρ Φ).det = s.prod := by
  have hex : Existence := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨ω, _, hω⟩ := hex.central.2.2 _ _ τ
  let z := a (lf v) Φ
  have hz : RamanujanSelberg.Unif v z := by
    apply unifOfNorm
    have eq := (hr.1 (lf v)).2.1 Φ
    rw [hΦ] at eq
    exact eq
  obtain ⟨hc, y, hy, hk, he⟩ := hs
  have hl := he z hz n le_rfl
  rw [centralSum (KO v n) τ.π y (blockScalarDiagonal n z) hk (topCentral v z),
    hω z y, Nat.sub_self, mul_zero, pow_zero, one_mul, lastCoefficient s hc] at hl
  rw [hr.2.2.cc _ _ τ ω hω Φ]
  exact smul_left_injective ℂ hy hl

/-- Already from the two challenge clauses, the products agree for
every spherical system in the matched representation at almost all places. -/
theorem determinantAgreement (σ : k ≃+* ℚ) (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (C : ∀ n, Coordinates n) {n : ℕ} (A : Isob k) (a ε rec)
    (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (ψ : Fam ℚ n) (π : Rep ℚ n) (hm : Model.Has σ ψ A) (hπ : π.Rec rec ψ) :
    ∀ᶠ p in cofinite, ∀ s, π.HasSatakeParameters (rationalPlace p) s →
      s.prod = (satI A (indexing σ p)).prod := by
  filter_upwards [localPacket σ h transfer C A a ε rec hr ψ π hm hπ] with p hp
  obtain ⟨τ, _, _, hfrob, hsph⟩ := hp
  obtain ⟨Φ, hΦ⟩ := degreeMinusOne h (rationalPlace p)
  intro s hs
  rw [← sphericalDeterminant h a ε rec hr _ τ s (hsph s hs) Φ hΦ,
    Matrix.det_eq_prod_roots_charpoly, hfrob Φ hΦ]

/-- In rank one the determinant is the entire parameter. -/
theorem finiteAgreementOne (σ : k ≃+* ℚ) (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (C : ∀ n, Coordinates n) (A : Isob k) (a ε rec)
    (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (ψ : Fam ℚ 1) (π : Rep ℚ 1) (hm : Model.Has σ ψ A) (hπ : π.Rec rec ψ) :
    ∀ᶠ p in cofinite, ∀ s, π.HasSatakeParameters (rationalPlace p) s →
      s = satI A (indexing σ p) := by
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  have hn := (forms.unique _ ψ _ hm).1
  filter_upwards [determinantAgreement σ h transfer C A a ε rec hr ψ π hm hπ,
    (indexing σ).injective.tendsto_cofinite.eventually (finiteWitness h A)] with p hd hv
  intro s hs
  have e := hd s hs
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hs.1
  obtain ⟨y, hy⟩ := Multiset.card_eq_one.mp (hv.2.1.trans hn)
  rw [hx, hy, Multiset.prod_singleton, Multiset.prod_singleton] at e
  rw [hx, hy, e]

/-- Residual local comparison in ranks at least two. Only the coefficients
strictly between the constant elementary symmetric function and the product
are requested. No automorphic representations or field identifications enter. -/
def IntermediateSatake : Prop :=
  ∀ n, 1 < n → ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
    ∀ (v : Pl ℚ) (τ : Irr (lf v) n), SphericalLine τ → (rec _ _ τ).Unr →
      ∀ s, Spherical τ s → ∃ Φ, LocalCorrespondence.LF.deg Φ = -1 ∧
        ∀ i, 0 < i → i < n →
          s.esymm i = ((rec _ _ τ).ρ Φ).charpoly.roots.esymm i

private theorem recoverRoots {s t : Multiset ℂ} (hs : s.card = n) (ht : t.card = n)
    (hd : s.prod = t.prod)
    (he : ∀ i, 0 < i → i < n → s.esymm i = t.esymm i) : s = t := by
  have h : eigenvalues n 1 s = eigenvalues n 1 t := by
    funext j
    apply congrArg ((√((1 : ℕ) : ℝ) : ℂ) ^ (j.val * (n - j.val)) * ·)
    by_cases hz : j.val = 0
    · rw [hz, Multiset.esymm_zero, Multiset.esymm_zero]
    by_cases hj : j.val = n
    · rw [hj, lastCoefficient s hs, lastCoefficient t ht, hd]
    exact he _ (Nat.pos_of_ne_zero hz) (by omega)
  exact (roots_eigenvalues (p := 1) one_pos hs).symm.trans
    ((congrArg (analyticRoots 1) h).trans (roots_eigenvalues one_pos ht))

/-- Agreement of the local Weil–Deligne representations away from a
finite set suffices. The family at infinity may be different. -/
theorem finiteAgreementNearby (σ : k ≃+* ℚ) (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (C : ∀ n, Coordinates n) (loc : IntermediateSatake)
    {n : ℕ} (hn : 0 < n) (A : Isob k) (a ε rec)
    (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (ψ ψ' : Fam ℚ n) (heq : ∀ᶠ v in cofinite, ψ.fin v = ψ'.fin v)
    (π : Rep ℚ n) (hm : Model.Has σ ψ' A) (hπ : π.Rec rec ψ) :
    ∀ᶠ p in cofinite, ∀ s, π.HasSatakeParameters (rationalPlace p) s →
      s = satI A (indexing σ p) := by
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  have hcard := (forms.unique _ ψ' _ hm).1
  filter_upwards [localPacketNearby σ h transfer C A a ε rec hr ψ ψ' heq π hm hπ,
    (indexing σ).injective.tendsto_cofinite.eventually (finiteWitness h A)] with p hp hv
  obtain ⟨τ, hline, hu, hfrob, hsph⟩ := hp
  intro s hs
  obtain ⟨Φ, hΦ⟩ := degreeMinusOne h (rationalPlace p)
  have hd := sphericalDeterminant h a ε rec hr _ τ s (hsph s hs) Φ hΦ
  rw [Matrix.det_eq_prod_roots_charpoly, hfrob Φ hΦ] at hd
  apply recoverRoots hs.1 (hv.2.1.trans hcard) hd.symm
  by_cases hone : n = 1
  · intro i hi hil
    omega
  have hn' : 1 < n := by omega
  obtain ⟨Φ', hΦ', he⟩ := loc n hn' a ε rec hr _ τ hline hu s (hsph s hs)
  rw [hfrob Φ' hΦ'] at he
  exact he

theorem finiteAgreementViaInterior (σ : k ≃+* ℚ) (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (C : ∀ n, Coordinates n) (loc : IntermediateSatake)
    {n : ℕ} (hn : 0 < n) (A : Isob k) (a ε rec)
    (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (ψ : Fam ℚ n) (π : Rep ℚ n) (hm : Model.Has σ ψ A) (hπ : π.Rec rec ψ) :
    ∀ᶠ p in cofinite, ∀ s, π.HasSatakeParameters (rationalPlace p) s →
      s = satI A (indexing σ p) :=
  finiteAgreementNearby σ h transfer C loc hn A a ε rec hr ψ ψ (.of_forall fun _ => rfl) π hm hπ

private theorem eigenvalueOnLine {ι Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (S : Set ι) (T : ι → Module.End ℂ Y) {x y : Y} {c α : ℂ}
    (hy : y ≠ 0) (hxy : y = c • x) (he : ∑ᶠ i ∈ S, T i y = α • y) :
    ∑ᶠ i ∈ S, T i x = α • x := by
  have hc : c ≠ 0 := by intro h; rw [hxy,h,zero_smul] at hy; exact hy rfl
  apply smul_right_injective Y hc
  change c • (∑ᶠ i ∈ S, T i x) = c • α • x
  rw [smul_comm c α, ← hxy, ← he, finsum_mem_def, finsum_mem_def, smul_finsum]
  congr 1
  funext i
  by_cases hi : i ∈ S
  · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi, hxy, map_smul]
  · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi, smul_zero]

/-- Two spherical parameters on the same fixed line agree. -/
theorem sphericalUnique (v : Pl ℚ) (τ : Irr (lf v) n) (hl : SphericalLine τ)
    {s t : Multiset ℂ} (hs : Spherical τ s) (ht : Spherical τ t) : s = t := by
  obtain ⟨x, hx, hL⟩ := hl
  obtain ⟨hc, y, hy, hky, he⟩ := hs
  obtain ⟨hd, z, hz, hkz, hf⟩ := ht
  obtain ⟨c, hxy⟩ := (hL y).mp hky
  obtain ⟨d, hxz⟩ := (hL z).mp hkz
  obtain ⟨u, hu⟩ := uniformizerExists v
  have hp : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (by
    simpa only [ne_eq, Ideal.absNorm_eq_zero_iff] using v.ne_bot)
  have eq : eigenvalues n (Ideal.absNorm v.asIdeal) s = eigenvalues n (Ideal.absNorm v.asIdeal) t := by
    funext j
    let K := KO v n
    let S := MulAction.orbit K (QuotientGroup.mk (blockScalarDiagonal (n := n) j.val u) : _ ⧸ K)
    have e := eigenvalueOnLine S (fun i => τ.π i.out) hy hxy (he u hu _ (Nat.le_of_lt_succ j.isLt))
    have f := eigenvalueOnLine S (fun i => τ.π i.out) hz hxz (hf u hu _ (Nat.le_of_lt_succ j.isLt))
    exact smul_left_injective ℂ hx (e.symm.trans f)
  exact (roots_eigenvalues hp hc).symm.trans
    ((congrArg (analyticRoots _) eq).trans (roots_eigenvalues hp hd))

/-- In all ranks the cuspidal dictionary fixes the full multiset in
any subquotient carrying the same parameter family, even if a different
representative of its isomorphism class was initially chosen. -/
theorem finiteAgreementCuspidal (σ : k ≃+* ℚ) (h : type_of% Results.words)
    (C : ∀ n, Coordinates n) {n : ℕ} (hn : 0 < n)
    (A : Isob k) (ha : A.card = 1) (a ε rec)
    (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (ψ : Fam ℚ n) (π : Rep ℚ n) (hm : Model.Has σ ψ A) (hπ : π.Rec rec ψ) :
    ∀ᶠ p in cofinite, ∀ s, π.HasSatakeParameters (rationalPlace p) s →
      s = satI A (indexing σ p) := by
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  obtain ⟨ρ, hρ, hrho⟩ := (forms.unique n ψ A hm).2.2.2.mp ha
  obtain ⟨f, hf, _⟩ := (forms.bijection n).2 ρ hρ
  have hf' := forms.cuspidal n hn f ρ hf
  have heq := (forms.unique n ψ A hm).2.2.1 _ ((hf'.parameters ψ).mp hrho)
  have fl := h.2.2.2.2.2.2.1.2 ℚ
  obtain ⟨_, ⟨c, hc⟩, hprod⟩ := fl.1 n π
  have hrec := (((fl.2 a ε rec hr n π).2 ψ hπ).2.1 c).mp hc
  have hc' := (((fl.2 a ε rec hr n ρ).2 ψ hrho).2.1 c).mpr hrec
  obtain ⟨⟨e, he⟩, ht, _⟩ := (hprod c).2 hc
  obtain ⟨T, hT⟩ := ht e he
  obtain ⟨U, hU⟩ := (((fl.1 n ρ).2.2 c).2 hc').2.1 e he
  filter_upwards [rationalPlace.injective.tendsto_cofinite.eventually he,
    (indexing σ).injective.tendsto_cofinite.eventually (finiteWitness h A)] with p hl hv
  intro s hs
  apply sphericalUnique _ (c.fin (rationalPlace p)) ⟨e (.inl _), hl⟩
    (sphericalFactor (C n) hT p s hs)
  apply sphericalFactor (C n) hU p
  apply (hf'.satake _ _).mpr
  rw [← heq] at hv ⊢
  exact ⟨hv.1 _ (Multiset.mem_singleton_self _), by rw [satI, Multiset.singleton_bind]; rfl⟩

/-- Semisimplicity gives honest conjugacy, so no unipotent factor
remains to be removed from the characteristic polynomial. -/
private theorem mappedPolynomial {x : LocalCorrespondence.LF} {E : Type} [Field E]
    (V : Place.WeilDeligne x E n) (i : E →+* ℂ) (U : LocalCorrespondence.WD x n)
    (e : V.IsoAfter i 1 U) (w : x.W) :
    (V.ρ w).charpoly.map i = (U.ρ w).charpoly := by
  obtain ⟨X, _, h⟩ := e
  have hx := h w
  rw [_root_.one_zpow, Units.val_one, mul_one] at hx
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_units_conj X ((V.ρ w).map i),
    ← hx, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (X.val.isUnit_iff_isUnit_det.mp X.isUnit),
    Matrix.mul_one]

/-- The finite comparison holds in every rank for integral infinity
types, with no cuspidality or extra local Satake hypothesis. -/
theorem finiteAgreementAlgebraicNearby (σ : k ≃+* ℚ) (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (galois : type_of% Results.galois_to_automorphic)
    (C : ∀ n, Coordinates n) {n : ℕ} (A : Isob k) (ha : IsLAlgebraic A)
    (a ε rec) (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (ψ ψ' : Fam ℚ n) (heq : ∀ᶠ v in cofinite, ψ.fin v = ψ'.fin v)
    (π : Rep ℚ n) (hm : Model.Has σ ψ' A) (hπ : π.Rec rec ψ) :
    ∀ᶠ p in cofinite, ∀ s, π.HasSatakeParameters (rationalPlace p) s →
      s = satI A (indexing σ p) := by
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  have hiso := (forms.isobaric _ ψ').2.1.mpr ⟨A, hm⟩
  have lifts := transfer.2.2.1.1 a ε rec hr ℚ
  have models := lifts.2.2.2.2.2.1
  have hfrob : CompletedLFunctionResults.HasFrobeniusEigenvalues ψ'
      (fun v => satI A (plE σ v)) :=
    ((models k σ n ψ' A hm).frobenius _).mpr (.of_forall fun _ => rfl)
  obtain ⟨ι⟩ := (h.2.2.2.2.2.1 a ε rec hr ℚ).2.2.2 2
  have adic := (lifts.2.2.2.2.1 2 n ι).1
  obtain ⟨⟨θ, hθ⟩, _, hmodels⟩ := adic.models k σ
  have halg := (hmodels θ 1 ψ' A hθ hm).2.1.mpr ha
  obtain ⟨ρ, hg, hss, hmatch⟩ := adic.galois ψ' hiso halg
  have hmatchψ : Model.Matching ι ρ ψ := by
    obtain ⟨b, hb, he⟩ := hmatch
    refine ⟨b, ?_, he⟩
    filter_upwards [hb, heq] with v hv eqv
    rw [eqv]
    exact hv
  have gl := (galois a ε rec hr ℚ).1
  have compat := gl.2.1 2 n ι ρ ψ' hg hiso hmatch
  have autom := gl.2.2 2 n ι ρ ψ' hg hiso hmatch
  have fl := h.2.2.2.2.2.2.1.2 ℚ
  obtain ⟨_, ⟨c, hc⟩, hf⟩ := fl.1 n π
  obtain ⟨⟨e, he⟩, ht, _⟩ := (hf c).2 hc
  obtain ⟨T, hT⟩ := ht e he
  filter_upwards [rationalPlace.injective.tendsto_cofinite.eventually hfrob] with p hp
  let v := rationalPlace p
  obtain ⟨V, hV⟩ := (compat.character v).1
  have hconj := compat.semisimple hss v V hV
  obtain ⟨R, hR, hV⟩ := hV
  have vector := (autom.vectors π ψ v R (c.fin v) hπ hmatchψ hR (hc.1 v)).2.2.2
  obtain ⟨Φ, hΦ⟩ := (h.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 ℚ).1 v
  intro s hs
  have eq := ((vector s V Φ hV hΦ).mp (sphericalFactor (C n) hT p s hs)).2
  rw [mappedPolynomial V _ _ hconj Φ] at eq
  exact eq.symm.trans (hp.2 Φ hΦ)


theorem finiteAgreementAlgebraic (σ : k ≃+* ℚ) (h : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (galois : type_of% Results.galois_to_automorphic)
    (C : ∀ n, Coordinates n) {n : ℕ} (A : Isob k) (ha : IsLAlgebraic A)
    (a ε rec) (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (ψ : Fam ℚ n) (π : Rep ℚ n) (hm : Model.Has σ ψ A) (hπ : π.Rec rec ψ) :
    ∀ᶠ p in cofinite, ∀ s, π.HasSatakeParameters (rationalPlace p) s →
      s = satI A (indexing σ p) :=
  finiteAgreementAlgebraicNearby σ h transfer galois C A ha a ε rec hr ψ ψ
    (.of_forall fun _ => rfl) π hm hπ

/-- Over the rationals, checking integrality of one list of exponents
suffices to apply the algebraic comparison. -/
theorem ArchMatch.algebraic (σ : k ≃+* ℚ) {w : InfinitePlace k}
    {A : Isob k} {ν : Fin n → ℂ} (hm : ArchMatch A w ν)
    (hint : ∀ i, ∃ a : ℤ, ν i = a) : IsLAlgebraic A := by
  intro π hπ t z hz
  have ht : t = w.embedding := by
    have h := Subsingleton.elim (t.comp σ.symm.toRingHom) (w.embedding.comp σ.symm.toRingHom)
    ext1 x
    have e : t (σ.symm (σ x)) = w.embedding (σ.symm (σ x)) := DFunLike.congr_fun h (σ x)
    rwa [σ.symm_apply_apply] at e
  subst t
  have hmz : z ∈ Finset.univ.val.map ν := by
    rw [hm.exponents]
    exact Multiset.mem_bind.mpr ⟨π, hπ, hz⟩
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hmz
  exact hint i

/-- Integrality is preserved by the sums occurring in a symmetric power. -/
theorem integralSymmetricWeights {m j : ℕ} {ν : Fin n → ℂ} {ν' : Fin m → ℂ}
    (hint : ∀ i, ∃ a : ℤ, ν i = a)
    (he : Finset.univ.val.map ν' = (Finset.univ : Finset (Sym (Fin n) j)).val.map
      fun t => (t.val.map ν).sum) : ∀ i, ∃ a : ℤ, ν' i = a := by
  intro i
  have hi : ν' i ∈ Finset.univ.val.map ν' :=
    Multiset.mem_map.mpr ⟨i, by rw [Finset.mem_val]; exact Finset.mem_univ i, rfl⟩
  rw [he] at hi
  obtain ⟨t, _, ht⟩ := Multiset.mem_map.mp hi
  rw [← ht]
  choose a ha using hint
  refine ⟨(t.val.map a).sum, ?_⟩
  rw [Int.cast_multiset_sum, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl (fun i _ => ha i))

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.localPacketNearby
#print axioms GlnChallenge.Draft.finiteAgreementNearby
#print axioms GlnChallenge.Draft.localPacket
#print axioms GlnChallenge.Draft.finiteAgreementViaFrobenius
#print axioms GlnChallenge.Draft.sphericalDeterminant
#print axioms GlnChallenge.Draft.determinantAgreement
#print axioms GlnChallenge.Draft.finiteAgreementOne
#print axioms GlnChallenge.Draft.finiteAgreementViaInterior
#print axioms GlnChallenge.Draft.sphericalUnique
#print axioms GlnChallenge.Draft.finiteAgreementCuspidal
#print axioms GlnChallenge.Draft.finiteAgreementAlgebraicNearby
#print axioms GlnChallenge.Draft.finiteAgreementAlgebraic
#print axioms GlnChallenge.Draft.ArchMatch.algebraic
#print axioms GlnChallenge.Draft.integralSymmetricWeights
