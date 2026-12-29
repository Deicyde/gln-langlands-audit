import SatakePrincipal

/-!
# Separating principal-series classification and the Hecke calculation

A spherical vector in a quotient admits a spherical preimage. Here we
use a finite sum over the compact group's orbit of any smooth preimage.
Left equivariance and the intertwining identity are preserved. Thus the
comparison at a finite place reduces to support with no eigenvalue data,
and a sum on the induced space independent of the quotient.
-/

noncomputable section
namespace GlnChallenge.Draft
open NumberField Matrix
open RamanujanSelberg (Pl Unif)
open LocalCorrespondence (lf Irr)
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

section
variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

private def R (g : G) : Module.End ℂ (G → X) where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem R_mul (k g : G) (f : G → X) : R k (R g f) = R (k*g) f :=
  funext fun x => congrArg f (mul_assoc x k g)

private theorem averageLift [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (hc : IsCompact (K : Set G))
    (π : Representation ℂ G Y) (T : (G → X) →ₗ[ℂ] Y) (f : G → X)
    (ho : IsOpen {k | ∀ g, f (g * k) = f g})
    (ht : ∀ g, T (R g f) = π g (T f)) (hk : ∀ k ∈ K, π k (T f) = T f) :
    ∃ F : G → X, T F = T f ∧ (∀ k ∈ K, ∀ g, F (g*k) = F g) ∧
      (∀ p (A : Module.End ℂ X), (∀ g, f (p*g) = A (f g)) → ∀ g, F (p*g) = A (F g)) ∧
      ∀ g, T (R g F) = π g (T F) := by
  let S : K → G → X := fun k => R k.val f
  have hS : IsLocallyConstant S := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro k
    refine ⟨_, ho.preimage (continuous_const (y := k.val⁻¹) |>.mul
      (continuous_subtype_val : Continuous (fun x : K => x.val))), ?_, ?_⟩
    · change ∀ g, f (g * (k.val⁻¹ * k.val)) = f g
      simp
    · intro x hx
      funext g
      change ∀ b, f (b * (k.val⁻¹ * x.val)) = f b at hx
      change f (g * x.val) = f (g * k.val)
      simpa only [mul_assoc, mul_inv_cancel_left] using hx (g * k.val)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let B := hS.range_finite.toFinset
  have hmem (b : G → X) : b ∈ B ↔ ∃ k : K, S k = b := Set.Finite.mem_toFinset _
  have hB : B.Nonempty := ⟨S 1, (hmem _).mpr ⟨1,rfl⟩⟩
  have h0 : (B.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hB).ne'
  let F := (B.card : ℂ)⁻¹ • ∑ b ∈ B, b
  have tr (b : G → X) (hb : b ∈ B) : T b = T f := by
    obtain ⟨k,rfl⟩ := (hmem _).mp hb
    exact (ht k.val).trans (hk _ k.2)
  have tf : T F = T f := by
    unfold F
    rw [map_smul, map_sum, Finset.sum_congr rfl tr,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ h0]
  refine ⟨F,tf,?_,?_,?_⟩
  · intro k hk' g
    have ha (u : G) (hu : u ∈ K) (b : G → X) (hb : b ∈ B) : R u b ∈ B := by
      obtain ⟨a,rfl⟩ := (hmem _).mp hb
      exact (hmem _).mpr ⟨⟨u,hu⟩ * a, (R_mul u a.val f).symm⟩
    have hfix : R k F = F := by
      unfold F
      rw [map_smul, map_sum]
      apply congrArg ((B.card : ℂ)⁻¹ • ·)
      refine Finset.sum_bij' (fun b _ => R k b) (fun b _ => R k⁻¹ b)
        (ha _ hk') (ha _ (K.inv_mem hk')) ?_ ?_ (fun _ _ => rfl)
      · intro b _
        rw [R_mul, inv_mul_cancel]
        exact funext fun x => congrArg b (mul_one x)
      · intro b _
        rw [R_mul, mul_inv_cancel]
        exact funext fun x => congrArg b (mul_one x)
    exact congrFun hfix g
  · intro p A hA g
    unfold F
    rw [Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply, map_smul, map_sum]
    apply congrArg ((B.card : ℂ)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨k,rfl⟩ := (hmem _).mp hb
    change f (p*g*k.val) = A (f (g*k.val))
    rw [mul_assoc, hA]
  · intro g
    unfold F
    rw [map_smul, map_sum, map_smul, map_sum, map_smul, map_sum, map_smul, map_sum]
    apply congrArg ((B.card : ℂ)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨k,rfl⟩ := (hmem _).mp hb
    change T (R g (R k.val f)) = π g (T (R k.val f))
    rw [R_mul, ht, map_mul, Module.End.mul_apply, ht]

omit [Group G] in
private theorem sumLift {ι : Type} (T : (G → X) →ₗ[ℂ] Y) (B : Set ι)
    (f : ι → G → X) (h : ∀ i, T (f i) ≠ 0) :
    T (∑ᶠ i ∈ B, f i) = ∑ᶠ i ∈ B, T (f i) := by
  by_cases hb : B.Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hb, map_sum, finsum_mem_eq_finite_toFinset_sum _ hb]
  have h1 : (B ∩ Function.support f).Infinite := by
    apply Set.Infinite.mono _ hb
    exact fun i hi => ⟨hi,fun e => h i (by rw [e,map_zero])⟩
  have h2 : (B ∩ Function.support (fun i => T (f i))).Infinite := by
    apply Set.Infinite.mono _ hb
    exact fun i hi => ⟨hi,h i⟩
  rw [finsum_mem_eq_zero_of_infinite h1, map_zero, finsum_mem_eq_zero_of_infinite h2]
end

open RamanujanSelberg (KO blockScalarDiagonal)
open LocalCorrespondence (Ind)
open WeilDeligneDictionary (Spherical)
open scoped TensorProduct

private theorem compact_K (v : Pl ℚ) :
    IsCompact (KO v n : Set ((lf v).G n)) := by
  let U := (v.adicCompletionIntegers ℚ).toSubring
  let φ : GL (Fin n) U →* GL (Fin n) (v.adicCompletion ℚ) := GeneralLinearGroup.map U.subtype
  have hU : CompactSpace U := by
    have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    let _ : Algebra ℤ ↥(v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
    exact (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toHomeomorph.symm.compactSpace
  have hR : IsTopologicalRing U := by unfold U; infer_instance
  have hm : CompactSpace (Matrix (Fin n) (Fin n) U) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → U))
  have ht : T1Space (Matrix (Fin n) (Fin n) U) :=
    inferInstanceAs (T1Space (Fin n → Fin n → U))
  have hcont : Continuous φ := by
    apply Continuous.of_coeHom_comp
    exact continuous_matrix fun i j => continuous_subtype_val.comp (Units.continuous_val.matrix_elem i j)
  exact isCompact_range hcont

/-- The support question concerns only the existence and ordering of
inducing characters. No Hecke eigenvalues are prescribed. -/
def PrincipalSupport : Prop :=
  ∀ n, 1 < n → ∀ (v : Pl ℚ) (τ : Irr (lf v) n), SphericalLine τ →
    ∃ σ ω, PrincipalData τ σ ω

/-- The left transformation law for the normalized induced space.
The finite Hecke calculation only needs this law and right invariance. -/
def InducedLaw {v : Pl ℚ} (e : (Σ _ : Fin n, Fin 1) ≃ Fin n)
    (σ : Fin n → Irr (lf v) 1)
    (F : (lf v).G n → ⨂[ℂ] i, (σ i).V) : Prop :=
  ∀ (p : (lf v).G n) (l : Fin n → (lf v).G 1) g,
    p.val.BlockTriangular (fun a => (e.symm a).1) →
    (∀ i a b, p.val (e ⟨i, a⟩) (e ⟨i, b⟩) = (l i).val a b) →
    F (p * g) = (∏ i, (‖(l i).val.det‖ : ℂ) ^ (
      (∑ j : Fin n with i < j, (1 : ℂ) - ∑ j : Fin n with j < i, (1 : ℂ)) / 2)) •
      PiTensorProduct.map (fun i => (σ i).π (l i)) (F g)

/-- The remaining Hecke calculation on a function before quotienting.
It has no irreducible quotient, Frobenius parameter or global input. -/
def PrincipalTransform : Prop :=
  ∀ n, 1 < n → ∀ (v : Pl ℚ) (e : (Σ _ : Fin n, Fin 1) ≃ Fin n),
    Monotone (fun a => (e.symm a).1) →
    ∀ (σ : Fin n → Irr (lf v) 1) (ω : Fin n → (lf v).Kˣ →* ℂˣ),
    (∀ i, (σ i).IsCentralCharacter (ω i)) →
    ∀ (F : (lf v).G n → ⨂[ℂ] i, (σ i).V), InducedLaw e σ F →
      (∀ k ∈ KO v n, ∀ g, F (g*k) = F g) → ∀ z, Unif v z → ∀ i ≤ n,
        (∑ᶠ h ∈ MulAction.orbit (KO v n)
          (QuotientGroup.mk (blockScalarDiagonal (n := n) i z) : _ ⧸ KO v n),
            (fun g => F (g*h.out))) =
          ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (n-i)) *
            (Finset.univ.val.map fun k => (ω k z : ℂ)).esymm i) • F

/-- A spherical vector in the quotient has a right-invariant lift by
finite averaging. Thus it suffices to do the calculation on the normalized
induced space. -/
theorem sphericalOfQuotient (calculation : PrincipalTransform) (hn : 1 < n)
    {v : Pl ℚ} {τ : Irr (lf v) n} {σ : Fin n → Irr (lf v) 1}
    {ω : Fin n → (lf v).Kˣ →* ℂˣ} (hp : PrincipalData τ σ ω)
    {s : Multiset ℂ} (hs : Spherical τ s) :
    ∀ z, Unif v z → s = Finset.univ.val.map fun i => (ω i z : ℂ) := by
  obtain ⟨⟨_,_,hω⟩,e,T,he,honto,hT⟩ := hp
  obtain ⟨hc,y,hy,hk,heig⟩ := hs
  obtain ⟨f,hf,rfl⟩ := (show y ∈ T '' Ind e σ 0 from
    honto.symm ▸ Set.mem_univ y)
  obtain ⟨F,ht,hK,hlaw,hm⟩ := averageLift (KO v n) (compact_K v) τ.π T f hf.1 (hT f hf) hk
  have hF : InducedLaw e σ F := by
    intro p l g htri hblock
    let A := PiTensorProduct.map (fun i => (σ i).π (l i))
    let a : ℂ := ∏ i, (‖(l i).val.det‖ : ℂ) ^ (
      (∑ j : Fin n with i < j, (1 : ℂ) - ∑ j : Fin n with j < i, (1 : ℂ)) / 2)
    refine hlaw p (a • A) ?_ g
    intro q
    simpa only [Pi.zero_apply, zero_add, Nat.cast_one] using! hf.2 p l q htri hblock
  intro z hz
  let t := Finset.univ.val.map fun k => (ω k z : ℂ)
  have htcard : t.card = n := by simp [t]
  have hv : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (by
    simpa only [ne_eq, Ideal.absNorm_eq_zero_iff] using v.ne_bot)
  have eq : eigenvalues n (Ideal.absNorm v.asIdeal) s =
      eigenvalues n (Ideal.absNorm v.asIdeal) t := by
    funext i
    have hi := Nat.le_of_lt_succ i.isLt
    apply smul_left_injective ℂ hy
    change eigenvalues n (Ideal.absNorm v.asIdeal) s i • T f =
      eigenvalues n (Ideal.absNorm v.asIdeal) t i • T f
    refine (heig z hz i.val hi).symm.trans ?_
    rw [← ht]
    have act := calculation n hn v e he σ ω (fun i => (hω i).1) F hF hK z hz i.val hi
    let B := MulAction.orbit (KO v n)
      (QuotientGroup.mk (blockScalarDiagonal (n := n) i.val z) : _ ⧸ KO v n)
    have hne (b : (lf v).G n ⧸ KO v n) : T (R b.out F) ≠ 0 := by
      rw [hm,ht]
      intro hzero
      have ez := congrArg (τ.π b.out⁻¹) hzero
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
        map_zero] at ez
      exact hy ez
    have eq' := sumLift T B (fun b => R b.out F) hne
    simp_rw [hm] at eq'
    refine eq'.symm.trans ?_
    exact (congrArg T act).trans (map_smul T _ _)
  exact (roots_eigenvalues hv hc).symm.trans
    ((congrArg (analyticRoots _) eq).trans (roots_eigenvalues hv htcard))

theorem sphericalOfTransform (support : PrincipalSupport)
    (calculation : PrincipalTransform) : SphericalPrincipal := by
  intro n hn v τ hline s hs
  obtain ⟨σ, ω, hp⟩ := support n hn v τ hline
  exact ⟨σ,ω,hp,sphericalOfQuotient calculation hn hp hs⟩

theorem intermediateOfTransform (h : type_of% Results.words)
    (support : PrincipalSupport) (calculation : PrincipalTransform) : IntermediateSatake :=
  intermediateOfPrincipal h (sphericalOfTransform support calculation)

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.sphericalOfTransform
#print axioms GlnChallenge.Draft.intermediateOfTransform
