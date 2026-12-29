module
public import SmoothSection
public import FiniteTopology
public import StableWindow

/-! # Growth and orthogonality in the real section -/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational
open Matrix Matrix.GeneralLinearGroup NumberField
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "A" => mixedEmbedding.mixedSpace ℚ
local notation "G" => GL (Fin n) ℝ

lemma evalMixed_injective : Function.Injective evalMixed := by
  intro a b h
  rw [← evalMixed_infty, ← evalMixed_infty] at h
  exact (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).symm.injective (infty.injective h)

/-- Orthogonal matrices lift to unitary matrices in the mixed space. -/
lemma lift_unitary {k : G} (hk : k ∈ orthogonalSubgroup (Fin n)) :
    (liftReal k).val ∈ unitaryGroup (Fin n) A := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  have he : evalMixed.mapMatrix ((liftReal k).val * star (liftReal k).val) =
      evalMixed.mapMatrix (1 : Matrix (Fin n) (Fin n) A) := by
    rw [map_one, map_mul]
    change (mixedGL (liftReal k)).val * (mixedGL (liftReal k)).valᵀ = 1
    rw [mixed_lift]
    exact mem_orthogonalSubgroup_iff_mul_transpose.mp hk
  apply Matrix.ext
  intro i j
  exact evalMixed_injective (congrFun (congrFun he i) j)

private lemma lift_entry (k : G) (i j : Fin n) :
    ‖(liftReal k).val i j‖ ≤ ‖(1 : A)‖ * gnorm k := by
  change ‖algebraMap ℝ A (k.val i j)‖ ≤ _
  rw [norm_algebraMap, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_entrySup _ _ _).trans (le_max_left _ _)) (norm_nonneg _)

lemma lift_height [NeZero n] (k : G) : mixedHeight (liftReal k) ≤
    ((n : ℝ) + n * (n * (‖(1 : A)‖ + ‖(1 : A)‖))) * gnorm k := by
  have hk : 1 ≤ (n : ℝ) * gnorm k := by
    have hn := show (n : ℝ) ≠ 0 by exact_mod_cast NeZero.ne n
    have h := inv_card_le_gnorm k
    rw [Fintype.card_fin, inv_le_iff_one_le_mul₀ (lt_of_le_of_ne (Nat.cast_nonneg n) hn.symm)] at h
    rw [mul_comm]
    exact h
  let t := ‖(1 : A)‖ * gnorm k
  rw [add_mul]
  apply add_le_add hk
  have hb : ∀ i j, ‖(liftReal k).val i j‖ + ‖(liftReal k)⁻¹.val i j‖ ≤ t + t := by
    intro i j
    apply add_le_add (lift_entry _ _ _)
    rw [← map_inv]
    simpa only [gnorm_inv] using lift_entry k⁻¹ i j
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb i j))).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, t]
  exact le_of_eq (by ring)

/-- The gln height bound at any finite slice implies slow increase in FC. -/
lemma growth_of_lift [NeZero n] {φ : G → ℂ}
    (h : ∃ C : ℝ, ∃ N : ℕ, ∀ k : G, ‖φ k‖ ≤ C * mixedHeight (liftReal k) ^ N) :
    IsSlowlyIncreasing φ := by
  obtain ⟨C, N, hc⟩ := h
  let d := (n : ℝ) + n * (n * (‖(1 : A)‖ + ‖(1 : A)‖))
  refine ⟨|C| * d ^ N, N, fun k => ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact (hc k).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀
    (mixedHeight_nonneg _) (lift_height k) _) (pow_nonneg (mixedHeight_nonneg _) _) (abs_nonneg _))

open JointCenter AutomorphicForm Transport IsDedekindDomain
open scoped IsDedekindDomain.FiniteAdeleRing
variable {B : Type} [Group B] (e : B ≃* Points n)
local notation "H" => GL (Fin n) 𝔸ᶠ[ℤ, ℚ]
local notation "F" => GL (Fin n) 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "D" => GL (Fin n) A

lemma return_open (j : F →* B) (hj : ∀ g, e (j g) = (matrixEquiv finEquiv n g, 1))
    (Y : Slices n) (h : IsOpen {g | (fun t => realize e Y (t * j g)) = realize e Y}) :
    IsOpen {g | ∀ x : Points n, flatten n Y (x.1 * matrixEquiv finEquiv n g, x.2) =
      flatten n Y x} := by
  have eq : {g | ∀ x : Points n, flatten n Y (x.1 * matrixEquiv finEquiv n g, x.2) =
      flatten n Y x} = {g | (fun t => realize e Y (t * j g)) = realize e Y} := by
    ext g
    constructor
    · intro hg
      funext t
      change flatten n Y (e (t * j g)) = flatten n Y (e t)
      rw [map_mul, hj]
      change flatten n Y ((e t).1 * matrixEquiv finEquiv n g, (e t).2 * 1) = _
      rw [mul_one]
      exact hg (e t)
    · intro hg x
      obtain ⟨t, rfl⟩ := e.surjective x
      have he : flatten n Y (e (t * j g)) = flatten n Y (e t) := congrFun hg t
      rw [map_mul, hj] at he
      change flatten n Y ((e t).1 * matrixEquiv finEquiv n g, (e t).2 * 1) = _ at he
      rwa [mul_one] at he
  rwa [eq]

lemma return_K (j : D →* B) (hj : ∀ k, e (j k) = (1, mixedGL k)) (Y : Slices n)
    (h : FiniteDimensional ℂ (Submodule.span ℂ {ψ : B → ℂ |
      ∃ k : D, k.val ∈ unitaryGroup (Fin n) A ∧ ψ = fun t => realize e Y (t * j k)})) :
    IsKFinite ((⊥ : Subgroup H).prod (orthogonalSubgroup (Fin n))) ℂ (flatten n Y) := by
  let V := Submodule.span ℂ {ψ : B → ℂ |
      ∃ k : D, k.val ∈ unitaryGroup (Fin n) A ∧ ψ = fun t => realize e Y (t * j k)}
  let T := LinearMap.funLeft ℂ ℂ e.symm
  have : FiniteDimensional ℂ V := h
  apply Submodule.finiteDimensional_of_le (S₂ := V.map T)
  apply Submodule.span_le.mpr
  apply Set.range_subset_iff.mpr
  rintro ⟨⟨x,k⟩,hx⟩
  obtain ⟨hx,hk⟩ := Subgroup.mem_prod.mp hx
  change x ∈ (⊥ : Subgroup H) at hx
  obtain rfl : x = 1 := Subgroup.mem_bot.mp hx
  refine ⟨fun t => realize e Y (t * j (liftReal k)), Submodule.subset_span
    ⟨liftReal k, lift_unitary hk, rfl⟩, ?_⟩
  funext p
  change flatten n Y (e (e.symm p * j (liftReal k))) = flatten n Y (p * (1,k))
  rw [map_mul, hj, mixed_lift, e.apply_symm_apply]

lemma return_growth [NeZero n] (j : D →* B) (hj : ∀ k, e (j k) = (1, mixedGL k))
    (Y : Slices n) (h : ∀ t : B, ∃ (C : ℝ) (N : ℕ), ∀ k : D,
      ‖realize e Y (t * j k)‖ ≤ C * mixedHeight k ^ N) (x : H) :
    IsSlowlyIncreasing (Y x).val := by
  obtain ⟨C,N,hb⟩ := h (e.symm (x,1))
  apply growth_of_lift
  refine ⟨C,N,fun k => ?_⟩
  have he := hb (liftReal k)
  unfold realize at he
  rw [Function.comp_apply, map_mul, e.apply_symm_apply, hj, mixed_lift] at he
  change ‖(Y (x * 1)).val (1 * k)‖ ≤ _ at he
  rwa [one_mul, mul_one] at he

lemma return_inv (ι : GL (Fin n) ℚ →* B)
    (hi : ∀ g, e (ι g) = diagonalEmbedding (Fin n) g) (Y : Slices n)
    (h : ∀ γ t, realize e Y (ι γ * t) = realize e Y t) :
    ∀ γ ∈ ratDiagonal (Fin n), ∀ x, flatten n Y (γ * x) = flatten n Y x := by
  rintro _ ⟨γ,rfl⟩ x
  obtain ⟨t,rfl⟩ := e.surjective x
  rw [← hi, ← map_mul]
  exact h γ t

lemma return_form (Y : Slices n) (hz : IsZFinite ℂ (Center n) Y)
    (hinv : ∀ γ ∈ ratDiagonal (Fin n), ∀ x, flatten n Y (γ * x) = flatten n Y x)
    (hle : ∃ U : Subgroup H, IsOpen (U : Set H) ∧ IsCompact (U : Set H) ∧
      ∀ u ∈ U, ∀ x : Points n, flatten n Y (x.1 * u, x.2) = flatten n Y x)
    (hk : IsKFinite ((⊥ : Subgroup H).prod (orthogonalSubgroup (Fin n))) ℂ (flatten n Y))
    (hg : ∀ x, IsSlowlyIncreasing (Y x).val) :
    ∃ x : automorphicForms (Fin n), evalForm e x = realize e Y := by
  obtain ⟨U,ho,hc,hu⟩ := hle
  have hf : IsSmoothAdelic (flatten n Y) :=
    smooth_of_level Y U ho fun u h x => Subtype.ext (funext fun y => hu u h (x,y))
  have ha : IsAutomorphicForm (flatten n Y) :=
    ⟨hf, hinv, ⟨U,ho,hc,hu⟩, hk, hz, hg⟩
  exact ⟨⟨_, ha⟩, rfl⟩

end GlnChallenge.Draft.Rational
end
end
#print axioms GlnChallenge.Draft.Rational.growth_of_lift
#print axioms GlnChallenge.Draft.Rational.return_form
