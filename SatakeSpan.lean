import SatakeSpace

/-!
# Generating a principal series by one section

A translated characteristic section detects each open cell at each
level of a descending chain of compact open subgroups. Compactness and
smoothness imply that every vector is a finite linear combination of
these translates.
-/
noncomputable section
namespace GlnChallenge.Draft
open NumberField Matrix
open RamanujanSelberg (Pl Unif KO blockScalarDiagonal)
open LocalCorrespondence (lf Irr Ind)
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace PrincipalGeneration

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V]
private theorem translated {B : Subgroup G} {χ : G → ℂ} {f : G → V}
    (hf : f ∈ space B χ) (k : G) : (fun x => f (x*k)) ∈ space B χ := by
  have ho := (show IsOpen _ from hf.1).preimage
    ((continuous_const (y := k⁻¹) |>.mul continuous_id).mul_const k)
  refine ⟨smoothOf _ _ ho ?_ ?_,?_⟩
  · change ∀ x, f (x*(k⁻¹*1*k)) = f x
    simp
  · intro u hu x
    change ∀ b, f (b*(k⁻¹*u*k)) = f b at hu
    simpa only [mul_assoc,mul_inv_cancel_left] using hu (x*k)
  · intro b hb x
    change f (b*x*k) = χ b • f (x*k)
    rw [mul_assoc,hf.2 _ hb]

omit [AddCommGroup V] [Module ℂ V] in
private theorem orbitLocallyConstant {f : G → V} (hf : Smooth f) :
    IsLocallyConstant (fun k x => f (x*k)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro k
  refine ⟨_,(show IsOpen _ from hf).preimage
    (continuous_const (y := k⁻¹) |>.mul continuous_id),?_,?_⟩
  · change ∀ g, f (g * (k⁻¹ * k)) = f g
    simp
  · intro x hx
    funext g
    change ∀ b, f (b*(k⁻¹*x)) = f b at hx
    simpa only [mul_assoc, mul_inv_cancel_left] using hx (g*k)

omit [AddCommGroup V] [Module ℂ V] in
private theorem finiteOrbit {K : Subgroup G} (hc : IsCompact (K : Set G))
    {f : G → V} (hf : Smooth f) (j : K → G) (hj : Continuous j) :
    (Set.range (fun k x => f (x*j k))).Finite := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  exact ((orbitLocallyConstant hf).comp_continuous hj).range_finite

/-- Compact-open subgroups descending to the integral part of B.
The two implications describe how multiplication by a diagonal element
moves the support of the distinguished section. -/
structure Cells (B K : Subgroup G) where
  H : ℕ → Subgroup G
  a : ℕ → G
  le (m) : H m ≤ K
  antitone : Antitone H
  op (m) : IsOpen (H m : Set G)
  lim (k) : (∀ m, k ∈ H m) → k ∈ B
  forward (m k) : k ∈ H m → a m ∈ B ∧ (a m)⁻¹ * k * a m ∈ H 0
  backward (m k) : k ∈ K → (∃ b ∈ B, b⁻¹ * (k * a m) ∈ H 0) → k ∈ H m

/-- Every smooth section on K is invariant on the left under one
of these subgroups. Compactness is used twice, first to reduce the
family of translates to finitely many and then to choose one level. -/
private theorem fixed {B K : Subgroup G} (hc : IsCompact (K : Set G)) (c : Cells B K)
    {χ : G → ℂ} (hχ : ∀ b ∈ B, b ∈ K → χ b = 1)
    {f : G → V} (hf : f ∈ space B χ) :
    ∃ m, ∀ k ∈ c.H m, ∀ y ∈ K, f (k*y) = f y := by
  let A := Set.range (fun k : K => fun x => f (x*k.val))
  have ha : A.Finite := finiteOrbit hc hf.1 _ continuous_subtype_val
  let U := ⋂ F ∈ A, {x | F x = F 1}
  have ho : IsOpen U := by
    apply ha.isOpen_biInter
    intro F hF
    apply (show IsLocallyConstant F from ?_).isOpen_fiber
    obtain ⟨k,rfl⟩ := hF
    simpa [Function.comp_def] using
      (orbitLocallyConstant (f := fun x => f (x*k.val)) (translated hf k.val).1).comp (fun x => x 1)
  have hu (x : G) : x ∈ U ↔ ∀ y ∈ K, f (x*y) = f y := by simp [U,A]
  have hd : Disjoint ((K : Set G) \ U) (⋂ m, (c.H m : Set G)) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨hx,hu'⟩ hm
    have hb := c.lim x (Set.mem_iInter.mp hm)
    exact hu' ((hu _).mpr fun y _ => by rw [hf.2 _ hb,hχ _ hb hx,one_smul])
  obtain ⟨m,hm⟩ := (hc.diff ho).elim_directed_family_closed _
    (fun m => (c.H m).isClosed_of_isOpen (c.op m)) hd
    (fun i j => ⟨max i j, c.antitone (le_max_left _ _), c.antitone (le_max_right _ _)⟩)
  refine ⟨m,fun k hk => (hu k).mp ?_⟩
  exact of_not_not fun h => Set.disjoint_left.mp hm ⟨c.le _ hk,h⟩ hk
omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem Law.nonzero {B K : Subgroup G} {χ : G → ℂ} (h : Law B K χ)
    (x : G) (hx : x ∈ B) : χ x ≠ 0 := by
  have he := h.mul x x⁻¹ hx (B.inv_mem hx)
  rw [mul_inv_cancel,h.unit 1 B.one_mem K.one_mem] at he
  exact fun h0 => one_ne_zero (he.trans (by rw [h0,zero_mul]))

/-- Extend u on the identity cell by B-equivariance and by zero.
At each level the translated section is constant and nonzero on the
corresponding cell whenever u is nonzero. -/
private theorem special {B K : Subgroup G} (c : Cells B K) {χ : G → ℂ} (h : Law B K χ)
    (u : V) :
    ∃ F ∈ space B χ, F 1 = u ∧ ∀ m, ∀ k ∈ K,
      F (k*c.a m) = if k ∈ c.H m then χ (c.a m) • u else 0 := by
  let P := fun x : G => ∃ b ∈ B, b⁻¹*x ∈ c.H 0
  let F := fun x => if h : P x then χ h.choose • u else 0
  have good (x b : G) (hb : b ∈ B) (hbx : b⁻¹*x ∈ c.H 0) :
      F x = χ b • u := by
    have hx : P x := ⟨b,hb,hbx⟩
    unfold F
    rw [dite_eq_left hx]
    obtain ⟨ha,ha'⟩ := hx.choose_spec
    have hh := (c.H 0).mul_mem hbx ((c.H 0).inv_mem ha')
    rw [_root_.mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right] at hh
    have h1 := h.unit _ (B.mul_mem (B.inv_mem hb) ha) (c.le _ hh)
    have h2 := h.mul b (b⁻¹*hx.choose) hb (B.mul_mem (B.inv_mem hb) ha)
    rw [mul_inv_cancel_left,h1,mul_one] at h2
    rw [h2]
  have bad (x : G) (hx : ¬P x) : F x = 0 := dite_eq_right hx
  refine ⟨F,⟨smoothOf _ _ (c.op 0) (c.H 0).one_mem ?_,?_⟩,?_,?_⟩
  · intro k hk g
    by_cases hg : P g
    · obtain ⟨b,hb,hb'⟩ := hg
      rw [good g b hb hb',good _ b hb (by rw [← mul_assoc]; exact (c.H 0).mul_mem hb' hk)]
    · rw [bad _ hg,bad]
      rintro ⟨b,hb,hb'⟩
      apply hg
      rw [← mul_assoc] at hb'
      exact ⟨b,hb,((c.H 0).mul_mem_cancel_right hk).mp hb'⟩
  · intro b hb g
    by_cases hg : P g
    · obtain ⟨r,hr,hr'⟩ := hg
      rw [good g r hr hr',good _ (b*r) (B.mul_mem hb hr) (by
        rwa [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]),h.mul _ _ hb hr,smul_smul]
    · rw [bad _ hg,smul_zero,bad]
      rintro ⟨r,hr,hr'⟩
      exact hg ⟨b⁻¹*r,B.mul_mem (B.inv_mem hb) hr,by rwa [_root_.mul_inv_rev,inv_inv,mul_assoc]⟩
  · rw [good _ 1 B.one_mem (by simp), h.unit _ B.one_mem K.one_mem,one_smul]
  · intro m k hk
    split_ifs with h'
    · obtain ⟨ha,hk'⟩ := c.forward _ _ h'
      exact good _ _ ha (by rwa [← mul_assoc])
    · exact bad _ fun e => h' (c.backward _ _ hk e)

/-- A finite sum over the distinct translates on K recovers each section.
The values on all of G follow from the decomposition G = BK. -/
theorem generated {B K : Subgroup G} (hc : IsCompact (K : Set G)) (c : Cells B K)
    (hi : ∀ g, ∃ b ∈ B, ∃ k ∈ K, g = b*k)
    {χ : G → ℂ} (h : Law B K χ) (l : V ≃ₗ[ℂ] ℂ) :
    Generated (space (V := V) B χ : Set (G → V)) := by
  let u := l.symm 1
  have hu : u ≠ 0 := by simp [u]
  obtain ⟨F,hF,h1,ht⟩ := special c h u
  refine ⟨⟨F,hF,fun e => hu (h1.symm.trans (congrFun e 1))⟩,{F},?_⟩
  apply Set.Subset.antisymm
  swap
  · apply Submodule.span_le.mpr
    rintro z ⟨w,hw,g,rfl⟩
    rw [Finset.mem_singleton.mp hw]
    exact translated hF _
  intro f hf
  obtain ⟨m,hm⟩ := fixed hc c h.unit hf
  let a := c.a m
  let A := fun k : K => fun x => F (x * (k.val⁻¹ * a))
  have hA : (Set.range A).Finite := finiteOrbit hc hF.1 (fun k => k.val⁻¹*a)
    (continuous_subtype_val.inv.mul_const _)
  let t := hA.toFinset
  have mem (z) : z ∈ t ↔ ∃ k, A k = z := Set.Finite.mem_toFinset _
  have ha : χ a ≠ 0 := h.nonzero _ (c.forward m _ (c.H m).one_mem).1
  have nz : χ a • u ≠ 0 := smul_ne_zero ha hu
  have ev (k y : K) : A k y.val = if y.val*k.val⁻¹ ∈ c.H m then χ a • u else 0 := by
    unfold A
    rw [← mul_assoc]
    exact ht m _ (K.mul_mem y.2 (K.inv_mem k.2))
  have eval (y : K) : A y y.val = χ a • u := by simp [ev]
  have un (k y : K) (hk : y.val*k.val⁻¹ ∈ c.H m) : A k = A y := by
    funext g
    obtain ⟨b,hb,r,hr,rfl⟩ := hi g
    have ht (k : K) := (translated hF (k.val⁻¹*a)).2 b hb r
    change A k (b*r) = A y (b*r)
    rw [show A k (b*r) = _ from ht k,show A y (b*r) = _ from ht y]
    change χ b • A k r = χ b • A y r
    rw [ev k ⟨r,hr⟩,ev y ⟨r,hr⟩]
    have he := (c.H m).mul_mem_cancel_right (y := r * y.val⁻¹) hk
    rw [← mul_assoc,inv_mul_cancel_right] at he
    simp only [he]
  let d : (G → V) → ℂ := fun z =>
    if h : z ∈ t then l (f ((mem _).mp h).choose.val) / χ a else 0
  have hd (y : K) : d (A y) • A y y.val = f y.val := by
    have hy := (mem _).mpr ⟨y,rfl⟩
    unfold d
    rw [dite_eq_left hy,eval]
    let k := ((mem _).mp hy).choose
    have hky : A k = A y := ((mem _).mp hy).choose_spec
    have hmm : y.val*k.val⁻¹ ∈ c.H m := by
      by_contra hn
      exact nz ((eval y).symm.trans ((congrFun hky.symm _).trans ((ev k y).trans (ite_eq_right hn))))
    have ef := hm _ hmm _ k.2
    rw [inv_mul_cancel_right] at ef
    rw [smul_smul,div_mul_cancel₀ _ ha,ef]
    apply l.injective
    simp [u,k]
  have eq : f = ∑ z ∈ t, d z • z := by
    funext g
    obtain ⟨b,hb,r,hr,rfl⟩ := hi g
    let y : K := ⟨r,hr⟩
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (A y) ((mem _).mpr ⟨y,rfl⟩)]
    · rw [hf.2 _ hb, Pi.smul_apply]
      have ht := (translated hF (y.val⁻¹*a)).2 b hb r
      change χ b • f y.val = d (A y) • A y (b*y.val)
      rw [show A y (b*y.val) = χ b • A y y.val from ht, smul_comm, hd]
    · intro z hz hne
      obtain ⟨k,rfl⟩ := (mem z).mp hz
      have ht := (translated hF (k.val⁻¹*a)).2 b hb r
      rw [Pi.smul_apply,show A k (b*r) = χ b • A k y.val from ht, ev,
        ite_eq_right (fun h => hne (un _ _ h)),smul_zero,smul_zero]
  rw [eq]
  refine Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ ?_
  obtain ⟨k,rfl⟩ := (mem _).mp hz
  exact Submodule.subset_span ⟨F,by simp,k.val⁻¹*a,rfl⟩

end PrincipalGeneration
end GlnChallenge.Draft
end

#print axioms GlnChallenge.Draft.PrincipalGeneration.generated
