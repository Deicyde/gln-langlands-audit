import TermRegular
import SliceBlocks
import SliceAutBlocks
import BlockGrowth
import CapelliLevi

/-!
# Automorphy on the two smaller groups

Restriction to either block preserves finite level, compact finiteness,
smoothness and moderate growth. These properties persist in the algebraic
span of the slices. Rational invariance descends from the Levi, and an
exact Capelli equation supplies the remaining finiteness condition.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents.SliceAut
open NumberField Matrix Matrix.GeneralLinearGroup IsDedekindDomain Filter
open AutomorphicRepresentation (IsAut SmFin rt finiteAdelicInclusion jArch
  InfiniteAdeleSpace UnitaryMatrices)
open RamanujanSelberg (G Ad capelli)
open KTypes (Space)
open JointCenter JointCenter.System Transport
open Smooth (ev)
open SliceRank (equiv_blocks finite_blocks mixed_blocks)
open scoped Classical IsDedekindDomain.FiniteAdeleRing Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false

variable {n r s : ℕ} {c : ℂ → ℂ}
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "AH" => InfiniteAdeleSpace ℚ
local notation "D" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))

private def compactPart (f : Space n) : Submodule ℂ (Space n) :=
  Submodule.span ℂ {ψ | ∃ k ∈ UnitaryMatrices n AH, ψ = rt (jArch k) f}

private structure Regular (f : Space n) : Prop where
  level : ∀ᶠ k : GL (Fin n) AF in 𝓝 1, rt (finiteAdelicInclusion k) f = f
  compact : FiniteDimensional ℂ (compactPart f)
  realPart : ∃ Y : Slices n, ev (groupEquiv n) Y = f ∧ ∀ a, IsSlowlyIncreasing (Y a).val

private theorem Regular.pull {g : Space n} (hg : TermRegular c g) (i : G ℚ r → G ℚ n)
    (iF : GL (Fin r) AF → GL (Fin n) AF) (hiF : Continuous iF) (ho : iF 1 = 1)
    (hF : ∀ x a, i (x * finiteAdelicInclusion a) = i x * finiteAdelicInclusion (iF a))
    (hK : ∀ k ∈ UnitaryMatrices r AH, ∃ u ∈ UnitaryMatrices n AH,
      ∀ x, i (x * jArch k) = i x * jArch u)
    (hR : ∃ Y : Slices r, ev (groupEquiv r) Y = g ∘ i ∧ ∀ a, IsSlowlyIncreasing (Y a).val) :
    Regular (g ∘ i) where
  level := by
    have h : rt (finiteAdelicInclusion (iF 1)) g = g := by funext x; simp [rt,ho]
    filter_upwards [(hg.level.preimage hiF).mem_nhds h] with k hk
    funext x
    change g (i (x * finiteAdelicInclusion k)) = g (i x)
    rw [hF]
    exact congrFun hk (i x)
  compact := by
    let T := LinearMap.funLeft ℂ ℂ i
    have : FiniteDimensional ℂ (compactPart g) := hg.compactFinite
    apply Submodule.finiteDimensional_of_le (S₂ := (compactPart g).map T)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    obtain ⟨u,hu,he⟩ := hK k hk
    refine ⟨rt (jArch u) g,Submodule.subset_span ⟨u,hu,rfl⟩,?_⟩
    funext x
    exact congrArg g (he x).symm
  realPart := hR

private theorem Regular.span {S : Set (Space n)} (h : ∀ f ∈ S, Regular f)
    {f : Space n} (hf : f ∈ Submodule.span ℂ S) : Regular f := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact h f hf
  | zero =>
    refine ⟨Eventually.of_forall (fun _ => rfl),?_,
      ⟨0,map_zero _,fun _ => isSlowlyIncreasing_const 0⟩⟩
    apply Submodule.finiteDimensional_of_le (S₂ := (⊥ : Submodule ℂ (Space n)))
    apply Submodule.span_le.mpr
    rintro _ ⟨k,_,rfl⟩
    exact Submodule.zero_mem _
  | add x y _ _ ix iy =>
    obtain ⟨X,hX,gX⟩ := ix.realPart
    obtain ⟨Y,hY,gY⟩ := iy.realPart
    refine ⟨?_,?_,⟨X+Y,by rw [map_add,hX,hY],fun a => (gX a).add (gY a)⟩⟩
    · filter_upwards [ix.level,iy.level] with k hx hy
      exact congrArg₂ (· + ·) hx hy
    have := ix.compact
    have := iy.compact
    apply Submodule.finiteDimensional_of_le (S₂ := compactPart x ⊔ compactPart y)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k,hk,rfl⟩)
      (Submodule.subset_span ⟨k,hk,rfl⟩)
  | smul a x _ ix =>
    obtain ⟨X,hX,gX⟩ := ix.realPart
    refine ⟨?_,?_,⟨a • X,by rw [map_smul,hX],fun b => (gX b).const_mul a⟩⟩
    · filter_upwards [ix.level] with k hx
      exact congrArg (a • ·) hx
    have := ix.compact
    apply Submodule.finiteDimensional_of_le (S₂ := compactPart x)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    exact (compactPart x).smul_mem a
      (show rt (jArch k) x ∈ compactPart x from Submodule.subset_span ⟨k,hk,rfl⟩)

private theorem Regular.sm {f : Space n} (hf : Regular f) : SmFin f where
  level := by
    apply isOpen_iff_mem_nhds.mpr
    intro k hk
    have h : Tendsto (fun x => k⁻¹ * x) (𝓝 k) (𝓝 1) := by
      simpa using (show Continuous (fun x => k⁻¹ * x) from continuous_const.mul continuous_id).tendsto k
    filter_upwards [h.eventually hf.level] with u hu
    funext x
    have he := congrFun hu (x * finiteAdelicInclusion k)
    simp only [rt,map_mul,map_inv,← mul_assoc,mul_inv_cancel_right] at he
    exact he.trans (congrFun hk _)
  compactFinite := hf.compact
  smooth x := by
    obtain ⟨Y,rfl,_⟩ := hf.realPart
    obtain ⟨Φ,hΦ,hv⟩ := smooth_mixed (Y (groupEquiv n x).1) (groupEquiv n x).2
    exact ⟨Φ,hΦ,fun h => (mixed_apply Y x h).trans (hv h)⟩

private theorem Regular.aut {f : Space n} (hf : Regular f)
    (hi : ∀ γ x, f (D γ * x) = f x) {χ : ℂ → ℂ}
    (hc : ∀ t, capelli (arch n) t f = χ t • f) : IsAut f where
  toSmFin := hf.sm
  inv := hi
  growth := by
    obtain ⟨Y,rfl,hY⟩ := hf.realPart
    exact transported_growth Y hY
  centreFinite := by
    let U := Submodule.span ℂ {f}
    have h : f ∈ U := Submodule.subset_span (Set.mem_singleton f)
    refine ⟨U,by unfold U; infer_instance,h,infinity_test ?_⟩
    intro t y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have he : capelli (arch n) t (a • f) = a • capelli (arch n) t f := by
      obtain ⟨Y,rfl,_⟩ := hf.realPart
      rw [← map_smul,CentralOrbit.action,CentralOrbit.action,smul_comm,map_smul]
    rw [he,hc]
    exact U.smul_mem _ (U.smul_mem _ h)

private theorem invariant {S : Set (Space n)} (h : ∀ f ∈ S, ∀ γ x, f (D γ * x) = f x)
    {f : Space n} (hf : f ∈ Submodule.span ℂ S) : ∀ γ x, f (D γ * x) = f x := by
  intro γ x
  induction hf using Submodule.span_induction with
  | mem f hf => exact h f hf γ x
  | zero => rfl
  | add _ _ _ _ ix iy => exact congrArg₂ (· + ·) ix iy
  | smul a _ _ ix => exact congrArg (a • ·) ix

variable [NeZero r] [NeZero s] {g : Space (r+s)}

abbrev leftSpace (g : Space (r+s)) : Submodule ℂ (Space r) :=
  Submodule.span ℂ (Set.range (fun b : G ℚ s => fun a : G ℚ r => g (blocksOver a b)))

abbrev rightSpace (g : Space (r+s)) : Submodule ℂ (Space s) :=
  Submodule.span ℂ (Set.range (fun a : G ℚ r => fun b : G ℚ s => g (blocksOver a b)))

omit [NeZero s] in
private theorem regular_left (hg : TermRegular c g) {f : Space r} (hf : f ∈ leftSpace g) :
    Regular f := by
  refine Regular.span ?_ hf
  rintro _ ⟨b,rfl⟩
  refine Regular.pull hg (fun a => blocksOver a b) (fun x => blocksOver x (1 : GL (Fin s) AF))
    ((continuous_blocks r s).comp (continuous_id.prodMk continuous_const))
    (blocksOver_one _ _) ?_ ?_ ?_
  · intro x a
    rw [finite_blocks,map_one,← blocksOver_mul,mul_one]
  · intro k hk
    refine ⟨blocksOver k (1 : GL (Fin s) AH),
      unitary_blocks hk (Submonoid.one_mem (unitaryGroup _ _)),fun x => ?_⟩
    rw [mixed_blocks,map_one,← blocksOver_mul,mul_one]
  obtain ⟨Y,rfl⟩ := hg.slices
  let p := groupEquiv s b
  have hY := return_growth (groupEquiv (r+s)) jArch mixed_map Y hg.growth
  refine ⟨fun a => sliceFirst p.2 (Y (blocksOver a p.1)),?_,
    fun a => growth_blocks_left (hY _) p.2⟩
  funext x
  change _ = flatten (r+s) Y (groupEquiv (r+s) (blocksOver x b))
  rw [equiv_blocks]
  rfl

omit [NeZero r] in
private theorem regular_right (hg : TermRegular c g) {f : Space s} (hf : f ∈ rightSpace g) :
    Regular f := by
  refine Regular.span ?_ hf
  rintro _ ⟨a,rfl⟩
  refine Regular.pull hg (fun b => blocksOver a b) (fun x => blocksOver (1 : GL (Fin r) AF) x)
    ((continuous_blocks r s).comp (continuous_const.prodMk continuous_id))
    (blocksOver_one _ _) ?_ ?_ ?_
  · intro x b
    rw [finite_blocks,map_one,← blocksOver_mul,mul_one]
  · intro k hk
    refine ⟨blocksOver (1 : GL (Fin r) AH) k,
      unitary_blocks (Submonoid.one_mem (unitaryGroup _ _)) hk,fun x => ?_⟩
    rw [mixed_blocks,map_one,← blocksOver_mul,mul_one]
  obtain ⟨Y,rfl⟩ := hg.slices
  let p := groupEquiv r a
  have hY := return_growth (groupEquiv (r+s)) jArch mixed_map Y hg.growth
  refine ⟨fun b => sliceSecond p.2 (Y (blocksOver p.1 b)),?_,
    fun b => growth_blocks_right (hY _) p.2⟩
  funext x
  change _ = flatten (r+s) Y (groupEquiv (r+s) (blocksOver a x))
  rw [equiv_blocks]
  rfl

omit [NeZero s] in
theorem smooth_left (hg : TermRegular c g) {f : Space r} (hf : f ∈ leftSpace g) :
    SmFin f := (regular_left hg hf).sm

omit [NeZero r] in
theorem smooth_right (hg : TermRegular c g) {f : Space s} (hf : f ∈ rightSpace g) :
    SmFin f := (regular_right hg hf).sm

omit [NeZero s] in
theorem slices_left (hg : TermRegular c g) {f : Space r} (hf : f ∈ leftSpace g) :
    ∃ Y : Slices r, ev (groupEquiv r) Y = f := by
  obtain ⟨Y,he,_⟩ := (regular_left hg hf).realPart
  exact ⟨Y,he⟩

omit [NeZero r] in
theorem slices_right (hg : TermRegular c g) {f : Space s} (hf : f ∈ rightSpace g) :
    ∃ Y : Slices s, ev (groupEquiv s) Y = f := by
  obtain ⟨Y,he,_⟩ := (regular_right hg hf).realPart
  exact ⟨Y,he⟩

omit [NeZero s] in
theorem left (hg : TermRegular c g)
    (hi : ∀ (γ : GL (Fin r) ℚ) (δ : GL (Fin s) ℚ) x, g (blocksOver (D γ) (D δ) * x) = g x)
    {f : Space r} (hf : f ∈ leftSpace g) {χ : ℂ → ℂ}
    (hc : ∀ t, capelli (arch r) t f = χ t • f) : IsAut f := by
  apply (regular_left hg hf).aut _ hc
  refine invariant ?_ hf
  rintro _ ⟨b,rfl⟩ γ x
  simpa only [map_one,← blocksOver_mul,one_mul] using hi γ 1 (blocksOver x b)

omit [NeZero r] in
theorem right (hg : TermRegular c g)
    (hi : ∀ (γ : GL (Fin r) ℚ) (δ : GL (Fin s) ℚ) x, g (blocksOver (D γ) (D δ) * x) = g x)
    {f : Space s} (hf : f ∈ rightSpace g) {χ : ℂ → ℂ}
    (hc : ∀ t, capelli (arch s) t f = χ t • f) : IsAut f := by
  apply (regular_right hg hf).aut _ hc
  refine invariant ?_ hf
  rintro _ ⟨a,rfl⟩ δ x
  simpa only [map_one,← blocksOver_mul,one_mul] using hi 1 δ (blocksOver a x)

end GlnChallenge.Draft.Rational.Constituents.SliceAut
end
#print axioms GlnChallenge.Draft.Rational.Constituents.SliceAut.left
#print axioms GlnChallenge.Draft.Rational.Constituents.SliceAut.right
#print axioms GlnChallenge.Draft.Rational.Constituents.SliceAut.slices_left
#print axioms GlnChallenge.Draft.Rational.Constituents.SliceAut.slices_right
