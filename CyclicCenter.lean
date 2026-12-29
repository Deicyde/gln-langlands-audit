import KernelHecke
import EigenMultiplicity

/-!
# Compact multiplicity from ordinary Capelli eigenspaces

The differential relations of the generator hold throughout its stable
span. The finite-dimensional orbit given by gln then controls arbitrary
generalized eigenvectors. This comparison needs no eigenvalues for the
finite Hecke operators, filtration of the kernel, or splitting of a
subquotient.
-/

noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup AutomorphicForm
open AutomorphicRepresentation (AdelicFunction Rep IsAut Stable rt jArch finiteAdelicInclusion)
open RamanujanSelberg (G capelli)
open JointCenter (Center Slices)
open KTypes (Space Part evaluate)
open Smooth (ev)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- Ordinary simultaneous eigenvectors of the actual gln differential
operators, with compact transformation law carried by a single finite
compact representation. No cyclic or irreducible quotient is involved. -/
def ExactMultiplicity (n : ℕ) : Prop :=
  ∀ φ : Space n, IsAut φ → ∀ (c : ℂ → ℂ) (U : Part n),
    U ≤ LinearMap.range (evaluate φ ⊤) →
    (∀ f ∈ U, IsAut f ∧ ∀ t, capelli (arch n) t f = c t • f) →
      FiniteDimensional ℂ U

namespace CentralOrbit

def gen (n : ℕ) (t : ℂ) : Center n :=
  ⟨capelliElement n t, capelli_central n t⟩

def operators (n : ℕ) : Subalgebra ℂ (Center n) :=
  Algebra.adjoin ℂ (Set.range (gen n))

def op (n : ℕ) (t : ℂ) : operators n :=
  ⟨gen n t, Algebra.subset_adjoin ⟨t,rfl⟩⟩

theorem action (t : ℂ) (Y : Slices n) :
    capelli (arch n) t (ev (groupEquiv n) Y) = ev (groupEquiv n) (op n t • Y) :=
  capelli_action t Y

theorem pullback_finite {U : Part n} (h : FiniteDimensional ℂ U) :
    FiniteDimensional ℂ (U.comap (ev (groupEquiv n))) := by
  let f := (ev (groupEquiv n)).restrict (p := U.comap (ev (groupEquiv n))) (q := U)
    (fun _ hx => hx)
  exact FiniteDimensional.of_injective f fun _ _ e =>
    Subtype.ext (Smooth.ev_inj _ (congrArg Subtype.val e))

/-- The gln finite-dimensional space need not consist entirely of smooth
vectors. Pulling it back by evaluation keeps exactly its smooth part. -/
theorem orbit_finite (Y : Slices n) (h : IsAut (ev (groupEquiv n) Y)) :
    FiniteDimensional ℂ (JointCenter.orbit (operators n) Y) := by
  obtain ⟨U,hU,hy,hc⟩ := h.centreFinite
  have hh : ∀ t, ∀ f ∈ U, capelli (arch n) t f ∈ U :=
    ((hc default).1 (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace))
  let D := U.comap (ev (groupEquiv n))
  have : FiniteDimensional ℂ D := pullback_finite hU
  have stable (z : Center n) (hz : z ∈ operators n) : ∀ X ∈ D, z • X ∈ D := by
    induction hz using Algebra.adjoin_induction with
    | mem z hm =>
      obtain ⟨t,rfl⟩ := hm
      intro X hX
      change ev (groupEquiv n) (op n t • X) ∈ U
      rw [← action]
      exact hh t _ hX
    | algebraMap c =>
      intro X hX
      rw [algebraMap_smul]
      exact D.smul_mem c hX
    | add a b _ _ ha hb =>
      intro X hX
      rw [add_smul]
      exact D.add_mem (ha _ hX) (hb _ hX)
    | mul a b _ _ ha hb =>
      intro X hX
      rw [mul_smul]
      exact ha _ (hb _ hX)
  apply Submodule.finiteDimensional_of_le (S₂ := D)
  intro X hX
  obtain ⟨z,rfl⟩ := JointCenter.mem_orbit.mp hX
  exact stable z.val z.property Y hy

def killed (z : Center n) : Part n :=
  (LinearMap.ker (Algebra.lsmul ℂ ℂ (Slices n) z)).map (ev (groupEquiv n))

theorem killed_stable (z : Center n) : Stable (killed z) := by
  rintro _ ⟨Y,hy,rfl⟩
  change z • Y = 0 at hy
  have move (g : G ℚ n) : rt g (ev (groupEquiv n) Y) ∈ killed z := by
    refine ⟨JointCenter.translate Y (groupEquiv n g),?_,?_⟩
    · change z • JointCenter.translate Y (groupEquiv n g) = 0
      rw [Smooth.translate_central,hy]
      rfl
    funext t
    change _ = JointCenter.flatten n Y (groupEquiv n (t*g))
    rw [map_mul]
    rfl
  refine ⟨infinity_test ?_,fun _ _ => move _,fun _ => move _⟩
  intro X
  refine ⟨Smooth.D X Y,?_,real_lie X Y |>.symm⟩
  change z • Smooth.D X Y = 0
  rw [Smooth.central_D,hy]
  funext x
  exact map_zero (lieDeriv X)

theorem propagate (z : Center n) (Y : Slices n) (hy : z • Y = 0)
    (X : Slices n) (hx : ev (groupEquiv n) X ∈ generated (ev (groupEquiv n) Y)) :
    z • X = 0 := by
  have h : generated (ev (groupEquiv n) Y) ≤ killed z :=
    sInf_le (show killed z ∈ {B : Part n | Stable B ∧ ev (groupEquiv n) Y ∈ B}
      from ⟨killed_stable z,Y,hy,rfl⟩)
  obtain ⟨A,ha,he⟩ := h hx
  obtain rfl := Smooth.ev_inj _ he
  exact ha

theorem evaluate_injective (φ : Space n) (B : Part n) :
    Function.Injective (evaluate φ B) := by
  intro T S h
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨x,hx⟩
  unfold KTypes.orbit at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,rfl⟩ := hx
    let p : KTypes.orbit φ := ⟨φ,KTypes.orbit_mem φ⟩
    change T.val (KTypes.act φ k p) = S.val (KTypes.act φ k p)
    rw [(T.property _).2,(S.property _).2]
    exact congrArg (rt k.val) h
  | zero => exact (map_zero T.val).trans (map_zero S.val).symm
  | add x y hx hy ix iy =>
    change T.val (⟨x,hx⟩ + ⟨y,hy⟩) = S.val (⟨x,hx⟩ + ⟨y,hy⟩)
    rw [map_add,map_add,ix,iy]
  | smul c x hx ix =>
    change T.val (c • ⟨x,hx⟩) = S.val (c • ⟨x,hx⟩)
    rw [map_smul,map_smul,ix]

private theorem contains_value {φ : Space n} {B : Part n} :
    LinearMap.range (evaluate φ B) ≤ B := by
  rintro _ ⟨T,rfl⟩
  exact (T.property _).1

private theorem in_type {φ : Space n} {B : Part n} :
    LinearMap.range (evaluate φ B) ≤ LinearMap.range (evaluate φ ⊤) := by
  rintro _ ⟨T,rfl⟩
  exact ⟨⟨T.val, fun y => ⟨Submodule.mem_top,(T.property y).2⟩⟩,rfl⟩

/-- No special presentation of the lower space is needed. It suffices
that it is stable and belongs to the stable span of the vector. -/
theorem multiplicity (hm : ExactMultiplicity n) {φ : Space n} (hφ : IsAut φ)
    {B : Part n} (hb : Stable B) (haut : ∀ x ∈ B, IsAut x)
    (hl : B ≤ generated φ) :
    FiniteDimensional ℂ (KTypes.maps (KTypes.act φ) B) := by
  obtain ⟨Y,rfl⟩ := slices_of_aut hφ
  let E := ev (groupEquiv n)
  let F := evaluate (E Y) B
  let X := (LinearMap.range F).comap E
  have hx {A} (ha : A ∈ X) : E A ∈ B := contains_value ha
  have finite : FiniteDimensional ℂ X := by
    apply Multiplicity.finite_of_eigen (orbit_finite Y hφ)
    · intro z hz A ha
      exact propagate z.val Y hz A (hl (hx ha))
    · intro z A ha
      exact KTypes.center_mem hb haut A ha z.val
    intro χ
    let D : Submodule ℂ (Slices n) :=
      { carrier := {A | A ∈ X ∧ ∀ z : operators n, z • A = χ z • A}
        zero_mem' := ⟨X.zero_mem,fun z => by rw [smul_zero,smul_zero]⟩
        add_mem' := fun h h' => ⟨X.add_mem h.1 h'.1,fun z => by
          rw [smul_add,smul_add,h.2 z,h'.2 z]⟩
        smul_mem' := fun c _ h => ⟨X.smul_mem c h.1,fun z => by
          rw [smul_comm z c,h.2 z,smul_comm (χ z) c]⟩ }
    have hd : FiniteDimensional ℂ (D.map E) := by
      apply hm _ hφ (fun t => χ (op n t))
      · rintro _ ⟨A,hA,rfl⟩
        exact in_type (B := B) hA.1
      rintro _ ⟨A,hA,rfl⟩
      exact ⟨haut _ (hx hA.1),fun t => (action t A).trans
        ((congrArg E (hA.2 (op n t))).trans (map_smul E _ _))⟩
    have : FiniteDimensional ℂ ((D.map E).comap E) := pullback_finite hd
    refine ⟨D,Submodule.finiteDimensional_of_le (S₂ := (D.map E).comap E) ?_,
      fun A h he => ⟨h,he⟩⟩
    exact fun A h => ⟨A,h,rfl⟩
  have hi : FiniteDimensional ℂ (LinearMap.range F) := by
    apply Submodule.finiteDimensional_of_le (S₂ := X.map E)
    intro f hf
    obtain ⟨A,rfl⟩ := slices_of_aut (haut _ (contains_value (φ := E Y) hf))
    exact ⟨A,hf,rfl⟩
  have : IsNoetherian ℂ (LinearMap.range F) :=
    isNoetherian_of_fg_of_noetherian _ (Module.Finite.iff_fg.mp hi)
  exact Module.Finite.of_injective F.rangeRestrict (fun a b h =>
    evaluate_injective (E Y) B (show F a = F b from congrArg Subtype.val h))

end CentralOrbit

theorem multiplicityAt (hm : ExactMultiplicity n) (π : Rep ℚ n) (φ : Space n)
    (he : π.V = generated φ) :
    FiniteDimensional ℂ (KTypes.maps (KTypes.act φ) π.W) := by
  have hv : φ ∈ π.V := he.symm ▸ (show φ ∈ generated φ from Submodule.mem_sInf.mpr fun _ h => h.2)
  have hw := π.irr.2.2.1.le
  exact CentralOrbit.multiplicity hm (π.aut _ hv) π.irr.1 (fun x hx => π.aut x (hw hx))
    (hw.trans he.le)

theorem cyclic_of_exact (h : ∀ n, 0 < n → ExactMultiplicity n) : CyclicMultiplicity :=
  fun n hn π φ he _ _ => multiplicityAt (h n hn) π φ he

end GlnChallenge.Draft.Rational
end

#print axioms GlnChallenge.Draft.Rational.CentralOrbit.orbit_finite
#print axioms GlnChallenge.Draft.Rational.CentralOrbit.propagate
#print axioms GlnChallenge.Draft.Rational.CentralOrbit.multiplicity
#print axioms GlnChallenge.Draft.Rational.multiplicityAt
#print axioms GlnChallenge.Draft.Rational.cyclic_of_exact
