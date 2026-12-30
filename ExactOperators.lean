import SupportComparison

/-!
# Linear operators on smooth slices and spherical vectors

We extend the action on smooth slices linearly to the ambient function
space. The identities about this extension are only used on smooth slices.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Operators
open NumberField Matrix Matrix.GeneralLinearGroup AutomorphicForm IsDedekindDomain
open AutomorphicRepresentation (rt finiteAdelicInclusion)
open RamanujanSelberg (G Pl KO hecke capelli emb finitePlaceEmbedding)
open KTypes (Space Fixed LocalGL localRep)
open JointCenter Transport Smooth
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

local instance (v : Pl ℚ) : CompactSpace (v.adicCompletionIntegers ℚ) := by
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let _ : Algebra ℤ ↥(v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toHomeomorph.symm.compactSpace

theorem heckePair (v : Pl ℚ) : (KO v n).IsHeckePair := by
  apply Subgroup.isHeckePair_of_relIndex
  intro g
  let K := KO v n
  have : Finite (MulAction.orbit K (QuotientGroup.mk g : LocalGL n v ⧸ K)) :=
    (finiteOrbit v g).to_subtype
  have : Finite (K ⧸ MulAction.stabilizer K (QuotientGroup.mk g : LocalGL n v ⧸ K)) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer K _)
  rw [Subgroup.IsHeckePair.stabilizer_eq] at this
  exact Subgroup.index_ne_zero_of_finite

theorem operator (v : Pl ℚ) (g : LocalGL n v)
    (f : (localRep v).subgroupInvariants (KO v n)) :
    ((localRep v).heckeOperator (KO v n) (heckePair v) g f).val = heckeLinear v g f.val := by
  change ∑ x ∈ ((heckePair v).finite_image_mk g).toFinset, Representation.translateOn f x =
    hecke v g f.val
  rw [hecke_sum]
  apply Finset.sum_congr
  · ext
    simp only [Set.Finite.mem_toFinset,Subgroup.IsHeckePair.image_mk_eq_orbit]
  intro x _
  conv => lhs; rw [← QuotientGroup.out_eq' x, Representation.translateOn_mk]
  rfl

theorem local_comm (v : Pl ℚ) (a b : LocalGL n v) {φ : Space n} (hp : Fixed v φ) :
    heckeLinear v a (heckeLinear v b φ) = heckeLinear v b (heckeLinear v a φ) := by
  let x : (localRep v).subgroupInvariants (KO v n) :=
    ⟨φ,Representation.mem_subgroupInvariants.mpr hp⟩
  have h := congrArg Subtype.val (Gelfand.integral_hecke_comm
    (R := ↥(v.adicCompletionIntegers ℚ)) (localRep v) (heckePair v) a b x)
  change ((localRep v).heckeOperator (KO v n) (heckePair v) a
    ((localRep v).heckeOperator (KO v n) (heckePair v) b x)).val =
    ((localRep v).heckeOperator (KO v n) (heckePair v) b
    ((localRep v).heckeOperator (KO v n) (heckePair v) a x)).val at h
  simp only [operator] at h
  exact h

theorem comm (v w : Pl ℚ) (a : LocalGL n v) (b : LocalGL n w)
    {φ : Space n} (hp : Fixed v φ) :
    heckeLinear v a (heckeLinear w b φ) = heckeLinear w b (heckeLinear v a φ) := by
  by_cases h : v = w
  · subst w; exact local_comm _ _ _ hp
  change hecke v a (hecke w b φ) = hecke w b (hecke v a φ)
  simp only [hecke_sum]
  simp only [show ∀ g : G ℚ n, ∀ f : Space n, rt g f = KTypes.right g f from fun _ _ => rfl,map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have ha : KTypes.coord w (emb (singleEntry v) y.out) = 1 := by
    rw [KTypes.coord_one,Function.update_of_ne (Ne.symm h)]
  have e := KTypes.commutes_away w _ ha x.out
  funext g
  change φ (g * finitePlaceEmbedding v y.out * finitePlaceEmbedding w x.out) =
    φ (g * finitePlaceEmbedding w x.out * finitePlaceEmbedding v y.out)
  rw [mul_assoc,mul_assoc,← singleEmb,← singleEmb,← map_mul,← map_mul,e]

def central (n : ℕ) (t : ℂ) : Module.End ℂ (Space n) :=
  (ev (groupEquiv n)).comp ((Algebra.lsmul ℂ ℂ (Slices n) (CentralOrbit.gen n t)).comp
    (ev (groupEquiv n)).leftInverse)

theorem action (t : ℂ) (Y : Slices n) :
    central n t (ev (groupEquiv n) Y) = ev (groupEquiv n) (CentralOrbit.gen n t • Y) := by
  simp only [central,LinearMap.comp_apply,
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (ev_inj _))]
  rfl

theorem real (t : ℂ) (Y : Slices n) :
    central n t (ev (groupEquiv n) Y) = capelli (arch n) t (ev (groupEquiv n) Y) :=
  (action t Y).trans (capelli_action t Y).symm

theorem central_comm (t u : ℂ) (Y : Slices n) :
    central n t (central n u (ev (groupEquiv n) Y)) =
      central n u (central n t (ev (groupEquiv n) Y)) := by
  simp only [action]
  rw [← mul_smul,← mul_smul,mul_comm]

lemma translate_eval (x : G ℚ n) (Y : Slices n) :
    rt x (ev (groupEquiv n) Y) = ev (groupEquiv n) (JointCenter.translate Y (groupEquiv n x)) := by
  funext g
  change flatten n Y (groupEquiv n (g * x)) = _
  rw [map_mul]
  rfl

theorem mixed_comm (t : ℂ) (v : Pl ℚ) (a : LocalGL n v) (Y : Slices n) :
    central n t (heckeLinear v a (ev (groupEquiv n) Y)) =
      heckeLinear v a (central n t (ev (groupEquiv n) Y)) := by
  rw [action]
  change central n t (hecke v a _) = hecke v a _
  rw [hecke_sum,hecke_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [translate_eval,translate_eval,action,Smooth.translate_central]

end GlnChallenge.Draft.Rational.Operators
end
#print axioms GlnChallenge.Draft.Rational.Operators.comm
#print axioms GlnChallenge.Draft.Rational.Operators.mixed_comm
