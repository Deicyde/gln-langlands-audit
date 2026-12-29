import RationalOutput
import SplitGL
import FiniteAdeles

/-!
# Explicit rational coordinates

The adelic group in gln is GL over the full adele ring. The draft uses
a product of GL over the finite adeles of ℤ and real GL. We identify
both, including their distinguished local embeddings and Hecke cosets.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix Matrix.GeneralLinearGroup IsDedekindDomain
open RamanujanSelberg (G Pl Ad KO Unif blockScalarDiagonal finitePlaceEmbedding
  infinitePlaceEmbedding emb)
open AutomorphicRepresentation (finiteAdelicInclusion)
open JointCenter (Points)
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

def groupEquiv (n : ℕ) : G ℚ n ≃* Points n :=
  ((splitGL (InfiniteAdeleRing ℚ) 𝔸ᶠ[𝓞 ℚ, ℚ] n).trans
    ((matrixEquiv infty n).prodCongr (matrixEquiv finEquiv n))).trans MulEquiv.prodComm

def arch (n : ℕ) : GL (Fin n) ℝ →* G ℚ n :=
  infinitePlaceEmbedding default
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)

theorem arch_map (g : GL (Fin n) ℝ) : groupEquiv n (arch n g) = (1, g) := by
  let r := InfinitePlace.Completion.ringEquivRealOfIsReal
    (v := (default : InfinitePlace ℚ)) Rat.isReal_infinitePlace
  apply Prod.ext <;> apply Units.ext <;> apply Matrix.ext <;> intro i j
  · change finEquiv (((1 : Matrix (Fin n) (Fin n) (Ad ℚ)) i j).2 + 0) =
      (1 : Matrix (Fin n) (Fin n) 𝔸ᶠ[ℤ, ℚ]) i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · change r (((1 : Matrix (Fin n) (Fin n) (Ad ℚ)) i j).1 default +
      Pi.single (M := fun w : InfinitePlace ℚ => w.Completion) default
        (r.symm ((g.val - 1) i j)) default) = g.val i j
    rw [Pi.single_eq_same, map_add, RingEquiv.apply_symm_apply, Matrix.sub_apply]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · change r 1 + _ = _
      rw [map_one, add_sub_cancel]
    · rfl

private theorem finite_entry (M : GL (Fin n) 𝔸ᶠ[𝓞 ℚ, ℚ]) (i j : Fin n) :
    (finiteAdelicInclusion M).val i j =
      ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ)) i j, M.val i j) := by
  change (1 + (M.val - 1).map (fun x => ((0 : InfiniteAdeleRing ℚ), x))) i j = _
  rw [Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply]
  apply Prod.ext <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem finite_inclusion (M : GL (Fin n) 𝔸ᶠ[𝓞 ℚ, ℚ]) :
    groupEquiv n (finiteAdelicInclusion M) = (matrixEquiv finEquiv n M, 1) := by
  apply Prod.ext <;> apply Units.ext <;> apply Matrix.ext <;> intro i j
  · change finEquiv ((finiteAdelicInclusion M).val i j).2 = finEquiv (M.val i j)
    rw [finite_entry]
  · change infty ((finiteAdelicInclusion M).val i j).1 = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [finite_entry]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
  [TopologicalSpace A] [TopologicalSpace B]

private theorem inverse_entry (e : A ≃A[ℚ] B) (g : GL (Fin n) A) (i j : Fin n) :
    e.symm ((GeneralLinearGroup.map e.toAlgEquiv.toRingEquiv.toRingHom g).val i j) =
      g.val i j := e.symm_apply_apply _

private theorem local_entry (e : A ≃A[ℚ] B) (g : GL (Fin n) B) (i j : Fin n) :
    e.symm (g.val i j) = (matrixEquiv e.symm.toAlgEquiv.toRingEquiv n g).val i j := rfl

end

private theorem gln_self (p : Nat.Primes) (g : GL (Fin n) (FieldAt p)) (i j : Fin n) :
    project (𝓞 ℚ) p ((emb (singleEntry (rationalPlace p)) g).val i j) =
      (localIso p n g).val i j := by
  have he := singleCoord (rationalPlace p) g (rationalPlace p) i j
  rw [Function.update_self] at he
  have h := congrArg (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm he.symm
  exact h.trans (local_entry (Padic.adicCompletionEquiv (𝓞 ℚ) p) g i j)

private theorem gln_other {u p : Nat.Primes} (hu : u ≠ p)
    (g : GL (Fin n) (FieldAt p)) (i j : Fin n) :
    project (𝓞 ℚ) u ((emb (singleEntry (rationalPlace p)) g).val i j) =
      (1 : Matrix (Fin n) (Fin n) ℚ_[u]) i j := by
  have he := singleCoord (rationalPlace p) g (rationalPlace u) i j
  rw [Function.update_of_ne (rationalPlace.injective.ne hu)] at he
  refine (congrArg (Padic.adicCompletionEquiv (𝓞 ℚ) u).symm he.symm).trans ?_
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem fc_self (p : Nat.Primes) (g : GL (Fin n) ℚ_[p]) (i j : Fin n) :
    project ℤ p ((padicToFiniteAdeles p g).val i j) = g.val i j := by
  change (Padic.adicCompletionEquiv ℤ p).symm
      ((FiniteAdeleRing.localMatrix (placeOfPrime p)
        (GeneralLinearGroup.map (Padic.adicCompletionEquiv ℤ p).toAlgEquiv.toRingEquiv.toRingHom
          g).val i j) (placeOfPrime p)) = _
  rw [FiniteAdeleRing.localMatrix_apply_self]
  exact inverse_entry (Padic.adicCompletionEquiv ℤ p) g i j

private theorem fc_other {u p : Nat.Primes} (hu : u ≠ p)
    (g : GL (Fin n) ℚ_[p]) (i j : Fin n) :
    project ℤ u ((padicToFiniteAdeles p g).val i j) =
      (1 : Matrix (Fin n) (Fin n) ℚ_[u]) i j := by
  have hh : placeOfPrime u ≠ placeOfPrime p :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm.injective.ne hu
  change (Padic.adicCompletionEquiv ℤ u).symm
      ((FiniteAdeleRing.localMatrix (placeOfPrime p)
        (GeneralLinearGroup.map (Padic.adicCompletionEquiv ℤ p).toAlgEquiv.toRingEquiv.toRingHom
          g).val i j) (placeOfPrime u)) = _
  rw [FiniteAdeleRing.localMatrix_apply_of_ne hh]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem projected (p u : Nat.Primes) (g : GL (Fin n) (FieldAt p)) (i j : Fin n) :
    project (𝓞 ℚ) u ((emb (singleEntry (rationalPlace p)) g).val i j) =
      project ℤ u ((padicToFiniteAdeles p (localIso p n g)).val i j) := by
  by_cases hu : u = p
  · subst u
    exact (gln_self p g i j).trans (fc_self p _ i j).symm
  · exact (gln_other hu g i j).trans (fc_other hu _ i j).symm

theorem finite_map (p : Nat.Primes) (g : GL (Fin n) (FieldAt p)) :
    groupEquiv n (finitePlaceEmbedding (rationalPlace p) g) =
      (padicToFiniteAdeles p (localIso p n g), 1) := by
  rw [← singleEmb, finite_inclusion]
  refine Prod.ext (Units.ext (Matrix.ext fun i j => separate ℤ fun u => ?_)) rfl
  exact (toInt_spec _ u).trans (projected p u g i j)

private theorem diagonal_coset (n : ℕ) (p : Nat.Primes) (t : (FieldAt p)ˣ)
    (ht : Unif (rationalPlace p) t) (i : ℕ) :
    (QuotientGroup.mk (localIso p n (blockScalarDiagonal i t)) :
      GL (Fin n) ℚ_[p] ⧸ integralSubgroup (Fin n) ℤ_[p] ℚ_[p]) =
      QuotientGroup.mk (diagOn (padicUnit p) (initSeg n i)) := by
  let u : (FieldAt p)ˣ := Units.mk0 (p.val : FieldAt p) (by
    intro h
    have he := uniformizer p
    rw [h, map_zero] at he
    exact WithZero.exp_ne_zero he.symm)
  have hu : Unif (rationalPlace p) u := uniformizer p
  have eq := sameCoset (n := n) (rationalPlace p) i ht hu
  rw [← diagonal p n i (blockScalarDiagonal i u) rfl]
  apply QuotientGroup.eq.mpr
  rw [← map_inv, ← map_mul]
  exact (compact p n _).mp (QuotientGroup.eq.mp eq)

def coordinates (n : ℕ) : Coordinates n where
  e := groupEquiv n
  j := arch n
  real := arch_map
  chart p := ⟨localIso p n, compact p n, finite_map p⟩
  size p := congrArg Nat.cast (size p)
  diagonal p t ht i _ := diagonal_coset n p t ht i

variable {k : CharactersWithLocalConditions.Fld} [NumberField k]

/-- The only remaining hypotheses concern regularity, weak support,
finiteness before quotienting, and the local dictionary. -/
theorem corrected (σ : k ≃+* ℚ) (w : InfinitePlace k)
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (reg : Regular coordinates) (supp : WeakSupport σ w arch)
    (win : FiniteWindows coordinates) (loc : LocalAgreement σ w coordinates) :
    Corrected :=
  correctedViaSubquotients σ w words transfer coordinates reg supp win loc

/-- Choose the bottom intermediate field as the copy of ℚ inside gln. -/
abbrev base : CharactersWithLocalConditions.Fld := ⊥

def baseEquiv : base ≃+* ℚ :=
  (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).toRingEquiv

local instance : NumberField (↥base) where
  to_charZero := inferInstance
  to_finiteDimensional :=
    (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm.toLinearEquiv.finiteDimensional

def realPlace : InfinitePlace base :=
  InfinitePlace.mk ((algebraMap ℚ ℂ).comp baseEquiv.toRingHom)

/-- No arbitrary indexing of places or choice of a model of ℚ remains. -/
theorem correctedOverRat
    (words : type_of% Results.words)
    (transfer : type_of% Results.functoriality_all_representations)
    (reg : Regular coordinates) (supp : WeakSupport baseEquiv realPlace arch)
    (win : FiniteWindows coordinates) (loc : LocalAgreement baseEquiv realPlace coordinates) :
    Corrected :=
  corrected baseEquiv realPlace words transfer reg supp win loc

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.coordinates
#print axioms GlnChallenge.Draft.Rational.corrected
#print axioms GlnChallenge.Draft.Rational.correctedOverRat
