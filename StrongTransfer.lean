import Challenge

/-!
# A simultaneous finite and archimedean symmetric-power lift

The three hypotheses of `strong` below are clauses in the gln specification.
The output is one isobaric sum at all places. A comparison with the FC
space of eigenforms is a separate question.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open scoped Classical

noncomputable section
namespace GlnChallenge.Draft
open NumberField Matrix Filter
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob satI)
open MainClauses.ArithmeticGeometry.FunctorialOperations

/-- Restrict the archimedean parameter to the complex multiplicative group.
On the universal cover, the exponents in its characters are of the form
νᵢ z + βᵢ conjugate(z). We record the first list with multiplicities. -/
def ArchMatch {k : Fld} [NumberField k] {m : ℕ} (A : Isob k)
    (w : InfinitePlace k) (ν : Fin m → ℂ) : Prop :=
  ∃ (l : ℂˣ →* GL (Fin m) ℂ) (β : Fin m → ℂ), IsLocalReciprocityComplex A w l ∧
    ∀ z : ℂ, (l (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))).val.charpoly.roots =
      Finset.univ.val.map fun i => Complex.exp (ν i * z + β i * star z)

/-- Symmetric power on general isobaric sums, including nonunitary inputs.
The same Y works for both conclusions. Finite eigenvalues are in analytic
normalization, and the archimedean conclusion transfers sums of exponents. -/
def StrongTransfer : Prop :=
  ∀ (k : Fld) [NumberField k] (m j : ℕ) (A : Isob k), AutomorphicTensorProduct.rank A = m →
    ∃ Y : Isob k, AutomorphicTensorProduct.rank Y = (m + j - 1).choose j ∧
      (∀ᶠ v in cofinite, ∀ (g : GL (Fin m) ℂ) (α : Fin m → ℂ),
        g.val.charpoly.roots = satI A v → g.val.charpoly.roots = Finset.univ.val.map α →
        satI Y v = (Finset.univ : Finset (Sym (Fin m) j)).val.map
          fun t => (t.val.map α).prod) ∧
      ∀ w (ν : Fin m → ℂ), ArchMatch A w ν →
        ∃ ν' : Fin ((m + j - 1).choose j) → ℂ, ArchMatch Y w ν' ∧
          Finset.univ.val.map ν' = (Finset.univ : Finset (Sym (Fin m) j)).val.map
            fun t => (t.val.map ν).sum

private theorem reindexRoots {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (F : κ → ℂ) :
    Finset.univ.val.map (fun i => F (e i)) = Finset.univ.val.map F := by
  change Finset.univ.val.map (F ∘ e.toEmbedding) = _
  rw [← Multiset.map_map, ← Finset.map_val, Finset.univ_map_equiv_to_embedding]

private theorem productExponents {m : ℕ} (ν β : Fin m → ℂ) (z : ℂ)
    (s : Multiset (Fin m)) :
    (s.map (fun i => Complex.exp (ν i * z + β i * star z))).prod =
      Complex.exp ((s.map ν).sum * z + (s.map β).sum * star z) := by
  have h := Complex.exp_multiset_sum (s.map fun i => ν i * z + β i * star z)
  rw [Multiset.map_map, Multiset.sum_map_add,
    Multiset.sum_map_mul_right, Multiset.sum_map_mul_right] at h
  exact h.symm

/-- Apply the same global lift to a finite representative and to every
value of the restricted archimedean representation. -/
theorem strong (H : AlgebraicLifts) (E : Examples) (B : Eigenvalues) : StrongTransfer := by
  intro k _ m j A hA
  have hr : ∃ r : GL (Fin m) ℂ →* GL (Fin ((m + j - 1).choose j)) ℂ,
      IsSymmetricPower j r ∧ IsAlgebraic r := by
    rw [← Nat.multichoose_eq]
    have ex := (E m j).1
    obtain ⟨r, hr⟩ := ex.1
    exact ⟨r, hr, (ex.2 _ _ hr).2.1⟩
  obtain ⟨r, hr, halg⟩ := hr
  obtain ⟨_, _, _, ⟨Y, hY, _⟩, laws⟩ := H k m _ r A halg hA
  refine ⟨Y, ((laws Y).2 hY).1, ?_, ?_⟩
  · filter_upwards [(laws Y).1.mp hY] with v hv
    intro g α hsat hα
    exact (hv g hsat).symm.trans ((B m _ j r g α hα).1 hr)
  intro w ν hm
  obtain ⟨l, β, hl, hroots⟩ := hm
  let e : Fin ((m + j - 1).choose j) ≃ Sym (Fin m) j :=
    Fintype.equivOfCardEq (by rw [Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_fin])
  let wt (a : Fin m → ℂ) (t : Sym (Fin m) j) := (t.val.map a).sum
  refine ⟨fun i => wt ν (e i), ⟨r.comp l, fun i => wt β (e i), hY.complex w l hl, ?_⟩,
    reindexRoots e (wt ν)⟩
  intro z
  refine ((B m _ j r _ _ (hroots z)).1 hr).trans ?_
  refine Eq.trans ?_ (reindexRoots e (fun t =>
    Complex.exp (wt ν t * z + wt β t * star z))).symm
  exact Multiset.map_congr rfl fun t _ => productExponents ν β z t.val

#print axioms StrongTransfer
#print axioms strong

-- Wrapper using the type of the original result as a hypothesis.
theorem strongFromOriginal (f : type_of% Results.functoriality_all_representations) :
    StrongTransfer := by
  have ops := f.2.1.1
  exact strong ops.2.1.2.2.2.2.1 ops.2.1.2.2.2.1 ops.2.2.2.1

#print axioms strongFromOriginal

end GlnChallenge.Draft
end
