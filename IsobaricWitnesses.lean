import StrongTransfer

/-!
# Adelic witnesses for isobaric sums

The dictionary and factorisation clauses of gln give an irreducible subquotient
of functions with the required parameters. We extract a pure tensor whose image
is a nonzero automorphic function and whose class survives in that subquotient.
The action identities in `IsProduct` are modulo the lower subspace.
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
open MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentation (Rep Fam IsAut)
open MainClauses.ArithmeticGeometry.FlathDecomposition (Components restricted)
open PiTensorProduct (tprod)

variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F]

/-- The same family matches the isobaric sum, the global representation,
and all its local factors. A representative of a nonzero pure tensor in
the subquotient is a genuine function on the adelic group. -/
def HasProductModel (σ : k ≃+* F) (A : Isob k) : Prop :=
  ∃ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec ∧
    ∃ (ψ : Fam F (AutomorphicTensorProduct.rank A))
      (π : Rep F (AutomorphicTensorProduct.rank A))
      (c : Components F (AutomorphicTensorProduct.rank A)),
      Model.Has σ ψ A ∧ π.Rec rec ψ ∧ π.Admissible ∧
      c.HasLocalComponents π ∧ c.Rec rec ψ ∧
      ∃ e T, c.Spherical e ∧ c.IsProduct π e T ∧
        ∃ y, (∀ᶠ p in cofinite, y p = e p) ∧ T (tprod ℂ y) ∈ π.V ∧
          T (tprod ℂ y) ∉ π.W ∧ T (tprod ℂ y) ≠ 0 ∧ IsAut (T (tprod ℂ y))

private theorem repOfFamily {n : ℕ} {rec : LocalCorrespondence.Rec} {ψ : Fam F n}
    (h : Model.Isobaric rec ψ .univ) : ∃ π : Rep F n, π.Rec rec ψ := by
  obtain ⟨_, _, _, _, eq, π, _, _, _, _, hπ⟩ := h
  subst n
  exact ⟨π, hπ⟩

/-- If every pure tensor landed in the lower submodule, the entire restricted
tensor product would land there, contradicting strictness of the subquotient. -/
private theorem pureTensor {n : ℕ} {π : Rep F n} {c : Components F n} {e T}
    (h : c.IsProduct π e T) :
    ∃ y, (∀ᶠ p in cofinite, y p = e p) ∧ T (tprod ℂ y) ∈ π.V ∧
      T (tprod ℂ y) ∉ π.W ∧ T (tprod ℂ y) ≠ 0 ∧ IsAut (T (tprod ℂ y)) := by
  have hw : ¬ (restricted e).map T ≤ π.W := by
    intro he
    exact π.irr.2.2.1.ne ((sup_eq_right.mpr he).symm.trans h.onto)
  have hgen : ∃ y, (∀ᶠ p in cofinite, y p = e p) ∧ T (tprod ℂ y) ∉ π.W := by
    by_contra! he
    apply hw
    rw [Submodule.map_le_iff_le_comap, restricted, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact he y hy
  obtain ⟨y, hy, hn⟩ := hgen
  have hv : T (tprod ℂ y) ∈ π.V := by
    rw [← h.onto]
    apply Submodule.mem_sup_left
    exact ⟨_, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨y, hy, hv, hn, fun hz => hn (hz.symm ▸ π.W.zero_mem), π.aut _ hv⟩

/-- The words clause alone supplies the adelic product model. -/
theorem productModel (h : type_of% Results.words) (σ : k ≃+* F) (A : Isob k) :
    HasProductModel σ A := by
  obtain ⟨a, ε, rec, hrec⟩ := h.2.1.2.2.1
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hrec k F σ).1
  obtain ⟨ψ, hψ⟩ := forms.exist A
  obtain ⟨π, hπ⟩ := repOfFamily ((forms.isobaric _ ψ).2.1.mpr ⟨A, hψ⟩)
  have flath := h.2.2.2.2.2.2.1.2 F
  obtain ⟨hadm, ⟨c, hc⟩, hf⟩ := flath.1 _ π
  have hmatch := ((flath.2 a ε rec hrec _ π).2 ψ hπ).2.1 c
  obtain ⟨⟨e, he⟩, ht, _⟩ := (hf c).2 hc
  obtain ⟨T, hT⟩ := ht e he
  exact ⟨a, ε, rec, hrec, ψ, π, c, hψ, hπ, hadm, hc, hmatch.mp hc,
    e, T, he, hT, pureTensor hT⟩

open AutomorphicRepresentationsGL
open BaseChangeAndInduction (pE)
open LocalLanglandsTheory (isobaricInfinityType₂ characterOnComplexUnits)

private theorem finiteData (h : Words.Components) (A : Isob k) :
    ∀ᶠ v in cofinite, AutomorphicTensorProduct.SphI A v ∧
      (satI A v).card = AutomorphicTensorProduct.rank A ∧ (0 : ℂ) ∉ satI A v := by
  induction A using Multiset.induction_on with
  | empty =>
    exact .of_forall fun _ => by simp [AutomorphicTensorProduct.SphI, satI, AutomorphicTensorProduct.rank]
  | cons π A ih =>
    filter_upwards [h.unramified k π, ih] with v hv hA
    obtain ⟨α, hm⟩ := (h.satake k π v).1.mp hv
    have hs := ((h.satake k π v).2 α hm).1
    obtain ⟨z, _, hz⟩ := hm.2
    have hq : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by
      have hp : Ideal.absNorm v.asIdeal ≠ 0 := by
        simpa only [ne_eq, Ideal.absNorm_eq_zero_iff] using v.ne_bot
      unfold SymplecticTransfer.qv
      exact_mod_cast hp
    have hn : (0 : ℂ) ∉ ms α := by
      intro he
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp he
      exact (Complex.cpow_ne_zero_iff.mpr (.inl hq)) ((hz i).symm.trans hi)
    refine ⟨?_, ?_, ?_⟩
    · intro ρ hρ
      rcases Multiset.mem_cons.mp hρ with rfl | hρ
      · exact hv
      · exact hA.1 _ hρ
    · rw [satI, Multiset.cons_bind, hs, Multiset.card_add]
      change (ms α).card + (satI A v).card = _
      rw [hA.2.1]
      simp [ms, AutomorphicTensorProduct.rank]
    · intro he
      rw [satI, Multiset.cons_bind, hs, Multiset.mem_add] at he
      exact he.elim hn hA.2.2

/-- At almost all places all local factors are spherical and their combined
Satake multiset has full rank and consists of nonzero numbers. -/
theorem finiteWitness (h : type_of% Results.words) (A : Isob k) :
    ∀ᶠ v in cofinite, AutomorphicTensorProduct.SphI A v ∧
      (satI A v).card = AutomorphicTensorProduct.rank A ∧ (0 : ℂ) ∉ satI A v :=
  finiteData h.1.2.2.2.2.1 A

private theorem realCard {n : ℕ} (β : SymplecticTransfer.Blocks n)
    (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ)
    (h : ∀ i, Fintype.card (β.B i) = (a i).1.dim) :
    (restrictRealParameterToComplex (Finset.univ.val.map a)).card = n := by
  rw [restrictRealParameterToComplex, Multiset.card_bind, Multiset.map_map]
  have hdim := Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk)
  rw [Fintype.card_sigma, Fintype.card_fin] at hdim
  refine Eq.trans ?_ hdim
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun i _ => ?_
  change _ = Fintype.card (β.B i)
  rw [h i]
  simp only [Function.comp_apply]
  cases (a i).1 <;> simp [SymmetricPowerDeduction.RI.dim]

private theorem archCard (h : Words.Components) (A : Isob k) (τ : k →+* ℂ) :
    (pE A τ).card = AutomorphicTensorProduct.rank A := by
  rw [pE, Multiset.card_bind, AutomorphicTensorProduct.rank]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun π _ => ?_
  have hπ := h.infinite k π.rk π.f
  simp only [Function.comp_apply, Cusp.parameterAtEmbedding]
  split
  next hr =>
    obtain ⟨β, a, _, ha, _, hpar, _⟩ := ((hπ.1 ⟨_, hr⟩).1 _).mpr rfl
    rw [hpar]
    exact realCard β a ha
  next hr =>
    obtain ⟨a, _, hpar, _⟩ :=
      ((hπ.2 ⟨_, InfinitePlace.not_isReal_iff_isComplex.mp hr⟩).1 _).mpr rfl
    split <;> rw [hpar] <;> simp

theorem archType (A : Isob k) (τ : k →+* ℂ) :
    pz (pE A τ) = isobaricInfinityType₂ A τ := by
  rw [pz, pE, Multiset.map_bind, isobaricInfinityType₂]
  refine Multiset.bind_congr fun π _ => ?_
  unfold Cusp.parameterAtEmbedding Cusp.inf
  split
  · rfl
  · split
    · rfl
    · rw [Multiset.map_map, antiholomorphicExponents]
      exact Multiset.map_congr rfl (fun _ _ => by simp [sub_eq_add_neg, neg_div])

theorem ch_exp (m : ℤ) (u z : ℂ) :
    chC m u (Complex.exp z) =
    Complex.exp ((u + (m : ℂ) / 2) * z + (u - (m : ℂ) / 2) * star z) := by
  rw [chC, Complex.norm_exp, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp,
    Complex.ofReal_exp, ← Complex.exp_sub, ← Complex.exp_int_mul, ← Complex.exp_add]
  have hs : star z = 2 * (z.re : ℂ) - z := by
    apply eq_sub_of_add_eq'
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using! Complex.add_conj z
  rw [hs]
  congr 1
  ring

private theorem ch_mul (m : ℤ) (u : ℂ) (x y : ℂˣ) :
    chC m u ↑(x * y) = chC m u x * chC m u y := by
  rw [Units.val_mul, ← Complex.exp_log x.ne_zero, ← Complex.exp_log y.ne_zero,
    ← Complex.exp_add, ch_exp, ch_exp, ch_exp, ← Complex.exp_add, star_add]
  congr 1
  ring

private def diagRepresentation {n : ℕ} (a : Fin n → ℤ × ℂ) : ℂˣ →* GL (Fin n) ℂ :=
  let f : ℂˣ →* (Fin n → ℂ) := {
    toFun := fun t i => chC (a i).1 (a i).2 t
    map_one' := by ext i; simp [chC]
    map_mul' := fun x y => funext fun _ => ch_mul _ _ x y }
  let d := (Matrix.diagonalRingHom (Fin n) ℂ).toMonoidHom.comp f
  { toFun := fun u => ⟨d u, d u⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩
    map_one' := Units.ext d.map_one
    map_mul' := fun x y => Units.ext (d.map_mul x y) }

private theorem enumerate {X : Type} (s : Multiset X) (n : ℕ) (hc : s.card = n) :
    ∃ a : Fin n → X, Finset.univ.val.map a = s := by
  have hl : s.toList.length = n := by simpa only [Multiset.length_toList] using hc
  rw [← hl]
  exact ⟨s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩

/-- The archimedean trace character has an explicit diagonal representation.
Its first exponents are precisely the given isobaric infinity type. -/
theorem archWitnessOfCard (A : Isob k) (w : InfinitePlace k) (m : ℕ)
    (hc : (pE A w.embedding).card = m) :
    ∃ ν : Fin m → ℂ, ArchMatch A w ν ∧
      Finset.univ.val.map ν = isobaricInfinityType₂ A w.embedding := by
  obtain ⟨a, ha⟩ := enumerate _ _ hc
  refine ⟨fun i => (a i).2 + ((a i).1 : ℂ) / 2,
    ⟨diagRepresentation a, fun i => (a i).2 - ((a i).1 : ℂ) / 2, ?_, ?_⟩, ?_⟩
  · intro u
    change (Matrix.diagonal fun i => chC (a i).1 (a i).2 u).trace = _
    rw [Matrix.trace_diagonal, characterOnComplexUnits, ← ha, Multiset.map_map]
    rfl
  · intro z
    change (Matrix.diagonal fun i => chC (a i).1 (a i).2 (Complex.exp z)).charpoly.roots = _
    simp only [ch_exp, Matrix.charpoly_diagonal]
    have e := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i => Complex.exp (((a i).2 + ((a i).1 : ℂ) / 2) * z +
          ((a i).2 - ((a i).1 : ℂ) / 2) * star z))
    rw [Multiset.map_map] at e
    exact e
  · rw [← archType, ← ha, pz, Multiset.map_map]
    rfl

/-- The archimedean witness has full rank by the local parameter clause. -/
theorem archWitness (h : type_of% Results.words) (A : Isob k) (w : InfinitePlace k) :
    ∃ ν : Fin (AutomorphicTensorProduct.rank A) → ℂ, ArchMatch A w ν ∧
      Finset.univ.val.map ν = isobaricInfinityType₂ A w.embedding := by
  exact archWitnessOfCard A w _ (archCard h.1.2.2.2.2.1 A w.embedding)

#print axioms HasProductModel
#print axioms productModel
#print axioms finiteWitness
#print axioms archWitness

end GlnChallenge.Draft
end
