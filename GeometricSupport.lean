import Obligations

/-!
# Near support for geometric families

An isobaric family may be changed by local isomorphisms before comparison.
For the possibly nonsemisimple Galois representations in the challenge,
the two global parameter families in the automorphy statement agree away
from finitely many places. We prove this by changing one family at good
places and applying uniqueness of the Weil–Deligne semisimplification.
-/

noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField Filter Matrix
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Rep Fam Formal)
open LocalCorrespondence (WD LF lf)
open RamanujanSelberg (Pl)
open MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.Model (Geometric Isobaric Matching)
open ArchimedeanLanglandsParameter (IsOrderedWeightBasis)
open SectionsAndComplements.Close
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {k : Fld} [NumberField k] (σ : k ≃+* ℚ)
variable {x : LF} {D U V : WD x n}

private theorem isoSelf (A : WD x n) : A.Iso A :=
  ⟨1, by simp, fun _ => by simp⟩

private theorem isoThrough (hu : D.Iso U) (hv : D.Iso V) : U.Iso V := by
  obtain ⟨a, ha, h⟩ := hu
  obtain ⟨b, hb, h'⟩ := hv
  have e (A B C : Matrix (Fin n) (Fin n) ℂ) (h₁ : B * a.val = a.val * A)
      (h₂ : C * b.val = b.val * A) : C * (b * a⁻¹).val = (b * a⁻¹).val * B := by
    apply a.isUnit.isRegular.right
    change C * (b * a⁻¹).val * a.val = (b * a⁻¹).val * B * a.val
    have he : (b * a⁻¹).val * a.val = b.val := by
      rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
    rw [Matrix.mul_assoc, he, h₂, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, he]
  exact ⟨_, e _ _ _ ha hb, fun w => e _ _ _ (h w) (h' w)⟩

def Supported (rec : LocalCorrespondence.Rec) (ψ : Fam ℚ n) : Prop :=
  ∃ χ : Fam ℚ n, Formal rec χ .univ ∧ (∀ᶠ v in cofinite, ψ.fin v = χ.fin v) ∧
    Nonempty ((χ.inf (algebraMap ℚ ℂ)).Equiv (ψ.inf (algebraMap ℚ ℂ)))

theorem Supported.weights {rec} {ψ : Fam ℚ n} (hs : Supported rec ψ)
    {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {l : Fin n → ℤ} {u : Fin n → ℂ}
    (hb : IsOrderedWeightBasis (ψ.inf (algebraMap ℚ ℂ)) b l u) :
    ∃ χ : Fam ℚ n, Formal rec χ .univ ∧ (∀ᶠ v in cofinite, ψ.fin v = χ.fin v) ∧
      ∃ b' : Module.Basis (Fin n) ℂ (Fin n → ℂ),
        IsOrderedWeightBasis (χ.inf (algebraMap ℚ ℂ)) b' l u := by
  obtain ⟨χ, hf, he, ⟨e⟩⟩ := hs
  let f := e.symm
  refine ⟨χ, hf, he, b.map f.toLinearEquiv, ?_, hb.2⟩
  intro x z i hx
  simp only [Module.Basis.map_apply]
  have h := DFunLike.congr_fun (f.toIntertwiningMap.isIntertwining' x) (b i)
  change f.toLinearEquiv (ψ.inf (algebraMap ℚ ℂ) x (b i)) =
    χ.inf (algebraMap ℚ ℂ) x (f.toLinearEquiv (b i)) at h
  rw [hb.1 x z i hx, map_smul] at h
  exact h.symm

include σ in
theorem supported_of_near_iso (h : type_of% Results.words)
    (a ε rec) (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {ψ χ : Fam ℚ n} (hi : Isobaric rec χ .univ)
    (he : ∀ᶠ v in cofinite, (χ.fin v).Iso (ψ.fin v))
    (ha : Nonempty ((χ.inf (algebraMap ℚ ℂ)).Equiv (ψ.inf (algebraMap ℚ ℂ)))) :
    Supported rec ψ := by
  have forms : Model.Forms rec σ := (h.2.2.2.2.1 a ε rec hr k ℚ σ).1
  let χ' : Fam ℚ n := ⟨fun v => if (χ.fin v).Iso (ψ.fin v) then ψ.fin v else χ.fin v, χ.inf⟩
  have hχ : χ.Iso χ' := by
    refine ⟨fun v => ?_, fun _ => ⟨Representation.Equiv.refl _⟩⟩
    change (χ.fin v).Iso (if _ then _ else _)
    split
    · assumption
    · exact isoSelf _
  obtain ⟨A, hm⟩ := (forms.isobaric n χ).2.1.mp hi
  have hm' := ((forms.unique n χ A hm).2.1 χ').mpr hχ
  refine ⟨χ', ((forms.isobaric n χ').1 .univ).1.mp
    ((forms.isobaric n χ').2.1.mpr ⟨A,hm'⟩), ?_, ha⟩
  filter_upwards [he] with v hv
  exact (ite_eq_left hv).symm

private theorem noMonodromy {E : Type} [Field E] {i : E →+* ℂ}
    {Y : Place.WeilDeligne x E n} (h : Y.Semisimplifies i V) (hv : V.N = 0) :
    Y.N = 0 := by
  obtain ⟨_, _, _, _, _, X, hx, _⟩ := h
  have hz : Y.N.map i = 0 := by
    apply X.isUnit.isRegular.left
    change X.val * Y.N.map i = X.val * 0
    rw [← hx, hv, zero_mul, mul_zero]
  ext a b
  apply i.injective
  simpa using congrArg (fun M => M a b) hz

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
variable {ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin n) (PadicAlgCl ℓ)}

/-- Even without global semisimplicity, the two parameters supplied by
the geometric automorphy clause agree at almost every finite place. -/
theorem geometric_agreement {rec : LocalCorrespondence.Rec} {χ ψ : Fam ℚ n}
    (hm : Matching ι ρ χ) (ha : Gs.IsAutomorphic rec ι ρ χ)
    (hp : Gs.IsFamilyOfRep ι ρ χ ψ) :
    ∀ᶠ v in cofinite, (χ.fin v).Iso (ψ.fin v) := by
  obtain ⟨φ, _, _, hφ, hown, _⟩ := ha.own
  have hψ := (hown ψ).mp hp
  have hf : Gs.IsFamilyOfRep ι ρ χ φ := (hown φ).mpr
    ⟨fun _ => isoSelf _, fun _ => ⟨Representation.Equiv.refl _⟩⟩
  let good := fun v => (φ.fin v).N = 0 ∧ (χ.fin v).N = 0
  let φ' : Fam ℚ n := ⟨fun v => if good v then χ.fin v else φ.fin v, φ.inf⟩
  have hf' : Gs.IsFamilyOfRep ι ρ χ φ' := by
    refine ⟨?_, hf.2⟩
    intro v Y hY
    change Y.Semisimplifies _ (if good v then χ.fin v else φ.fin v)
    split
    · rename_i hg
      apply (ha.monodromy v Y hY).2.1.mpr
      intro m
      rw [hg.2, noMonodromy (hf.1 v Y hY) hg.1]
      by_cases e : m = 0
      · simp [e]
      · simp [zero_pow e]
    · exact hf.1 v Y hY
  have hχ := (hown φ').mp hf'
  obtain ⟨b, hb, _⟩ := hm
  obtain ⟨c, hc, _⟩ := hφ
  filter_upwards [hb, hc] with v hv hv'
  have he : φ'.fin v = χ.fin v := ite_eq_left (show good v from ⟨hv'.1.1, hv.1.1⟩)
  have hi := hχ.1 v
  rw [he] at hi
  exact isoThrough hi (hψ.1 v)

include σ in
theorem geometric_support (h : type_of% Results.words)
    (galois : type_of% Results.galois_to_automorphic)
    (a ε rec) (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {ψ : Fam ℚ n} (hg : Geometric ρ)
    (hp : ∀ χ : Fam ℚ n, Isobaric rec χ .univ → Matching ι ρ χ →
      Gs.IsFamilyOfRep ι ρ χ ψ) : Supported rec ψ := by
  have gl := (galois a ε rec hr ℚ).1
  obtain ⟨χ, hi, _, hu⟩ := (gl.1 ℓ n ι ρ hg).1
  have hm := (hu χ hi).mpr
    ⟨fun _ => isoSelf _, fun _ => ⟨Representation.Equiv.refl _⟩⟩
  have hψ := hp χ hi hm
  exact supported_of_near_iso σ h a ε rec hr hi
    (geometric_agreement hm (gl.2.2 ℓ n ι ρ χ hg hi hm) hψ) (hψ.2 _)

open scoped Quaternion
open ArchimedeanLanglandsParameter (W)
open AutomorphicRepresentationsGL (chC)

/-- Every nonzero complex scalar lies in the archimedean Weil group. -/
private theorem complexElement (τ : ℚ →+* ℂ) (z : ℂˣ) :
    ∃ x : W τ, x.1.val = (z.val : ℍ) := by
  let x : ℍˣ := Units.map Quaternion.ofComplex.toMonoidHom z
  have hx : x.val = (z.val : ℍ) := rfl
  have hc : x ∈ Subgroup.centralizer {y : ℍˣ | ∃ t : ℂ, y.val = t} := by
    rw [Subgroup.mem_centralizer_iff]
    rintro y ⟨t, ht⟩
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, ht, hx, ← Quaternion.coeComplex_mul,
      ← Quaternion.coeComplex_mul, mul_comm]
  refine ⟨⟨x, Subgroup.centralizer_le_normalizer _ hc, ?_⟩, hx⟩
  change x ∈ Subgroup.centralizer {y : ℍˣ | ∃ a : ℚ, y.val = τ a}
  rw [Subgroup.mem_centralizer_iff]
  rintro y ⟨a, ha⟩
  exact Subgroup.mem_centralizer_iff.mp hc y ⟨τ a, ha⟩

private theorem basisTrace (T : Module.End ℂ (Fin n → ℂ))
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (d : Fin n → ℂ)
    (h : ∀ i, T (b i) = d i • b i) :
    LinearMap.trace ℂ _ T = (Finset.univ.val.map d).sum := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  change (∑ i, LinearMap.toMatrix b b T i i) = ∑ i, d i
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply, h, map_smul, b.repr_self]
  simp


/-- The normalization in gln is the negative Hodge–Tate weight. -/
theorem hodgeWeights {χ : Fam ℚ n} {τ : ℚ →+* ℂ}
    {b b' : Module.Basis (Fin n) ℂ (Fin n → ℂ)}
    {l p q : Fin n → ℤ} {u : Fin n → ℂ}
    (ho : IsOrderedWeightBasis (χ.inf τ) b l u)
    (hh : Place.IsHodgeBasis (χ.inf τ) b' p q) :
    (Finset.univ.val.map fun i => u i + (l i : ℂ) / 2) =
      (Finset.univ.val.map p).map fun m => ((-m : ℤ) : ℂ) := by
  have h :
      (Finset.univ.val.map fun i => (u i + (l i : ℂ) / 2, u i - (l i : ℂ) / 2)) =
      (Finset.univ.val.map fun i => (((-p i : ℤ) : ℂ), ((-q i : ℤ) : ℂ))) := by
    apply archPairs_unique
    intro z
    obtain ⟨x, hx⟩ := complexElement τ (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))
    change x.1.val = (Complex.exp z : ℍ) at hx
    rw [Multiset.map_map, Multiset.map_map]
    have hc : star (Complex.exp z) = Complex.exp (star z) := (Complex.exp_conj (x := z)).symm
    refine Eq.trans ?_ (basisTrace (χ.inf τ x) b'
      (fun i => Complex.exp ((-p i : ℤ) * z + (-q i : ℤ) * star z)) ?_)
    · exact (basisTrace (χ.inf τ x) b
        (fun i => Complex.exp ((u i + (l i : ℂ) / 2) * z + (u i - (l i : ℂ) / 2) * star z))
        (fun i => by rw [← ch_exp]; exact ho.1 x _ i hx)).symm
    · intro i
      rw [hh _ _ hx i, hc, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul]
  have e := congrArg (Multiset.map Prod.fst) h
  rw [Multiset.map_map, Multiset.map_map] at e
  rw [Multiset.map_map]
  exact e

private theorem agreement_of_eventually {rec : LocalCorrespondence.Rec} {χ ψ : Fam ℚ n}
    (hm : Matching ι ρ χ) (ha : Gs.IsAutomorphic rec ι ρ χ)
    (hp : ∀ᶠ v in cofinite, ∀ Y, Place.IsWeilDeligneAt ρ v Y →
      Y.Semisimplifies ι.toRingHom (ψ.fin v)) :
    ∀ᶠ v in cofinite, (χ.fin v).Iso (ψ.fin v) := by
  obtain ⟨φ, _, _, _, hown, _⟩ := ha.own
  have hf : Gs.IsFamilyOfRep ι ρ χ φ := (hown φ).mpr
    ⟨fun _ => isoSelf _, fun _ => ⟨Representation.Equiv.refl _⟩⟩
  let good := fun v => ∀ Y, Place.IsWeilDeligneAt ρ v Y → Y.Semisimplifies ι.toRingHom (ψ.fin v)
  let φ' : Fam ℚ n := ⟨fun v => if good v then ψ.fin v else φ.fin v, φ.inf⟩
  have hf' : Gs.IsFamilyOfRep ι ρ χ φ' := by
    refine ⟨?_, hf.2⟩
    intro v Y hY
    change Y.Semisimplifies _ (if good v then ψ.fin v else φ.fin v)
    split
    · rename_i hg
      exact hg Y hY
    · exact hf.1 v Y hY
  filter_upwards [hp, geometric_agreement hm ha hf'] with v hv hi
  have e : φ'.fin v = ψ.fin v := ite_eq_left (show good v from hv)
  rwa [e] at hi

/-- A sufficient condition expressed solely in terms of a geometric
Galois representation and its finite and Hodge–Tate realizations.
No automorphic representation or isobaric family is part of the data. -/
def GeometricDatum (ψ : Fam ℚ n) (s : Multiset ℂ) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (ι : PadicAlgCl ℓ ≃+* ℂ)
    (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin n) (PadicAlgCl ℓ)),
    Geometric ρ ∧
    (∀ᶠ v in cofinite, ∀ Y, Place.IsWeilDeligneAt ρ v Y →
      Y.Semisimplifies ι.toRingHom (ψ.fin v)) ∧
    ∃ e m, MainClauses.ArithmeticGeometry.Field.HasWeights ρ e m ∧
      s = m.map fun z => ((-z : ℤ) : ℂ)

include σ in
theorem geometric_near (h : type_of% Results.words)
    (galois : type_of% Results.galois_to_automorphic)
    (a ε rec) (hr : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {ψ : Fam ℚ n} {s : Multiset ℂ} (hd : GeometricDatum ψ s) :
    ∃ ψ' : Fam ℚ n, Formal rec ψ' .univ ∧ (∀ᶠ v in cofinite, ψ.fin v = ψ'.fin v) ∧
      ∃ (b' : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (l' : Fin n → ℤ) (u' : Fin n → ℂ),
        IsOrderedWeightBasis (ψ'.inf (algebraMap ℚ ℂ)) b' l' u' ∧
        s = (Finset.univ.val.map fun i => u' i + (l' i : ℂ) / 2) := by
  obtain ⟨L, hL, i, R, hg, hp, e, m, hw, hs⟩ := hd
  have gl := (galois a ε rec hr ℚ).1
  obtain ⟨χ, hi, _, hu⟩ := (gl.1 L n i R hg).1
  have hm := (hu χ hi).mpr
    ⟨fun _ => isoSelf _, fun _ => ⟨Representation.Equiv.refl _⟩⟩
  have ha := gl.2.2 L n i R χ hg hi hm
  have hc := gl.2.1 L n i R χ hg hi hm
  let τ := algebraMap ℚ ℂ
  obtain ⟨⟨B,p,q,hB⟩,he⟩ := hc.hodgeTate τ
  have heq := ((he B p q hB e m).1 (Subsingleton.elim _ _)).mp hw
  obtain ⟨π,hπ,_⟩ := ha.isobaric
  obtain ⟨b,l,u,hb,_⟩ := orderedCentral π χ hπ τ
  let η : Fam ℚ n := ⟨ψ.fin, χ.inf⟩
  have H := supported_of_near_iso σ h a ε rec hr (ψ := η) hi
    (agreement_of_eventually (ψ := ψ) hm ha hp) ⟨Representation.Equiv.refl _⟩
  obtain ⟨ψ', hf, he', b', hb'⟩ := H.weights (b := b) (l := l) (u := u) hb
  exact ⟨ψ', hf, he', b', l, u, hb', by rw [hs, heq]; exact (hodgeWeights (χ := χ) (τ := τ) hb hB).symm⟩

/-- The residual support problem excludes parameters already arising
from geometric data. -/
def ResidualSupport : Prop :=
  ∀ (n : ℕ) [NeZero n] (π : Rep ℚ n), π.Admissible → ¬π.Cuspidal →
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
    ∀ ψ : Fam ℚ n, π.Rec rec ψ → ¬ Formal rec ψ .univ →
    (∃ c : FlathDecomposition.Components ℚ n, c.HasLocalComponents π ∧ c.Rec rec ψ) →
    ∀ b (l : Fin n → ℤ) u, IsOrderedWeightBasis (ψ.inf (algebraMap ℚ ℂ)) b l u →
      ¬GeometricDatum ψ (Finset.univ.val.map fun i => u i + (l i : ℂ) / 2) →
      ∃ ψ' : Fam ℚ n, Formal rec ψ' .univ ∧ (∀ᶠ v in cofinite, ψ.fin v = ψ'.fin v) ∧
        ∃ (b' : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (l' : Fin n → ℤ) (u' : Fin n → ℂ), IsOrderedWeightBasis (ψ'.inf (algebraMap ℚ ℂ)) b' l' u' ∧
          (Finset.univ.val.map fun i => u i + (l i : ℂ) / 2) =
          (Finset.univ.val.map fun i => u' i + (l' i : ℂ) / 2)

include σ in
theorem near_of_residual (h : type_of% Results.words)
    (galois : type_of% Results.galois_to_automorphic)
    (remaining : ResidualSupport) : NearSupport := by
  intro n hn π ha hc a ε rec hr ψ hπ hf hv b l u hb
  by_cases hg : GeometricDatum ψ (Finset.univ.val.map fun i => u i + (l i : ℂ) / 2)
  · exact geometric_near σ h galois a ε rec hr hg
  exact remaining n π ha hc a ε rec hr ψ hπ hf hv b l u hb hg

end GlnChallenge.Draft.Rational
end
#print axioms GlnChallenge.Draft.Rational.geometric_support
#print axioms GlnChallenge.Draft.Rational.near_of_residual
