import LeviTerm
import Eigenspaces

/-!
# Extracting a simultaneous spherical eigenvector after taking a constant term

The class in the original representation need not lift to an eigenvector
outside the kernel. Take the image of a finite Hecke window first. The
common eigenline in that image is nonzero as a function, even if it belongs
to the image of the lower space.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents
open NumberField Matrix Filter IsDedekindDomain
open AutomorphicRepresentation (Rep rt)
open RamanujanSelberg (G KO Pl hecke finitePlaceEmbedding Unif blockScalarDiagonal q)
open KTypes (Part Space)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

private theorem mapped_eigen {E F ι : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F]
    (U : Submodule ℂ E) (T : ι → Module.End ℂ U) (R : ι → Module.End ℂ F) (D : U →ₗ[ℂ] F)
    (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (hd : ∀ i x, D (T i x) = R i (D x))
    (W : Submodule ℂ F) (hw : ∀ i x, x ∈ W → R i x ∈ W)
    (v : U) (hv : D v ∉ W) (a : ι → ℂ) (hq : ∀ i, R i (D v) - a i • D v ∈ W) :
    ∃ x : U, D x ≠ 0 ∧ ∀ i, R i (D x) = a i • D x := by
  have h (i : ι) : ∀ y ∈ D.range, R i y ∈ D.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,hd i x⟩
  let A : ι → Module.End ℂ D.range := fun i => (R i).restrict (h i)
  have hc : ∀ i j x, A i (A j x) = A j (A i x) := by
    rintro i j ⟨_,x,rfl⟩
    apply Subtype.ext
    change R i (R j (D x)) = R j (R i (D x))
    rw [← hd,← hd,← hd,← hd,comm]
  obtain ⟨y,hy,he⟩ := simultaneousClass A a hc (W.comap D.range.subtype)
    (fun i x hx => hw i x.val hx) (v := D.rangeRestrict v) hv hq
  obtain ⟨x,hx⟩ := y.property
  refine ⟨x,?_,fun i => ?_⟩
  · rw [hx]
    exact fun hz => hy (Subtype.ext hz)
  rw [hx]
  exact congrArg Subtype.val (he i)

variable {n i : ℕ} (π : Rep ℚ n) (c : Cell n i)

def termLinear : π.V →ₗ[ℂ] Space n where
  toFun x := term c x.val
  map_add' x y := term_add c _ _ (π.aut _ x.property) (π.aut _ y.property)
  map_smul' a x := term_smul c a x.val

/-- A single nonzero function in the image has the prescribed Hecke
eigenvalues at almost all places, simultaneously for every coefficient. -/
theorem term_eigen (h : type_of% Results.words) (finite : KernelFinite)
    (hn : 0 < n) (ha : π.Admissible)
    (hd : ∀ f ∈ π.V, f ∉ π.W → term c f ≠ 0) :
    ∃ g ∈ termImage π c π.V le_rfl, g ≠ 0 ∧
      ∀ᶠ v in cofinite, ∃ s, π.HasSatakeParameters v s ∧ SphericalAt g v s := by
  obtain ⟨φ,hv,hw,_,_,data⟩ := repSatake h π
  have good := eventually_cofinite.mp (rationalPlace.injective.tendsto_cofinite.eventually data)
  obtain ⟨P,hS,he,_⟩ := windows h finite n hn π ha φ hv hw good.toFinset
  let J := {p : Nat.Primes // p ∉ P.S}
  let v (p : J) := rationalPlace p.val
  have ok (p : J) := of_not_not (fun hb => p.property (hS (good.mem_toFinset.mpr hb)))
  choose s hs using ok
  choose u hu using fun p : J => uniformizerExists (v p)
  let T := P.T
  let E := P.evaluate (coordinates n).e
  let U : Submodule ℂ P.E := π.V.comap E
  have : FiniteDimensional ℂ P.E := P.finite
  let D : U →ₗ[ℂ] Space n := (termLinear π c).comp (E.restrict (p := U) (q := π.V) (fun _ hx => hx))
  let L := FiniteTest n P.S
  let b (t : L) : KTypes.LocalGL n (v t.1) := blockScalarDiagonal t.2.val (u t.1)
  let R (t : L) := heckeLinear (v t.1) (b t)
  have orbit (t : L) (x : P.E) : E (T t x) = hecke (v t.1) (b t) (E x) := by
    funext g
    exact (P.orbit ((coordinates n).chart t.1.val) t.1.property _ t.2
      ((coordinates n).diagonal _ _ (hu t.1) _ (Nat.le_of_lt_succ t.2.isLt)) x g).symm
  have stable (t : L) (x : P.E) (hx : x ∈ U) : T t x ∈ U := by
    change E (T t x) ∈ π.V
    rw [orbit]
    exact (term_hecke π c _ _ _ hx).1
  let A (t : L) : Module.End ℂ U := (T t).restrict (stable t)
  have eq (t : L) (x : U) : D (A t x) = R t (D x) := by
    change term c (E (T t x.val)) = hecke (v t.1) (b t) (term c (E x.val))
    rw [orbit]
    exact (term_hecke π c _ _ _ x.property).2
  let W := termImage π c π.W π.irr.2.2.1.le
  have inv (t : L) (x : Space n) (hx : x ∈ W) : R t x ∈ W := by
    change hecke (v t.1) (b t) x ∈ W
    rw [hecke_sum]
    apply W.sum_mem
    intro y _
    rw [← singleEmb]
    exact (termImage_stable π c π.irr.2.2.1.le π.irr.1 _ hx).2.2 _
  let x : U := ⟨P.v,show E P.v ∈ π.V from he.symm ▸ hv⟩
  have hx : D x = term c φ := congrArg (term c) he
  let a (t : L) := (√(q (v t.1)) : ℂ) ^ (t.2.val * (n-t.2.val)) * (s t.1).esymm t.2.val
  have sur : D x ∉ W := hx.symm ▸ term_nonzero_modulo π c hd hv hw
  have iq (t : L) : R t (D x) - a t • D x ∈ W := by
    rw [hx]
    exact term_hecke_modulo π c _ _ φ hv _
      ((hs t.1).2.2 _ (hu t.1) _ (Nat.le_of_lt_succ t.2.isLt))
  obtain ⟨y,hy,hy'⟩ := mapped_eigen (E := ↥P.E) U A R D (fun i j z => Subtype.ext (P.commute i j z.val))
    eq W inv x sur a iq
  let f := E y.val
  have hf : f ∈ π.V := y.property
  refine ⟨term c f,⟨_,hf,rfl⟩,hy,?_⟩
  have hgood : ∀ᶠ p : Nat.Primes in cofinite, p ∉ P.S :=
    eventually_cofinite.mpr (P.S.finite_toSet.subset fun _ h => of_not_not h)
  have hskip := rationalPlace.symm.injective.tendsto_cofinite.eventually hgood
  filter_upwards [hskip,sphericalEventually (π.aut _ hf).level] with w hp hk
  obtain ⟨p,rfl⟩ := rationalPlace.surjective w
  rw [Equiv.symm_apply_apply] at hp
  let j : J := ⟨p,hp⟩
  refine ⟨s j,(hs j).1,(hs j).1.1,fun k h => ?_,fun z hz l hl => ?_⟩
  · rw [← term_right,hk k h]
  have e : hecke (rationalPlace p) (blockScalarDiagonal l z) (term c f) =
      hecke (v j) (blockScalarDiagonal l (u j)) (term c f) := by
    funext g
    rw [hecke,hecke,sameCoset (n := n) _ l hz (hu j)]
  rw [e]
  exact hy' (j,⟨l,Nat.lt_succ_of_le hl⟩)

end GlnChallenge.Draft.Rational.Constituents
end
#print axioms GlnChallenge.Draft.Rational.Constituents.term_eigen
