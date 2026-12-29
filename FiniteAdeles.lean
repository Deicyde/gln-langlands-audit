module
public import RationalPrime

/-! # Identifying the two finite adele rings of ℚ prime by prime -/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational
open NumberField IsDedekindDomain Filter Rat.HeightOneSpectrum
open scoped IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 450000
local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

section
variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  [IsIntegralClosure R ℤ ℚ]

def project (p : Nat.Primes) : 𝔸ᶠ[R, ℚ] →+* ℚ_[p] :=
  (Padic.adicCompletionEquiv R p).symm.toAlgEquiv.toRingEquiv.toRingHom.comp
    (FiniteAdeleRing.evalRingHom R ℚ (primesEquiv.symm p))

theorem separate {a b : 𝔸ᶠ[R, ℚ]} (h : ∀ p, project R p a = project R p b) : a = b := by
  apply DFunLike.ext
  intro v
  obtain ⟨p, rfl⟩ := (primesEquiv (R := R)).symm.surjective v
  exact (Padic.adicCompletionEquiv R p).symm.injective (h p)

theorem integral (a : 𝔸ᶠ[R, ℚ]) :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ x : ℤ_[p], project R p a = (x : ℚ_[p]) := by
  filter_upwards [(primesEquiv (R := R)).symm.injective.tendsto_cofinite.eventually a.property]
    with p hp
  let y : ((primesEquiv (R := R)).symm p).adicCompletionIntegers ℚ := ⟨_, hp⟩
  exact ⟨_, (PadicInt.coe_adicCompletionIntegersEquiv_symm_apply R p y).symm⟩

private theorem reindexed {I J : Type} (e : I ≃ J) {B : J → Type}
    (x : ∀ i, B (e i)) (P : ∀ j, B j → Prop) (h : ∀ᶠ i in cofinite, P (e i) (x i)) :
    ∃ y : ∀ j, B j, (∀ᶠ j in cofinite, P j (y j)) ∧ ∀ i, y (e i) = x i := by
  let y := Equiv.piCongrLeft B e x
  have hy (i : I) : y (e i) = x i := Equiv.piCongrLeft_apply_apply B e x i
  refine ⟨y, ?_, hy⟩
  filter_upwards [e.symm.injective.tendsto_cofinite.eventually h] with j hj
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [e.symm_apply_apply] at hj
  rwa [hy]

theorem reconstruct (f : ∀ p : Nat.Primes, ℚ_[p])
    (hf : ∀ᶠ p : Nat.Primes in cofinite, ∃ x : ℤ_[p], f p = (x : ℚ_[p])) :
    ∃ a : 𝔸ᶠ[R, ℚ], ∀ p, project R p a = f p := by
  let v := (primesEquiv (R := R)).symm
  let b (p : Nat.Primes) : (v p).adicCompletion ℚ := Padic.adicCompletionEquiv R p (f p)
  have hi : ∀ᶠ p in cofinite, b p ∈ (v p).adicCompletionIntegers ℚ := by
    filter_upwards [hf] with p hp
    obtain ⟨x, hx⟩ := hp
    change Padic.adicCompletionEquiv R p (f p) ∈ _
    rw [hx, ← PadicInt.coe_adicCompletionIntegersEquiv_apply]
    exact (PadicInt.adicCompletionIntegersEquiv R p x).property
  obtain ⟨a, ha, he⟩ := reindexed (B := fun w : HeightOneSpectrum R => w.adicCompletion ℚ) v b
    (fun w x => x ∈ w.adicCompletionIntegers ℚ) hi
  refine ⟨⟨a, ha⟩, fun p => ?_⟩
  change (Padic.adicCompletionEquiv R p).symm (a (v p)) = _
  rw [he]
  exact (Padic.adicCompletionEquiv R p).symm_apply_apply (f p)

end

def toInt (a : 𝔸ᶠ[𝓞 ℚ, ℚ]) : 𝔸ᶠ[ℤ, ℚ] :=
  (reconstruct ℤ (fun p => project (𝓞 ℚ) p a) (integral (𝓞 ℚ) a)).choose

theorem toInt_spec (a : 𝔸ᶠ[𝓞 ℚ, ℚ]) (p : Nat.Primes) :
    project ℤ p (toInt a) = project (𝓞 ℚ) p a :=
  (reconstruct ℤ (fun p => project (𝓞 ℚ) p a) (integral (𝓞 ℚ) a)).choose_spec p

def finEquiv : 𝔸ᶠ[𝓞 ℚ, ℚ] ≃+* 𝔸ᶠ[ℤ, ℚ] := by
  let f : 𝔸ᶠ[𝓞 ℚ, ℚ] →+* 𝔸ᶠ[ℤ, ℚ] :=
    { toFun := toInt
      map_one' := separate ℤ fun p => by rw [toInt_spec, map_one, map_one]
      map_zero' := separate ℤ fun p => by rw [toInt_spec, map_zero, map_zero]
      map_add' := fun _ _ => separate ℤ fun p => by
        rw [toInt_spec, map_add, map_add, toInt_spec, toInt_spec]
      map_mul' := fun _ _ => separate ℤ fun p => by
        rw [toInt_spec, map_mul, map_mul, toInt_spec, toInt_spec] }
  refine RingEquiv.ofBijective f ?_
  constructor
  · intro a b hab
    apply separate (𝓞 ℚ)
    intro p
    rw [← toInt_spec, ← toInt_spec, show toInt a = toInt b from hab]
  · intro b
    obtain ⟨a, ha⟩ := reconstruct (𝓞 ℚ) (fun p => project ℤ p b) (integral ℤ b)
    exact ⟨a, separate ℤ (fun p => (toInt_spec a p).trans (ha p))⟩

theorem finEquiv_apply (a : 𝔸ᶠ[𝓞 ℚ, ℚ]) (p : Nat.Primes) :
    finEquiv a (primesEquiv.symm p) =
      Padic.adicCompletionEquiv ℤ p (project (𝓞 ℚ) p a) :=
  (Padic.adicCompletionEquiv ℤ p).symm_apply_eq.mp (toInt_spec a p)

end GlnChallenge.Draft.Rational
end
end
#print axioms GlnChallenge.Draft.Rational.finEquiv_apply
