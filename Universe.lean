module
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
set_option autoImplicit false
open NumberField

namespace ZetaEuler

/-- Number-field isomorphisms preserve the coefficients of the Dedekind series. -/
theorem zeta_congr {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    (e : K ≃+* L) : dedekindZeta K = dedekindZeta L := by
  let r := RingOfIntegers.mapRingEquiv e
  let g := r.idealComapOrderIso.symm.toEquiv
  have h (I : Ideal (𝓞 K)) : I.absNorm = (g I).absNorm := by
    exact Nat.card_congr (Ideal.quotientEquiv I (g I) r rfl).toEquiv
  have hc (n : ℕ) : Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} =
      Nat.card {J : Ideal (𝓞 L) // J.absNorm = n} := by
    apply Nat.card_congr
    exact g.subtypeEquiv (fun I => by rw [h I])
  funext s
  simp only [dedekindZeta, hc]

/-- Realize a number field from any universe inside ℂ without changing its zeta series. -/
theorem smallModel (K : Type*) [Field K] [NumberField K] :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : NumberField K₀), ∀ s : ℂ, 1 < s.re →
      dedekindZeta K s = dedekindZeta K₀ s := by
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := AlgEquiv.ofInjectiveField φ
  let : FiniteDimensional ℚ φ.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  let : NumberField φ.fieldRange := ⟨⟩
  refine ⟨φ.fieldRange, inferInstance, inferInstance, fun s _ => ?_⟩
  exact congrFun (zeta_congr (L := φ.fieldRange) e.toRingEquiv) s

end ZetaEuler
