module
public import FormalConjecturesForMathlib.NumberTheory.Hecke.GeneralLinearGroup
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import GelfandHecke

/-!
# Transpose and the spherical Hecke operators

Smith normal form over a PID shows that transpose preserves every double
coset of the integral subgroup in GL over its fraction field. This gives
commuting Hecke operators on the invariant vectors of any representation.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Gelfand
open Matrix Matrix.GeneralLinearGroup Module
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {ι R F : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def tr (g : GL ι R) : GL ι R :=
  ⟨g.valᵀ, g.invᵀ, by rw [← transpose_mul, g.inv_val, transpose_one],
    by rw [← transpose_mul, g.val_inv, transpose_one]⟩

private def columns (b : Basis ι R (ι → R)) : GL ι R :=
  ⟨(Pi.basisFun R ι).toMatrix b, b.toMatrix (Pi.basisFun R ι),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩

private theorem columns_apply (b : Basis ι R (ι → R)) (i j : ι) :
    (columns b).val i j = b j i := Pi.basisFun_repr _ _ _ _

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- Smith bases of the range yield a diagonal matrix after invertible
changes of basis on both sides. -/
theorem diagonalize {M : Matrix ι ι R} (h : M.det ≠ 0) :
    ∃ (u v : GL ι R) (d : ι → R), M * v.val = u.val * diagonal d := by
  let f := M.mulVecLin
  let e := LinearEquiv.ofInjective f (Matrix.mulVec_injective_of_det_ne_zero h)
  obtain ⟨b, d, c, hc⟩ := Submodule.exists_smith_normal_form_of_rank_eq
    (N := LinearMap.range f) (Pi.basisFun R ι) e.finrank_eq.symm
  refine ⟨columns b, columns (c.map e.symm), d, ?_⟩
  ext i j
  rw [mul_diagonal, columns_apply, mul_comm (b j i), Matrix.mul_apply]
  simp only [columns_apply, Basis.map_apply]
  have eq : f (e.symm (c j)) = d j • b j :=
    (congrArg Subtype.val (e.apply_symm_apply (c j))).trans (hc j)
  exact congrFun eq i

theorem transpose_integral {M : Matrix ι ι R} (h : M.det ≠ 0) :
    ∃ l r : GL ι R, Mᵀ = l.val * M * r.val := by
  obtain ⟨u, v, d, hd⟩ := diagonalize h
  have he : M = u.val * diagonal d * v.inv := by rw [← hd, mul_assoc, v.val_inv, mul_one]
  refine ⟨tr v⁻¹ * u⁻¹, v * tr u, ?_⟩
  change Mᵀ = v.invᵀ * u.inv * M * (v.val * u.valᵀ)
  rw [← mul_assoc, mul_assoc _ M, hd, mul_assoc _ u.inv, ← mul_assoc u.inv,
    u.inv_val, one_mul]
  exact (congrArg Matrix.transpose he).trans (by
    rw [transpose_mul, transpose_mul, diagonal_transpose, mul_assoc])

variable [Field F] [Algebra R F] [IsFractionRing R F]

/-- A common denominator reduces the double-coset claim to integral matrices. -/
theorem transpose_double_coset (g : GL ι F) :
    ∃ l r : integralSubgroup ι R F, tr g = l.val * g * r.val := by
  obtain ⟨a, ha, h, _⟩ := exists_common_denom (R := R) g
  choose M hM using h
  let f := algebraMap R F
  have hn : f a ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors f
    (IsFractionRing.injective R F) (mem_nonZeroDivisors_of_ne_zero ha)
  have hm : f.mapMatrix (Matrix.of M) = f a • g.val := by
    ext i j
    rw [show f a • g.val = a • g.val from algebraMap_smul F a _]
    exact hM i j
  have hd : (Matrix.of M).det ≠ 0 := by
    intro hz
    have e := congrArg f hz
    rw [map_zero, RingHom.map_det] at e
    change (f.mapMatrix (Matrix.of M)).det = 0 at e
    rw [hm, det_smul] at e
    exact mul_ne_zero (pow_ne_zero _ hn) (GeneralLinearGroup.det_ne_zero g) e
  obtain ⟨l, r, he⟩ := transpose_integral hd
  refine ⟨⟨GeneralLinearGroup.map f l, l, rfl⟩, ⟨GeneralLinearGroup.map f r, r, rfl⟩,
    Units.ext ?_⟩
  have eq := congrArg f.mapMatrix he
  change (f.mapMatrix (Matrix.of M))ᵀ = f.mapMatrix (l.val * Matrix.of M * r.val) at eq
  rw [map_mul, map_mul, hm, transpose_smul, Matrix.mul_smul, Matrix.smul_mul] at eq
  exact smul_right_injective _ hn eq

theorem integral_hecke_comm {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (ρ : Representation A (GL ι F) V) (h : (integralSubgroup ι R F).IsHeckePair)
    (a b : GL ι F) (x : ρ.subgroupInvariants (integralSubgroup ι R F)) :
    ρ.heckeOperator _ h a (ρ.heckeOperator _ h b x) =
    ρ.heckeOperator _ h b (ρ.heckeOperator _ h a x) :=
  hecke_comm ρ h tr (fun _ => Units.ext rfl) (fun g h => Units.ext (transpose_mul g.val h.val))
    (fun _ => Units.ext rfl) (transpose_double_coset (R := R)) a b x

end GlnChallenge.Draft.Gelfand
end
end
#print axioms GlnChallenge.Draft.Gelfand.transpose_double_coset
#print axioms GlnChallenge.Draft.Gelfand.integral_hecke_comm
