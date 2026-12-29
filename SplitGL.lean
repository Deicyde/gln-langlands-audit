module
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing

/-!
# Product coordinates for the rational adelic group

Taking invertible matrices commutes with binary products. The unique
archimedean completion of the rationals identifies the infinite adeles with ℝ.
-/

@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.Rational
open Matrix NumberField
set_option autoImplicit false

/-- Split a square matrix entry by entry. -/
def splitMatrix (A B : Type) [CommRing A] [CommRing B] (n : ℕ) :
    Matrix (Fin n) (Fin n) (A × B) ≃* Matrix (Fin n) (Fin n) A × Matrix (Fin n) (Fin n) B where
  toFun M := ((RingHom.fst A B).mapMatrix M, (RingHom.snd A B).mapMatrix M)
  invFun N := Matrix.of fun i j => (N.1 i j, N.2 i j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := Prod.ext (map_mul _ _ _) (map_mul _ _ _)

/-- Projection onto both coefficient rings gives the product decomposition of GL. -/
def splitGL (A B : Type) [CommRing A] [CommRing B] (n : ℕ) :
    GL (Fin n) (A × B) ≃* GL (Fin n) A × GL (Fin n) B :=
  (Units.mapEquiv (splitMatrix A B n)).trans MulEquiv.prodUnits

variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}

@[simp] theorem splitGL_fst (g : GL (Fin n) (A × B)) :
    (splitGL A B n g).1 = GeneralLinearGroup.map (RingHom.fst A B) g := rfl

@[simp] theorem splitGL_snd (g : GL (Fin n) (A × B)) :
    (splitGL A B n g).2 = GeneralLinearGroup.map (RingHom.snd A B) g := rfl

@[simp] theorem splitGL_symm_apply (p : GL (Fin n) A × GL (Fin n) B) (i j : Fin n) :
    ((splitGL A B n).symm p).val i j = (p.1.val i j, p.2.val i j) := rfl

/-- Evaluate at the unique infinite place of ℚ and identify its completion with ℝ. -/
def infty : InfiniteAdeleRing ℚ ≃+* ℝ :=
  (RingEquiv.piUnique (fun v : InfinitePlace ℚ => v.Completion)).trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)

theorem infty_apply (x : InfiniteAdeleRing ℚ) :
    infty x = InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
      (x default) := rfl

@[simp] theorem infty_algebraMap (q : ℚ) :
    infty (algebraMap ℚ (InfiniteAdeleRing ℚ) q) = (q : ℝ) := by
  exact DFunLike.congr_fun (RingHom.ext_rat
    (infty.toRingHom.comp (algebraMap ℚ (InfiniteAdeleRing ℚ))) (Rat.castHom ℝ)) q

end GlnChallenge.Draft.Rational
end
end
#print axioms GlnChallenge.Draft.Rational.splitGL
#print axioms GlnChallenge.Draft.Rational.infty
#print axioms GlnChallenge.Draft.Rational.infty_algebraMap
