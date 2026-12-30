import RealComparison

/-!
# Adelic block coordinates for slices

The two-block embedding commutes with the rational, finite and
archimedean embeddings and preserves the integral finite subgroup.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents.SliceRank
open NumberField Matrix Matrix.GeneralLinearGroup IsDedekindDomain
open AutomorphicRepresentation (finiteAdelicInclusion jArch InfiniteAdeleSpace)
open RamanujanSelberg (G Ad)
open KTypes (integerGL)
open JointCenter.System (blocksOver blocksOver_one map_blocksOver)
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
variable {r s : ℕ}
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "AH" => InfiniteAdeleSpace ℚ

theorem equiv_blocks (a : G ℚ r) (b : G ℚ s) :
    groupEquiv (r+s) (blocksOver a b) =
      (blocksOver (groupEquiv r a).1 (groupEquiv s b).1,
       blocksOver (groupEquiv r a).2 (groupEquiv s b).2) := by
  apply Prod.ext
  · exact map_blocksOver (finEquiv.toRingHom.comp (RingHom.snd (InfiniteAdeleRing ℚ) AF)) a b
  · exact map_blocksOver (infty.toRingHom.comp (RingHom.fst (InfiniteAdeleRing ℚ) AF)) a b

theorem arch_blocks (x : GL (Fin r) ℝ) (y : GL (Fin s) ℝ) :
    arch (r+s) (blocksOver x y) = blocksOver (arch r x) (arch s y) := by
  apply (groupEquiv _).injective
  rw [arch_map,equiv_blocks,arch_map,arch_map,blocksOver_one]

theorem finite_blocks (x : GL (Fin r) AF) (y : GL (Fin s) AF) :
    finiteAdelicInclusion (blocksOver x y) =
      blocksOver (finiteAdelicInclusion x) (finiteAdelicInclusion y) := by
  apply (groupEquiv _).injective
  rw [finite_group_map,equiv_blocks,finite_group_map,finite_group_map,blocksOver_one]
  exact Prod.ext (map_blocksOver finEquiv.toRingHom x y) rfl

theorem mixed_blocks (x : GL (Fin r) AH) (y : GL (Fin s) AH) :
    jArch (blocksOver x y) = blocksOver (jArch x) (jArch y) := by
  apply (groupEquiv _).injective
  rw [mixed_map,equiv_blocks,mixed_map,mixed_map,blocksOver_one]
  exact Prod.ext rfl (map_blocksOver evalMixed x y)

theorem integer_blocks {a : GL (Fin r) AF} {b : GL (Fin s) AF}
    (ha : a ∈ integerGL r) (hb : b ∈ integerGL s) : blocksOver a b ∈ integerGL (r+s) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨blocksOver x y,map_blocksOver KTypes.integralRing.subtype x y⟩

end GlnChallenge.Draft.Rational.Constituents.SliceRank
end

#print axioms GlnChallenge.Draft.Rational.Constituents.SliceRank.arch_blocks
#print axioms GlnChallenge.Draft.Rational.Constituents.SliceRank.finite_blocks
