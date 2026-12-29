module
public import CapelliSplit
public import PrincipalCharacter
public import BlockExponential

/-!
# Radial action of the Capelli determinant on the real Levi

Left invariance under the rectangular unipotent radical annihilates
differential words with an upper-right matrix unit on their left, at
block diagonal points. This gives a product of shifted Capelli operators.
Restriction along either block intertwines the full enveloping algebra.
-/
@[expose] public section
noncomputable section
namespace GlnChallenge.Draft.JointCenter.System
open Matrix Matrix.GeneralLinearGroup AutomorphicForm Sampling
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {r s n k : ℕ}
local notation "G" => GL (Fin n) ℝ
local notation "V" => smoothGL (Fin n)
local notation "R" => Matrix (Fin n) (Fin n) ℝ
local notation "U" => universalEnveloping (Fin n)

private lemma single_exp_ne {i j : Fin n} (h : i ≠ j) (t : ℝ) :
    (expGL (t • single i j 1)).val = 1 + single i j t := by
  rw [coe_expGL, smul_single, smul_eq_mul, mul_one, NormedSpace.exp_eq_tsum ℝ]
  have hsq : (single i j t : R) ^ 2 = 0 := by
    rw [sq, single_mul_single_of_ne _ _ _ _ (Ne.symm h)]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    rw [pow_eq_zero_of_le (show 2 ≤ k by simp only [Finset.mem_range, not_lt] at hk; exact hk) hsq, smul_zero]

private lemma radical_conj {g : G} (hg : Levi r g) (hg' : Levi r g⁻¹)
    {i j : Fin n} (hi : i.val < r) (hj : r ≤ j.val) (t : ℝ) :
    Radical r (g * expGL (t • single i j 1) * g⁻¹) := by
  intro a b hab
  have hij : i ≠ j := by intro e; subst i; omega
  rw [Units.val_mul,Units.val_mul,single_exp_ne hij,mul_add,mul_one,add_mul,
    Units.mul_inv,Matrix.add_apply,add_eq_left,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro c _
  by_cases e : c = j
  · subst c
    rw [Matrix.mul_single_apply_same]
    by_cases ha : a.val < r
    · rw [hg' _ _ (by omega),mul_zero]
    · rw [hg _ _ (by omega),zero_mul,zero_mul]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ e,zero_mul]

private def atLevi (f : V) (g : G) : U →ₗ[ℂ] ℂ where
  toFun x := (envelopingAction x f).val g
  map_add' := by intros; rw [map_add,LinearMap.add_apply]; rfl
  map_smul' := by intros; rw [map_smul,LinearMap.smul_apply]; rfl

lemma unit_derivative (i j : Fin n) :
    envelopingAction (HC.E i j) = lieDeriv (single i j 1) := by
  rw [HC.E,envelopingAction,UniversalEnvelopingAlgebra.lift_ι_apply]
  have e : single i j (1 : ℂ) = (single i j (1 : ℝ)).map Complex.ofReal := by
    ext a b
    simp [single_apply,apply_ite]
  rw [e]
  exact complex_direction _

private lemma radical_kills (f : V)
    (hf : ∀ u : G, Radical r u → ∀ g, f.val (u*g) = f.val g)
    {g : G} (hg : Levi r g) (hg' : Levi r g⁻¹)
    {i j : Fin n} (hi : i.val < r) (hj : r ≤ j.val) (x : U) :
    atLevi f g (HC.E i j * x) = 0 := by
  change (envelopingAction (_ * _) f).val g = 0
  rw [map_mul,Module.End.mul_apply,unit_derivative,coe_lieDeriv,lieDerivFun]
  have e (t : ℝ) : (envelopingAction x f).val (g * expGL (t • single i j 1)) =
      (envelopingAction x f).val g := by
    have h := HC.equivariant _ 1 x f
      (fun y => by rw [hf _ (radical_conj hg hg' hi hj t) y,one_mul]) g
    simpa using h
  simp_rw [e]
  exact deriv_const _ _

open HC.Capelli in
theorem levi_capelli (f : smoothGL (Fin (r+s)))
    (hf : ∀ u, Radical r u → ∀ g, f.val (u*g) = f.val g)
    (a : GL (Fin r) ℝ) (b : GL (Fin s) ℝ) (v : ℂ) :
    (envelopingAction (HC.Capelli.det (r+s) v) f).val (blocks a b) =
      (envelopingAction (blockDet (Fin.natAdd r) (v + (r:ℂ)/2))
        (envelopingAction (blockDet (Fin.castAdd s) (v - (s:ℂ)/2)) f)).val (blocks a b) := by
  have hi : Levi r (blocks a b)⁻¹ := by rw [← blocks_inv]; exact blocks_levi _ _
  have h := HC.Capelli.split finSumFinEquiv v (atLevi f (blocks a b)) fun i j x =>
    radical_kills f hf (blocks_levi a b) hi (by simp) (by simp) x
  change _ = (envelopingAction (_ * _) f).val _ at h
  rw [map_mul,Module.End.mul_apply] at h
  exact h

local notation "mat" m => Matrix (Fin m) (Fin m) ℝ

/-- Block embedding at the level of ambient real vector spaces. -/
def blockCoordinates (r s : ℕ) : ((mat r) × (mat s)) →ₗ[ℝ] mat (r+s) where
  toFun x := Matrix.reindexLinearEquiv ℝ ℝ finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks x.1 0 0 x.2)
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,← map_add,Matrix.fromBlocks_add,add_zero]
  map_smul' c x := by simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,← map_smul,
    Matrix.fromBlocks_smul,smul_zero]

/-- Smooth restriction with the second block fixed. -/
def sliceFirst (b : GL (Fin s) ℝ) : smoothGL (Fin (r+s)) →ₗ[ℂ] smoothGL (Fin r) where
  toFun H := ⟨fun a => H.val (blocks a b), by
    obtain ⟨F,hF,eF⟩ := H.property
    refine ⟨fun A => F (blockCoordinates r s (A,b.val)), ?_, fun a => eF (blocks a b)⟩
    apply hF.comp ((blockCoordinates r s).toContinuousLinearMap.contDiff.comp
      (contDiff_id.prodMk contDiff_const)).contDiffOn
    intro A hA
    exact isUnit_coe (blocks (show IsUnit A from hA).unit b)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Smooth restriction with the first block fixed. -/
def sliceSecond (a : GL (Fin r) ℝ) : smoothGL (Fin (r+s)) →ₗ[ℂ] smoothGL (Fin s) where
  toFun H := ⟨fun b => H.val (blocks a b), by
    obtain ⟨F,hF,eF⟩ := H.property
    refine ⟨fun B => F (blockCoordinates r s (a.val,B)), ?_, fun b => eF (blocks a b)⟩
    apply hF.comp ((blockCoordinates r s).toContinuousLinearMap.contDiff.comp
      (contDiff_const.prodMk contDiff_id)).contDiffOn
    intro B hB
    exact isUnit_coe (blocks a (show IsUnit B from hB).unit)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sliceFirst_val (b : GL (Fin s) ℝ) (H : smoothGL (Fin (r+s))) (a : GL (Fin r) ℝ) :
    (sliceFirst b H).val a = H.val (blocks a b) := rfl

theorem sliceSecond_val (a : GL (Fin r) ℝ) (H : smoothGL (Fin (r+s))) (b : GL (Fin s) ℝ) :
    (sliceSecond a H).val b = H.val (blocks a b) := rfl

private lemma block_action (e : Fin k ↪ Fin n) (T : V →ₗ[ℂ] smoothGL (Fin k))
    (h : ∀ i j : Fin k, ∀ f : V, T (lieDeriv (single (e i) (e j) 1) f) =
      lieDeriv (single i j 1) (T f))
    (z : universalEnveloping (Fin k)) (f : V) :
    T (envelopingAction (HC.Capelli.blockMap e z) f) = envelopingAction z (T f) := by
  obtain ⟨u,rfl⟩ := (show Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℂ
    (Matrix (Fin k) (Fin k) ℂ)) from RingCon.mkₐ_surjective _) z
  induction u using TensorAlgebra.induction generalizing f with
  | algebraMap a =>
    simp only [AlgHom.commutes,Module.algebraMap_end_apply,map_smul]
  | «ι» X =>
    let J := UniversalEnvelopingAlgebra.ι ℂ (L := Matrix (Fin k) (Fin k) ℂ)
    have eq : J X = ∑ i, ∑ j, X i j • HC.E i j := by
      conv => lhs; rw [matrix_eq_sum_single X]
      simp only [J,map_sum,HC.E,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
    change T (envelopingAction (HC.Capelli.blockMap e (J X)) f) = envelopingAction (J X) (T f)
    simp only [eq,map_sum,map_smul,HC.Capelli.blockMap_E,unit_derivative,
      LinearMap.sum_apply,LinearMap.smul_apply,h]
  | mul x y hx hy =>
    simp only [map_mul,Module.End.mul_apply,hx,hy]
  | add x y hx hy =>
    simp only [map_add,LinearMap.add_apply,hx,hy]

theorem sliceFirst_action (b : GL (Fin s) ℝ) (z : universalEnveloping (Fin r))
    (H : smoothGL (Fin (r+s))) :
    sliceFirst b (envelopingAction (HC.Capelli.blockMap (Fin.castAddEmb s) z) H) =
      envelopingAction z (sliceFirst b H) := by
  refine block_action _ _ ?_ z H
  intro i j f
  apply Subtype.ext
  funext a
  rw [sliceFirst_val,coe_lieDeriv,lieDerivFun,coe_lieDeriv,lieDerivFun]
  change deriv (fun t : ℝ => f.val (blocks a b *
    expGL (t • single (Fin.castAdd s i) (Fin.castAdd s j) 1))) 0 = _
  simp_rw [← blocks_exp_top,← blocks_mul,mul_one,sliceFirst_val]

theorem sliceSecond_action (a : GL (Fin r) ℝ) (z : universalEnveloping (Fin s))
    (H : smoothGL (Fin (r+s))) :
    sliceSecond a (envelopingAction (HC.Capelli.blockMap (Fin.natAddEmb r) z) H) =
      envelopingAction z (sliceSecond a H) := by
  refine block_action _ _ ?_ z H
  intro i j f
  apply Subtype.ext
  funext b
  rw [sliceSecond_val,coe_lieDeriv,lieDerivFun,coe_lieDeriv,lieDerivFun]
  change deriv (fun t : ℝ => f.val (blocks a b *
    expGL (t • single (Fin.natAdd r i) (Fin.natAdd r j) 1))) 0 = _
  simp_rw [← blocks_exp_bottom,← blocks_mul,mul_one,sliceSecond_val]

/-- The simultaneous eigenvalue equation on block diagonal points, with
both factors written as images of enveloping algebras of smaller groups. -/
theorem blocks_eigen (H : smoothGL (Fin (r+s)))
    (hf : ∀ u, Radical r u → ∀ g, H.val (u*g) = H.val g)
    (t c : ℂ) (he : envelopingAction (HC.Capelli.det (r+s) t) H = c • H)
    (a : GL (Fin r) ℝ) (b : GL (Fin s) ℝ) :
    (envelopingAction
      (HC.Capelli.blockMap (Fin.natAddEmb r) (HC.Capelli.det s (t + (r:ℂ)/2)) *
       HC.Capelli.blockMap (Fin.castAddEmb s) (HC.Capelli.det r (t - (s:ℂ)/2))) H).val
        (blocks a b) = c * H.val (blocks a b) := by
  rw [map_mul,Module.End.mul_apply,HC.Capelli.blockMap_det,HC.Capelli.blockMap_det]
  have h := levi_capelli H hf a b t
  rw [he] at h
  exact h.symm

end GlnChallenge.Draft.JointCenter.System
end
end

#print axioms GlnChallenge.Draft.JointCenter.System.levi_capelli
#print axioms GlnChallenge.Draft.JointCenter.System.sliceFirst_action
#print axioms GlnChallenge.Draft.JointCenter.System.sliceSecond_action
#print axioms GlnChallenge.Draft.JointCenter.System.blocks_eigen
