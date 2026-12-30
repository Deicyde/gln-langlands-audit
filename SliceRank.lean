import SliceBlocks
import TermRegular

/-!
# Finite rank of the two-block adelic restriction

Apply the real slice theorem simultaneously to a basis of the compact
orbit. Rational block invariance gives the arithmetic condition. After
reducing the two finite factors, each adelic slice is obtained from a
real slice by one of finitely many linear maps.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.Constituents.SliceRank
open NumberField Matrix Matrix.GeneralLinearGroup IsDedekindDomain AutomorphicForm
open AutomorphicRepresentation (rt finiteAdelicInclusion)
open RamanujanSelberg (G Ad uni blk Blk)
open KTypes (Space integerGL orbit act finK)
open JointCenter.System JointCenter.Sampling
open scoped Classical IsDedekindDomain.FiniteAdeleRing
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
variable {n r s : ℕ} {c : ℂ → ℂ}
local notation "AF" => 𝔸ᶠ[𝓞 ℚ, ℚ]
local notation "D" => GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ))
local notation "zR" => GeneralLinearGroup.map (Int.castRingHom ℝ)
local notation "zF" => GeneralLinearGroup.map (Int.castRingHom AF)
local notation "zQ" => GeneralLinearGroup.map (Int.castRingHom ℚ)
local notation "V" => smoothGL (Fin (r+s))
local notation "L" => GL (Fin (r+s)) ℝ

theorem arch_radical {v : GL (Fin n) ℝ} (hv : Radical r v) :
    ∃ x : Domain n r, arch n v = uni x := by
  let x : Domain n r := fun b => (infty.symm ((v.val - 1) b.val.1 b.val.2), 0)
  refine ⟨x,?_⟩
  have h1 : CuspBound.unip 1 x = v := by
    apply Units.ext
    ext a b
    simp only [CuspBound.unip,uni,Matrix.add_apply,blk,Matrix.of_apply]
    split
    · simp [x,Matrix.sub_apply]
    · rename_i h
      rw [hv _ _ h,add_zero]
  have h2 : uni (fun b => (x b).2) = 1 := by
    apply Units.ext
    ext i j
    simp [uni,x,blk]
  simpa only [one_smul,h1,h2,one_pow,map_one,mul_one] using (CuspBound.split_uni 1 x).symm

private theorem left {g : Space n} {u : G ℚ n} (h : ∀ x, g (u * x) = g x)
    (y : orbit g) (x : G ℚ n) : y.val (u*x) = y.val x := by
  induction y using KTypes.orbit_induction with
  | hk k =>
    change g (u*x*k.val) = g (x*k.val)
    rw [mul_assoc,h]
  | hz => rfl
  | ha a b ha hb => exact congrArg₂ (· + ·) ha hb
  | hs z a ha => exact congrArg (z • ·) ha

private theorem expansion {g : Space n} {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℂ (orbit g)) (v : orbit g) (x : G ℚ n) :
    v.val x = ∑ i, b.repr v i * (b i).val x := by
  conv => lhs; rw [← b.sum_repr v]
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul]

variable {g : Space (r+s)} {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem arithmetic (hg : TermRegular c g)
    (hq : ∀ (γ : GL (Fin r) ℚ) (δ : GL (Fin s) ℚ) y,
      g (blocksOver (D γ) (D δ) * y) = g y)
    (b : Module.Basis ι ℂ (orbit g)) (F : ℂ →ₗ[ℂ] (ι → V))
    (he : ∀ z i x, (F z i).val x = z * (b i).val (arch (r+s) x)) :
    (Set.range fun δ : {δ : GL (Fin (r+s)) ℤ // Levi r (zR δ)} =>
      shift F δ.val).Finite := by
  let pick := fun T : Module.End ℂ (orbit g) =>
    fun (z : ℂ) (i : ι) (x : L) => z * (T (b i)).val (arch (r+s) x)
  apply (hg.finite_actions.image pick).subset
  rintro _ ⟨⟨γ,hγ⟩,rfl⟩
  refine ⟨_,⟨⟨(zF γ)⁻¹,(integerGL _).inv_mem (CuspBound.integral_map γ)⟩,rfl⟩,?_⟩
  funext z i x
  simp only [pick,shift,he,← CuspBound.move]
  obtain ⟨a,d,rfl⟩ := levi_blocks_int hγ
  rw [map_blocksOver (Int.castRingHom ℚ),map_blocksOver (algebraMap ℚ (Ad ℚ)),
    left (hq _ _) (b i)]
  rfl

private theorem realSlices [NeZero r] [NeZero s] (hg : TermRegular c g)
    (hq : ∀ (γ : GL (Fin r) ℚ) (δ : GL (Fin s) ℚ) y,
      g (blocksOver (D γ) (D δ) * y) = g y)
    (hu : ∀ (x : Domain (r+s) r) y, g (uni x * y) = g y)
    (b : Module.Basis ι ℂ (orbit g)) :
    ∃ X : Submodule ℂ (ι → smoothGL (Fin r)), FiniteDimensional ℂ X ∧
      ∀ y : GL (Fin s) ℝ, ∃ v : X, ∀ i x,
        (v.val i).val x = (b i).val (arch (r+s) (blocksOver x y)) := by
  choose v hv hgv hev using fun i => hg.orbitPart (b i)
  let F := LinearMap.toSpanSingleton ℂ (ι → V) v
  have he (z : ℂ) (i : ι) (x : L) :
      (F z i).val x = z * (b i).val (arch (r+s) x) := by
    change z * (v i).val x = _
    rw [hv]
  have hF : Along r F := by
    refine ⟨?_,?_,?_,?_,arithmetic hg hq b F he⟩
    · intro u hu' z i x
      obtain ⟨a,ha⟩ := arch_radical hu'
      rw [he,he,map_mul,ha,left (hu a)]
    · exact fun z i => (hgv i).const_mul z
    · intro k hk
      let T := act g ⟨arch (r+s) k,Restriction.orthogonal hk⟩
      refine ⟨Matrix.of fun i j => b.repr (T (b i)) j,fun z i x => ?_⟩
      rw [he,map_mul]
      change z * (T (b i)).val (arch (r+s) x) = _
      rw [expansion b,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [he,Matrix.of_apply,mul_left_comm]
    · intro t
      refine ⟨c t,fun z i => ?_⟩
      change envelopingAction (HC.Capelli.det _ t) (z • v i) = c t • z • v i
      rw [map_smul,hev,smul_comm]
  obtain ⟨⟨X,hX,hx⟩,_⟩ := block_regular _ _ (NeZero.pos r) (NeZero.pos s) F hF
  refine ⟨X,regular_finite X (boundary_all r) hX,fun y => ?_⟩
  obtain ⟨q,hq',eq⟩ := hx 1 y
  refine ⟨⟨q,hq'⟩,fun i x => ?_⟩
  exact (eq i x).trans ((he 1 i _).trans (one_mul _))

private def evaluate (b : Module.Basis ι ℂ (orbit g))
    (X : Submodule ℂ (ι → smoothGL (Fin r)))
    (x : G ℚ r → GL (Fin r) ℝ) (k : G ℚ r → integerGL (r+s))
    (T : Module.End ℂ (orbit g)) : X →ₗ[ℂ] Space r where
  toFun v a := ∑ i, b.repr (act g (finK (k a)) (T ⟨g,KTypes.orbit_mem g⟩)) i *
    (v.val i).val (x a)
  map_add' v w := by
    funext a
    simp only [Submodule.coe_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' z v := by
    funext a
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The adelic left slices of a regular, radical-invariant vector span
a finite-dimensional space provided rational block invariance holds. -/
theorem finite [NeZero r] [NeZero s] (hg : TermRegular c g)
    (hq : ∀ (γ : GL (Fin r) ℚ) (δ : GL (Fin s) ℚ) y,
      g (blocksOver (D γ) (D δ) * y) = g y)
    (hu : ∀ (x : Domain (r+s) r) y, g (uni x * y) = g y) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun d : G ℚ s => fun a : G ℚ r => g (blocksOver a d))) := by
  let := hg.orbit_finite
  let b := Module.finBasis ℂ (orbit g)
  obtain ⟨X,hX,hv⟩ := realSlices hg hq hu b
  choose γ u x hu' hx using fun a : G ℚ r => finite_real a
  let k (a : G ℚ r) : integerGL (r+s) :=
    ⟨blocksOver (u a) 1,integer_blocks (hu' a) (integerGL s).one_mem⟩
  let J := Set.range fun a : integerGL (r+s) => act g (finK a)
  have : Finite J := hg.finite_actions.to_subtype
  let W := fun t : J => (evaluate b X x k t.val).range
  have : FiniteDimensional ℂ (⨆ t, W t : Submodule ℂ (Space r)) := by
    unfold W
    infer_instance
  apply Submodule.finiteDimensional_of_le (S₂ := ⨆ t, W t)
  apply Submodule.span_le.mpr
  rintro _ ⟨d,rfl⟩
  obtain ⟨δ,w,y,hw,hy⟩ := finite_real d
  let l : integerGL (r+s) := ⟨blocksOver 1 w,integer_blocks (integerGL r).one_mem hw⟩
  let t : J := ⟨_,l,rfl⟩
  obtain ⟨v,hv'⟩ := hv y
  apply le_iSup W t
  refine ⟨v,?_⟩
  funext a
  let z := act g (finK (k a)) (act g (finK l) ⟨g,KTypes.orbit_mem g⟩)
  change (∑ i, b.repr z i * (v.val i).val (x a)) = _
  simp_rw [hv']
  rw [← expansion b z]
  change g (arch (r+s) (blocksOver (x a) y) * finiteAdelicInclusion (blocksOver (u a) 1) *
    finiteAdelicInclusion (blocksOver 1 w)) = g (blocksOver a d)
  rw [mul_assoc,← map_mul,← blocksOver_mul,mul_one,one_mul,arch_blocks,finite_blocks,
    ← blocksOver_mul,← hx,← hy,blocksOver_mul,hq]

end GlnChallenge.Draft.Rational.Constituents.SliceRank
end

#print axioms GlnChallenge.Draft.Rational.Constituents.SliceRank.finite
