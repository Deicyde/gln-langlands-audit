import CuspNorm
import NormTwistReal

/-!
# The determinant twist on automorphic vectors

The diagonal Lie derivatives pick up a scalar. In the column expansion
of the Capelli operator, this is exactly translation of the parameter.
-/
noncomputable section
namespace GlnChallenge.Draft.Rational.NormTwist
open NumberField Matrix Matrix.GeneralLinearGroup Filter
open AutomorphicRepresentation (IsAut rt jArch finiteAdelicInclusion UnitaryMatrices InfiniteAdeleSpace)
open RamanujanSelberg (G capelli lie elementaryLieDerivative)
open JointCenter Transport CuspNorm
open KTypes (Space)
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {f : Space n}

local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "F" => AutomorphicRepresentation.FiniteAdeleRingOf ℚ
local notation "E" => Smooth.ev (groupEquiv n)

/-- The positive real character whose real part at infinity is the
absolute value of the determinant raised to the power t. -/
def power (n : ℕ) (t : ℝ) : G ℚ n →* ℝ := twist n (-(t : ℂ)*n/2)

def apply (t : ℝ) : Space n →ₗ[ℂ] Space n where
  toFun f x := (power n t x : ℂ) * f x
  map_add' f g := by ext1; exact mul_add _ _ _
  map_smul' c f := by ext1; exact mul_left_comm _ _ _

theorem eval (t : ℝ) (f : Space n) (x : G ℚ n) :
    apply t f x = (power n t x : ℂ) * f x := rfl

theorem nonzero (t : ℝ) (hf : f ≠ 0) : apply t f ≠ 0 := by
  intro h
  apply hf
  funext x
  exact (mul_eq_zero.mp (congrFun h x)).resolve_left
    (Complex.ofReal_ne_zero.mpr (twist_pos _ x).ne')

variable [NeZero n]

omit [NeZero n] in
theorem power_eq (t : ℝ) (x : G ℚ n) :
    power n t x = Real.exp (logDet x * n * t) := by
  change (‖Complex.exp (_ * (logDet x : ℂ))‖ ^ 2)⁻¹ = _
  rw [Complex.norm_exp,← Real.exp_nat_mul,← Real.exp_neg]
  congr 1
  rw [show - (t : ℂ) * n / 2 * logDet x =
      (↑(-t * n / 2 * logDet x) : ℂ) by push_cast; rfl,Complex.ofReal_re]
  push_cast
  ring

theorem power_arch (t : ℝ) (x : GL (Fin n) ℝ) :
    power n t (arch n x) = |x.val.det| ^ t := by
  rw [power_eq,logDet_arch,System.time,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _)),
    Real.rpow_def_of_pos (abs_pos.mpr x.det_ne_zero)]

private def lift (t : ℝ) (Y : Slices n) : Slices n := fun a =>
  (power n t ((groupEquiv n).symm (a,1)) : ℂ) •
    (⟨_,real_smooth t (Y a).property⟩ : smoothGL (Fin n))

private lemma lift_eval (t : ℝ) (Y : Slices n) :
    E (lift t Y) = apply t (E Y) := by
  funext x
  have he : (groupEquiv n).symm ((groupEquiv n x).1,1) * arch n (groupEquiv n x).2 = x := by
    apply (groupEquiv n).injective
    rw [map_mul, MulEquiv.apply_symm_apply,arch_map,Prod.mk_mul_mk,mul_one,one_mul]
  have hp := congrArg (power n t) he
  rw [map_mul,power_arch] at hp
  rw [eval,← hp,Complex.ofReal_mul,mul_assoc]
  rfl

omit [NeZero n] in
private lemma path (Y : Slices n) (X : M) (g : G ℚ n) :
    HasDerivAt (fun s : ℝ => E Y (g * arch n (expGL (s • X)))) (lie (arch n) X (E Y) g) 0 := by
  change HasDerivAt (fun s : ℝ => flatten n Y (groupEquiv n (g * arch n (expGL (s • X)))))
    (lie (arch n) X (realize (groupEquiv n) Y) g) 0
  rw [real_lie]
  simp only [map_mul, arch_map, flatten, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul,
    Prod.snd_mul, mul_one]
  change HasDerivAt _ ((lieDeriv X (Y (groupEquiv n g).1)).val (groupEquiv n g).2) 0
  rw [coe_lieDeriv,lieDerivFun_eq_fderiv (Y (groupEquiv n g).1).property]
  exact hasDerivAt_lieDerivFun (Y (groupEquiv n g).1).property _ _

private lemma lie_shift (t : ℝ) (X : M) (Y : Slices n) (g : G ℚ n) :
    lie (arch n) X (apply t (E Y)) g =
      (power n t g : ℂ) * (lie (arch n) X (E Y) g + ↑(X.trace * t) * E Y g) := by
  have h := (((real_flow t X).ofReal_comp.const_mul (power n t g : ℂ)).fun_mul (path Y X g)).deriv
  change deriv (fun s : ℝ => apply t (E Y) (g * arch n (expGL (s • X)))) 0 = _
  simp only [eval,map_mul,power_arch,Complex.ofReal_mul]
  simp only [zero_smul,expGL_zero,Units.val_one,Matrix.det_one,abs_one,Real.one_rpow,
    Complex.ofReal_one,mul_one,map_one] at h
  rw [h,Complex.ofReal_mul]
  ring

omit [NeZero n] in
private lemma elementary (i j : Fin n) (g : G ℚ n) (f : Space n) :
    elementaryLieDerivative (arch n) i j f g = lie (arch n) (single i j 1) f g := by
  have hz : lie (arch n) (single i j RCLike.I) f g = 0 := by
    rw [show (RCLike.I : ℝ) = 0 from rfl,Matrix.single_zero]
    change deriv (fun s : ℝ => f (g * arch n (expGL (s • (0 : M))))) 0 = 0
    simp
  simp only [elementaryLieDerivative,hz,mul_zero,sub_zero,Module.finrank_self,Nat.cast_one,div_one]

private def word (σ : Equiv.Perm (Fin n)) (bs : List (Fin n)) (v : ℂ) (f : Space n) : Space n :=
  bs.foldr (fun b f x => elementaryLieDerivative (arch n) (σ b) b f x +
      if σ b = b then (v + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) f

private lemma word_shift (t : ℝ) (v : ℂ) (σ : Equiv.Perm (Fin n)) (Y : Slices n)
    (bs : List (Fin n)) :
    ∃ Z : Slices n, word σ bs (v + t) (E Y) = E Z ∧
      word σ bs v (apply t (E Y)) = apply t (E Z) := by
  induction bs with
  | nil => exact ⟨Y,rfl,rfl⟩
  | cons i bs ih =>
    obtain ⟨Z,h₁,h₂⟩ := ih
    let X : M := single (σ i) i 1
    let A : Slices n := fun a => lieDeriv X (Z a)
    have hl : lie (arch n) X (E Z) = E A := real_lie X Z
    let c := v + t + ((n : ℂ) - 1) / 2 - i.val
    refine ⟨A + (if σ i = i then c else 0) • Z,?_,?_⟩
    · funext g
      change elementaryLieDerivative (arch n) (σ i) i (word σ bs (v + t) (E Y)) g +
        (if σ i = i then c * word σ bs (v + t) (E Y) g else 0) = _
      rw [h₁,elementary, map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← hl]
      split <;> simp [X]
    funext g
    change elementaryLieDerivative (arch n) (σ i) i (word σ bs v (apply t (E Y))) g +
      (if σ i = i then (v + ((n : ℂ) - 1) / 2 - i.val) * word σ bs v (apply t (E Y)) g else 0) = _
    rw [h₂,elementary,lie_shift, map_add,map_smul,eval,eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← hl]
    by_cases h : σ i = i
    · simp only [h,↓reduceIte,X,trace_single_eq_same,one_mul,c]
      ring
    simp only [h,↓reduceIte,trace_single_eq_of_ne _ _ _ h,zero_mul,Complex.ofReal_zero,add_zero,X]

theorem capelli_shift (t : ℝ) (hf : IsAut f) (v : ℂ) :
    capelli (arch n) v (apply t f) = apply t (capelli (arch n) (v + t) f) := by
  obtain ⟨Y,rfl⟩ := slices_of_aut hf
  funext g
  rw [eval,capelli,capelli,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  obtain ⟨Z,h₁,h₂⟩ := word_shift t v σ Y (List.finRange n)
  change _ * word σ (List.finRange n) v (apply t (E Y)) g =
    _ * (_ * word σ (List.finRange n) (v + t) (E Y) g)
  rw [h₁,h₂,eval,mul_left_comm]

theorem eigen (t : ℝ) (hf : IsAut f) {χ : ℂ → ℂ}
    (hc : ∀ v, capelli (arch n) v f = χ v • f) (v : ℂ) :
    capelli (arch n) v (apply t f) = χ (v + t) • apply t f := by
  rw [capelli_shift t hf,hc,map_smul]

private def stabilizer (f : Space n) : Subgroup (GL (Fin n) F) where
  carrier := {k | rt (finiteAdelicInclusion k) f = f}
  one_mem' := by funext g; simp [rt]
  mul_mem' := by
    intro x y hx hy
    funext g
    change f (g * finiteAdelicInclusion (x*y)) = f g
    rw [map_mul,← mul_assoc]
    exact (congrFun hy _).trans (congrFun hx _)
  inv_mem' := by
    intro x hx
    funext g
    exact (show f (g * finiteAdelicInclusion x⁻¹) =
      f (g * finiteAdelicInclusion x⁻¹ * finiteAdelicInclusion x) from
        (congrFun hx _).symm).trans (by rw [map_inv,inv_mul_cancel_right])

omit [NeZero n] in
private theorem level (t : ℝ) (hf : IsAut f) :
    IsOpen {k | rt (finiteAdelicInclusion k) (apply t f) = apply t f} := by
  have h : IsOpen (integralUnits : Set Fˣ) :=
    (integral_open.preimage Units.continuous_val).inter
      (integral_open.preimage Units.continuous_coe_inv)
  have hd : IsOpen {k : GL (Fin n) F | GeneralLinearGroup.det k ∈ integralUnits} :=
    h.preimage GeneralLinearGroup.continuous_det
  apply (stabilizer (apply t f)).isOpen_of_mem_nhds (g := 1)
  filter_upwards [hf.level.mem_nhds (stabilizer f).one_mem,
    hd.mem_nhds (show GeneralLinearGroup.det (1 : GL (Fin n) F) ∈ integralUnits by
      rw [map_one]; exact integralUnits.one_mem)] with k hk hu
  have hz : logDet (finiteAdelicInclusion k) = 0 := by
    rw [logDet,finite_rm,finite_fm,System.time,Units.val_one,Matrix.det_one,abs_one,
      Real.log_one,zero_div,zero_add,modulus_integral hu, Real.log_one,zero_div]
  have hv : power n t (finiteAdelicInclusion k) = 1 := by rw [power_eq,hz];simp
  funext g
  change apply t f (g * finiteAdelicInclusion k) = apply t f g
  rw [eval,map_mul,hv,mul_one,eval]
  exact congrArg (_ * ·) (congrFun hk _)

omit [NeZero n] in
private theorem compact (t : ℝ) (hf : IsAut f) :
    FiniteDimensional ℂ (Submodule.span ℂ
      {ψ | ∃ k ∈ UnitaryMatrices n (InfiniteAdeleSpace ℚ), ψ = rt (jArch k) (apply t f)}) := by
  let V := Submodule.span ℂ
      {ψ | ∃ k ∈ UnitaryMatrices n (InfiniteAdeleSpace ℚ), ψ = rt (jArch k) f}
  have : FiniteDimensional ℂ V := hf.compactFinite
  apply Submodule.finiteDimensional_of_le (S₂ := V.map (apply t))
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  refine ⟨rt (jArch k) f,Submodule.subset_span ⟨k,hk,rfl⟩,?_⟩
  funext g
  have he : power n t (jArch k) = 1 := twist_compact _ k hk
  simp only [rt,eval,map_mul,he,mul_one]

omit [NeZero n] in
private lemma capelli_smul (Y : Slices n) (c v : ℂ) :
    capelli (arch n) v (c • E Y) = c • capelli (arch n) v (E Y) := by
  rw [← map_smul]
  change capelli (arch n) v (realize (groupEquiv n) (c • Y)) =
    c • capelli (arch n) v (realize (groupEquiv n) Y)
  rw [capelli_action,capelli_action]
  have h : act (capelliElement n v) (c • Y) = c • act (capelliElement n v) Y := by
    funext x
    exact map_smul (envelopingAction (capelliElement n v)) c (Y x)
  rw [h]
  rfl

theorem aut (t : ℝ) (hf : IsAut f) {χ : ℂ → ℂ}
    (hc : ∀ v, capelli (arch n) v f = χ v • f) : IsAut (apply t f) where
  level := level t hf
  compactFinite := compact t hf
  smooth g := by
    obtain ⟨Y,rfl⟩ := slices_of_aut hf
    rw [← lift_eval]
    let Z := lift t Y
    obtain ⟨Φ,hΦ,hv⟩ := smooth_mixed (Z (groupEquiv n g).1) (groupEquiv n g).2
    exact ⟨Φ,hΦ,fun h => (mixed_apply Z g h).trans (hv h)⟩
  inv γ g := by
    simp only [eval,power,map_mul,twist_rational,hf.inv,one_mul]
  growth g := by
    obtain ⟨Y,rfl⟩ := slices_of_aut hf
    rw [← lift_eval]
    apply transported_growth
    intro a
    exact (real_growth t (return_growth (groupEquiv n) jArch mixed_map Y hf.growth a)).const_mul _
  centreFinite := by
    obtain ⟨Y,rfl⟩ := slices_of_aut hf
    have he := eigen t hf hc
    rw [← lift_eval] at he ⊢
    let x := E (lift t Y)
    let U := Submodule.span ℂ {x}
    have hx : x ∈ U := Submodule.subset_span (Set.mem_singleton x)
    refine ⟨U,by unfold U; infer_instance,hx,infinity_test ?_⟩
    intro v ψ hψ
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hψ
    rw [capelli_smul,he]
    exact U.smul_mem _ (U.smul_mem _ hx)

end GlnChallenge.Draft.Rational.NormTwist
end
#print axioms GlnChallenge.Draft.Rational.NormTwist.aut
#print axioms GlnChallenge.Draft.Rational.NormTwist.eigen
#print axioms GlnChallenge.Draft.Rational.NormTwist.nonzero
