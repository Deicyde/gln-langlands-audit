import SatakeTransform

/-!
# A matrix-counting formulation of the principal-series Hecke calculation

Partition a finite double coset according to the positions of the
uniformizer on the diagonal in triangular form. The required multiplicities,
weighted by the normalizing modulus, are independent of the subset.
The hypothesis below concerns matrices, cardinalities and scalars only.
-/

noncomputable section
namespace GlnChallenge.Draft
open NumberField Matrix
open RamanujanSelberg (Pl KO Unif blockScalarDiagonal)
open LocalCorrespondence (lf Irr)
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

private theorem tensorScalars {X : Fin n → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    (L : ∀ i, Module.End ℂ (X i)) (c : Fin n → ℂ)
    (h : ∀ i x, L i x = c i • x) (u : ⨂[ℂ] i, X i) :
    PiTensorProduct.map L u = (∏ i, c i) • u := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, PiTensorProduct.map_tprod]
    simp_rw [h]
    rw [MultilinearMap.map_smul_univ, smul_comm]
  | add a b ha hb => rw [map_add, ha, hb, smul_add]

private theorem cellSum {ι X : Type} [AddCommGroup X] [Module ℂ X]
    (B : Finset ι) (t : ι → Finset (Fin n)) (i : ℕ) (u : X) (f : ι → X)
    (w : Finset (Fin n) → ℂ) (a : Fin n → ℂ) (c : ℂ)
    (hmem : ∀ b ∈ B, t b ∈ Finset.univ.powersetCard i)
    (hf : ∀ b ∈ B, f b = (w (t b) * ∏ k ∈ t b, a k) • u)
    (hcount : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
      ((B.filter fun b => t b = J).card : ℂ) * w J = c) :
    ∑ b ∈ B, f b = (c * (Finset.univ.val.map a).esymm i) • u := by
  rw [← Finset.sum_fiberwise_of_maps_to hmem, Finset.esymm_map_val, Finset.mul_sum,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro J hJ
  have hs : ∀ b ∈ B.filter (fun b => t b = J), f b = (w J * ∏ k ∈ J, a k) • u := by
    intro b hb
    obtain ⟨hb, hJ⟩ := Finset.mem_filter.mp hb
    rw [hf _ hb, hJ]
  rw [Finset.sum_congr rfl hs, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    ← mul_assoc, hcount J hJ]

def diagBlock {v : Pl ℚ} (z : (lf v).Kˣ) (J : Finset (Fin n)) (j : Fin n) :
    (lf v).G 1 :=
  blockScalarDiagonal 1 (if j ∈ J then z else 1)

def modulusWeight {v : Pl ℚ} (z : (lf v).Kˣ) (J : Finset (Fin n)) : ℂ :=
  ∏ i, (‖(diagBlock (v := v) z J i).val.det‖ : ℂ) ^ (
    (∑ j : Fin n with i < j, (1 : ℂ) - ∑ j : Fin n with j < i, (1 : ℂ)) / 2)

def TriangularCount : Prop :=
  ∀ n, 1 < n → ∀ (v : Pl ℚ) (e : (Σ _ : Fin n, Fin 1) ≃ Fin n),
    Monotone (fun a => (e.symm a).1) → ∀ z, Unif v z → ∀ i ≤ n,
    ∀ g : (lf v).G n, ∃ (B : Finset ((lf v).G n ⧸ KO v n))
      (t : ((lf v).G n ⧸ KO v n) → Finset (Fin n)),
      (B : Set _) = MulAction.orbit (KO v n)
        (QuotientGroup.mk (blockScalarDiagonal (n := n) i z) : _ ⧸ KO v n) ∧
      (∀ b ∈ B, t b ∈ Finset.univ.powersetCard i ∧
        ∃ (p k : (lf v).G n), k ∈ KO v n ∧ g * b.out = p * g * k ∧
          p.val.BlockTriangular (fun a => (e.symm a).1) ∧
          ∀ j a b', p.val (e ⟨j, a⟩) (e ⟨j, b'⟩) =
            (diagBlock (v := v) z (t b) j).val a b') ∧
      (∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        ((B.filter fun b => t b = J).card : ℂ) * modulusWeight (v := v) z J =
          (√(RamanujanSelberg.q v) : ℂ) ^ (i * (n-i)))

theorem transformOfCount (h : TriangularCount) : PrincipalTransform := by
  intro n hn v e he σ ω hω F hF hK z hz i hi
  funext g
  obtain ⟨B,t,hB,ht,hw⟩ := h n hn v e he z hz i hi g
  rw [← hB, finsum_mem_coe_finset, Finset.sum_apply, Pi.smul_apply]
  refine cellSum B t i (F g) (fun b => F (g * b.out)) (modulusWeight (v := v) z)
    (fun k => (ω k z : ℂ)) _ (fun b hb => (ht b hb).1) ?_ hw
  intro b hb
  obtain ⟨_, p, k, hk, eq, htri, hd⟩ := ht b hb
  let L := fun j => (σ j).π (diagBlock (v := v) z (t b) j)
  let c := fun j => if j ∈ t b then (ω j z : ℂ) else 1
  have hc (j : Fin n) (x : (σ j).V) : L j x = c j • x := by
    unfold L c diagBlock
    rw [hω j]
    by_cases hj : j ∈ t b <;> simp [hj]
  have prod : (∏ j, c j) = ∏ j ∈ t b, (ω j z : ℂ) :=
    Finset.prod_ite_mem_eq (t b) (fun j => (ω j z : ℂ))
  change F (g * b.out) = _
  rw [eq,hK _ hk,hF p (diagBlock (v := v) z (t b)) g htri hd]
  change modulusWeight (v := v) z (t b) • PiTensorProduct.map L (F g) = _
  rw [tensorScalars L c hc, prod, smul_smul]

theorem intermediateOfCount (h : type_of% Results.words) (support : PrincipalSupport)
    (count : TriangularCount) : IntermediateSatake :=
  intermediateOfTransform h support (transformOfCount count)

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.transformOfCount
#print axioms GlnChallenge.Draft.intermediateOfCount
