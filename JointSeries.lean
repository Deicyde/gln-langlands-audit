import ExactOperators
import HeckeSeries
import Separate

/-! # Simultaneous separation of the two generating series -/
noncomputable section
namespace GlnChallenge.Draft.Rational.Operators
open NumberField Matrix
open RamanujanSelberg (G Pl)
open KTypes (Space Fixed)
open JointCenter Smooth Constituents Separate
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false

variable {n r s : ℕ}
abbrev Op (n : ℕ) := Module.End ℂ (Space n)

def Supported (S : Set (Pl ℚ)) (A : Op n) : Prop :=
  (∃ t, A = central n t) ∨ ∃ v ∈ S, ∃ u a z, A = series v u a z

theorem mixed (v : Pl ℚ) (u : (v.adicCompletion ℚ)ˣ)
    (a : ℝ) (z t : ℂ) (Y : Slices n) :
    central n t (series v u a z (ev (groupEquiv n) Y)) =
    series v u a z (central n t (ev (groupEquiv n) Y)) := by
  simp only [series,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,mixed_comm]

theorem commutes {S : Set (Pl ℚ)} {A B : Op n} (hA : Supported S A) (hB : Supported S B)
    {f : Space n} (hk : ∀ v ∈ S, Fixed v f)
    (hy : ∃ Y : Slices n, ev (groupEquiv n) Y = f) : A (B f) = B (A f) := by
  obtain ⟨Y,rfl⟩ := hy
  rcases hA with ⟨t,rfl⟩|⟨v,hv,u,a,z,rfl⟩ <;>
    rcases hB with ⟨t',rfl⟩|⟨w,hw,u',a',z',rfl⟩
  · exact central_comm _ _ _
  · exact mixed _ _ _ _ _ _
  · exact (mixed _ _ _ _ _ _).symm
  simp only [series,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [comm v w _ _ (hk v hv),smul_comm]

theorem fixed_columns {X : Type} {H : X → Space n} {v : Pl ℚ}
    (h : ∀ b, Fixed v (H b)) {f : Space n} (hf : f ∈ columns H) : Fixed v f := by
  have hs : columns H ≤ (KTypes.localRep v).subgroupInvariants (RamanujanSelberg.KO v n) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun b =>
      Representation.mem_subgroupInvariants.mpr (h b))
  exact Representation.mem_subgroupInvariants.mp (hs hf)

def Paired (S : Set (Pl ℚ)) (H : G ℚ s → Space r) (f : Space r) (g : Space s) : Prop :=
  ∀ (A : Op r) (B : Op s) (d : ℂ), Supported S A → d ≠ 0 →
    (∀ x y, B (fun z => A (H z) x) y = d * H y x) →
      ∃ a b : ℂ, A f = a • f ∧ B g = b • g ∧ a*b = d

theorem extract (S : Set (Pl ℚ)) (H : G ℚ s → Space r) (hn : H ≠ 0)
    (hd : FiniteDimensional ℂ (columns H)) (hk : ∀ v ∈ S, ∀ b, Fixed v (H b))
    (hy : ∀ f ∈ columns H, ∃ Y : Slices r, ev (groupEquiv r) Y = f) :
    ∃ f ∈ columns H, ∃ g ∈ columns (Separate.row H), f ≠ 0 ∧ g ≠ 0 ∧ Paired S H f g := by
  let ι := {i : Op r × Op s × ℂ // Supported S i.1 ∧ i.2.2 ≠ 0 ∧
    ∀ x y, i.2.1 (fun z => i.1 (H z) x) y = i.2.2 * H y x}
  have hc (i j : ι) (f) (hf : f ∈ columns H) :
      i.val.1 (j.val.1 f) = j.val.1 (i.val.1 f) :=
    commutes i.property.1 j.property.1 (fun v hv => fixed_columns (hk v hv) hf) (hy f hf)
  obtain ⟨f,hf,g,hg,nf,ng,e⟩ :=
    Separate.separate H hn (fun i : ι => i.val.1) (fun i => i.val.2.1)
      (fun i => i.val.2.2) (fun i => i.property.2.1) (fun i => i.property.2.2) hc
  exact ⟨f,hf,g,hg,nf,ng,fun A B d hA h0 he => e ⟨(A,B,d),hA,h0,he⟩⟩

end GlnChallenge.Draft.Rational.Operators
end
#print axioms GlnChallenge.Draft.Rational.Operators.extract
