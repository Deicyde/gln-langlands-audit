import SatakeUnramified
import GraphLift
import ResidueMap

/-!
# Counting the intermediate Hecke cosets

The residue space of a lattice determines its coset. Reduced column
bases over the residue field give a disjoint cell decomposition. Each
basis lifts to an integral shear times the diagonal uniformizer matrix.
This proves the precise multiplicities for every prime and every index.
-/
noncomputable section
namespace GlnChallenge.Draft
open NumberField Matrix GlnChallenge.Draft.Lattice
open RamanujanSelberg (Pl Unif KO blockScalarDiagonal)
open LocalCorrespondence (lf)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false

private theorem initial_card {i n : ℕ} (hi : i ≤ n) :
    (Finset.univ.filter fun j : Fin n => j.val < i).card = i := by
  rcases hi.eq_or_lt with rfl | h
  · simp
  · have he : (Finset.univ.filter fun j : Fin n => j.val < i) = Finset.Iio (⟨i,h⟩ : Fin n) := by
      ext a
      rw [Finset.mem_filter, Finset.mem_Iio, and_iff_right (Finset.mem_univ _)]
      rfl
    rw [he, Fin.card_Iio]

private theorem coord_rank {k : Type} [Field k] {n : ℕ} (I : Finset (Fin n)) :
    Module.finrank k (Lattice.coord I k) = n - I.card := by
  have he : Lattice.coord I k = Residue.graph (J := I) (fun _ => (0 : k)) := by
    ext x
    rw [Residue.mem_graph]
    change (∀ i ∈ I, x i = 0) ↔ _
    simp [Residue.entry]
  rw [he, Residue.graph_rank]

theorem integralCells : IntegralCells := by
  intro n _ v z hz i hi
  let R := (v.adicCompletionIntegers ℚ).toSubring
  let I := Finset.univ.filter fun j : Fin n => j.val < i
  have hc : I.card = i := initial_card hi
  have he : blockScalarDiagonal (n := n) i z = Lattice.d I z := by
    apply Units.ext
    change Matrix.diagonal (fun j : Fin n => if j.val < i then z.val else 1) =
      Matrix.diagonal (fun j : Fin n => if j ∈ I then z.val else 1)
    simp [I]
  rw [he]
  obtain ⟨hz',k,hk,hf,r,hq,hr,test⟩ := residueMap hz
  obtain ⟨U,hu,hd,hg⟩ := classify hz' test I
  have rank (b) (hb : b ∈ Lattice.orbit R I z) : Module.finrank k (U b) = n - i := by
    rw [hd b hb, coord_rank, hc]
  have onto (J : Finset (Fin n)) (hj : J.card = i) (a : Residue.Slots J → k) :
      ∃ b ∈ Lattice.orbit R I z, U b = Residue.graph a := by
    obtain ⟨g,hg',_⟩ := Lattice.lift hr J a z
    obtain ⟨hm,he'⟩ := hg J (hc.trans hj.symm) g
    exact ⟨_,hm,he'.trans hg'⟩
  obtain ⟨B,t,hB,ht,count⟩ := Residue.enumerate hi _ U hu rank onto
  refine ⟨B,t,hB,?_,?_⟩
  · intro b hb
    obtain ⟨hj,a,ha⟩ := ht b hb
    obtain ⟨g,hg',htri,hdiag⟩ := Lattice.lift hr _ a z
    obtain ⟨hm,he'⟩ := hg (t b) (hc.trans hj.symm) g
    have hb' : b ∈ Lattice.orbit R I z := by rw [← hB]; exact hb
    exact ⟨hj, _, hu hm hb' ((he'.trans hg').trans ha.symm), htri, hdiag⟩
  · intro J hJ
    exact (count J hJ).trans (by rw [hq]; rfl)

theorem triangularCount : TriangularCount := countOfCells integralCells

theorem intermediateOfQuotients (h : type_of% Results.words) (q : PowerQuotients) :
    IntermediateSatake :=
  intermediateOfPower h q (transformOfCount triangularCount)

end GlnChallenge.Draft
end
#print axioms GlnChallenge.Draft.integralCells
#print axioms GlnChallenge.Draft.triangularCount
#print axioms GlnChallenge.Draft.intermediateOfQuotients
