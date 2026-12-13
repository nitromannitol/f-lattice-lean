import FLatticePaper.Tiles.ThreeOneOddFirstSecondPhysical
import FLatticePaper.Tiles.ThreeOneOddPeriodMatePhysical
import FLatticePaper.Tiles.ThreeOneOddFirstFourthPhysicalEmpty
import FLatticePaper.Tiles.ThreeOneOddDisjointPhysical

/-! The six ordinary first-odd repeated-parent physical interfaces. -/
namespace FLatticePaper.Tiles.ThreeOneOddSameParentPhysicalDispatch

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeOneHorizontal FixedInterfaceExact

def cells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD i.val 0)

def physicalCase (k : ℕ) (i j : Fin 4) (e : Site × Site) : Prop :=
  (i = 0 ∧ j = 1 ∧ (e = ThreeOneOddFirstSecondPhysical.highEdge k ∨ e = ThreeOneOddFirstSecondPhysical.lowEdge k)) ∨
  (i = 0 ∧ j = 2 ∧ False) ∨
  (i = 0 ∧ j = 3 ∧ False) ∨
  (i = 1 ∧ j = 2 ∧ False) ∨
  (i = 1 ∧ j = 3 ∧ False) ∨
  (i = 2 ∧ j = 3 ∧ (e = ThreeOneOddPeriodMatePhysical.highEdge k ∨ e = ThreeOneOddPeriodMatePhysical.lowEdge k))

theorem ordered (k : ℕ) (i j : Fin 4) (hij : i < j) (e : Site × Site) :
    e ∈ sharedEdges (cells k i) (cells k j) ↔ physicalCase k i j e := by
  have hi_bound := i.isLt
  have hj_bound := j.isLt
  have hv : i.val < j.val := hij
  have hpairs : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨
      (i.val = 0 ∧ j.val = 3) ∨ (i.val = 1 ∧ j.val = 2) ∨
      (i.val = 1 ∧ j.val = 3) ∨ (i.val = 2 ∧ j.val = 3) := by omega
  rcases hpairs with h01 | h02 | h03 | h12 | h13 | h23
  · have hi : i = (0 : Fin 4) := Fin.ext (by simpa using h01.1)
    have hj : j = (1 : Fin 4) := Fin.ext (by simpa using h01.2)
    subst i
    subst j
    simpa [physicalCase, Fin.ext_iff, cells, ThreeOneOddFirstSecondPhysical.cells] using
      ThreeOneOddFirstSecondPhysical.physical_shared_iff k e
  · have hi : i = (0 : Fin 4) := Fin.ext (by simpa using h02.1)
    have hj : j = (2 : Fin 4) := Fin.ext (by simpa using h02.2)
    subst i
    subst j
    have hcase : physicalCase k (0 : Fin 4) (2 : Fin 4) e ↔ False := by
      simp [physicalCase, Fin.ext_iff]
    simp only [hcase, iff_false]
    change e ∉ sharedEdges (cells k (0 : Fin 4)) (cells k (2 : Fin 4))
    have hempty : sharedEdges (cells k (0 : Fin 4)) (cells k (2 : Fin 4)) = ∅ := by
      exact (ThreeOneOddDisjointPhysical.far_pairs k).1.1
    rw [hempty]
    simp
  · have hi : i = (0 : Fin 4) := Fin.ext (by simpa using h03.1)
    have hj : j = (3 : Fin 4) := Fin.ext (by simpa using h03.2)
    subst i
    subst j
    have hcase : physicalCase k (0 : Fin 4) (3 : Fin 4) e ↔ False := by
      simp [physicalCase, Fin.ext_iff]
    simp only [hcase, iff_false]
    change e ∉ sharedEdges (cells k (0 : Fin 4)) (cells k (3 : Fin 4))
    have hempty : sharedEdges (cells k (0 : Fin 4)) (cells k (3 : Fin 4)) = ∅ := by
      exact ThreeOneOddFirstFourthPhysicalEmpty.forward_empty k
    rw [hempty]
    simp
  · have hi : i = (1 : Fin 4) := Fin.ext (by simpa using h12.1)
    have hj : j = (2 : Fin 4) := Fin.ext (by simpa using h12.2)
    subst i
    subst j
    have hcase : physicalCase k (1 : Fin 4) (2 : Fin 4) e ↔ False := by
      simp [physicalCase, Fin.ext_iff]
    simp only [hcase, iff_false]
    change e ∉ sharedEdges (cells k (1 : Fin 4)) (cells k (2 : Fin 4))
    have hempty : sharedEdges (cells k (1 : Fin 4)) (cells k (2 : Fin 4)) = ∅ := by
      exact (ThreeOneOddDisjointPhysical.far_pairs k).2.1.1
    rw [hempty]
    simp
  · have hi : i = (1 : Fin 4) := Fin.ext (by simpa using h13.1)
    have hj : j = (3 : Fin 4) := Fin.ext (by simpa using h13.2)
    subst i
    subst j
    have hcase : physicalCase k (1 : Fin 4) (3 : Fin 4) e ↔ False := by
      simp [physicalCase, Fin.ext_iff]
    simp only [hcase, iff_false]
    change e ∉ sharedEdges (cells k (1 : Fin 4)) (cells k (3 : Fin 4))
    have hempty : sharedEdges (cells k (1 : Fin 4)) (cells k (3 : Fin 4)) = ∅ := by
      exact (ThreeOneOddDisjointPhysical.far_pairs k).2.2.1
    rw [hempty]
    simp
  · have hi : i = (2 : Fin 4) := Fin.ext (by simpa using h23.1)
    have hj : j = (3 : Fin 4) := Fin.ext (by simpa using h23.2)
    subst i
    subst j
    simpa [physicalCase, Fin.ext_iff, sharedEdges, Set.mem_setOf_eq,
      cells, ThreeOneOddPeriodMatePhysical.cells, ThreeOneOddPeriodMateTranslation.cells] using
      ThreeOneOddPeriodMatePhysical.physical_shared_iff k e

theorem reversed (k : ℕ) (i j : Fin 4) (hij : i < j) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k j) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (cells k i)) ↔
    physicalCase k i j (e.2, e.1) := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using ordered k i j hij (e.2, e.1)

end FLatticePaper.Tiles.ThreeOneOddSameParentPhysicalDispatch
