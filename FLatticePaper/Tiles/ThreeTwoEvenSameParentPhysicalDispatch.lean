import FLatticePaper.Tiles.ThreeTwoEvenFirstSecondPhysicalEdges
import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdPhysicalComplete
import FLatticePaper.Tiles.SecondExitExtremePhysicalEmpty
import FLatticePaper.Tiles.ThreeTwoEvenMiddlePhysicalComplete
import FLatticePaper.Tiles.ThreeTwoEvenSecondFourthPhysicalComplete
import FLatticePaper.Tiles.ThreeTwoEvenThirdFourthPhysicalEdges

/-! All distinct ordinary second-even odd-parent physical interfaces. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenSameParentPhysicalDispatch

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven FixedInterfaceExact

/-- Actual indexed cell copies of the repeated odd parent. -/
def cells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD i.val 0)

/-- The six ordered cases; each edge is directed along the lower-index copy. -/
def physicalCase (k : ℕ) (i j : Fin 4) (e : Site × Site) : Prop :=
  (i = 0 ∧ j = 1 ∧ ∃ x y : ℤ, ThreeTwoEvenFirstSecondPhysicalEdges.edgeRow k x y ∧
    e = ThreeTwoEvenFirstSecondPhysicalEdges.westEdge x y) ∨
  (i = 0 ∧ j = 2 ∧ (e = ThreeTwoEvenFirstThirdPhysicalSpurs.lowerEdge k ∨
    e = ThreeTwoEvenFirstThirdPhysicalSpurs.upperEdge k)) ∨
  (i = 0 ∧ j = 3 ∧ False) ∨
  (i = 1 ∧ j = 2 ∧ (e = ThreeTwoEvenMiddlePhysicalComplete.firstEdge k ∨
    e = ThreeTwoEvenMiddlePhysicalComplete.secondEdge k)) ∨
  (i = 1 ∧ j = 3 ∧ (e = ThreeTwoEvenSecondFourthPhysicalComplete.lowerEdge k ∨
    e = ThreeTwoEvenSecondFourthPhysicalComplete.upperEdge k)) ∨
  (i = 2 ∧ j = 3 ∧ ∃ x y : ℤ, ThreeTwoEvenThirdFourthPhysicalEdges.edgeRow k x y ∧
    e = ThreeTwoEvenThirdFourthPhysicalEdges.westEdge x y)

/-- The exact physical interface for any two ordered distinct indices. -/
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
    simpa [physicalCase, Fin.ext_iff, cells, ThreeTwoEvenFirstSecondPhysicalEdges.cells] using
      ThreeTwoEvenFirstSecondPhysicalEdges.physical_shared_iff k e
  · have hi : i = (0 : Fin 4) := Fin.ext (by simpa using h02.1)
    have hj : j = (2 : Fin 4) := Fin.ext (by simpa using h02.2)
    subst i
    subst j
    simpa [physicalCase, Fin.ext_iff, cells, ThreeTwoEvenFirstThirdPhysicalSpurs.cells] using
      ThreeTwoEvenFirstThirdPhysicalComplete.physical_shared_iff k e
  · have hi : i = (0 : Fin 4) := Fin.ext (by simpa using h03.1)
    have hj : j = (3 : Fin 4) := Fin.ext (by simpa using h03.2)
    subst i
    subst j
    have hcase : physicalCase k (0 : Fin 4) (3 : Fin 4) e ↔ False := by
      simp [physicalCase, Fin.ext_iff]
    simp only [hcase, iff_false]
    change e ∉ sharedEdges (cells k (0 : Fin 4)) (cells k (3 : Fin 4))
    have hempty : sharedEdges (cells k (0 : Fin 4)) (cells k (3 : Fin 4)) = ∅ := by
      exact (SecondExitExtremePhysicalEmpty.ordinary k).1
    rw [hempty]
    simp
  · have hi : i = (1 : Fin 4) := Fin.ext (by simpa using h12.1)
    have hj : j = (2 : Fin 4) := Fin.ext (by simpa using h12.2)
    subst i
    subst j
    simpa [physicalCase, Fin.ext_iff, sharedEdges, Set.mem_setOf_eq,
      cells, ThreeTwoEvenExactSameParentCells.cells] using
      ThreeTwoEvenMiddlePhysicalComplete.physical_shared_iff k e
  · have hi : i = (1 : Fin 4) := Fin.ext (by simpa using h13.1)
    have hj : j = (3 : Fin 4) := Fin.ext (by simpa using h13.2)
    subst i
    subst j
    simpa [physicalCase, Fin.ext_iff, sharedEdges, Set.mem_setOf_eq,
      cells, ThreeTwoEvenSecondFourthPhysicalComplete.cells] using
      ThreeTwoEvenSecondFourthPhysicalComplete.physical_shared_iff k e
  · have hi : i = (2 : Fin 4) := Fin.ext (by simpa using h23.1)
    have hj : j = (3 : Fin 4) := Fin.ext (by simpa using h23.2)
    subst i
    subst j
    simpa [physicalCase, Fin.ext_iff, sharedEdges, Set.mem_setOf_eq,
      cells, ThreeTwoEvenThirdFourthPhysicalEdges.cells] using
      ThreeTwoEvenThirdFourthPhysicalEdges.physical_shared_iff k e

/-- Reverse the edge endpoints for the opposite directed interface. -/
theorem reversed (k : ℕ) (i j : Fin 4) (hij : i < j) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k j) ∧
      (e.2, e.1) ∈ CellTile.boundaryEdges (cells k i)) ↔
    physicalCase k i j (e.2, e.1) := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using
    ordered k i j hij (e.2, e.1)

end FLatticePaper.Tiles.ThreeTwoEvenSameParentPhysicalDispatch
