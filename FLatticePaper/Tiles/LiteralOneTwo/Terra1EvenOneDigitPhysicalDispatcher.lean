import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneDigitPhysicalDispatcher
import FLatticePaper.Tiles.LiteralOneOne.Terra1EvenOneOnePhysicalDispatcher
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoCompleteDispatcher
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneThreePhysicalDispatcher

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace FLatticePaper.Tiles.Terra1EvenOneDigitPhysicalDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak ChildGlue ThreeOneOddOrderedDispatch
open Terra1OddOneDigitPhysicalDispatcher

/-- Invert the phase-zero native even-P and even-Q index maps. -/
def sourceJ (i : Fin 4) : Fin 4 := RotationOffsets.oddQToEvenP false i
def sourceI (j : Fin 2) : Fin 2 := RotationOffsets.oddPToEvenQ false j

theorem inverse_indices (i : Fin 4) (j : Fin 2) :
    RotationOffsets.oddQToEvenP false (sourceJ i) = i ∧
    RotationOffsets.oddPToEvenQ false (sourceI j) = j := by
  constructor
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl

abbrev oddCells (d : Digit) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (oddRegister d))) ((evenP (child d)).getD i.val 0)
abbrev evenCells (d : Digit) (j : Fin 2) : CellTile :=
  shift (cellTileOf (evenTile (evenRegister d))) ((evenQ (child d)).getD j.val 0)

def oddBlock (d : Digit) (i : Fin 4) (j : Fin 2) : List (Site × Site) :=
  match d with
  | .one => Terra1EvenOneOnePhysicalDispatcher.targetPBlock (sourceI j) (sourceJ i)
  | .two => Terra1EvenOneTwoCompleteDispatcher.oddBlock i j
  | .three => Terra1EvenOneThreePhysicalDispatcher.targetPBlock i j

def evenBlock (d : Digit) (i : Fin 4) (j : Fin 2) : List (Site × Site) :=
  match d with
  | .one => Terra1EvenOneOnePhysicalDispatcher.targetQBlock (sourceI j) (sourceJ i)
  | .two => Terra1EvenOneTwoCompleteDispatcher.evenBlock i j
  | .three => Terra1EvenOneThreePhysicalDispatcher.targetQBlock i j

theorem reverse_order (d : Digit) (i : Fin 4) (j : Fin 2) :
    evenBlock d i j = reverseEdges (oddBlock d i j) := by
  cases d with
  | one =>
    change Terra1EvenOneOnePhysicalDispatcher.targetQBlock (sourceI j) (sourceJ i) =
      reverseEdges (Terra1EvenOneOnePhysicalDispatcher.targetPBlock (sourceI j) (sourceJ i))
    rw [Terra1EvenOneOnePhysicalDispatcher.reverse_order, reverseEdges_involutive]
  | two => rfl
  | three =>
    change Terra1EvenOneThreePhysicalDispatcher.targetQBlock i j =
      reverseEdges (Terra1EvenOneThreePhysicalDispatcher.targetPBlock i j)
    rw [Terra1EvenOneThreePhysicalDispatcher.reverse_order, reverseEdges_involutive]

theorem one_odd_physical_iff (i : Fin 4) (j : Fin 2) (e : Site × Site) :
    e ∈ oddBlock .one i j ↔ e ∈ CellTile.boundaryEdges (oddCells .one i) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (evenCells .one j) := by
  have h := Terra1EvenOneOnePhysicalDispatcher.target_p_physical_iff (sourceI j) (sourceJ i) e
  change e ∈ Terra1EvenOneOnePhysicalDispatcher.targetPBlock (sourceI j) (sourceJ i) ↔
    e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile [Digit.one]))
      ((evenP [Digit.one, Digit.one]).getD (RotationOffsets.oddQToEvenP false (sourceJ i)).val 0)) ∧
    (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile [Digit.one]))
      ((evenQ [Digit.one, Digit.one]).getD (RotationOffsets.oddPToEvenQ false (sourceI j)).val 0)) at h
  rw [(inverse_indices i j).1, (inverse_indices i j).2] at h
  exact h

theorem one_even_physical_iff (i : Fin 4) (j : Fin 2) (e : Site × Site) :
    e ∈ evenBlock .one i j ↔ e ∈ CellTile.boundaryEdges (evenCells .one j) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (oddCells .one i) := by
  have h := Terra1EvenOneOnePhysicalDispatcher.target_q_physical_iff (sourceI j) (sourceJ i) e
  change e ∈ Terra1EvenOneOnePhysicalDispatcher.targetQBlock (sourceI j) (sourceJ i) ↔
    e ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile [Digit.one]))
      ((evenQ [Digit.one, Digit.one]).getD (RotationOffsets.oddPToEvenQ false (sourceI j)).val 0)) ∧
    (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile [Digit.one]))
      ((evenP [Digit.one, Digit.one]).getD (RotationOffsets.oddQToEvenP false (sourceJ i)).val 0)) at h
  rw [(inverse_indices i j).1, (inverse_indices i j).2] at h
  exact h

theorem odd_physical_iff (d : Digit) (i : Fin 4) (j : Fin 2) (e : Site × Site) :
    e ∈ oddBlock d i j ↔ e ∈ CellTile.boundaryEdges (oddCells d i) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (evenCells d j) := by
  cases d with
  | one => exact one_odd_physical_iff i j e
  | two => exact Terra1EvenOneTwoCompleteDispatcher.odd_physical_iff i j e
  | three => exact Terra1EvenOneThreePhysicalDispatcher.target_p_physical_iff i j e

theorem even_physical_iff (d : Digit) (i : Fin 4) (j : Fin 2) (e : Site × Site) :
    e ∈ evenBlock d i j ↔ e ∈ CellTile.boundaryEdges (evenCells d j) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (oddCells d i) := by
  cases d with
  | one => exact one_even_physical_iff i j e
  | two => exact Terra1EvenOneTwoCompleteDispatcher.even_physical_iff i j e
  | three => exact Terra1EvenOneThreePhysicalDispatcher.target_q_physical_iff i j e

theorem physical_dispatch (d : Digit) (i : Fin 4) (j : Fin 2) :
    evenBlock d i j = reverseEdges (oddBlock d i j) ∧
    (∀ e, e ∈ oddBlock d i j ↔ e ∈ CellTile.boundaryEdges (oddCells d i) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (evenCells d j)) ∧
    (∀ e, e ∈ evenBlock d i j ↔ e ∈ CellTile.boundaryEdges (evenCells d j) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (oddCells d i)) :=
  ⟨reverse_order d i j, odd_physical_iff d i j, even_physical_iff d i j⟩
end FLatticePaper.Tiles.Terra1EvenOneDigitPhysicalDispatcher
