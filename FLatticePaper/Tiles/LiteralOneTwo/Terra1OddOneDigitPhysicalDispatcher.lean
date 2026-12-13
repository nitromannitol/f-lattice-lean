import FLatticePaper.Tiles.LiteralOneOne.Terra1OneOneCompleteDispatcher
import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoOrderedDispatcher
import FLatticePaper.Tiles.LiteralOneTwo.Terra1SwappedOneThreeOrderedDispatcher

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace FLatticePaper.Tiles.Terra1OddOneDigitPhysicalDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak ChildGlue ThreeOneOddOrderedDispatch

def child (d : Digit) : Word := [Digit.one, d]
def oddRegister : Digit → Word
  | .one => [Digit.one]
  | .two => [Digit.one]
  | .three => []
def evenRegister : Digit → Word
  | .one => [Digit.one]
  | .two => []
  | .three => [Digit.one]

theorem actual_registers (d : Digit) :
    regsAt (child d) = (some (oddRegister d), some (evenRegister d)) := by
  cases d <;> decide

def sourceI (j : Fin 4) : Fin 4 := RotationOffsets.evenPToOddQ true j
def sourceJ (i : Fin 2) : Fin 2 := RotationOffsets.evenQToOddP true i

theorem inverse_indices (i : Fin 2) (j : Fin 4) :
    RotationOffsets.evenPToOddQ true (sourceI j) = j ∧
    RotationOffsets.evenQToOddP true (sourceJ i) = i := by
  constructor
  · fin_cases j <;> rfl
  · fin_cases i <;> rfl

abbrev oddCells (d : Digit) (i : Fin 2) : CellTile :=
  shift (cellTileOf (oddTile (oddRegister d))) ((oddP (child d)).getD i.val 0)
abbrev evenCells (d : Digit) (j : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile (evenRegister d))) ((oddQ (child d)).getD j.val 0)

def oddBlock (d : Digit) (i : Fin 2) (j : Fin 4) : List (Site × Site) :=
  match d with
  | .one => Terra1OneOneCompleteDispatcher.oddBlock i j
  | .two => Terra1OddOneTwoPhysicalDispatcher.oddBlock i j
  | .three => Terra1SwappedOneThreePhysicalDispatcher.targetPBlock (sourceI j) (sourceJ i)
def evenBlock (d : Digit) (i : Fin 2) (j : Fin 4) : List (Site × Site) :=
  match d with
  | .one => Terra1OneOneCompleteDispatcher.evenBlock i j
  | .two => Terra1OddOneTwoPhysicalDispatcher.evenBlock i j
  | .three => Terra1SwappedOneThreePhysicalDispatcher.targetQBlock (sourceI j) (sourceJ i)

theorem reverse_order (d : Digit) (i : Fin 2) (j : Fin 4) :
    evenBlock d i j = reverseEdges (oddBlock d i j) := by
  cases d with
  | one => rfl
  | two => rfl
  | three =>
    change Terra1SwappedOneThreePhysicalDispatcher.targetQBlock (sourceI j) (sourceJ i) =
      reverseEdges (Terra1SwappedOneThreePhysicalDispatcher.targetPBlock (sourceI j) (sourceJ i))
    rw [Terra1SwappedOneThreePhysicalDispatcher.reverse_order, reverseEdges_involutive]

theorem three_odd_physical_iff (i : Fin 2) (j : Fin 4) (e : Site × Site) :
    e ∈ oddBlock .three i j ↔ e ∈ CellTile.boundaryEdges (oddCells .three i) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (evenCells .three j) := by
  have h := Terra1SwappedOneThreePhysicalDispatcher.target_p_physical_iff (sourceI j) (sourceJ i) e
  change e ∈ Terra1SwappedOneThreePhysicalDispatcher.targetPBlock (sourceI j) (sourceJ i) ↔
    e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile []))
      ((oddP [Digit.one, Digit.three]).getD (RotationOffsets.evenQToOddP true (sourceJ i)).val 0)) ∧
    (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile [Digit.one]))
      ((oddQ [Digit.one, Digit.three]).getD (RotationOffsets.evenPToOddQ true (sourceI j)).val 0)) at h
  rw [(inverse_indices i j).1, (inverse_indices i j).2] at h
  exact h

theorem three_even_physical_iff (i : Fin 2) (j : Fin 4) (e : Site × Site) :
    e ∈ evenBlock .three i j ↔ e ∈ CellTile.boundaryEdges (evenCells .three j) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (oddCells .three i) := by
  have h := Terra1SwappedOneThreePhysicalDispatcher.target_q_physical_iff (sourceI j) (sourceJ i) e
  change e ∈ Terra1SwappedOneThreePhysicalDispatcher.targetQBlock (sourceI j) (sourceJ i) ↔
    e ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile [Digit.one]))
      ((oddQ [Digit.one, Digit.three]).getD (RotationOffsets.evenPToOddQ true (sourceI j)).val 0)) ∧
    (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile []))
      ((oddP [Digit.one, Digit.three]).getD (RotationOffsets.evenQToOddP true (sourceJ i)).val 0)) at h
  rw [(inverse_indices i j).1, (inverse_indices i j).2] at h
  exact h

theorem odd_physical_iff (d : Digit) (i : Fin 2) (j : Fin 4) (e : Site × Site) :
    e ∈ oddBlock d i j ↔ e ∈ CellTile.boundaryEdges (oddCells d i) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (evenCells d j) := by
  cases d with
  | one => exact Terra1OneOneCompleteDispatcher.odd_physical_iff i j e
  | two => exact Terra1OddOneTwoPhysicalDispatcher.odd_physical_iff i j e
  | three => exact three_odd_physical_iff i j e

theorem even_physical_iff (d : Digit) (i : Fin 2) (j : Fin 4) (e : Site × Site) :
    e ∈ evenBlock d i j ↔ e ∈ CellTile.boundaryEdges (evenCells d j) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (oddCells d i) := by
  cases d with
  | one => exact Terra1OneOneCompleteDispatcher.even_physical_iff i j e
  | two => exact Terra1OddOneTwoPhysicalDispatcher.even_physical_iff i j e
  | three => exact three_even_physical_iff i j e

theorem physical_dispatch (d : Digit) (i : Fin 2) (j : Fin 4) :
    evenBlock d i j = reverseEdges (oddBlock d i j) ∧
    (∀ e, e ∈ oddBlock d i j ↔ e ∈ CellTile.boundaryEdges (oddCells d i) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (evenCells d j)) ∧
    (∀ e, e ∈ evenBlock d i j ↔ e ∈ CellTile.boundaryEdges (evenCells d j) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (oddCells d i)) :=
  ⟨reverse_order d i j, odd_physical_iff d i j, even_physical_iff d i j⟩
end FLatticePaper.Tiles.Terra1OddOneDigitPhysicalDispatcher
