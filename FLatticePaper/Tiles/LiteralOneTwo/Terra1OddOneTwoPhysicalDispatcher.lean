import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoFourTranslations
import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoRemainingPhysical

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1OddOneTwoPhysicalDispatcher
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak ChildGlue ThreeOneOddOrderedDispatch

abbrev node : Word := [Digit.one, Digit.two]
abbrev oddCells (i : Fin 2) : CellTile := Terra1OddOneTwoRemainingPhysical.oddCells i
abbrev evenCells (j : Fin 4) : CellTile := Terra1OddOneTwoRemainingPhysical.evenCells j

/-- The four translated lists and the four checked remaining lists, in odd direction. -/
def oddBlock (i : Fin 2) (j : Fin 4) : List (Site × Site) :=
  match i.val, j.val with
  | 0, 0 => Terra1OddOneTwoFourTranslations.oddBlock 0
  | 0, 2 => Terra1OddOneTwoFourTranslations.oddBlock 1
  | 1, 1 => Terra1OddOneTwoFourTranslations.oddBlock 2
  | 1, 3 => Terra1OddOneTwoFourTranslations.oddBlock 3
  | _, _ => Terra1OddOneTwoRemainingPhysical.sharedOdd i j

/-- The even-directed list retains the exact opposite order and direction. -/
def evenBlock (i : Fin 2) (j : Fin 4) : List (Site × Site) := reverseEdges (oddBlock i j)

/-- All eight actual odd-directed physical boundary predicates. -/
theorem odd_physical_iff (i : Fin 2) (j : Fin 4) (e : Site × Site) :
    e ∈ oddBlock i j ↔ e ∈ CellTile.boundaryEdges (oddCells i) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (evenCells j) := by
  fin_cases i <;> fin_cases j
  · change e ∈ Terra1OddOneTwoFourTranslations.oddBlock 0 ↔
      e ∈ CellTile.boundaryEdges (Terra1OddOneTwoFourTranslations.targetOddCells 0) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (Terra1OddOneTwoFourTranslations.targetEvenCells 0)
    exact Terra1OddOneTwoFourTranslations.odd_physical_iff 0 e
  · exact Terra1OddOneTwoRemainingPhysical.odd_physical_iff 0 1 e
  · change e ∈ Terra1OddOneTwoFourTranslations.oddBlock 1 ↔
      e ∈ CellTile.boundaryEdges (Terra1OddOneTwoFourTranslations.targetOddCells 1) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (Terra1OddOneTwoFourTranslations.targetEvenCells 1)
    exact Terra1OddOneTwoFourTranslations.odd_physical_iff 1 e
  · exact Terra1OddOneTwoRemainingPhysical.odd_physical_iff 0 3 e
  · exact Terra1OddOneTwoRemainingPhysical.odd_physical_iff 1 0 e
  · change e ∈ Terra1OddOneTwoFourTranslations.oddBlock 2 ↔
      e ∈ CellTile.boundaryEdges (Terra1OddOneTwoFourTranslations.targetOddCells 2) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (Terra1OddOneTwoFourTranslations.targetEvenCells 2)
    exact Terra1OddOneTwoFourTranslations.odd_physical_iff 2 e
  · exact Terra1OddOneTwoRemainingPhysical.odd_physical_iff 1 2 e
  · change e ∈ Terra1OddOneTwoFourTranslations.oddBlock 3 ↔
      e ∈ CellTile.boundaryEdges (Terra1OddOneTwoFourTranslations.targetOddCells 3) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (Terra1OddOneTwoFourTranslations.targetEvenCells 3)
    exact Terra1OddOneTwoFourTranslations.odd_physical_iff 3 e

/-- All eight exact opposite physical boundary predicates. -/
theorem even_physical_iff (i : Fin 2) (j : Fin 4) (e : Site × Site) :
    e ∈ evenBlock i j ↔ e ∈ CellTile.boundaryEdges (evenCells j) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (oddCells i) := by
  rw [evenBlock, mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- The two empty physical rows remain empty in both directions. -/
theorem empty_rows : oddBlock 0 1 = [] ∧ oddBlock 1 2 = [] ∧
    evenBlock 0 1 = [] ∧ evenBlock 1 2 = [] :=
  ⟨Terra1OddOneTwoRemainingPhysical.literal_01, Terra1OddOneTwoRemainingPhysical.literal_12,
    Terra1OddOneTwoRemainingPhysical.reverse_01, Terra1OddOneTwoRemainingPhysical.reverse_12⟩

/-- Exact reverse order and both physical directions for each actual indexed pair. -/
theorem physical_dispatch (i : Fin 2) (j : Fin 4) :
    evenBlock i j = reverseEdges (oddBlock i j) ∧
    (∀ e, e ∈ oddBlock i j ↔ e ∈ CellTile.boundaryEdges (oddCells i) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (evenCells j)) ∧
    (∀ e, e ∈ evenBlock i j ↔ e ∈ CellTile.boundaryEdges (evenCells j) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (oddCells i)) :=
  ⟨rfl, odd_physical_iff i j, even_physical_iff i j⟩

end FLatticePaper.Tiles.Terra1OddOneTwoPhysicalDispatcher
