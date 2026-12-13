import FLatticePaper.Tiles.LiteralOneTwo.Terra1OddOneTwoFourTranslations
import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoP0Q0

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace FLatticePaper.Tiles.Terra1OddOneTwoRemainingPhysical
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SurgicalWeak ChildGlue
open ThreeOneOddOrderedDispatch

abbrev node : Word := [Digit.one, Digit.two]
abbrev oddCells (i : Fin 2) : CellTile :=
  shift (cellTileOf (oddTile [Digit.one])) ((oddP node).getD i.val 0)
abbrev evenCells (j : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile [])) ((oddQ node).getD j.val 0)

/-- Exact offsets for the actual two P and four Q copies. -/
theorem p0 : (oddP node).getD 0 0 = (0,0) := by decide +kernel
theorem p1 : (oddP node).getD 1 0 = (4,6) := by decide +kernel
theorem q0 : (oddQ node).getD 0 0 = (10,4) := by decide +kernel
theorem q1 : (oddQ node).getD 1 0 = (13,5) := by decide +kernel
theorem q2 : (oddQ node).getD 2 0 = (-3,7) := by decide +kernel
theorem q3 : (oddQ node).getD 3 0 = (0,8) := by decide +kernel

/-- The actual executable placed boundary walks. -/
def oddBoundary (i : Fin 2) : List (Site × Site) :=
  edgesFrom ((oddP node).getD i.val 0) (boundaryWordOf (oddBottom [Digit.one]) (oddRight [Digit.one]))
def evenBoundary (j : Fin 4) : List (Site × Site) :=
  edgesFrom ((oddQ node).getD j.val 0) (boundaryWordOf (evenBottom []) (evenRight []))
def sharedOdd (i : Fin 2) (j : Fin 4) : List (Site × Site) :=
  (oddBoundary i).filter (fun e => decide ((e.2,e.1) ∈ evenBoundary j))
def sharedEven (i : Fin 2) (j : Fin 4) : List (Site × Site) := reverseEdges (sharedOdd i j)

/-- The filtered word walk exactly equals physical odd-directed membership. -/
theorem odd_physical_iff (i : Fin 2) (j : Fin 4) (e : Site × Site) :
    e ∈ sharedOdd i j ↔ e ∈ (oddCells i).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells j).boundaryEdges := by
  simp only [sharedOdd, List.mem_filter, decide_eq_true_eq]
  exact and_congr
    (Terra1PhaseZeroLiteral.placed_edges_iff (cellTileOf (oddTile [Digit.one])) ((oddP node).getD i.val 0)
      (oddBottom [Digit.one]) (oddRight [Digit.one]) (OverlapSides.boundary_odd [Digit.one]) e).symm
    (Terra1PhaseZeroLiteral.placed_edges_iff (cellTileOf (evenTile [])) ((oddQ node).getD j.val 0)
      (evenBottom []) (evenRight []) (OverlapSides.boundary_even []) (e.2,e.1)).symm

/-- Reversing the exact list gives physical even-directed membership. -/
theorem even_physical_iff (i : Fin 2) (j : Fin 4) (e : Site × Site) :
    e ∈ sharedEven i j ↔ e ∈ (evenCells j).boundaryEdges ∧
      (e.2,e.1) ∈ (oddCells i).boundaryEdges := by
  rw [sharedEven, mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- These four decisions evaluate only the already proved executable boundary words. -/
theorem literal_01 : sharedOdd 0 1 = [] := by
  simp only [sharedOdd, oddBoundary, evenBoundary,
    Terra1EvenOneTwoP0Q0.literal_words.1, Terra1EvenOneTwoP0Q0.literal_words.2.1,
    Terra1EvenOneTwoP0Q0.literal_words.2.2.1, Terra1EvenOneTwoP0Q0.literal_words.2.2.2]
  decide +kernel

theorem literal_12 : sharedOdd 1 2 = [] := by
  simp only [sharedOdd, oddBoundary, evenBoundary,
    Terra1EvenOneTwoP0Q0.literal_words.1, Terra1EvenOneTwoP0Q0.literal_words.2.1,
    Terra1EvenOneTwoP0Q0.literal_words.2.2.1, Terra1EvenOneTwoP0Q0.literal_words.2.2.2]
  decide +kernel

theorem literal_03 : sharedOdd 0 3 = [((3,8),(2,8)), ((2,8),(1,8))] := by
  simp only [sharedOdd, oddBoundary, evenBoundary,
    Terra1EvenOneTwoP0Q0.literal_words.1, Terra1EvenOneTwoP0Q0.literal_words.2.1,
    Terra1EvenOneTwoP0Q0.literal_words.2.2.1, Terra1EvenOneTwoP0Q0.literal_words.2.2.2]
  decide +kernel

theorem literal_10 : sharedOdd 1 0 = [((9,8),(10,8)), ((10,8),(11,8))] := by
  simp only [sharedOdd, oddBoundary, evenBoundary,
    Terra1EvenOneTwoP0Q0.literal_words.1, Terra1EvenOneTwoP0Q0.literal_words.2.1,
    Terra1EvenOneTwoP0Q0.literal_words.2.2.1, Terra1EvenOneTwoP0Q0.literal_words.2.2.2]
  decide +kernel

theorem reverse_01 : sharedEven 0 1 = [] := by
  rw [sharedEven, literal_01]
  rfl

theorem reverse_12 : sharedEven 1 2 = [] := by
  rw [sharedEven, literal_12]
  rfl

theorem reverse_03 : sharedEven 0 3 = [((1,8),(2,8)), ((2,8),(3,8))] := by
  rw [sharedEven, literal_03]
  rfl

theorem reverse_10 : sharedEven 1 0 = [((11,8),(10,8)), ((10,8),(9,8))] := by
  rw [sharedEven, literal_10]
  rfl

end FLatticePaper.Tiles.Terra1OddOneTwoRemainingPhysical
