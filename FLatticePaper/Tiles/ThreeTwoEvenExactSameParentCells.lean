import FLatticePaper.Tiles.ThreeTwoEvenFirstSecondDisjointCells
import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdSharedCells
import FLatticePaper.Tiles.ThreeTwoEvenFirstFourthDisjointCells
import FLatticePaper.Tiles.ThreeTwoEvenMiddleSharedCells
import FLatticePaper.Tiles.ThreeTwoEvenSecondFourthSharedCells
import FLatticePaper.Tiles.ThreeTwoEvenThirdFourthDisjointCells

/-! Exact cell intersections of all six distinct P-copy pairs at the second even exit. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenExactSameParentCells

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven

/-- The actual indexed odd-parent cell copy. -/
def cells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD i.val 0)

/-- The exact row shared by P[0] and P[2]. -/
def row02 (k : ℕ) (z : Site) : Prop :=
  z.2 = den k + 1 ∧ 1 ≤ z.1 ∧ z.1 ≤ den k + 1

/-- The exact three-part region shared by P[1] and P[2]. -/
def row12 (k : ℕ) (z : Site) : Prop :=
  (z.2 = den k + 2 ∧ 0 ≤ z.1 ∧ z.1 ≤ den k - 2) ∨
  (den k + 3 ≤ z.2 ∧ z.2 ≤ 2 * den k ∧
    den k + 3 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 2 * den k + 3) ∨
  (z.2 = 2 * den k + 1 ∧ 5 - den k ≤ z.1 ∧ z.1 ≤ 3)

/-- The exact row shared by P[1] and P[3]. -/
def row13 (k : ℕ) (z : Site) : Prop :=
  z.2 = 2 * den k + 2 ∧ 2 - den k ≤ z.1 ∧ z.1 ≤ 2

/-- All unordered distinct indexed pairs, with exact shared cells or disjointness. -/
theorem all_pairs (k : ℕ) :
    Disjoint (cells k 0) (cells k 1) ∧
    (∀ z, z ∈ cells k 0 ∧ z ∈ cells k 2 ↔ row02 k z) ∧
    Disjoint (cells k 0) (cells k 3) ∧
    (∀ z, z ∈ cells k 1 ∧ z ∈ cells k 2 ↔ row12 k z) ∧
    (∀ z, z ∈ cells k 1 ∧ z ∈ cells k 3 ↔ row13 k z) ∧
    Disjoint (cells k 2) (cells k 3) :=
  ⟨ThreeTwoEvenFirstSecondDisjointCells.first_second_disjoint k,
    ThreeTwoEvenFirstThirdSharedCells.first_third_shared_cell_iff k,
    ThreeTwoEvenFirstFourthDisjointCells.first_fourth_disjoint k,
    ThreeTwoEvenMiddleSharedCells.middle_shared_cell_iff k,
    ThreeTwoEvenSecondFourthSharedCells.second_fourth_shared_cell_iff k,
    ThreeTwoEvenThirdFourthDisjointCells.third_fourth_disjoint k⟩

end FLatticePaper.Tiles.ThreeTwoEvenExactSameParentCells
