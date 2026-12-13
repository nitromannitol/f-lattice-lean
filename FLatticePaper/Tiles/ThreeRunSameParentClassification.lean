import FLatticePaper.Tiles.DoubledOffsets
import FLatticePaper.Tiles.SameParentFirstExit
import FLatticePaper.Tiles.SameParentSecondExit
import FLatticePaper.Tiles.SameParentSeparatedExits
import FLatticePaper.Tiles.SameParentOddExits

/-! The six unordered pairs of the repeated parent at each ordinary three-run exit. -/

namespace FLatticePaper.Tiles.ThreeRunSameParentClassification

open FLatticePaper.Farey
open Standard StandardClause ChildGlue

/-- Cell-disjoint period neighbors, site-disjoint far pairs, or two copies sharing a cell. -/
def ContactCase (T : Tile) (offsets : List Site) (i j : Fin 4) : Prop :=
  let a := offsets.getD i 0
  let b := offsets.getD j 0
  let X : CellTile := shift (cellTileOf T) a
  let Y : CellTile := shift (cellTileOf T) b
  (((i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)) ∧ Disjoint X Y) ∨
    Disjoint (shift T a) (shift T b) ∨ ∃ c, c ∈ X ∧ c ∈ Y

/-- All six odd-parent pairs at the first even child have one of the indicated contacts. -/
theorem even_first (k : ℕ) (i j : Fin 4) (hij : i < j) :
    ContactCase (oddTile (ThreeOneHorizontal.run k)) (evenP (ThreeOneHorizontal.exitWord k)) i j := by
  have hregs := ThreeOneHorizontal.registers_exit k
  have h0 := DoubledOffsets.even_child_cells_disjoint _ _ _ hregs 0
  have h1 := DoubledOffsets.even_child_cells_disjoint _ _ _ hregs 1
  obtain ⟨h02, h03, h13⟩ := SameParentSeparatedExits.first_even_P_separated k
  have h12 := SameParentFirstExit.even_child_middle_cell k
  fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij
  · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, h0⟩
  · exact Or.inr (Or.inl h02)
  · exact Or.inr (Or.inl h03)
  · exact Or.inr (Or.inr ⟨_, h12⟩)
  · exact Or.inr (Or.inl h13)
  · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, h1⟩

/-- All six odd-parent pairs at the second even child have one of the indicated contacts. -/
theorem even_second (k : ℕ) (i j : Fin 4) (hij : i < j) :
    ContactCase (oddTile (ThreeTwoEven.oddRun k)) (evenP (ThreeTwoEven.exitWord k)) i j := by
  have hregs := ThreeTwoEven.registers_exit k
  have h0 := DoubledOffsets.even_child_cells_disjoint _ _ _ hregs 0
  have h1 := DoubledOffsets.even_child_cells_disjoint _ _ _ hregs 1
  have h02 := SameParentSecondExit.first_third k
  have h03 := SameParentSeparatedExits.second_even_P_separated k
  have h12 := SameParentSecondExit.middle k
  have h13 := SameParentSecondExit.second_fourth k
  fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij
  · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, h0⟩
  · exact Or.inr (Or.inr ⟨_, h02⟩)
  · exact Or.inr (Or.inl h03)
  · exact Or.inr (Or.inr ⟨_, h12⟩)
  · exact Or.inr (Or.inr ⟨_, h13⟩)
  · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, h1⟩

/-- All six even-parent pairs at the first odd child have one of the indicated contacts. -/
theorem odd_first (k : ℕ) (i j : Fin 4) (hij : i < j) :
    ContactCase (evenTile (ThreeOneHorizontal.run k)) (oddQ (ThreeOneHorizontal.exitWord k)) i j := by
  have hregs := ThreeOneHorizontal.registers_exit k
  have h0 := DoubledOffsets.odd_child_cells_disjoint _ _ _ hregs 0
  have h1 := DoubledOffsets.odd_child_cells_disjoint _ _ _ hregs 1
  obtain ⟨h02, h12, h13⟩ := SameParentOddExits.first_separated k
  have h03 := SameParentOddExits.first_common_cell k
  fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij
  · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, h0⟩
  · exact Or.inr (Or.inl h02)
  · exact Or.inr (Or.inr ⟨_, h03⟩)
  · exact Or.inr (Or.inl h12)
  · exact Or.inr (Or.inl h13)
  · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, h1⟩

/-- All six even-parent pairs at the second odd child have one of the indicated contacts. -/
theorem odd_second (k : ℕ) (i j : Fin 4) (hij : i < j) :
    ContactCase (evenTile (ThreeTwoEven.evenRun k)) (oddQ (ThreeTwoEven.exitWord k)) i j := by
  have hregs := ThreeTwoEven.registers_exit k
  have h0 := DoubledOffsets.odd_child_cells_disjoint _ _ _ hregs 0
  have h1 := DoubledOffsets.odd_child_cells_disjoint _ _ _ hregs 1
  obtain ⟨h02, h03, h12, h13⟩ := SameParentOddExits.second_separated k
  fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij
  · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, h0⟩
  · exact Or.inr (Or.inl h02)
  · exact Or.inr (Or.inl h03)
  · exact Or.inr (Or.inl h12)
  · exact Or.inr (Or.inl h13)
  · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, h1⟩

end FLatticePaper.Tiles.ThreeRunSameParentClassification
