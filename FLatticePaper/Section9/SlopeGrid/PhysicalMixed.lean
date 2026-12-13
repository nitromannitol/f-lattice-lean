import FLatticePaper.Section9.SlopeGrid.ChartRectangle
import FLatticePaper.Section9.SlopeGrid.ChartWordNums

/-!
# `C ≥ 3` for the physical grids

The mixed second difference of the physical grid of every tile type at a physical word is at
least three.
-/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper FLatticePaper.Farey

/-- At a chart word of chart one, the physical grid of every tile type has mixed second
difference at least three. -/
theorem physicalC_physGrid {w : Word} (hw : IsChartWord 1 w) (t : TileType) (i j : ℤ) :
    3 ≤ mixed (physGrid w t) i j := by
  rw [physGrid_eq_chartGrid]
  obtain ⟨hP, hQ, hJ, hH⟩ := physicalC w hw i j
  cases t
  · exact hP
  · exact hQ
  · exact hJ
  · exact hH

/-- At a physical word, the physical grid of every tile type has mixed second difference at
least three. -/
theorem physicalC_physGrid' {w : Word} (hw : Physical w) (t : TileType) (i j : ℤ) :
    3 ≤ mixed (physGrid w t) i j :=
  physicalC_physGrid ((isChartWord_one_iff w).2 hw) t i j

end FLatticePaper.Section9.SlopeGrid
