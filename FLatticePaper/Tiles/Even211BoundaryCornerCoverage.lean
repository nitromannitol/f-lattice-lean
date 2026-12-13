import FLatticePaper.Tiles.Even211OpeningGuardCoverage
import FLatticePaper.Tiles.StandardCornerCells

/-! Standard-copy corner coverage of the actual even boundary piece. -/
namespace FLatticePaper.Tiles.Even211BoundaryCornerCoverage
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalAltTiles SurgicalDict AlternateBoundaryIntersection
open AlternateEvenTwoOneOneCoverCondition

/-- Any even standard-copy boundary union has a covering corner cell at each vertex. -/
theorem even_boundary_has_corner_cell (w : Word) : HasCornerCell (evenBoundaryPiece w) := by
  simp only [evenBoundaryPiece,altEvenPFam,altEvenQFam,tileUnion,
    List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,Finset.union_empty,
    SurgicalDict.doubled,Standard.shift]
  repeat' (first | exact (stateAt_hcc w).1 | exact (stateAt_hcc w).2 | apply hasCornerCell_union | apply hasCornerCell_shift)

/-- The literal required piece at even [two,one,one] has corner-cell coverage. -/
theorem required_has_corner_cell : HasCornerCell required :=
  even_boundary_has_corner_cell [Digit.two,Digit.one,Digit.one]

end FLatticePaper.Tiles.Even211BoundaryCornerCoverage
