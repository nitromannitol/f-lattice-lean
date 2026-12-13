import FLatticePaper.Tiles.Even113ArithmeticReader

/-! Three exact arithmetic cell reads at row zero. -/
namespace FLatticePaper.Tiles.Even113RowReads
open FLatticePaper FLatticePaper.Tiles Even113ArithmeticReader

/-- The two endpoint reads are true and the middle read is false. -/
theorem row_zero_reads : cellRead (-19,0) = true ∧ cellRead (-10,0) = false ∧
    cellRead (0,0) = true := by
  decide +kernel

end FLatticePaper.Tiles.Even113RowReads
