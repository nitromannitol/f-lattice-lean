import FLatticePaper.Section9.SlopeGrid.ChartInductionProof
import FLatticePaper.Section9.SlopeGrid.ChartAgreement
import FLatticePaper.Section9.SlopeGrid.ChartSupport

/-!
# The rectangle rule

The rectangle induction and `C ≥ 3` for the four physical tiles, from the agreement and support
clauses of the rectangle rule.
-/

namespace FLatticePaper.Section9.SlopeGrid

/-- The rectangle induction: at every physical word and its turn, the rectangle rule and `C ≥ 3`. -/
theorem rectangleInduction : RectangleInduction :=
  rectangleInduction_of agreementStatement supportStatement

/-- `C ≥ 3` for the grids of the four physical tiles at every physical word. -/
theorem physicalC : PhysicalC :=
  physicalC_of agreementStatement supportStatement

end FLatticePaper.Section9.SlopeGrid
