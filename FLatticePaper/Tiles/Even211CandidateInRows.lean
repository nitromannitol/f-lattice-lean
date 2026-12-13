import FLatticePaper.Tiles.Even211GapBlock0
import FLatticePaper.Tiles.Even211GapBlock1
import FLatticePaper.Tiles.Even211GapBlock2
import FLatticePaper.Tiles.Even211GapBlock3
import FLatticePaper.Tiles.Even211GapBlock4
import FLatticePaper.Tiles.Even211GapBlock5
import FLatticePaper.Tiles.Even211GapBlock6
import FLatticePaper.Tiles.Even211GapBlock7

/-! Converse inclusion for the exact even [two,one,one] candidate. -/
namespace FLatticePaper.Tiles.Even211CandidateInRows
open FLatticePaper FLatticePaper.Tiles
open ConnectedRowSegments AlternateEvenTwoOneOneCoverCondition
open Even211CandidateBounds Even211RowConnectivity Even211GapBridge

set_option maxRecDepth 8192 in
/-- Every candidate cell belongs to one of the 96 saved row intervals. -/
theorem candidate_subset_rows : candidate ⊆ rowUnion segments := by
  intro c hc
  have hb := candidate_bounds c hc
  by_cases h0 : c.2 < 7
  · exact block_covers 0 7 Even211GapBlock0.checked c hc (by omega) (by omega)
  by_cases h1 : c.2 < 14
  · exact block_covers 7 7 Even211GapBlock1.checked c hc (by omega) (by omega)
  by_cases h2 : c.2 < 21
  · exact block_covers 14 7 Even211GapBlock2.checked c hc (by omega) (by omega)
  by_cases h3 : c.2 < 28
  · exact block_covers 21 7 Even211GapBlock3.checked c hc (by omega) (by omega)
  by_cases h4 : c.2 < 35
  · exact block_covers 28 7 Even211GapBlock4.checked c hc (by omega) (by omega)
  by_cases h5 : c.2 < 42
  · exact block_covers 35 7 Even211GapBlock5.checked c hc (by omega) (by omega)
  by_cases h6 : c.2 < 49
  · exact block_covers 42 7 Even211GapBlock6.checked c hc (by omega) (by omega)
  exact block_covers 49 4 Even211GapBlock7.checked c hc (by omega) (by omega)

end FLatticePaper.Tiles.Even211CandidateInRows
