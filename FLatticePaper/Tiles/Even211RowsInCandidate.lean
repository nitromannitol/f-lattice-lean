import FLatticePaper.Tiles.Even211RowReaderBridge

/-! The saved 96-interval union lies in the actual even aperture candidate. -/
namespace FLatticePaper.Tiles.Even211RowsInCandidate
open FLatticePaper FLatticePaper.Tiles
open ConnectedRowSegments AlternateEvenTwoOneOneCoverCondition
open Even211RowConnectivity Even211RowReaderBridge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The Boolean reader checks exactly the cells in the 96 saved intervals. -/
theorem saved_segments_read : segments.all segmentRead = true := by
  decide +kernel

/-- One-sided inclusion of the saved row union in the actual candidate. -/
theorem rows_subset_candidate : rowUnion segments ⊆ candidate :=
  rowUnion_subset_of_read segments saved_segments_read

end FLatticePaper.Tiles.Even211RowsInCandidate
