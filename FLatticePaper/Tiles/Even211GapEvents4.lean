import FLatticePaper.Tiles.Even211IntervalPartitionBridge

namespace FLatticePaper.Tiles.Even211GapEvents4
open FLatticePaper.Tiles.Even211IntervalPartitionBridge
open FLatticePaper.Tiles.Even211RowConnectivity
open FLatticePaper.Tiles.SolEven211ComplementGaps

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Check all interval transition points for row indices 44 through 54. -/
theorem checked : checkRows gaps segments 44 11 = true := by
  decide +kernel

end FLatticePaper.Tiles.Even211GapEvents4
