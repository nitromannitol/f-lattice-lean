import FLatticePaper.Tiles.Even211GapBridge

namespace FLatticePaper.Tiles.Even211GapBlock3
open FLatticePaper.Tiles.Even211GapBridge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The saved-row gaps at heights 21 through 27 contain no candidate cell. -/
theorem checked : checkBlock 21 7 = true := by
  decide +kernel

end FLatticePaper.Tiles.Even211GapBlock3
