import FLatticePaper.Tiles.Even211GapBridge

namespace FLatticePaper.Tiles.Even211GapBlock1
open FLatticePaper.Tiles.Even211GapBridge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The saved-row gaps at heights 7 through 13 contain no candidate cell. -/
theorem checked : checkBlock 7 7 = true := by
  decide +kernel

end FLatticePaper.Tiles.Even211GapBlock1
