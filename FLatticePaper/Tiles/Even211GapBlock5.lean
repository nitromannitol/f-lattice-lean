import FLatticePaper.Tiles.Even211GapBridge

namespace FLatticePaper.Tiles.Even211GapBlock5
open FLatticePaper.Tiles.Even211GapBridge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The saved-row gaps at heights 35 through 41 contain no candidate cell. -/
theorem checked : checkBlock 35 7 = true := by
  decide +kernel

end FLatticePaper.Tiles.Even211GapBlock5
