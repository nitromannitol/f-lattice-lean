import FLatticePaper.Tiles.Even211GapBridge

namespace FLatticePaper.Tiles.Even211GapBlock6
open FLatticePaper.Tiles.Even211GapBridge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The saved-row gaps at heights 42 through 48 contain no candidate cell. -/
theorem checked : checkBlock 42 7 = true := by
  decide +kernel

end FLatticePaper.Tiles.Even211GapBlock6
