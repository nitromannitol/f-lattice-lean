import FLatticePaper.Tiles.Even211GapBridge

namespace FLatticePaper.Tiles.Even211GapBlock0
open FLatticePaper.Tiles.Even211GapBridge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The saved-row gaps at heights 0 through 6 contain no candidate cell. -/
theorem checked : checkBlock 0 7 = true := by
  decide +kernel

end FLatticePaper.Tiles.Even211GapBlock0
