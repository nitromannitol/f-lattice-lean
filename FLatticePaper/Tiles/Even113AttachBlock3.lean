import FLatticePaper.Tiles.Even113CoreAttachment

namespace FLatticePaper.Tiles.Even113AttachBlock3
open FLatticePaper.Tiles.Even113CoreAttachment

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Exact core-neighbor checks for cell rows 21 through 27. -/
theorem checked : checkRows 21 7 = true := by
  decide +kernel

end FLatticePaper.Tiles.Even113AttachBlock3
