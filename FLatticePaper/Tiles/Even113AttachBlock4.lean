import FLatticePaper.Tiles.Even113CoreAttachment

namespace FLatticePaper.Tiles.Even113AttachBlock4
open FLatticePaper.Tiles.Even113CoreAttachment

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Exact core-neighbor checks for cell rows 28 through 34. -/
theorem checked : checkRows 28 7 = true := by
  decide +kernel

end FLatticePaper.Tiles.Even113AttachBlock4
