import FLatticePaper.Tiles.Even113CoreAttachment

namespace FLatticePaper.Tiles.Even113AttachBlock2
open FLatticePaper.Tiles.Even113CoreAttachment

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Exact core-neighbor checks for cell rows 14 through 20. -/
theorem checked : checkRows 14 7 = true := by
  decide +kernel

end FLatticePaper.Tiles.Even113AttachBlock2
