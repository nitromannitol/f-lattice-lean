import FLatticePaper.Tiles.Even113CoreAttachment

namespace FLatticePaper.Tiles.Even113AttachBlock5
open FLatticePaper.Tiles.Even113CoreAttachment

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Exact core-neighbor checks for cell rows 35 through 40. -/
theorem checked : checkRows 35 6 = true := by
  decide +kernel

end FLatticePaper.Tiles.Even113AttachBlock5
