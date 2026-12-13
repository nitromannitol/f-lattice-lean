import FLatticePaper.Tiles.Even133CoreAttachment
namespace FLatticePaper.Tiles.Even133AttachBlock3
open FLatticePaper.Tiles.Even133CoreAttachment
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked : checkRows 12 4 = true := by
  decide +kernel
end FLatticePaper.Tiles.Even133AttachBlock3
