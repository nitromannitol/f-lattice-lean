import FLatticePaper.Tiles.Even233CoreAttachment
namespace FLatticePaper.Tiles.Even233AttachBlock3
open FLatticePaper.Tiles.Even233CoreAttachment
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked : checkRows 12 4 = true := by
  decide +kernel
end FLatticePaper.Tiles.Even233AttachBlock3
