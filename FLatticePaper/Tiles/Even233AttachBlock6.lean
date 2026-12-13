import FLatticePaper.Tiles.Even233CoreAttachment
namespace FLatticePaper.Tiles.Even233AttachBlock6
open FLatticePaper.Tiles.Even233CoreAttachment
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked : checkRows 24 3 = true := by
  decide +kernel
end FLatticePaper.Tiles.Even233AttachBlock6
