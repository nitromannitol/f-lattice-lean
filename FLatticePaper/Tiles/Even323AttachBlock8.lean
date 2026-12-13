import FLatticePaper.Tiles.Even323CoreAttachment
namespace FLatticePaper.Tiles.Even323AttachBlock8
open FLatticePaper.Tiles.Even323CoreAttachment
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked : checkRows 24 1 = true := by
  decide +kernel
end FLatticePaper.Tiles.Even323AttachBlock8
