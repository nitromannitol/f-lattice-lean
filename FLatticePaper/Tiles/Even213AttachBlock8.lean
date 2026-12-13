import FLatticePaper.Tiles.Even213CoreAttachment
namespace FLatticePaper.Tiles.Even213AttachBlock8
open FLatticePaper.Tiles.Even213CoreAttachment
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked : checkRows 32 4 = true := by
  decide +kernel
end FLatticePaper.Tiles.Even213AttachBlock8
