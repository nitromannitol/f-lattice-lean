import FLatticePaper.Tiles.Even123CoreAttachment
namespace FLatticePaper.Tiles.Even123AttachBlock4
open FLatticePaper.Tiles.Even123CoreAttachment
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked : checkRows 28 7 = true := by
  decide +kernel
end FLatticePaper.Tiles.Even123AttachBlock4
