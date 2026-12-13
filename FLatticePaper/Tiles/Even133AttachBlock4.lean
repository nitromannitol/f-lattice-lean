import FLatticePaper.Tiles.Even133CoreAttachment
namespace FLatticePaper.Tiles.Even133AttachBlock4
open FLatticePaper.Tiles.Even133CoreAttachment
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked : checkRows 16 4 = true := by
  decide +kernel
end FLatticePaper.Tiles.Even133AttachBlock4
