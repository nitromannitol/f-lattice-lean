import FLatticePaper.Tiles.Even313CoreAttachment
namespace FLatticePaper.Tiles.Even313AttachBlock10
open FLatticePaper.Tiles.Even313CoreAttachment
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked : checkRows 30 3 = true := by
  decide +kernel
end FLatticePaper.Tiles.Even313AttachBlock10
