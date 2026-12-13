import FLatticePaper.Tiles.Even233AttachBlock0
import FLatticePaper.Tiles.Even233AttachBlock1
import FLatticePaper.Tiles.Even233AttachBlock2
import FLatticePaper.Tiles.Even233AttachBlock3
import FLatticePaper.Tiles.Even233AttachBlock4
import FLatticePaper.Tiles.Even233AttachBlock5
import FLatticePaper.Tiles.Even233AttachBlock6

/-! Every actual tight cell attaches to the connected six-copy core. -/
namespace FLatticePaper.Tiles.Even233TightAttachment
open FLatticePaper FLatticePaper.Tiles
open Even233CoreConnectivity Even233CoreAttachment Even233TightBounds

set_option maxRecDepth 8192 in
theorem tight_attaches (c : GInt) (hc : c ∈ tight) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  have hb := tight_bounds c hc
  by_cases h0 : c.2 < 2
  · exact checkRows_sound 0 4 Even233AttachBlock0.checked c hc (by omega) (by omega)
  by_cases h1 : c.2 < 6
  · exact checkRows_sound 4 4 Even233AttachBlock1.checked c hc (by omega) (by omega)
  by_cases h2 : c.2 < 10
  · exact checkRows_sound 8 4 Even233AttachBlock2.checked c hc (by omega) (by omega)
  by_cases h3 : c.2 < 14
  · exact checkRows_sound 12 4 Even233AttachBlock3.checked c hc (by omega) (by omega)
  by_cases h4 : c.2 < 18
  · exact checkRows_sound 16 4 Even233AttachBlock4.checked c hc (by omega) (by omega)
  by_cases h5 : c.2 < 22
  · exact checkRows_sound 20 4 Even233AttachBlock5.checked c hc (by omega) (by omega)
  exact checkRows_sound 24 3 Even233AttachBlock6.checked c hc (by omega) (by omega)

end FLatticePaper.Tiles.Even233TightAttachment
