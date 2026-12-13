import FLatticePaper.Tiles.Even323AttachBlock0
import FLatticePaper.Tiles.Even323AttachBlock1
import FLatticePaper.Tiles.Even323AttachBlock2
import FLatticePaper.Tiles.Even323AttachBlock3
import FLatticePaper.Tiles.Even323AttachBlock4
import FLatticePaper.Tiles.Even323AttachBlock5
import FLatticePaper.Tiles.Even323AttachBlock6
import FLatticePaper.Tiles.Even323AttachBlock7
import FLatticePaper.Tiles.Even323AttachBlock8

/-! Every actual tight cell attaches to the connected six-copy core. -/
namespace FLatticePaper.Tiles.Even323TightAttachment
open FLatticePaper FLatticePaper.Tiles
open Even323CoreConnectivity Even323CoreAttachment Even323TightBounds

set_option maxRecDepth 8192 in
theorem tight_attaches (c : GInt) (hc : c ∈ tight) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  have hb := tight_bounds c hc
  by_cases h0 : c.2 < 3
  · exact checkRows_sound 0 3 Even323AttachBlock0.checked c hc (by omega) (by omega)
  by_cases h1 : c.2 < 6
  · exact checkRows_sound 3 3 Even323AttachBlock1.checked c hc (by omega) (by omega)
  by_cases h2 : c.2 < 9
  · exact checkRows_sound 6 3 Even323AttachBlock2.checked c hc (by omega) (by omega)
  by_cases h3 : c.2 < 12
  · exact checkRows_sound 9 3 Even323AttachBlock3.checked c hc (by omega) (by omega)
  by_cases h4 : c.2 < 15
  · exact checkRows_sound 12 3 Even323AttachBlock4.checked c hc (by omega) (by omega)
  by_cases h5 : c.2 < 18
  · exact checkRows_sound 15 3 Even323AttachBlock5.checked c hc (by omega) (by omega)
  by_cases h6 : c.2 < 21
  · exact checkRows_sound 18 3 Even323AttachBlock6.checked c hc (by omega) (by omega)
  by_cases h7 : c.2 < 24
  · exact checkRows_sound 21 3 Even323AttachBlock7.checked c hc (by omega) (by omega)
  exact checkRows_sound 24 1 Even323AttachBlock8.checked c hc (by omega) (by omega)

end FLatticePaper.Tiles.Even323TightAttachment
