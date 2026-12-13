import FLatticePaper.Tiles.Even313AttachBlock0
import FLatticePaper.Tiles.Even313AttachBlock1
import FLatticePaper.Tiles.Even313AttachBlock2
import FLatticePaper.Tiles.Even313AttachBlock3
import FLatticePaper.Tiles.Even313AttachBlock4
import FLatticePaper.Tiles.Even313AttachBlock5
import FLatticePaper.Tiles.Even313AttachBlock6
import FLatticePaper.Tiles.Even313AttachBlock7
import FLatticePaper.Tiles.Even313AttachBlock8
import FLatticePaper.Tiles.Even313AttachBlock9
import FLatticePaper.Tiles.Even313AttachBlock10

/-! Every actual tight cell attaches to the connected six-copy core. -/
namespace FLatticePaper.Tiles.Even313TightAttachment
open FLatticePaper FLatticePaper.Tiles
open Even313CoreConnectivity Even313CoreAttachment Even313TightBounds

set_option maxRecDepth 8192 in
theorem tight_attaches (c : GInt) (hc : c ∈ tight) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  have hb := tight_bounds c hc
  by_cases h0 : c.2 < 3
  · exact checkRows_sound 0 3 Even313AttachBlock0.checked c hc (by omega) (by omega)
  by_cases h1 : c.2 < 6
  · exact checkRows_sound 3 3 Even313AttachBlock1.checked c hc (by omega) (by omega)
  by_cases h2 : c.2 < 9
  · exact checkRows_sound 6 3 Even313AttachBlock2.checked c hc (by omega) (by omega)
  by_cases h3 : c.2 < 12
  · exact checkRows_sound 9 3 Even313AttachBlock3.checked c hc (by omega) (by omega)
  by_cases h4 : c.2 < 15
  · exact checkRows_sound 12 3 Even313AttachBlock4.checked c hc (by omega) (by omega)
  by_cases h5 : c.2 < 18
  · exact checkRows_sound 15 3 Even313AttachBlock5.checked c hc (by omega) (by omega)
  by_cases h6 : c.2 < 21
  · exact checkRows_sound 18 3 Even313AttachBlock6.checked c hc (by omega) (by omega)
  by_cases h7 : c.2 < 24
  · exact checkRows_sound 21 3 Even313AttachBlock7.checked c hc (by omega) (by omega)
  by_cases h8 : c.2 < 27
  · exact checkRows_sound 24 3 Even313AttachBlock8.checked c hc (by omega) (by omega)
  by_cases h9 : c.2 < 30
  · exact checkRows_sound 27 3 Even313AttachBlock9.checked c hc (by omega) (by omega)
  exact checkRows_sound 30 3 Even313AttachBlock10.checked c hc (by omega) (by omega)

end FLatticePaper.Tiles.Even313TightAttachment
