import FLatticePaper.Tiles.Even213AttachBlock0
import FLatticePaper.Tiles.Even213AttachBlock1
import FLatticePaper.Tiles.Even213AttachBlock2
import FLatticePaper.Tiles.Even213AttachBlock3
import FLatticePaper.Tiles.Even213AttachBlock4
import FLatticePaper.Tiles.Even213AttachBlock5
import FLatticePaper.Tiles.Even213AttachBlock6
import FLatticePaper.Tiles.Even213AttachBlock7
import FLatticePaper.Tiles.Even213AttachBlock8
import FLatticePaper.Tiles.Even213AttachBlock9
import FLatticePaper.Tiles.Even213AttachBlock10
import FLatticePaper.Tiles.Even213AttachBlock11

/-! Every actual tight cell attaches to the connected six-copy core. -/
namespace FLatticePaper.Tiles.Even213TightAttachment
open FLatticePaper FLatticePaper.Tiles
open Even213CoreConnectivity Even213CoreAttachment

set_option maxRecDepth 8192 in
theorem tight_attaches (c : GInt) (hc : c ∈ tight) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  have hb := tight_bounds c hc
  by_cases h0 : c.2 < 4
  · exact checkRows_sound 0 4 Even213AttachBlock0.checked c hc (by omega) (by omega)
  by_cases h1 : c.2 < 8
  · exact checkRows_sound 4 4 Even213AttachBlock1.checked c hc (by omega) (by omega)
  by_cases h2 : c.2 < 12
  · exact checkRows_sound 8 4 Even213AttachBlock2.checked c hc (by omega) (by omega)
  by_cases h3 : c.2 < 16
  · exact checkRows_sound 12 4 Even213AttachBlock3.checked c hc (by omega) (by omega)
  by_cases h4 : c.2 < 20
  · exact checkRows_sound 16 4 Even213AttachBlock4.checked c hc (by omega) (by omega)
  by_cases h5 : c.2 < 24
  · exact checkRows_sound 20 4 Even213AttachBlock5.checked c hc (by omega) (by omega)
  by_cases h6 : c.2 < 28
  · exact checkRows_sound 24 4 Even213AttachBlock6.checked c hc (by omega) (by omega)
  by_cases h7 : c.2 < 32
  · exact checkRows_sound 28 4 Even213AttachBlock7.checked c hc (by omega) (by omega)
  by_cases h8 : c.2 < 36
  · exact checkRows_sound 32 4 Even213AttachBlock8.checked c hc (by omega) (by omega)
  by_cases h9 : c.2 < 40
  · exact checkRows_sound 36 4 Even213AttachBlock9.checked c hc (by omega) (by omega)
  by_cases h10 : c.2 < 44
  · exact checkRows_sound 40 4 Even213AttachBlock10.checked c hc (by omega) (by omega)
  exact checkRows_sound 44 3 Even213AttachBlock11.checked c hc (by omega) (by omega)

end FLatticePaper.Tiles.Even213TightAttachment
