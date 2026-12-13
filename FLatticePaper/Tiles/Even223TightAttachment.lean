import FLatticePaper.Tiles.Even223AttachBlock0
import FLatticePaper.Tiles.Even223AttachBlock1
import FLatticePaper.Tiles.Even223AttachBlock2
import FLatticePaper.Tiles.Even223AttachBlock3
import FLatticePaper.Tiles.Even223AttachBlock4
import FLatticePaper.Tiles.Even223AttachBlock5
import FLatticePaper.Tiles.Even223AttachBlock6

/-! Every actual tight cell attaches to the connected six-copy core. -/
namespace FLatticePaper.Tiles.Even223TightAttachment
open FLatticePaper FLatticePaper.Tiles
open Even223CoreConnectivity Even223CoreAttachment

set_option maxRecDepth 8192 in
theorem tight_attaches (c : GInt) (hc : c ∈ tight) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  have hb := tight_bounds c hc
  by_cases h0 : c.2 < 4
  · exact checkRows_sound 0 4 Even223AttachBlock0.checked c hc (by omega) (by omega)
  by_cases h1 : c.2 < 8
  · exact checkRows_sound 4 4 Even223AttachBlock1.checked c hc (by omega) (by omega)
  by_cases h2 : c.2 < 12
  · exact checkRows_sound 8 4 Even223AttachBlock2.checked c hc (by omega) (by omega)
  by_cases h3 : c.2 < 16
  · exact checkRows_sound 12 4 Even223AttachBlock3.checked c hc (by omega) (by omega)
  by_cases h4 : c.2 < 20
  · exact checkRows_sound 16 4 Even223AttachBlock4.checked c hc (by omega) (by omega)
  by_cases h5 : c.2 < 24
  · exact checkRows_sound 20 4 Even223AttachBlock5.checked c hc (by omega) (by omega)
  exact checkRows_sound 24 3 Even223AttachBlock6.checked c hc (by omega) (by omega)

end FLatticePaper.Tiles.Even223TightAttachment
