import FLatticePaper.Tiles.Even123AttachBlock0
import FLatticePaper.Tiles.Even123AttachBlock1
import FLatticePaper.Tiles.Even123AttachBlock2
import FLatticePaper.Tiles.Even123AttachBlock3
import FLatticePaper.Tiles.Even123AttachBlock4
import FLatticePaper.Tiles.Even123AttachBlock5
import FLatticePaper.Tiles.Even123AttachBlock6

/-! Edge connectivity of the literal even [one,two,three] tight candidate. -/
namespace FLatticePaper.Tiles.Even123TightConnectivity
open FLatticePaper FLatticePaper.Tiles
open Even123ArithmeticReader Even123CoreReader Even123CoreConnectivity Even123CoreAttachment

set_option maxRecDepth 8192 in
/-- Every actual tight cell lies in the core or shares an edge with it. -/
theorem tight_attaches (c : GInt) (hc : c ∈ tight) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  have hb := tight_bounds c hc
  by_cases h0 : c.2 < 7
  · exact checkRows_sound 0 7 Even123AttachBlock0.checked c hc (by omega) (by omega)
  by_cases h1 : c.2 < 14
  · exact checkRows_sound 7 7 Even123AttachBlock1.checked c hc (by omega) (by omega)
  by_cases h2 : c.2 < 21
  · exact checkRows_sound 14 7 Even123AttachBlock2.checked c hc (by omega) (by omega)
  by_cases h3 : c.2 < 28
  · exact checkRows_sound 21 7 Even123AttachBlock3.checked c hc (by omega) (by omega)
  by_cases h4 : c.2 < 35
  · exact checkRows_sound 28 7 Even123AttachBlock4.checked c hc (by omega) (by omega)
  by_cases h5 : c.2 < 42
  · exact checkRows_sound 35 7 Even123AttachBlock5.checked c hc (by omega) (by omega)
  exact checkRows_sound 42 3 Even123AttachBlock6.checked c hc (by omega) (by omega)

/-- The literal even [one,two,three] tight reconstruction is edge-connected. -/
theorem tight_connected : EdgeConnected tight := by
  apply (edgeConnected_iff tight).mpr
  exact edgeConnectedIn_of_core core_connected core_subset tight_attaches

end FLatticePaper.Tiles.Even123TightConnectivity
