import FLatticePaper.Tiles.Even113AttachBlock0
import FLatticePaper.Tiles.Even113AttachBlock1
import FLatticePaper.Tiles.Even113AttachBlock2
import FLatticePaper.Tiles.Even113AttachBlock3
import FLatticePaper.Tiles.Even113AttachBlock4
import FLatticePaper.Tiles.Even113AttachBlock5

/-! Edge connectivity of the literal even [one,one,three] tight candidate. -/
namespace FLatticePaper.Tiles.Even113TightConnectivity
open FLatticePaper FLatticePaper.Tiles
open Even113TightReconstruction Even113CoreReader Even113CoreConnectivity Even113CoreAttachment

set_option maxRecDepth 8192 in
/-- Every actual tight cell lies in the core or shares an edge with it. -/
theorem tight_attaches (c : GInt) (hc : c ∈ tight) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  have hb := tight_bounds c hc
  by_cases h0 : c.2 < 7
  · exact checkRows_sound 0 7 Even113AttachBlock0.checked c hc (by omega) (by omega)
  by_cases h1 : c.2 < 14
  · exact checkRows_sound 7 7 Even113AttachBlock1.checked c hc (by omega) (by omega)
  by_cases h2 : c.2 < 21
  · exact checkRows_sound 14 7 Even113AttachBlock2.checked c hc (by omega) (by omega)
  by_cases h3 : c.2 < 28
  · exact checkRows_sound 21 7 Even113AttachBlock3.checked c hc (by omega) (by omega)
  by_cases h4 : c.2 < 35
  · exact checkRows_sound 28 7 Even113AttachBlock4.checked c hc (by omega) (by omega)
  exact checkRows_sound 35 6 Even113AttachBlock5.checked c hc (by omega) (by omega)

/-- The literal even [one,one,three] tight reconstruction is edge-connected. -/
theorem tight_connected : EdgeConnected tight := by
  apply (edgeConnected_iff tight).mpr
  exact edgeConnectedIn_of_core core_connected core_subset tight_attaches

end FLatticePaper.Tiles.Even113TightConnectivity
