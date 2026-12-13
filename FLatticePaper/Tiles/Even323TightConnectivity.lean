import FLatticePaper.Tiles.Even323TightAttachment

/-! Edge connectivity of the literal even [three,two,three] tight reconstruction. -/
namespace FLatticePaper.Tiles.Even323TightConnectivity
open FLatticePaper FLatticePaper.Tiles
open Even323CoreConnectivity Even323TightAttachment

/-- The literal tight reconstruction is edge-connected. -/
theorem tight_connected : EdgeConnected tight := by
  apply (edgeConnected_iff tight).mpr
  exact edgeConnectedIn_of_core core_connected core_subset tight_attaches

end FLatticePaper.Tiles.Even323TightConnectivity
