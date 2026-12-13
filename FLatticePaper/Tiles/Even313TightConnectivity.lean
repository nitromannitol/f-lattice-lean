import FLatticePaper.Tiles.Even313TightAttachment

/-! Edge connectivity of the literal even [three,one,three] tight reconstruction. -/
namespace FLatticePaper.Tiles.Even313TightConnectivity
open FLatticePaper FLatticePaper.Tiles
open Even313CoreConnectivity Even313TightAttachment

/-- The literal tight reconstruction is edge-connected. -/
theorem tight_connected : EdgeConnected tight := by
  apply (edgeConnected_iff tight).mpr
  exact edgeConnectedIn_of_core core_connected core_subset tight_attaches

end FLatticePaper.Tiles.Even313TightConnectivity
