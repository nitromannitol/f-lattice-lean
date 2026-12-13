import FLatticePaper.Tiles.Even223TightAttachment

/-! Edge connectivity of the literal even [two,two,three] tight reconstruction. -/
namespace FLatticePaper.Tiles.Even223TightConnectivity
open FLatticePaper FLatticePaper.Tiles
open Even223CoreConnectivity Even223TightAttachment

/-- The literal tight reconstruction is edge-connected. -/
theorem tight_connected : EdgeConnected tight := by
  apply (edgeConnected_iff tight).mpr
  exact edgeConnectedIn_of_core core_connected core_subset tight_attaches

end FLatticePaper.Tiles.Even223TightConnectivity
