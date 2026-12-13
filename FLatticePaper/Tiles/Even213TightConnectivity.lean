import FLatticePaper.Tiles.Even213TightAttachment

/-! Edge connectivity of the literal even [two,one,three] tight reconstruction. -/
namespace FLatticePaper.Tiles.Even213TightConnectivity
open FLatticePaper FLatticePaper.Tiles
open Even213CoreConnectivity Even213TightAttachment

/-- The literal tight reconstruction is edge-connected. -/
theorem tight_connected : EdgeConnected tight := by
  apply (edgeConnected_iff tight).mpr
  exact edgeConnectedIn_of_core core_connected core_subset tight_attaches

end FLatticePaper.Tiles.Even213TightConnectivity
