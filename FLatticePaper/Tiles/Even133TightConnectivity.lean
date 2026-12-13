import FLatticePaper.Tiles.Even133TightAttachment

/-! Edge connectivity of the literal even [one,three,three] tight reconstruction. -/
namespace FLatticePaper.Tiles.Even133TightConnectivity
open FLatticePaper FLatticePaper.Tiles
open Even133CoreConnectivity Even133TightAttachment

/-- The literal tight reconstruction is edge-connected. -/
theorem tight_connected : EdgeConnected tight := by
  apply (edgeConnected_iff tight).mpr
  exact edgeConnectedIn_of_core core_connected core_subset tight_attaches

end FLatticePaper.Tiles.Even133TightConnectivity
