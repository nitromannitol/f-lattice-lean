import FLatticePaper.Tiles.Even233TightAttachment

/-! Edge connectivity of the literal even [two,three,three] tight reconstruction. -/
namespace FLatticePaper.Tiles.Even233TightConnectivity
open FLatticePaper FLatticePaper.Tiles
open Even233CoreConnectivity Even233TightAttachment

/-- The literal tight reconstruction is edge-connected. -/
theorem tight_connected : EdgeConnected tight := by
  apply (edgeConnected_iff tight).mpr
  exact edgeConnectedIn_of_core core_connected core_subset tight_attaches

end FLatticePaper.Tiles.Even233TightConnectivity
