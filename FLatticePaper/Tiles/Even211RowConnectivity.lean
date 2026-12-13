import FLatticePaper.Tiles.ConnectedRowSegments
import FLatticePaper.Tiles.Even211ExactIntersection

/-! A saved row-interval connectivity certificate for the even [two,one,one] candidate. -/
namespace FLatticePaper.Tiles.Even211RowConnectivity
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open ConnectedRowSegments AlternateEvenTwoOneOneCoverCondition

/-- The 96 row intervals, in reverse attachment order, from the saved 1,306-cell inventory. -/
def segments : List Segment := [
  ⟨23, 6, 7⟩, ⟨22, 5, 7⟩, ⟨21, 4, 7⟩, ⟨20, 2, 7⟩,
  ⟨52, 5, 6⟩, ⟨51, 4, 6⟩, ⟨50, 3, 6⟩, ⟨49, 1, 6⟩,
  ⟨48, -1, 6⟩, ⟨47, -2, 7⟩, ⟨46, 19, 20⟩, ⟨46, -4, 7⟩,
  ⟨45, 18, 20⟩, ⟨45, -6, 7⟩, ⟨44, 17, 20⟩, ⟨44, -7, 7⟩,
  ⟨43, 15, 20⟩, ⟨43, -8, 7⟩, ⟨42, 13, 20⟩, ⟨42, -10, 8⟩,
  ⟨41, 12, 21⟩, ⟨41, -12, 8⟩, ⟨40, -13, 21⟩, ⟨39, -15, 21⟩,
  ⟨38, -17, 21⟩, ⟨37, -18, 21⟩, ⟨36, -20, 22⟩, ⟨0, 0, 1⟩,
  ⟨1, 0, 2⟩, ⟨2, 0, 3⟩, ⟨3, 0, 5⟩, ⟨4, 0, 7⟩,
  ⟨5, -1, 8⟩, ⟨6, -1, 10⟩, ⟨6, -14, -13⟩, ⟨7, -1, 12⟩,
  ⟨7, -14, -12⟩, ⟨8, -1, 13⟩, ⟨8, -14, -11⟩, ⟨9, -1, 14⟩,
  ⟨9, -14, -9⟩, ⟨10, -2, 16⟩, ⟨10, -14, -7⟩, ⟨11, -2, 18⟩,
  ⟨11, -15, -6⟩, ⟨12, -3, 19⟩, ⟨12, -15, -5⟩, ⟨13, -3, 21⟩,
  ⟨13, -15, -5⟩, ⟨14, -3, 23⟩, ⟨14, -15, -5⟩, ⟨15, -3, 24⟩,
  ⟨15, -15, -5⟩, ⟨16, -3, 26⟩, ⟨16, -16, -5⟩, ⟨17, -3, 26⟩,
  ⟨17, -16, -5⟩, ⟨18, -1, 26⟩, ⟨18, -16, -5⟩, ⟨19, 0, 25⟩,
  ⟨19, -16, -5⟩, ⟨20, 11, 25⟩, ⟨20, -16, -6⟩, ⟨21, 12, 25⟩,
  ⟨21, -17, -6⟩, ⟨22, 13, 25⟩, ⟨22, -17, -6⟩, ⟨23, 13, 25⟩,
  ⟨23, -17, -6⟩, ⟨24, 13, 24⟩, ⟨24, -18, -6⟩, ⟨25, 13, 24⟩,
  ⟨25, -18, -7⟩, ⟨26, 13, 24⟩, ⟨26, -18, -7⟩, ⟨27, 13, 24⟩,
  ⟨27, -18, -7⟩, ⟨28, 12, 24⟩, ⟨28, -18, -7⟩, ⟨29, 12, 23⟩,
  ⟨29, -1, 0⟩, ⟨29, -19, -7⟩, ⟨30, 12, 23⟩, ⟨30, -1, 1⟩,
  ⟨30, -19, -7⟩, ⟨31, 12, 23⟩, ⟨31, -1, 2⟩, ⟨31, -19, -6⟩,
  ⟨32, 12, 22⟩, ⟨32, -1, 4⟩, ⟨32, -19, -5⟩, ⟨33, 11, 22⟩,
  ⟨33, -19, 6⟩, ⟨34, 11, 22⟩, ⟨34, -20, 7⟩, ⟨35, -20, 22⟩
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Each row interval shares a column with a later adjacent-row interval. -/
theorem segments_attached : attached segments = true := by
  decide +kernel

/-- The explicit interval union is edge-connected. -/
theorem row_union_connected : EdgeConnected (rowUnion segments) :=
  rowUnion_connected segments segments_attached

/-- Only the stated candidate-to-row-union equality remains to transfer connectivity. -/
theorem candidate_connected_of_row_equality (h : candidate = rowUnion segments) : EdgeConnected candidate := by
  rw [h]
  exact row_union_connected

end FLatticePaper.Tiles.Even211RowConnectivity
