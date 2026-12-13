import FLatticePaper.Tiles.AlternateBoundaryIntersection
import FLatticePaper.Tiles.CellConnectivity

/-! # An exterior cell realization at the even child of word 12 -/

namespace FLatticePaper.Tiles.AlternateBoundaryExteriorSmall

open FLatticePaper.Farey
open AlternateBoundaryIntersection

private instance (a b : GInt) : Decidable (CellAdj a b) := by
  unfold CellAdj
  infer_instance

/-- Each cell preceding the last one has an edge neighbor later in the list. -/
private def attached : List GInt → Bool
  | [] => true
  | [_] => true
  | x :: y :: ys => (y :: ys).any (fun a => decide (CellAdj a x)) && attached (y :: ys)

private theorem connected : ∀ (cells : List GInt), attached cells = true →
    EdgeConnected cells.toFinset
  | [], _ => by simp [EdgeConnected]
  | [x], _ => by
      intro a ha b hb
      have ha' : a = x := by simpa using ha
      have hb' : b = x := by simpa using hb
      subst a
      subst b
      exact .refl
  | x :: y :: ys, h => by
      simp only [attached, Bool.and_eq_true] at h
      obtain ⟨a, ha, hadj⟩ := List.any_eq_true.mp h.1
      have hs : EdgeConnectedIn (y :: ys).toFinset := connected (y :: ys) h.2
      apply edgeConnectedIn_of_core hs
      · intro b hb
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hb))
      · intro b hb
        rcases List.mem_cons.mp (List.mem_toFinset.mp hb) with rfl | hc
        · exact Or.inr ⟨a, List.mem_toFinset.mpr ha, of_decide_eq_true hadj⟩
        · exact Or.inl (List.mem_toFinset.mpr hc)

/-- The two reconstructed boundary components joined by the five allowed cells in column -4.
The order is a reverse breadth-first traversal from the lower-left cell. -/
private def exteriorCells : List GInt :=
  [(12, 12), (8, 22), (12, 13), (11, 12), (8, 21), (7, 22), (11, 13),
   (10, 12), (9, 19), (8, 20), (7, 21), (11, 14), (10, 13), (10, 17),
   (9, 18), (8, 19), (7, 20), (6, 21), (11, 15), (10, 14), (10, 16),
   (9, 17), (8, 18), (7, 19), (6, 20), (5, 21), (10, 15), (9, 14),
   (9, 16), (8, 17), (7, 18), (6, 19), (5, 20), (9, 15), (8, 16),
   (7, 17), (6, 18), (5, 19), (4, 20), (8, 15), (7, 16), (6, 17),
   (5, 18), (4, 19), (3, 20), (7, 15), (6, 16), (5, 17), (4, 18),
   (3, 19), (2, 20), (6, 15), (5, 16), (4, 17), (3, 18), (2, 19),
   (5, 15), (4, 14), (4, 16), (3, 17), (2, 18), (1, 19), (4, 15),
   (3, 14), (2, 13), (3, 16), (2, 17), (1, 18), (0, 19), (3, 15),
   (2, 14), (1, 13), (2, 16), (1, 17), (0, 18), (-1, 19), (2, 15),
   (1, 14), (1, 16), (0, 17), (-1, 18), (1, 15), (0, 16), (-1, 17),
   (-2, 18), (-4, 18), (0, 15), (-1, 16), (-2, 17), (-3, 18), (-4, 17),
   (-1, 15), (-2, 16), (-3, 17), (-2, 15), (-3, 16), (-3, 15), (-4, 15),
   (11, 7), (-4, 14), (12, 5), (11, 6), (10, 7), (-4, 13), (12, 4),
   (11, 5), (10, 6), (9, 7), (7, 9), (-4, 12), (11, 4), (10, 5),
   (9, 6), (8, 7), (7, 8), (6, 9), (-4, 11), (10, 4), (9, 5),
   (8, 6), (7, 7), (6, 8), (-4, 10), (9, 4), (8, 5), (7, 6),
   (6, 7), (5, 8), (-3, 10), (-4, 9), (9, 3), (8, 4), (7, 5),
   (6, 6), (5, 7), (4, 8), (-2, 10), (-3, 9), (8, 3), (7, 4),
   (6, 5), (5, 6), (4, 7), (-2, 9), (-3, 8), (7, 3), (6, 4),
   (5, 5), (4, 6), (3, 7), (-2, 8), (-3, 7), (6, 3), (5, 4),
   (4, 5), (3, 6), (2, 7), (-1, 8), (-2, 7), (6, 2), (5, 3),
   (4, 4), (3, 5), (2, 6), (1, 7), (-1, 7), (-2, 6), (5, 2),
   (4, 3), (3, 4), (2, 5), (1, 6), (0, 7), (-1, 6), (-2, 5),
   (4, 2), (3, 3), (2, 4), (1, 5), (0, 6), (-1, 5), (3, 2),
   (2, 3), (1, 4), (0, 5), (-1, 4), (3, 1), (2, 2), (1, 3),
   (0, 4), (-1, 3), (2, 1), (1, 2), (0, 3), (1, 1), (0, 2),
   (1, 0), (0, 1), (0, 0)]

private def exteriorWord : F2Word :=
  [.one, .one, .i, .one, .one, .i, .one, .one, .one, .i, .one, .one,
   .one, .i, .one, .one, .one, .i, .i, .negOne, .i, .i, .negOne, .negOne,
   .negOne, .negOne, .i, .i, .negOne, .negOne, .negI, .negOne, .negOne, .negI, .negOne, .negOne,
   .negOne, .negOne, .i, .negOne, .i, .i, .negOne, .negOne, .i, .i, .i, .i,
   .one, .one, .one, .one, .negI, .negI, .one, .one, .i, .one, .one, .i,
   .one, .one, .one, .one, .negI, .one, .negI, .negI, .one, .one, .one, .i,
   .i, .negOne, .i, .i, .negOne, .i, .i, .negOne, .i, .i, .negOne, .i,
   .i, .i, .negOne, .negOne, .negI, .negOne, .negOne, .negI, .negOne, .negOne, .negOne, .negI,
   .negOne, .negOne, .negOne, .negI, .negOne, .negOne, .negOne, .negI, .negI, .one, .negI, .negOne,
   .negI, .negI, .negI, .negI, .negI, .negI, .negI, .one, .negI, .negI, .one, .negI,
   .negI, .one, .negI, .negI, .one, .negI, .negI, .negI]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem exterior_simple : IsSimpleTile exteriorCells.toFinset := by
  refine ⟨⟨(0, 0), exteriorWord, ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩, connected exteriorCells (by decide +kernel)⟩
  unfold IsLowerLeft CellTile.vertices
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The even alternate boundary at word 12 has a simple cell realization with exterior sites. -/
theorem even_twelve : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.one, Digit.two]) false =
      evenBoundaryPiece [Digit.one, Digit.two] := by
  refine ⟨exteriorCells.toFinset, exterior_simple, ?_⟩
  decide +kernel

end FLatticePaper.Tiles.AlternateBoundaryExteriorSmall
