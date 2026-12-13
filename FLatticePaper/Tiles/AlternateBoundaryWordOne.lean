import FLatticePaper.Tiles.AlternateBoundaryIntersection
import FLatticePaper.Tiles.CellConnectivity

/-! # Simple cell realizations of the alternate boundaries at the word one -/

namespace FLatticePaper.Tiles.AlternateBoundaryWordOne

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

private def oddCells : List GInt :=
  [(0, 10), (-6, 8), (-1, 10), (0, 9), (-5, 8), (-6, 7),
   (-1, 9), (-3, 9), (-4, 2), (-4, 8), (-5, 7), (-2, 9),
   (-1, 8), (-3, 2), (-3, 8), (-4, 3), (-4, 7), (-5, 6),
   (-2, 8), (-3, 3), (-3, 7), (-4, 4), (-4, 6), (-5, 5),
   (-2, 3), (-2, 7), (-3, 4), (-3, 6), (-4, 5), (-2, 4),
   (-2, 6), (-3, 5), (4, 8), (-1, 4), (-2, 5), (3, 8),
   (4, 7), (1, 7), (-1, 5), (3, 7), (4, 6), (5, 5),
   (2, 7), (1, 6), (0, 5), (3, 6), (4, 5), (5, 4),
   (6, 3), (2, 6), (1, 5), (3, 5), (4, 4), (5, 3),
   (6, 2), (2, 5), (3, 4), (4, 3), (5, 2), (2, 4),
   (3, 3), (4, 2), (2, 3), (3, 2), (2, 2), (3, 1),
   (1, 2), (2, 1), (0, 2), (1, 1), (0, 1), (1, 0),
   (0, 0)]

private def oddWord : F2Word :=
  [.one, .one, .i, .one, .one, .i, .one, .one, .one,
   .i, .i, .negOne, .i, .i, .negOne, .i, .i, .i,
   .negOne, .negOne, .negI, .negOne, .negOne, .negI, .negI, .negOne, .negOne,
   .i, .i, .one, .i, .one, .i, .i, .negOne, .negOne,
   .negI, .negOne, .negOne, .negI, .negOne, .negOne, .negOne, .negI, .negI,
   .one, .negI, .negI, .one, .negI, .negI, .negI, .one, .one,
   .i, .one, .i, .one, .i, .one, .one, .negI, .negI,
   .negOne, .negOne, .negI, .negI, .negI]

set_option maxHeartbeats 2000000 in
private theorem odd_simple : IsSimpleTile oddCells.toFinset := by
  refine ⟨⟨(0, 0), oddWord, ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩, connected oddCells (by decide +kernel)⟩
  unfold IsLowerLeft CellTile.vertices
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- At the word one the odd standard-copy boundary has a simple cell realization. -/
theorem odd_word_one : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.one]) true =
      oddBoundaryPiece [Digit.one] := by
  refine ⟨oddCells.toFinset, odd_simple, ?_⟩
  have hvertices : CellTile.vertices oddCells.toFinset = oddBoundaryPiece [Digit.one] := by decide +kernel
  rw [hvertices]
  exact odd_boundary_intersection [Digit.one] (by decide)

private def evenCells : List GInt :=
  [(6, 12), (8, 6), (5, 12), (6, 11), (7, 6), (8, 7),
   (5, 11), (6, 6), (6, 10), (7, 7), (7, 9), (0, 10),
   (4, 11), (5, 10), (6, 7), (6, 9), (7, 8), (1, 10),
   (0, 9), (3, 11), (4, 10), (5, 9), (6, 8), (2, 10),
   (1, 9), (3, 10), (4, 9), (5, 8), (2, 9), (1, 8),
   (3, 9), (4, 8), (2, 8), (1, 7), (3, 8), (2, 7),
   (3, 7), (3, 6), (4, 5), (5, 4), (6, 3), (-2, 6),
   (3, 5), (4, 4), (5, 3), (6, 2), (-1, 6), (-2, 5),
   (3, 4), (4, 3), (5, 2), (-1, 5), (2, 4), (3, 3),
   (4, 2), (0, 5), (-1, 4), (1, 4), (2, 3), (3, 2),
   (0, 4), (-1, 3), (1, 3), (2, 2), (3, 1), (0, 3),
   (1, 2), (2, 1), (0, 2), (1, 1), (0, 1), (1, 0),
   (0, 0)]

private def evenWord : F2Word :=
  [.one, .one, .i, .one, .one, .i, .one, .one, .one,
   .i, .i, .negOne, .i, .negOne, .i, .negOne, .i, .i,
   .one, .one, .negI, .negI, .one, .one, .one, .i, .i,
   .negOne, .i, .i, .negOne, .i, .i, .i, .negOne, .negOne,
   .negI, .negOne, .negOne, .negI, .negOne, .negOne, .negOne, .negI, .negI,
   .one, .negI, .negI, .one, .one, .negI, .negI, .negOne, .negOne,
   .i, .negOne, .i, .negOne, .negOne, .negI, .negI, .one, .negI,
   .negI, .one, .negI, .negI, .negI]

set_option maxHeartbeats 2000000 in
private theorem even_simple : IsSimpleTile evenCells.toFinset := by
  refine ⟨⟨(0, 0), evenWord, ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩, connected evenCells (by decide +kernel)⟩
  unfold IsLowerLeft CellTile.vertices
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- At the word one the even standard-copy boundary has a simple cell realization. -/
theorem even_word_one : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.one]) false =
      evenBoundaryPiece [Digit.one] := by
  refine ⟨evenCells.toFinset, even_simple, ?_⟩
  have hvertices : CellTile.vertices evenCells.toFinset = evenBoundaryPiece [Digit.one] := by decide +kernel
  rw [hvertices]
  exact even_boundary_intersection [Digit.one] (by decide)

end FLatticePaper.Tiles.AlternateBoundaryWordOne
