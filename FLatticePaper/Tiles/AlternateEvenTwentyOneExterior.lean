import FLatticePaper.Tiles.AlternateBoundaryIntersection
import FLatticePaper.Tiles.CellRealizationReduction
import FLatticePaper.Tiles.SimpleCellConnectedComplement

/-! A finite simple exterior realization for the even alternate boundary at word 21. -/
namespace FLatticePaper.Tiles.AlternateEvenTwentyOneExterior
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open AlternateBoundaryIntersection

private instance (a b : GInt) : Decidable (CellAdj a b) := by
  unfold CellAdj
  infer_instance

private def attached : List GInt → Bool
  | [] => true
  | [_] => true
  | x :: y :: ys => (y :: ys).any (fun a => decide (CellAdj a x)) && attached (y :: ys)

private theorem connected : ∀ (cells : List GInt), attached cells = true → EdgeConnected cells.toFinset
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

private def cells : List GInt :=
  [
   (3, 13), (2, 20), (12, 26), (4, 13), (3, 14), (2, 19), (3, 20), (4, 21),
   (5, 22), (11, 26), (12, 25), (4, 14), (3, 15), (2, 18), (3, 19), (4, 20),
   (5, 21), (6, 22), (7, 23), (11, 25), (12, 24), (5, 14), (4, 15), (3, 16),
   (3, 18), (4, 19), (5, 20), (6, 21), (7, 22), (8, 23), (9, 24), (10, 25),
   (11, 24), (12, 23), (5, 15), (4, 16), (3, 17), (4, 18), (5, 19), (6, 20),
   (7, 21), (8, 22), (9, 23), (10, 24), (11, 23), (12, 22), (13, 21), (6, 15),
   (5, 16), (4, 17), (5, 18), (6, 19), (7, 20), (8, 21), (9, 22), (10, 23),
   (11, 22), (12, 21), (13, 20), (7, 15), (6, 16), (5, 17), (6, 18), (7, 19),
   (8, 20), (9, 21), (10, 22), (11, 21), (12, 20), (13, 19), (7, 16), (6, 17),
   (7, 18), (8, 19), (9, 20), (10, 21), (11, 20), (12, 19), (13, 18), (7, 17),
   (8, 18), (9, 19), (10, 20), (11, 19), (12, 18), (13, 17), (14, 16), (8, 17),
   (9, 18), (10, 19), (11, 18), (12, 17), (13, 16), (14, 15), (9, 17), (10, 18),
   (11, 17), (12, 16), (13, 15), (14, 14), (10, 17), (11, 16), (12, 15), (13, 14),
   (10, 16), (11, 15), (12, 14), (10, 15), (11, 14), (12, 13), (10, 14), (11, 13),
   (10, 13), (11, 12), (9, 13), (10, 12), (8, 13), (9, 12), (8, 12), (9, 11),
   (7, 12), (8, 11), (9, 10), (7, 11), (8, 10), (9, 9), (10, 8), (6, 11),
   (7, 10), (8, 9), (9, 8), (10, 7), (5, 11), (6, 10), (7, 9), (8, 8),
   (9, 7), (10, 6), (1, 14), (5, 10), (6, 9), (7, 8), (8, 7), (9, 6),
   (-2, 12), (1, 13), (5, 9), (6, 8), (7, 7), (8, 6), (-2, 11), (-1, 12),
   (0, 13), (1, 12), (2, 11), (4, 9), (5, 8), (6, 7), (7, 6), (8, 5),
   (-2, 10), (-1, 11), (0, 12), (1, 11), (2, 10), (3, 9), (4, 8), (5, 7),
   (6, 6), (7, 5), (-1, 10), (0, 11), (1, 10), (2, 9), (3, 8), (4, 7),
   (5, 6), (6, 5), (7, 4), (-1, 9), (0, 10), (1, 9), (2, 8), (3, 7),
   (4, 6), (5, 5), (6, 4), (-1, 8), (0, 9), (1, 8), (2, 7), (3, 6),
   (4, 5), (5, 4), (-1, 7), (0, 8), (1, 7), (2, 6), (3, 5), (4, 4),
   (5, 3), (-1, 6), (0, 7), (1, 6), (2, 5), (3, 4), (4, 3), (-1, 5),
   (0, 6), (1, 5), (2, 4), (3, 3), (0, 5), (1, 4), (2, 3), (3, 2),
   (0, 4), (1, 3), (2, 2), (0, 3), (1, 2), (2, 1), (0, 2), (1, 1),
   (0, 1), (1, 0), (0, 0)
  ]

private def boundary : F2Word :=
  [
   .one, .one, .i, .one, .i, .one, .i, .one, .one, .i,
   .one, .one, .i, .one, .i, .one, .one, .i, .i, .i,
   .negOne, .i, .i, .i, .one, .one, .i, .one, .i, .one,
   .one, .i, .i, .i, .negOne, .i, .i, .i, .i, .i,
   .negOne, .i, .i, .i, .i, .i, .negOne, .negOne, .negI, .negOne,
   .negI, .negOne, .negI, .negOne, .negOne, .negI, .negOne, .negOne, .negI, .negOne,
   .negI, .negOne, .negOne, .negI, .negI, .negI, .one, .negI, .negI, .negI,
   .negI, .negI, .one, .one, .i, .one, .i, .one, .one, .i,
   .i, .one, .one, .negI, .negI, .negI, .negOne, .negOne, .negI, .negOne,
   .negI, .negOne, .negOne, .negI, .negI, .negOne, .negOne, .i, .i, .negOne,
   .i, .i, .i, .negOne, .negI, .negOne, .negI, .negOne, .negOne, .negI,
   .negI, .negI, .one, .negI, .negI, .negI, .negI, .negI, .one, .negI,
   .negI, .negI, .negI, .negI
  ]

/-- The explicit 227-cell allowed cover, with its three-cell opening. -/
def certificateCells : CellTile := cells.toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem simple : IsSimpleTile cells.toFinset := by
  refine ⟨⟨(0, 0), boundary, ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩, connected cells (by decide +kernel)⟩
  unfold IsLowerLeft CellTile.vertices
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The literal certificate has precisely the requested intersection. -/
theorem certificate_intersection :
    certificateCells.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.two,Digit.one]) false =
      evenBoundaryPiece [Digit.two,Digit.one] := by
  decide +kernel

/-- All certificate cells avoid the excluded alternate vertices. -/
theorem certificate_allowed (c : GInt) (hc : c ∈ certificateCells) :
    Disjoint (cellCorners c)
      (JointFamilyPaper.paperJointData.altBdry (some [Digit.two,Digit.one]) false \
        evenBoundaryPiece [Digit.two,Digit.one]) :=
  CellRealizationReduction.corners_avoid_excluded certificate_intersection hc

/-- The literal certificate has one simple boundary and is edge-connected. -/
theorem certificate_simple : IsSimpleTile certificateCells := simple

/-- The even alternate boundary at [two,one] has a simple exterior realization. -/
theorem even_twenty_one : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.two,Digit.one]) false =
      evenBoundaryPiece [Digit.two,Digit.one] :=
  ⟨certificateCells,certificate_simple,certificate_intersection⟩

end FLatticePaper.Tiles.AlternateEvenTwentyOneExterior
