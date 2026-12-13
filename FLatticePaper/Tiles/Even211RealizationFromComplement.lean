import FLatticePaper.Tiles.Even211CandidateInRows
import FLatticePaper.Tiles.Even211RowsInCandidate

/-! The exact even [two,one,one] realization reduced to exterior connectivity. -/
namespace FLatticePaper.Tiles.Even211RealizationFromComplement

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open ConnectedRowSegments Even211RowConnectivity AlternateEvenTwoOneOneCoverCondition

private theorem mem_row_union (ss : List Segment) (x y : ℤ) :
    (x, y) ∈ rowUnion ss ↔ ∃ s ∈ ss, y = s.row ∧ s.left ≤ x ∧ x ≤ s.right := by
  simp only [Even211RowReaderBridge.mem_rowUnion_iff, mem_cells]

/-- A checkerboard has a change in occupancy across its upper row. -/
private theorem checkerboard_at_endpoint (ss : List Segment) (x y : ℤ)
    (h : CheckerboardAt (rowUnion ss) (x, y)) :
    ∃ s ∈ ss, (x, y) = (s.left, s.row) ∨ (x, y) = (s.right + 1, s.row) := by
  simp only [CheckerboardAt, gOne, gI, Prod.mk_sub_mk, sub_zero] at h
  rcases h with ⟨hp, _, hn, _⟩ | ⟨hp, _, hn, _⟩
  · obtain ⟨s, hs, hy, hl, hr⟩ := (mem_row_union ss x y).mp hp
    have hx : x = s.left := by
      by_contra he
      exact hn ((mem_row_union ss (x - 1) y).mpr ⟨s, hs, hy, by omega, by omega⟩)
    exact ⟨s, hs, Or.inl (Prod.ext hx hy)⟩
  · obtain ⟨s, hs, hy, hl, hr⟩ := (mem_row_union ss (x - 1) y).mp hp
    have hx : x = s.right + 1 := by
      by_contra he
      exact hn ((mem_row_union ss x y).mpr ⟨s, hs, hy, by omega, by omega⟩)
    exact ⟨s, hs, Or.inr (Prod.ext hx hy)⟩

private def rowRead (ss : List Segment) (x y : ℤ) : Bool :=
  ss.any fun s => decide (y = s.row ∧ s.left ≤ x ∧ x ≤ s.right)

private theorem row_read_iff (ss : List Segment) (x y : ℤ) :
    rowRead ss x y = true ↔ (x, y) ∈ rowUnion ss := by
  simp only [rowRead, List.any_eq_true, decide_eq_true_eq, mem_row_union]

private def clearAt (ss : List Segment) (x y : ℤ) : Bool :=
  let ne := rowRead ss x y
  let sw := rowRead ss (x - 1) (y - 1)
  let nw := rowRead ss (x - 1) y
  let se := rowRead ss x (y - 1)
  decide (¬ ((ne = true ∧ sw = true ∧ nw ≠ true ∧ se ≠ true) ∨
    (nw = true ∧ se = true ∧ ne ≠ true ∧ sw ≠ true)))

private theorem clear_at_iff (ss : List Segment) (x y : ℤ) :
    clearAt ss x y = true ↔ ¬ CheckerboardAt (rowUnion ss) (x, y) := by
  simp only [clearAt, decide_eq_true_eq, ne_eq, row_read_iff, CheckerboardAt, gOne, gI,
    Prod.mk_sub_mk, sub_zero]

private def endpointRead (ss : List Segment) (s : Segment) : Bool :=
  clearAt ss s.left s.row && clearAt ss (s.right + 1) s.row

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem saved_endpoints_clear : segments.all (endpointRead segments) = true := by
  decide +kernel

/-- The actual aperture candidate is exactly the saved row union. -/
theorem candidate_eq_rows : candidate = rowUnion segments :=
  Finset.Subset.antisymm Even211CandidateInRows.candidate_subset_rows
    Even211RowsInCandidate.rows_subset_candidate

theorem candidate_edge_connected : EdgeConnected candidate :=
  candidate_connected_of_row_equality candidate_eq_rows

theorem candidate_checkerboard_free : ∀ v, ¬ CheckerboardAt candidate v := by
  rw [candidate_eq_rows]
  rintro ⟨x, y⟩ hv
  obtain ⟨s, hs, hwhere⟩ := checkerboard_at_endpoint segments x y hv
  have hclear : ¬ CheckerboardAt (rowUnion segments) (s.left, s.row) ∧
      ¬ CheckerboardAt (rowUnion segments) (s.right + 1, s.row) := by
    simpa only [endpointRead, Bool.and_eq_true, clear_at_iff] using
      (List.all_eq_true.mp saved_endpoints_clear s hs)
  rcases hwhere with hleft | hright
  · exact hclear.1 (hleft ▸ hv)
  · exact hclear.2 (hright ▸ hv)

/-- Exterior connectivity suffices for the literal simple realization. -/
theorem even_two_one_one_of_complement
    (hext : ∀ x ∉ candidate, ∀ y ∉ candidate, Relation.ReflTransGen
      (fun a b : GInt => a ∉ candidate ∧ b ∉ candidate ∧ CellAdj a b) x y) :
    ∃ T : CellTile, IsSimpleTile T ∧
      T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.two, Digit.one, Digit.one]) false =
        AlternateBoundaryIntersection.evenBoundaryPiece [Digit.two, Digit.one, Digit.one] :=
  realization_if_candidate_certified ⟨(0, 0), Even211CandidateBounds.bounds_sharp.2.2.1⟩
    candidate_checkerboard_free candidate_edge_connected hext Even211ExactIntersection.exact_intersection

end FLatticePaper.Tiles.Even211RealizationFromComplement
