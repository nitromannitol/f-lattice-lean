import FLatticePaper.Tiles.Even211ArithmeticReader
import FLatticePaper.Tiles.Even211RowsInCandidate

/-! Sharp coordinate bounds for the actual even [two,one,one] candidate. -/
namespace FLatticePaper.Tiles.Even211CandidateBounds
open FLatticePaper FLatticePaper.Tiles
open AlternateEvenTwoOneOneCoverCondition Even211ArithmeticReader
open ConnectedRowSegments Even211RowConnectivity Even211RowReaderBridge Even211RowsInCandidate

/-- Coordinate bounds for the normalized near-ladder predicate. -/
theorem ladder_bounds (z : GInt) (h : ladderRead z) :
    -1 ≤ z.1 ∧ z.1 ≤ 5 ∧ 0 ≤ z.2 ∧ z.2 ≤ 10 := by
  simp only [ladderRead, Prod.fst_sub, Prod.snd_sub] at h
  omega

/-- Coordinate bounds for the normalized near-stair predicate. -/
theorem stair_bounds (z : GInt) (h : stairRead z) :
    0 ≤ z.1 ∧ z.1 ≤ 6 ∧ 0 ≤ z.2 ∧ z.2 ≤ 8 := by
  simp only [stairRead, Prod.fst_sub, Prod.snd_sub] at h
  omega

/-- Bounds for the actual odd standard parent. -/
theorem odd_bounds (z : GInt) (h : oddRead z) :
    -2 ≤ z.1 ∧ z.1 ≤ 16 ∧ 0 ≤ z.2 ∧ z.2 ≤ 22 := by
  simp only [oddRead] at h
  rcases h with h | h | h | h | h | h
  all_goals first | have hh := ladder_bounds _ h | have hh := stair_bounds _ h
  all_goals try simp only [Prod.fst_sub, Prod.snd_sub] at hh
  all_goals omega

/-- Bounds for the actual even standard parent. -/
theorem even_bounds (z : GInt) (h : evenRead z) :
    -3 ≤ z.1 ∧ z.1 ≤ 11 ∧ 0 ≤ z.2 ∧ z.2 ≤ 24 := by
  simp only [evenRead] at h
  rcases h with h | h | h | h | h | h
  all_goals first | have hh := ladder_bounds _ h | have hh := stair_bounds _ h
  all_goals try simp only [Prod.fst_sub, Prod.snd_sub] at hh
  all_goals omega

/-- Every actual required site lies in this coordinate rectangle. -/
theorem site_bounds (z : GInt) (h : siteProp z) :
    -20 ≤ z.1 ∧ z.1 ≤ 27 ∧ 0 ≤ z.2 ∧ z.2 ≤ 53 := by
  simp only [siteProp] at h
  rcases h with h | h | h | h | h | h
  all_goals first | have hh := odd_bounds _ h | have hh := even_bounds _ h
  all_goals try simp only [Prod.fst_sub, Prod.snd_sub] at hh
  all_goals omega

/-- Candidate membership has the sharp bounding box of its actual cells. -/
theorem candidate_bounds (c : GInt) (hc : c ∈ candidate) :
    -20 ≤ c.1 ∧ c.1 ≤ 26 ∧ 0 ≤ c.2 ∧ c.2 ≤ 52 := by
  have h := (candidate_iff c).mp hc
  simp only [cellRead, Bool.and_eq_true, siteRead, decide_eq_true_eq, and_assoc] at h
  have h0 := site_bounds c h.1
  have h3 := site_bounds (c + (gOne + gI)) h.2.2.2.1
  simp only [Prod.fst_add, Prod.snd_add, gOne, gI] at h3
  omega

set_option maxRecDepth 4096 in
/-- Each of the four bounds is attained by a cell of the checked saved row union. -/
theorem bounds_sharp :
    (-20,35) ∈ candidate ∧ (26,16) ∈ candidate ∧
    (0,0) ∈ candidate ∧ (5,52) ∈ candidate := by
  have cell_in (s : Segment) (x y : ℤ) (hs : s ∈ segments)
      (hc : y = s.row ∧ s.left ≤ x ∧ x ≤ s.right) : (x,y) ∈ candidate := by
    apply rows_subset_candidate
    exact (mem_rowUnion_iff segments _).mpr ⟨s,hs,(mem_cells s x y).mpr hc⟩
  refine ⟨cell_in ⟨35,-20,22⟩ (-20) 35 ?_ ?_,
    cell_in ⟨16,-3,26⟩ 26 16 ?_ ?_,
    cell_in ⟨0,0,1⟩ 0 0 ?_ ?_,
    cell_in ⟨52,5,6⟩ 5 52 ?_ ?_⟩
  all_goals decide +kernel

end FLatticePaper.Tiles.Even211CandidateBounds
