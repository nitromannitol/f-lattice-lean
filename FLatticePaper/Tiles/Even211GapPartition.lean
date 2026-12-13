import FLatticePaper.Tiles.Even211GapEvents0
import FLatticePaper.Tiles.Even211GapEvents1
import FLatticePaper.Tiles.Even211GapEvents2
import FLatticePaper.Tiles.Even211GapEvents3
import FLatticePaper.Tiles.Even211GapEvents4

set_option maxRecDepth 8192

/-! Exact complement partition in the padded box. -/
namespace FLatticePaper.Tiles.Even211GapPartition
open FLatticePaper FLatticePaper.Tiles
open ConnectedRowSegments Even211RowConnectivity Even211RowReaderBridge
open SolEven211ComplementGaps Even211IntervalPartitionBridge

set_option maxRecDepth 8192 in
/-- All saved gap intervals lie in the stated padded box. -/
theorem gaps_bounded : gaps.all (fun s =>
    decide (-21 ≤ s.left ∧ s.right ≤ 27 ∧ -1 ≤ s.row ∧ s.row ≤ 53)) = true := by
  decide +kernel

theorem gaps_in_box (x y : ℤ) (h : (x,y) ∈ rowUnion gaps) :
    -21 ≤ x ∧ x ≤ 27 ∧ -1 ≤ y ∧ y ≤ 53 := by
  obtain ⟨s,hs,hc⟩ := (mem_rowUnion_iff gaps _).mp h
  rw [mem_cells] at hc
  have hb := List.all_eq_true.mp gaps_bounded s hs
  simp only [decide_eq_true_eq] at hb
  omega

set_option maxRecDepth 8192 in
/-- The two interval readers are complementary at every padded-box point. -/
theorem box_agrees (x y : ℤ) (hx0 : -21 ≤ x) (hx1 : x ≤ 27)
    (hy0 : -1 ≤ y) (hy1 : y ≤ 53) : agrees gaps segments x y = true := by
  by_cases h0 : y + 1 < 11
  · exact checkRows_sound gaps segments 0 11 Even211GapEvents0.checked x y (by omega) (by omega) hx0 hx1
  by_cases h1 : y + 1 < 22
  · exact checkRows_sound gaps segments 11 11 Even211GapEvents1.checked x y (by omega) (by omega) hx0 hx1
  by_cases h2 : y + 1 < 33
  · exact checkRows_sound gaps segments 22 11 Even211GapEvents2.checked x y (by omega) (by omega) hx0 hx1
  by_cases h3 : y + 1 < 44
  · exact checkRows_sound gaps segments 33 11 Even211GapEvents3.checked x y (by omega) (by omega) hx0 hx1
  exact checkRows_sound gaps segments 44 11 Even211GapEvents4.checked x y (by omega) (by omega) hx0 hx1

/-- The saved gap union is exactly the padded-box complement of the saved occupied union. -/
theorem gaps_iff_padded_complement (z : GInt) :
    z ∈ rowUnion gaps ↔ -21 ≤ z.1 ∧ z.1 ≤ 27 ∧ -1 ≤ z.2 ∧ z.2 ≤ 53 ∧
      z ∉ rowUnion segments := by
  rcases z with ⟨x,y⟩
  constructor
  · intro h
    have hb := gaps_in_box x y h
    have ha := box_agrees x y hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    exact ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,(agrees_spec gaps segments x y ha).mp h⟩
  · rintro ⟨hx0,hx1,hy0,hy1,hout⟩
    exact (agrees_spec gaps segments x y (box_agrees x y hx0 hx1 hy0 hy1)).mpr hout

end FLatticePaper.Tiles.Even211GapPartition
