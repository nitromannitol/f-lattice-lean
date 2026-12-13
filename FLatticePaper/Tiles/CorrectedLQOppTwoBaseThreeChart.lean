import FLatticePaper.Tiles.CorrectedLQOppStd2ThreeOffsets

/-! # The first opposite head after a two following threes

The first head is written in the paper's alternate-ladder chart. Its overlap
with the zero-run even-first child consists of a segment and one corner. -/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeChart

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open LCorrecProps ConnectedAltL CorrectedLQOppStd
open CorrectedLQOppStd2ThreeRegisters CorrectedLQOppStd2ThreeSelect

/-- The intersection with the unshifted even register is the chart segment and
its exceptional endpoint. -/
theorem chart_even (d a b : ℤ) (hd : 4 ≤ d)
    (hz : (a, b) ∈ PaperAltBase.ladderAltF d) :
    ((a + 2 - 2 * d, b - 2) : Site) ∈ stairF (d - 1) ↔
      (a = 2 * d - 2 ∧ b = 2) ∨ (a + b = 2 * d + 1 ∧ 3 ≤ b ∧ b ≤ d) := by
  rw [mem_stairF (by omega)]
  simp only [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq] at hz
  omega

/-- The other even copy misses the first head. -/
theorem chart_even_far (d a b : ℤ) (hd : 4 ≤ d)
    (hz : (a, b) ∈ PaperAltBase.ladderAltF d) :
    ((a - 2 * d, b - 2 * d - 6) : Site) ∉ stairF (d - 1) := by
  rw [mem_stairF (by omega)]
  simp only [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq] at hz
  omega

/-- Of the four odd copies, only the copy at the second even period meets the
first head, and its intersection is the top corner. -/
theorem chart_odd (d a b : ℤ) (hd : 4 ≤ d)
    (hz : (a, b) ∈ PaperAltBase.ladderAltF d) :
    ((a + 3 - 3 * d, b - 3) : Site) ∉ ladderF d ∧
      ((a + 2 - 2 * d, b - d - 4) : Site) ∉ ladderF d ∧
      (((a - d, b - d - 2) : Site) ∈ ladderF d ↔ a = d ∧ b = d + 2) ∧
      ((a - 1, b - 2 * d - 3) : Site) ∉ ladderF d := by
  have hd' : 2 ≤ d := by omega
  simp only [mem_ladderF hd']
  simp only [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq] at hz
  omega

/-- In the first-head chart, the complete even-first child meets the head
exactly at the stated segment, its endpoint, and the top corner. -/
theorem chart_child_overlap (d a b : ℤ) (hd : 4 ≤ d)
    (hz : (a, b) ∈ PaperAltBase.ladderAltF d) :
    ((a + 2 - 2 * d, b - 2) : Site) ∈
        CorrectedLQOppStd2ThreeStrips.child (ladderF d) (stairF (d - 1))
          (A d) (B d) (U d 0) (V d 0) ↔
      (a = 2 * d - 2 ∧ b = 2) ∨ (a + b = 2 * d + 1 ∧ 3 ≤ b ∧ b ≤ d) ∨
        (a = d ∧ b = d + 2) := by
  let x : Site := (a + 2 - 2 * d, b - 2)
  change x ∈ CorrectedLQOppStd2ThreeStrips.child (ladderF d) (stairF (d - 1))
    (A d) (B d) (U d 0) (V d 0) ↔ _
  have hfar : x - (A d + (B d + B d)) = ((a - 2 * d, b - 2 * d - 6) : Site) := by
    apply Prod.ext <;> simp [x, A, B] <;> ring
  have hu : x - U d 0 = ((a + 3 - 3 * d, b - 3) : Site) := by
    apply Prod.ext <;> simp [x, U, A] <;> ring
  have hub : x - (U d 0 + B d) = ((a + 2 - 2 * d, b - d - 4) : Site) := by
    apply Prod.ext
    all_goals simp [x, U, A, B]
    all_goals ring
  have hv : x - V d 0 = ((a - d, b - d - 2) : Site) := by
    apply Prod.ext <;> simp [x, V, B] <;> ring
  have hvb : x - (V d 0 + B d) = ((a - 1, b - 2 * d - 3) : Site) := by
    apply Prod.ext <;> simp [x, V, B] <;> ring
  obtain ⟨hleft, hleftB, hcorner, hcornerB⟩ := chart_odd d a b hd hz
  simp only [CorrectedLQOppStd2ThreeStrips.child, Finset.mem_union, mem_shift,
    hfar, hu, hub, hv, hvb, chart_even_far d a b hd hz, hleft, hleftB, hcornerB,
    or_false]
  rw [show x = ((a + 2 - 2 * d, b - 2) : Site) from rfl,
    chart_even d a b hd hz, hcorner]
  all_goals simp only [or_assoc]

/-- Exact positive first-head overlap with the opposite tile after a nonempty
run of threes followed by two. Coordinates on the right use the placed
alternate tile, whose paper chart is translated by `(1, 1)`. -/
theorem first_head_overlap (m : ℕ) (z : Site)
    (hz : z ∈ altOddT (List.replicate (m + 1) Digit.three)) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    z + ((1, -1) : Site) - A d ∈ evenTile (word m 0) ↔
      (z.1 = 2 * d - 1 ∧ z.2 = 3) ∨
        (z.1 + z.2 = 2 * d + 3 ∧ 4 ≤ z.2 ∧ z.2 ≤ d + 1) ∨
        (z.1 = d + 1 ∧ z.2 = d + 3) := by
  dsimp only
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  change z + ((1, -1) : Site) - A d ∈ evenTile (word m 0) ↔ _
  have hd : 4 ≤ d := by dsimp only [d]; omega
  have hp : oddTile (List.replicate (m + 1) Digit.three) = ladderF d := by
    exact SiteBase.oddTile_rep_three (m + 1) (by omega)
  have hq : register m 0 = stairF (d - 1) := by
    change evenTile (List.replicate m Digit.three) = stairF (d - 1)
    rw [SiteBase.evenTile_rep_three]
    congr 1
    dsimp only [d]
    push_cast
    ring
  have hchild : evenTile (word m 0) = CorrectedLQOppStd2ThreeStrips.child
      (oddTile (List.replicate (m + 1) Digit.three)) (register m 0)
      (A d) (B d) (U d 0) (V d 0) := by
    change register m 1 = _
    simpa only [A, B, U, V] using register_succ m 0
  rw [hchild, hp, hq]
  rw [LDisjointBase.head_shape_threes (m + 1) (by omega), mem_shift] at hz
  obtain ⟨a, b⟩ := z
  simp only [Prod.mk_sub_mk] at hz
  have hpos : ((a, b) : Site) + ((1, -1) : Site) - A d =
      ((a - 1 + 2 - 2 * d, b - 1 - 2) : Site) := by
    apply Prod.ext <;> simp [A] <;> ring
  rw [hpos]
  have hc := chart_child_overlap d (a - 1) (b - 1) hd hz
  rw [hc]
  omega

/-- The same overlap at the actual positive head and opposite-tile offsets. -/
theorem first_placed_head_overlap (m : ℕ) (z : Site)
    (hz : z ∈ altOddT (List.replicate (m + 1) Digit.three)) :
    let w := word m 0
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    z + eHeadPos w true 0 - oppStd (w ++ [Digit.three]) true ∈ evenTile w ↔
      (z.1 = 2 * d - 1 ∧ z.2 = 3) ∨
        (z.1 + z.2 = 2 * d + 3 ∧ 4 ≤ z.2 ∧ z.2 ≤ d + 1) ∨
        (z.1 = d + 1 ∧ z.2 = d + 3) := by
  dsimp only
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  have hoff := CorrectedLQOppStd2ThreeOffsets.offsets m 0 0 0
  have hh := hoff.2.2.1
  have ho := hoff.2.2.2.1
  change eHeadPos (word m 0) true 0 = ((1, -1) : Site) + ((0 : ℤ) + 1) • B d at hh
  change oppStd (word m 0 ++ [Digit.three]) true = A d + B d at ho
  rw [hh, ho]
  simp only [zero_add, one_smul]
  rw [show z + (((1, -1) : Site) + B d) - (A d + B d) =
    z + ((1, -1) : Site) - A d by abel]
  exact first_head_overlap m z hz

end FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeChart
