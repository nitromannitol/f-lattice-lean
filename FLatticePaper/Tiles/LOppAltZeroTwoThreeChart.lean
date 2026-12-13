import FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeChart

/-! # The added opposite head after a nonempty run of threes

The added head meets only the two odd copies in the even child. Its overlap
is a boundary segment and one corner of the base alternate ladder.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoThreeChart

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open LCorrecProps ConnectedAltL CorrectedLQOppStd
open CorrectedLQOppStd2ThreeRegisters CorrectedLQOppStd2ThreeSelect

set_option maxHeartbeats 400000 in
/-- The six child-copy tests in the added-head ladder chart. -/
theorem added_copy_tests (d a b : ℤ) (hd : 4 ≤ d)
    (hz : (a, b) ∈ PaperAltBase.ladderAltF d) :
    ((a + 3 - 3 * d, b + d - 1) : Site) ∉ stairF (d - 1) ∧
      ((a + 1 - 3 * d, b - d - 5) : Site) ∉ stairF (d - 1) ∧
      ((a + 4 - 4 * d, b + d - 2) : Site) ∉ ladderF d ∧
      ((a + 3 - 3 * d, b - 3) : Site) ∉ ladderF d ∧
      (((a + 1 - 2 * d, b - 1) : Site) ∈ ladderF d ↔
        a + b = 2 * d + 1 ∧ 3 ≤ b ∧ b ≤ d) ∧
      (((a - d, b - d - 2) : Site) ∈ ladderF d ↔ a = d ∧ b = d + 2) := by
  simp only [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq] at hz
  have hs : 2 ≤ d - 1 := by omega
  have hl : 2 ≤ d := by omega
  simp only [mem_stairF hs, mem_ladderF hl]
  omega

/-- The complete even child meets the added head exactly on the segment
and at the top corner. -/
theorem added_child_overlap (d a b : ℤ) (hd : 4 ≤ d)
    (hz : (a, b) ∈ PaperAltBase.ladderAltF d) :
    ((a + 3 - 3 * d, b + d - 1) : Site) ∈
        CorrectedLQOppStd2ThreeStrips.child (ladderF d) (stairF (d - 1))
          (A d) (B d) (U d 0) (V d 0) ↔
      (a + b = 2 * d + 1 ∧ 3 ≤ b ∧ b ≤ d) ∨ (a = d ∧ b = d + 2) := by
  let x : Site := (a + 3 - 3 * d, b + d - 1)
  change x ∈ CorrectedLQOppStd2ThreeStrips.child (ladderF d) (stairF (d - 1))
    (A d) (B d) (U d 0) (V d 0) ↔ _
  have hfar : x - (A d + (B d + B d)) = ((a + 1 - 3 * d, b - d - 5) : Site) := by
    apply Prod.ext <;> simp [x, A, B] <;> ring
  have hu : x - U d 0 = ((a + 4 - 4 * d, b + d - 2) : Site) := by
    apply Prod.ext <;> simp [x, U, A] <;> ring
  have hub : x - (U d 0 + B d) = ((a + 3 - 3 * d, b - 3) : Site) := by
    apply Prod.ext <;> simp [x, U, A, B]
    all_goals ring
  have hv : x - V d 0 = ((a + 1 - 2 * d, b - 1) : Site) := by
    apply Prod.ext <;> simp [x, V, B] <;> ring
  have hvb : x - (V d 0 + B d) = ((a - d, b - d - 2) : Site) := by
    apply Prod.ext <;> simp [x, V, B] <;> ring
  obtain ⟨h0, hfar', hu', hub', hv', hvb'⟩ := added_copy_tests d a b hd hz
  simp only [CorrectedLQOppStd2ThreeStrips.child, Finset.mem_union, mem_shift,
    hfar, hu, hub, hv, hvb, hfar', hu', hub', hv', hvb', or_false]
  rw [show x = ((a + 3 - 3 * d, b + d - 1) : Site) from rfl]
  simp only [h0, false_or]

/-- The same overlap in the placed alternate-head coordinates. -/
theorem added_head_overlap (m : ℕ) (z : Site)
    (hz : z ∈ altOddT (List.replicate (m + 1) Digit.three)) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    z + ((1, -1) : Site) + B d - A d ∈ evenTile (word m 0) ↔
      (z.1 + z.2 = 2 * d + 3 ∧ 4 ≤ z.2 ∧ z.2 ≤ d + 1) ∨
        (z.1 = d + 1 ∧ z.2 = d + 3) := by
  dsimp only
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  change z + ((1, -1) : Site) + B d - A d ∈ evenTile (word m 0) ↔ _
  have hd : 4 ≤ d := by dsimp [d]; omega
  have hp : oddTile (List.replicate (m + 1) Digit.three) = ladderF d :=
    SiteBase.oddTile_rep_three (m + 1) (by omega)
  have hq : register m 0 = stairF (d - 1) := by
    change evenTile (List.replicate m Digit.three) = stairF (d - 1)
    rw [SiteBase.evenTile_rep_three]
    congr 1
    dsimp [d]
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
  have hpos : ((a, b) : Site) + ((1, -1) : Site) + B d - A d =
      ((a - 1 + 3 - 3 * d, b - 1 + d - 1) : Site) := by
    apply Prod.ext <;> simp [A, B] <;> ring
  rw [hpos]
  have hc := added_child_overlap d (a - 1) (b - 1) hd hz
  rw [hc]
  omega

end FLatticePaper.Tiles.LOppAltZeroTwoThreeChart
