import FLatticePaper.Tiles.EvenPlusBase
import FLatticePaper.Tiles.HeadQRegion

/-! # Overlaps with the opposite even tile at a short pure-two correction

The stem and the first head meet the opposite near-ladder tile on a horizontal
and a vertical segment, respectively.  The accompanying identities evaluate
the three base odometers in the paper charts on these segments.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppFamK0

open FLatticePaper.Construction FLatticePaper.Tiles.Standard
open FLatticePaper.Tiles.EvenPlusPairs FLatticePaper.Tiles.HeadQRegion

/-- The opposite near-ladder meets the stem only on its top three sites. -/
theorem stem_overlap (d x y : ℤ) (hd : 3 ≤ d)
    (hs : (x - 1, y) ∈ nstairF d)
    (hq : (x - d, y - 2 * d + 2) ∈ nladderF (d + 1)) :
    y = 2 * d - 1 ∧ d ≤ x ∧ x ≤ d + 2 := by
  rw [mem_nstairF (by omega)] at hs
  rw [mem_nladderF (by omega)] at hq
  omega

/-- The opposite near-ladder meets the first head only on its vertical edge. -/
theorem head_overlap (d x y : ℤ) (hd : 3 ≤ d)
    (hh : (x, y - 1) ∈ paperNearStairAltTile d)
    (hq : (x - d, y - 2 * d + 2) ∈ nladderF (d + 1)) :
    x = d ∧ 2 * d - 1 ≤ y ∧ y ≤ 3 * d - 2 := by
  rw [mem_altTile_explicit] at hh
  rw [mem_nladderF (by omega)] at hq
  omega

/-- The bridge, contained in the two-by-two square, misses the opposite tile. -/
theorem bridge_disjoint (d x y : ℤ) (hd : 3 ≤ d) (hy : y ≤ 2)
    (hq : (x - d, y - 2 * d + 2) ∈ nladderF (d + 1)) : False := by
  rw [mem_nladderF (by omega)] at hq
  omega

/-- The bottom of the head segment is shared by the stem and opposite tile. -/
theorem shared_site (d : ℤ) (hd : 3 ≤ d) :
    (d - 1, 2 * d - 1) ∈ nstairF d ∧
      (d, 2 * d - 2) ∈ paperNearStairAltTile d ∧
      (0, 1) ∈ nladderF (d + 1) ∧
      (d, 2 * d - 2) ∉ paperNearStairAltA d := by
  rw [mem_nstairF (by omega), mem_altTile_explicit, mem_nladderF (by omega)]
  simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq]
  omega

/-- The standard stair value on the top edge of the stem. -/
theorem stem_value (d t : ℤ) (hd : 3 ≤ d) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    paperNearStairValue d (d - 1 + t, 2 * d - 1) =
      -((d - t) ^ 2 / 4) + 1 - d := by
  rw [nsv_eq]
  have hi : ¬ ((d - 1 + t = 0 ∧ 2 * d - 1 = d + 1) ∨
      (d - 1 + t = d + 1 ∧ 2 * d - 1 = d - 1)) := by omega
  rw [if_neg hi, min_eq_left (by omega)]
  have e : 2 * d - 1 - (d - 1 + t) = d - t := by ring
  rw [e]
  ring

/-- The near-ladder value on the bottom edge of the opposite tile. -/
theorem ladder_bottom_value (d t : ℤ) (hd : 3 ≤ d) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    paperNearLadderValue (d + 1) (t, 1) = 0 := by
  rw [nlv_eq]
  have hi : ¬ ((t = -1 ∧ 1 = 2 * (d + 1) + 1) ∨
      (t = (d + 1) + 1 ∧ 1 = (d + 1) - 1) ∨ (1 - t = d + 1 ∧ 0 < t ∧ t < d + 1)) := by omega
  rw [if_neg hi, min_eq_left (by omega), min_eq_left (by omega), max_eq_right (by omega)]
  have ht0 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht0 with rfl | rfl | rfl <;> norm_num

/-- The alternate stair value on the overlap with the first head. -/
theorem head_value (d t : ℤ) (hd : 3 ≤ d) (ht : 0 ≤ t) (_ht' : t ≤ d - 1) :
    paperNearStairAltValue d (d, 2 * d - 2 + t) =
      -((d - 2 + t) ^ 2 / 4) + 1 - d - t := by
  rw [nsav_eq]
  have hi : ¬ ((-1 ≤ d ∧ d ≤ 0 ∧ 2 * d - 2 + t = 2 * d) ∨
      (d ≤ d ∧ d ≤ d + 1 ∧ 2 * d - 2 + t = d - 2) ∨
      (2 * d - 2 + t - d = d - 1 ∧ 0 < d ∧ d < d)) := by omega
  rw [if_neg hi, min_eq_left (by omega)]
  have e : 2 * d - 2 + t - d = d - 2 + t := by ring
  rw [e]
  by_cases h : t ≤ 1
  · rw [min_eq_right (by omega), max_eq_right (by omega)]
    ring
  · rw [min_eq_left (by omega), max_eq_left (by omega)]
    ring

/-- The near-ladder value on the vertical edge opposite the first head. -/
theorem ladder_edge_value (d t : ℤ) (hd : 3 ≤ d) (_ht : 0 ≤ t) (ht' : t ≤ d - 1) :
    paperNearLadderValue (d + 1) (0, t + 1) = -((t + 1) ^ 2 / 4) := by
  rw [nlv_eq]
  have hi : ¬ ((0 = -1 ∧ t + 1 = 2 * (d + 1) + 1) ∨
      (0 = (d + 1) + 1 ∧ t + 1 = (d + 1) - 1) ∨ (t + 1 - 0 = d + 1 ∧ 0 < (0 : ℤ) ∧ 0 < d + 1)) := by omega
  rw [if_neg hi, min_eq_left (by omega), min_eq_left (by omega), max_eq_right (by omega)]
  simp only [sub_zero, add_zero]

/-- Translating the quadratic argument by an even number changes its quarter by
an integer polynomial. -/
theorem translated_square (m t : ℤ) :
    (t + 1 + 2 * m) ^ 2 / 4 = (t + 1) ^ 2 / 4 + m * (t + 1) + m ^ 2 := by
  have e : (t + 1 + 2 * m) ^ 2 = (t + 1) ^ 2 + 4 * (m * (t + 1) + m ^ 2) := by ring
  rw [e, Int.add_mul_ediv_left _ _ (by norm_num)]
  ring

/-- The stem's quadratic increases by the required affine slope on its three sites. -/
theorem stem_square_difference (m t : ℤ) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    (2 * m + 3) ^ 2 / 4 - (2 * m + 3 - t) ^ 2 / 4 = (m + 1) * t := by
  have q3 : (2 * m + 3) ^ 2 / 4 = m ^ 2 + 3 * m + 2 := by
    have e : (2 * m + 3) ^ 2 = 4 * (m ^ 2 + 3 * m + 2) + 1 := by ring
    rw [e]
    omega
  have q2 : (2 * m + 3 - 1) ^ 2 / 4 = (m + 1) ^ 2 := by
    have e : (2 * m + 3 - 1) ^ 2 = 4 * (m + 1) ^ 2 := by ring
    rw [e]
    omega
  have q1 : (2 * m + 3 - 2) ^ 2 / 4 = m ^ 2 + m := by
    have e : (2 * m + 3 - 2) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
    rw [e]
    omega
  have ht0 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht0 with rfl | rfl | rfl
  · simp
  · rw [q3, q2]
    ring
  · rw [q3, q1]
    ring

/-- The stem values differ from the shared-site value by the opposite affine slope. -/
theorem stem_chart_difference (m t : ℤ) (hm : 0 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    paperNearStairValue (2 * m + 3) (2 * m + 3 - 1 + t, 2 * (2 * m + 3) - 1) =
      paperNearStairValue (2 * m + 3) (2 * m + 3 - 1, 2 * (2 * m + 3) - 1) + (m + 1) * t := by
  have h1 := stem_value (2 * m + 3) t (by omega) ht ht'
  have h0 := stem_value (2 * m + 3) 0 (by omega) (by omega) (by omega)
  simp only [add_zero, sub_zero] at h0
  rw [h1, h0]
  have hq := stem_square_difference m t ht ht'
  linarith

/-- The chart-value difference along the head overlap has slope `-(m+1)`. -/
theorem head_chart_difference (m t : ℤ) (hm : 0 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 2 * m + 2) :
    paperNearStairAltValue (2 * m + 3) (2 * m + 3, 2 * (2 * m + 3) - 2 + t) -
        paperNearLadderValue (2 * m + 4) (0, t + 1) =
      -(m * (t + 1) + m ^ 2) + 1 - (2 * m + 3) - t := by
  have h1 := head_value (2 * m + 3) t (by omega) ht (by omega)
  have h2 := ladder_edge_value (2 * m + 3) t (by omega) ht (by omega)
  have e : 2 * m + 3 - 2 + t = t + 1 + 2 * m := by ring
  rw [e, translated_square] at h1
  have hd : 2 * m + 3 + 1 = 2 * m + 4 := by ring
  rw [hd] at h2
  rw [h1, h2]
  ring

end FLatticePaper.Tiles.CorrectedLQOppFamK0
