import FLatticePaper.Tiles.LOppAltZeroOneThreesCover
import FLatticePaper.Tiles.LOppAltZeroTwoThreeValues

/-! # Values on the added-head diagonal after threes and one

The standard and alternate ladder values have an explicit difference on
the overlap segment, before applying the physical affine factors.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneThreesValues

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard

set_option maxHeartbeats 400000 in
/-- The base values on the selected diagonal differ by `-t-1`. -/
theorem segment_difference (d t : ℤ) (hd : 4 ≤ d) (ht : 1 ≤ t) (ht' : t ≤ d - 2) :
    paperLadderAltValue d (-t - 1, t) -
      paperLadderValue d (2 * d + 1 - t, t + 2) = -t - 1 := by
  have hA : ¬ ((-t - 1 = -1 ∧ t = -1) ∨
      (-t - 1 = d ∧ t = d + 2) ∨
      (-t - 1 + t = d ∧ 0 < -t - 1 ∧ -t - 1 < d - 1)) := by omega
  have hR : ¬ (((2 * d + 1 - t, t + 2) : Site) = (0, 0) ∨
      ((2 * d + 1 - t, t + 2) : Site) = (d + 2, d + 2) ∨
      (2 * d + 1 - t + (t + 2) = d + 2 ∧ 1 < t + 2 ∧ t + 2 < d + 1)) := by
    simp only [Prod.mk.injEq]
    omega
  rw [BaseTileProps.pladA, BaseTileProps.plV, if_neg hA, if_neg hR]
  rw [min_eq_right (by omega : -t - 1 ≤ (0 : ℤ)),
    min_eq_left (by omega : (0 : ℤ) ≤ d - (-t - 1) - 1),
    max_eq_right (by omega : -t - 1 + t - d ≤ 0),
    min_eq_right (by omega : (0 : ℤ) ≤ 2 * d + 1 - t - 1),
    min_eq_right (by omega : d + 1 - (2 * d + 1 - t) ≤ (0 : ℤ)),
    max_eq_left (by omega : (0 : ℤ) ≤ 2 * d + 1 - t + (t + 2) - d - 2)]
  have he : (t + 2) * (t + 2 + 1) = t * (t + 1) + 2 * (2 * t + 3) := by ring
  rw [he, Int.add_mul_ediv_left _ _ (by norm_num)]
  ring

/-- On the physical diagonal, the affine correction converts the base
difference to the constant `2d+5`. -/
theorem segment_with_affine (d t x y : ℤ) (hd : 4 ≤ d) (ht : 1 ≤ t) (ht' : t ≤ d - 2)
    (hx : x = d + 3 - t) (hs : x + y = 3 * d + 9) :
    paperLadderAltValue d (-t - 1, t) -
      paperLadderValue d (2 * d + 1 - t, t + 2) + y = 2 * d + 5 := by
  have h := segment_difference d t hd ht ht'
  omega

set_option maxHeartbeats 400000 in
/-- The alternate-ladder values at the two first-head contacts. -/
theorem first_head_increment (d : ℤ) (hd : 4 ≤ d) :
    paperLadderAltValue d (1 - d, d) -
      paperLadderAltValue d (1 - d, d - 2) = -2 * d + 1 := by
  have hC : ¬ ((1 - d = -1 ∧ d = -1) ∨ (1 - d = d ∧ d = d + 2) ∨
      (1 - d + d = d ∧ 0 < 1 - d ∧ 1 - d < d - 1)) := by omega
  have hS : ¬ ((1 - d = -1 ∧ d - 2 = -1) ∨ (1 - d = d ∧ d - 2 = d + 2) ∨
      (1 - d + (d - 2) = d ∧ 0 < 1 - d ∧ 1 - d < d - 1)) := by omega
  rw [BaseTileProps.pladA, BaseTileProps.pladA, if_neg hC, if_neg hS]
  rw [min_eq_right (by omega : 1 - d ≤ (0 : ℤ)),
    min_eq_left (by omega : (0 : ℤ) ≤ d - (1 - d) - 1),
    max_eq_right (by omega : 1 - d + d - d ≤ 0),
    max_eq_right (by omega : 1 - d + (d - 2) - d ≤ 0)]
  have h1 := BaseTileProps.two_mul_T2 d
  have h2 := BaseTileProps.two_mul_T2 (d - 2)
  nlinarith

/-- The two added-head contacts have zero raw alternate-ladder value. -/
theorem added_contact_values (d : ℤ) (hd : 4 ≤ d) :
    paperLadderAltValue d (-1, -1) = 0 ∧ paperLadderAltValue d (0, -1) = 0 := by
  constructor
  · rw [BaseTileProps.pladA]
    have h : ((-1 : ℤ) = -1 ∧ (-1 : ℤ) = -1) ∨
        ((-1 : ℤ) = d ∧ (-1 : ℤ) = d + 2) ∨
        ((-1 : ℤ) + -1 = d ∧ 0 < (-1 : ℤ) ∧ (-1 : ℤ) < d - 1) := by left; norm_num
    rw [if_pos h, min_eq_right (by omega : (-1 : ℤ) ≤ 0),
      min_eq_left (by omega : (0 : ℤ) ≤ d - (-1) - 1),
      max_eq_right (by omega : (-1 : ℤ) + -1 - d ≤ 0)]
    norm_num
  · rw [BaseTileProps.pladA]
    have h : ¬ ((0 = -1 ∧ (-1 : ℤ) = -1) ∨ (0 = d ∧ (-1 : ℤ) = d + 2) ∨
        (0 + (-1 : ℤ) = d ∧ 0 < (0 : ℤ) ∧ (0 : ℤ) < d - 1)) := by omega
    rw [if_neg h]
    rw [min_eq_left (by omega : (0 : ℤ) ≤ 0),
      min_eq_left (by omega : (0 : ℤ) ≤ d - 0 - 1),
      max_eq_right (by omega : (0 : ℤ) + -1 - d ≤ 0)]
    norm_num

/-- The even-register value increment between the short and added contacts. -/
theorem even_contact_increment (d : ℤ) (hd : 4 ≤ d) :
    paperStairValue (d + 1) (3, d) - paperStairValue (d + 1) (2, d + 2) = 2 * d := by
  have hS : paperStairValue (d + 1) (3, d) = -(d * (d + 1) / 2) + d := by
    unfold paperStairValue
    simp only [Prod.mk.injEq]
    split_ifs with h
    · exfalso; omega
    · norm_num
  have hH := BaseTileProps.stairV_2d1 (d + 1) (by omega)
  have he : d + 1 + 1 = d + 2 := by omega
  simp only [he] at hH
  rw [hS, hH]
  have h1 := BaseTileProps.two_mul_T2 d
  have h2 := BaseTileProps.two_mul_T2 (d + 2)
  nlinarith

/-- The two adjacent stair values differ by one. -/
theorem even_adjacent_values (d : ℤ) (hd : 4 ≤ d) :
    paperStairValue (d + 1) (2, d + 2) -
      paperStairValue (d + 1) (1, d + 2) = 1 := by
  have h1 := BaseTileProps.stairV_2d1 (d + 1) (by omega)
  have h2 := BaseTileProps.stairV_1d1 (d + 1) (by omega)
  have he : d + 1 + 1 = d + 2 := by omega
  simp only [he] at h1 h2
  linarith [h1, h2]

/-- The odd-register value at the even/odd calibration contact vanishes. -/
theorem odd_contact_value (d : ℤ) (hd : 4 ≤ d) :
    paperLadderValue d (2 * d, 1) = 0 := by
  rw [BaseTileProps.plV]
  simp only [Prod.mk.injEq]
  split_ifs with h
  · exfalso; omega
  · rw [min_eq_right (by omega : (0 : ℤ) ≤ 2 * d - 1),
      min_eq_right (by omega : d + 1 - 2 * d ≤ (0 : ℤ)),
      max_eq_left (by omega : (0 : ℤ) ≤ 2 * d + 1 - d - 2)]
    norm_num; ring

end FLatticePaper.Tiles.LOppAltZeroOneThreesValues
