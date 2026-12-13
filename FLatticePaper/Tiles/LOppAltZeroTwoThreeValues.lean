import FLatticePaper.Tiles.LOppAltZeroTwoThreeSide

/-! # Base-ladder values on the added-head overlap

The selected segment and the head contact have explicit base-odometer values.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoThreeValues

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily CorrectedLQOppStd2ThreeSelect

/-- The standard ladder value on the selected left diagonal. -/
theorem ladder_left_segment (d b : ℤ) (hd : 4 ≤ d) (hb : 3 ≤ b) (hb' : b ≤ d) :
    paperLadderValue d (2 - b, b - 1) = -((b - 1) * b / 2) := by
  rw [BaseTileProps.plV]
  simp only [Prod.mk.injEq]
  split_ifs with h
  · exfalso; omega
  · rw [min_eq_left (by omega : 2 - b - 1 ≤ (0 : ℤ)),
      min_eq_left (by omega : (0 : ℤ) ≤ d + 1 - (2 - b)),
      max_eq_right (by omega : 2 - b + (b - 1) - d - 2 ≤ 0)]
    rw [show b - 1 + 1 = b by omega]
    ring

/-- The alternate and standard values on the selected diagonal differ by
minus one. -/
theorem segment_difference (d b : ℤ) (hd : 4 ≤ d) (hb : 3 ≤ b) (hb' : b ≤ d) :
    paperLadderAltValue d (2 * d + 1 - b, b) -
      paperLadderValue d (2 - b, b - 1) = -1 := by
  rw [CorrectedLQOppTwoBaseThreeValues.alternate_segment d b hd hb hb',
    ladder_left_segment d b hd hb hb']
  have he : b * (b + 1) = (b - 1) * b + 2 * b := by ring
  rw [he, Int.add_mul_ediv_left _ _ (by norm_num)]
  ring

/-- The alternate ladder value at the shared point of the two heads. -/
theorem alternate_head_contact (d : ℤ) (hd : 4 ≤ d) :
    paperLadderAltValue d (d - 1, d + 2) = -((d + 2) * (d + 3) / 2) + d + 1 := by
  rw [BaseTileProps.pladA]
  split_ifs with h
  · exfalso; omega
  · rw [min_eq_left (by omega : (0 : ℤ) ≤ d - 1),
      min_eq_left (by omega : (0 : ℤ) ≤ d - (d - 1) - 1),
      max_eq_left (by omega : (0 : ℤ) ≤ d - 1 + (d + 2) - d)]
    rw [show d + 2 + 1 = d + 3 by omega]
    ring

/-- The standard ladder value at the contact of the corrected and plain
neighboring copies. -/
theorem ladder_copy_contact (d : ℤ) (hd : 4 ≤ d) :
    paperLadderValue d (2 - d, d + 1) = -((d + 1) * (d + 2) / 2) + 2 := by
  rw [BaseTileProps.plV]
  simp only [Prod.mk.injEq]
  split_ifs with h
  · exfalso; omega
  · rw [min_eq_left (by omega : 2 - d - 1 ≤ (0 : ℤ)),
      min_eq_left (by omega : (0 : ℤ) ≤ d + 1 - (2 - d)),
      max_eq_right (by omega : 2 - d + (d + 1) - d - 2 ≤ 0)]
    rw [show d + 1 + 1 = d + 2 by omega]
    ring

/-- The plain ladder has value zero at the contact point of its two copies. -/
theorem ladder_one_zero (d : ℤ) (hd : 4 ≤ d) :
    paperLadderValue d (1, 0) = 0 := by
  rw [BaseTileProps.plV]
  simp only [Prod.mk.injEq]
  split_ifs with h
  · exfalso; omega
  · rw [min_eq_left (by omega : (0 : ℤ) ≤ d + 1 - 1),
      max_eq_right (by omega : (1 : ℤ) + 0 - d - 2 ≤ 0)]
    norm_num

/-- The contact of the two heads gives the same residual as the short
comparison on the selected segment. -/
theorem segment_normalization (d : ℤ) (hd : 4 ≤ d) :
    -1 + dotS (1, 1 - d) (A d + B d) +
        (paperLadderAltValue d (d - 1, d + 2) -
          paperLadderAltValue d (2 * d - 2, 1) - dotS (1, -d) (2, 2 * d + 3)) =
      1 - d * (d + 3) / 2 - dotS (1, -d) (A d + B d) := by
  rw [alternate_head_contact d hd, (CorrectedLQOppTwoBaseThreeValues.alternate_contacts d hd).1,
    CorrectedLQOppTwoBaseThreeValues.comparison_division]
  simp only [A, B, dotS, Prod.fst_add, Prod.snd_add  ]
  have h1 := BaseTileProps.two_mul_T2 (d + 2)
  have h2 := BaseTileProps.two_mul_T2 d
  rw [show d + 2 + 1 = d + 3 by omega] at h1
  nlinarith

/-- The isolated corner has the same residual as the selected segment,
using the normalization from the adjacent-copy contact. -/
theorem corner_normalization (d : ℤ) (hd : 4 ≤ d) :
    paperLadderAltValue d (d, d + 2) - dotS (1, -d) (V d 0 + B d) -
      (paperLadderValue d (2 - d, d + 1) - paperLadderValue d (1, 0) -
        dotS (1, -d) (V d 0 + B d + ((1, 0) : Site))) = -1 := by
  rw [CorrectedLQOppTwoBaseThreeValues.alternate_top d hd, ladder_copy_contact d hd,
    ladder_one_zero d hd]
  simp only [V, B, Nat.cast_zero, add_zero, dotS,
    Prod.fst_add, Prod.snd_add  ]
  have h1 := BaseTileProps.two_mul_T2 (d + 2)
  have h2 := BaseTileProps.two_mul_T2 (d + 1)
  rw [show d + 2 + 1 = d + 3 by omega] at h1
  rw [show d + 1 + 1 = d + 2 by omega] at h2
  nlinarith

end FLatticePaper.Tiles.LOppAltZeroTwoThreeValues
