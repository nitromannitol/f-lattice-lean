import FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeChart

/-! # Values at the first opposite overlap after threes

The values of the base ladder, stair and alternate ladder determine the two
contact constants and the comparison on the positive first head and stem. -/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeValues

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open CorrectedLQOppStd2ThreeSelect JointFamily JointInduction SurgicalWeak SurgicalAlt

/-- The stair has value zero on the part of its lower boundary met by the stem. -/
theorem stair_bottom (d a : ℤ) (hd : 4 ≤ d) (ha : 3 ≤ a) :
    paperStairValue (d - 1) (a - 2, 0) = 0 := by
  have hi : ¬ ((a - 2, 0) = ((0 : ℤ), (0 : ℤ)) ∨
      (a - 2, 0) = ((2 : ℤ), (d - 1) + 1)) := by
    simp only [Prod.mk.injEq]
    omega
  simp only [paperStairValue, if_neg hi]
  rw [min_eq_right (by omega : (0 : ℤ) ≤ (a - 2) - 1)]
  norm_num

/-- The top edge of the standard ladder has the stated value. -/
theorem ladder_stem (d a : ℤ) (_hd : 4 ≤ d) (ha : 3 ≤ a) (ha' : a ≤ d + 1) :
    paperLadderValue d (a, d + 2) = -((d + 2) * (d + 3) / 2) + (d + 2) + a := by
  rw [BaseTileProps.plV]
  simp only [Prod.mk.injEq]
  split_ifs with h
  · exfalso; omega
  · rw [min_eq_right (by omega : (0 : ℤ) ≤ a - 1),
      min_eq_left (by omega : (0 : ℤ) ≤ d + 1 - a),
      max_eq_left (by omega : (0 : ℤ) ≤ a + (d + 2) - d - 2)]
    rw [show d + 2 + 1 = d + 3 by omega]
    ring

/-- The alternate ladder value on the segment of the first-head overlap. -/
theorem alternate_segment (d b : ℤ) (hd : 4 ≤ d) (hb : 3 ≤ b) (hb' : b ≤ d) :
    paperLadderAltValue d (2 * d + 1 - b, b) = -(b * (b + 1) / 2) + b - 1 := by
  rw [BaseTileProps.pladA]
  split_ifs with h
  · exfalso; omega
  · rw [min_eq_left (by omega : (0 : ℤ) ≤ 2 * d + 1 - b),
      min_eq_right (by omega : d - (2 * d + 1 - b) - 1 ≤ 0),
      max_eq_left (by omega : (0 : ℤ) ≤ 2 * d + 1 - b + b - d)]
    ring

/-- The alternate ladder values on the two sites next to the stem. -/
theorem alternate_near_contact (d b : ℤ) (hd : 4 ≤ d) (hb : 1 ≤ b) (hb' : b ≤ 2) :
    paperLadderAltValue d (2 * d - 2, b) = -(b * (b + 1) / 2) + b - 1 := by
  rw [BaseTileProps.pladA]
  split_ifs with h
  · exfalso; omega
  · rw [min_eq_left (by omega : (0 : ℤ) ≤ 2 * d - 2),
      min_eq_right (by omega : d - (2 * d - 2) - 1 ≤ 0),
      max_eq_left (by omega : (0 : ℤ) ≤ 2 * d - 2 + b - d)]
    ring

/-- The alternate ladder at the two adjacent points of the first-head chart. -/
theorem alternate_contacts (d : ℤ) (hd : 4 ≤ d) :
    paperLadderAltValue d (2 * d - 2, 1) = -1 ∧
      paperLadderAltValue d (2 * d - 2, 2) = -2 := by
  constructor
  · simpa using alternate_near_contact d 1 hd (by omega) (by omega)
  · simpa using alternate_near_contact d 2 hd (by omega) (by omega)

/-- The alternate ladder value at its isolated top corner. -/
theorem alternate_top (d : ℤ) (hd : 4 ≤ d) :
    paperLadderAltValue d (d, d + 2) = -((d + 2) * (d + 3) / 2) + d + 2 := by
  rw [BaseTileProps.pladA]
  have hi : (d = -1 ∧ d + 2 = -1) ∨ (d = d ∧ d + 2 = d + 2) ∨
      (d + (d + 2) = d ∧ 0 < d ∧ d < d - 1) := by simp
  rw [if_pos hi, min_eq_left (by omega : (0 : ℤ) ≤ d),
    min_eq_right (by omega : d - d - 1 ≤ 0),
    max_eq_left (by omega : (0 : ℤ) ≤ d + (d + 2) - d)]
  rw [show d + 2 + 1 = d + 3 by omega]
  ring

/-- The common site of the two standard subcopies has these two base values. -/
theorem standard_contact_values (d : ℤ) (hd : 4 ≤ d) :
    paperStairValue (d - 1) (1, d) = -(d * (d + 1) / 2) + d ∧
      paperLadderValue d (d - 1, 0) = 0 := by
  constructor
  · have hi : ¬ ((1, d) = ((0 : ℤ), (0 : ℤ)) ∨
        (1, d) = ((2 : ℤ), (d - 1) + 1)) := by simp
    simp only [paperStairValue, if_neg hi]
    norm_num
  · rw [BaseTileProps.plV]
    simp only [Prod.mk.injEq]
    split_ifs with h
    · exfalso; omega
    · rw [min_eq_right (by omega : (0 : ℤ) ≤ d - 1 - 1),
        min_eq_left (by omega : (0 : ℤ) ≤ d + 1 - (d - 1)),
        max_eq_right (by omega : d - 1 + 0 - d - 2 ≤ 0)]
      ring

/-- The ladder value at the stem-head contact. -/
theorem stem_contact_value (d : ℤ) (hd : 4 ≤ d) :
    paperLadderValue d (2, d + 1) = -((d + 1) * (d + 2) / 2) + d + 2 := by
  rw [BaseTileProps.plV]
  simp only [Prod.mk.injEq]
  split_ifs with h
  · exfalso; omega
  · rw [min_eq_right (by omega : (0 : ℤ) ≤ 2 - 1),
      min_eq_left (by omega : (0 : ℤ) ≤ d + 1 - 2),
      max_eq_left (by omega : (0 : ℤ) ≤ 2 + (d + 1) - d - 2)]
    rw [show d + 1 + 1 = d + 2 by omega]
    ring

/-- The standard copies and the positive stem and head really meet at the
points used to normalize their constants. -/
theorem contact_sites (d : ℤ) (hd : 4 ≤ d) :
    (1, d) ∈ stairF (d - 1) ∧ (d - 1, 0) ∈ ladderF d ∧
      (2, d + 1) ∈ ladderF d ∧ (2 * d - 2, 1) ∈ PaperAltBase.ladderAltF d ∧
      ((1, d) : Site) = ((d - 1, 0) : Site) + V d 0 ∧
      ((d + 1, d + 2) : Site) = ((2, d + 1) : Site) + U d 0 ∧
      ((d + 1, d + 2) : Site) = ((2 * d - 2, 1) : Site) + (1, 1) + ((1, -1) : Site) + B d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_stairF (by omega)]
    omega
  · rw [mem_ladderF (by omega)]
    omega
  · rw [mem_ladderF (by omega)]
    omega
  · simp only [PaperAltBase.ladderAltF, PaperAltBase.boxF, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
    omega
  · apply Prod.ext <;> simp [V]
  · apply Prod.ext <;> simp [U] <;> omega
  · apply Prod.ext <;> simp [B] <;> ring

/-- The stair value on the diagonal part of the first-head overlap. -/
theorem stair_segment (d b : ℤ) (hb : 3 ≤ b) :
    paperStairValue (d - 1) (3 - b, b - 2) = -((b - 2) * (b - 1) / 2) := by
  have hi : ¬ ((3 - b, b - 2) = ((0 : ℤ), (0 : ℤ)) ∨
      (3 - b, b - 2) = ((2 : ℤ), (d - 1) + 1)) := by
    simp only [Prod.mk.injEq]
    omega
  simp only [paperStairValue, if_neg hi,
    min_eq_left (by omega : 3 - b - 1 ≤ (0 : ℤ)), add_zero]
  rw [show b - 2 + 1 = b - 1 by omega]
  ring

/-- The two expressions for the constant use exact integer division. -/
theorem comparison_division (d : ℤ) :
    d * (d + 3) / 2 = d * (d + 1) / 2 + d := by
  rw [show d * (d + 3) = d * (d + 1) + 2 * d by ring,
    Int.add_mul_ediv_left (d * (d + 1)) d (by decide)]

/-- The two contacts give the same increment between the odd and even pieces. -/
theorem contact_increments (d : ℤ) (hd : 4 ≤ d) :
    paperStairValue (d - 1) (1, d) -
        (paperLadderValue d (d - 1, 0) + (1 + (1 - d) * d)) = d * (d - 1) / 2 - 1 ∧
      paperLadderValue d (2, d + 1) -
        (paperLadderAltValue d (2 * d - 2, 1) + ((d + 1) + (1 - d) * (d + 2))) =
          d * (d - 1) / 2 - 1 := by
  obtain ⟨hQ, hP⟩ := standard_contact_values d hd
  have hS := stem_contact_value d hd
  have hH := (alternate_contacts d hd).1
  have ht := BaseTileProps.two_mul_T2 d
  have ht' := BaseTileProps.two_mul_T2 (d - 1)
  rw [show (d - 1) * (d - 1 + 1) = d * (d - 1) by ring] at ht'
  have ht2 := BaseTileProps.two_mul_T2 (d + 1)
  rw [show d + 1 + 1 = d + 2 by omega] at ht2
  rw [hQ, hP, hS, hH]
  constructor <;> nlinarith

/-- The stem and the unshifted stair give the same normalized difference at
every point of their overlap. -/
theorem stem_comparison (d a : ℤ) (hd : 4 ≤ d) (ha : 3 ≤ a) (ha' : a ≤ d + 1) :
    paperLadderValue d (a, d + 2) -
        (paperStairValue (d - 1) (a - 2, 0) + (a - 2)) = 1 - d * (d + 3) / 2 := by
  rw [ladder_stem d a hd ha ha', stair_bottom d a hd ha, comparison_division]
  have ht := BaseTileProps.two_mul_T2 d
  have ht' := BaseTileProps.two_mul_T2 (d + 2)
  rw [show d + 2 + 1 = d + 3 by omega] at ht'
  nlinarith

/-- The head segment and the unshifted stair have the same normalized
difference as the stem, including the outer affine factor. -/
theorem head_segment_comparison (d b : ℤ) (hd : 4 ≤ d) (hb : 3 ≤ b) (hb' : b ≤ d) :
    paperLadderAltValue d (2 * d + 1 - b, b) +
        (d + 4 - b + (1 - d) * (b + d + 1)) + (d * (d - 1) / 2 - 1) -
      (paperStairValue (d - 1) (3 - b, b - 2) + (3 - b - d * (b - 2))) =
        1 - d * (d + 3) / 2 := by
  rw [alternate_segment d b hd hb hb', stair_segment d b hb, comparison_division]
  have ht := BaseTileProps.two_mul_T2 d
  have ht' := BaseTileProps.two_mul_T2 (d - 1)
  rw [show (d - 1) * (d - 1 + 1) = d * (d - 1) by ring] at ht'
  have ht2 := BaseTileProps.two_mul_T2 b
  have ht3 := BaseTileProps.two_mul_T2 (b - 2)
  rw [show b - 2 + 1 = b - 1 by omega] at ht3
  nlinarith

/-- The exceptional endpoint of the head segment has the same normalized difference. -/
theorem head_endpoint_comparison (d : ℤ) (hd : 4 ≤ d) :
    paperLadderAltValue d (2 * d - 2, 2) +
        (d + 1 + (1 - d) * (d + 3)) + (d * (d - 1) / 2 - 1) -
      paperStairValue (d - 1) (0, 0) = 1 - d * (d + 3) / 2 := by
  rw [(alternate_contacts d hd).2, BaseTileProps.stairV_00, comparison_division]
  have ht := BaseTileProps.two_mul_T2 d
  have ht' := BaseTileProps.two_mul_T2 (d - 1)
  rw [show (d - 1) * (d - 1 + 1) = d * (d - 1) by ring] at ht'
  nlinarith

/-- The isolated top corner has the same difference on the odd copy at `V`. -/
theorem head_corner_comparison (d : ℤ) (hd : 4 ≤ d) :
    paperLadderAltValue d (d, d + 2) + (3 + (1 - d) * (2 * d + 3)) +
        (d * (d - 1) / 2 - 1) -
      (paperLadderValue d (0, 0) + (2 - d + (1 - d) * d) +
        (d * (d - 1) / 2 - 1) + (2 - d - d * d)) =
          1 - d * (d + 3) / 2 := by
  have hzero : paperLadderValue d (0, 0) = 0 := by
    rw [BaseTileProps.plV]
    simp only [Prod.mk.injEq, true_or, if_true, sub_zero]
    rw [min_eq_left (by omega : (0 : ℤ) ≤ d + 1),
      max_eq_right (by omega : (0 : ℤ) + 0 - d - 2 ≤ 0)]
    norm_num
  rw [alternate_top d hd, hzero, comparison_division]
  have ht := BaseTileProps.two_mul_T2 d
  have ht' := BaseTileProps.two_mul_T2 (d + 2)
  rw [show d + 2 + 1 = d + 3 by omega] at ht'
  nlinarith

/-- The paper base conditions supply the three actual family values used in
the comparison, including the empty predecessor when `m = 0`. -/
theorem family_base_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (n m : ℕ)
    (hg : GoodBelow D f n) (hm : m + 1 < n) :
    let v := List.replicate (m + 1) Digit.three
    let r := List.replicate m Digit.three
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    (f v).tOdd.dom = ladderF d ∧
      (∀ x ∈ (f v).tOdd.dom, (f v).tOdd.val x = paperLadderValue d x) ∧
      (f r).tEven.dom = stairF (2 * (m : ℤ) + 3) ∧
      (∀ x ∈ (f r).tEven.dom, (f r).tEven.val x = paperStairValue (2 * (m : ℤ) + 3) x) ∧
      (∀ x : Site, x ∈ (f v).aOdd.dom ↔ x - (1, 1) ∈ paperLadderAltTile d) ∧
      (∀ x ∈ (f v).aOdd.dom, (f v).aOdd.val x = paperLadderAltValue d (x - (1, 1))) := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let r := List.replicate m Digit.three
  have hv := (hg v (by simpa [v] using hm)).1
  have hr := (hg r (by simp only [r, List.length_replicate]; omega)).1
  have hvbase := AltRotStep.isBase_replicate_three (m + 1)
  have hrbase := AltRotStep.isBase_replicate_three m
  have hbase : PaperBaseCond v (f v).tOdd (f v).tEven := by
    obtain ⟨ho, he, _, _⟩ := hv.2.2.1.1 hvbase
    have h := hv.1.2.2.1 hvbase
    rw [ho, he]
    rwa [hS] at h
  have halt : PaperAltBaseCond v (f v).aOdd (f v).aEven := by
    obtain ⟨_, _, ho, he⟩ := hv.2.2.1.1 hvbase
    have h := hv.2.1.2.2.1 hvbase
    rw [ho, he]
    rwa [hA] at h
  have hprev : PaperBaseCond r (f r).tOdd (f r).tEven := by
    obtain ⟨ho, he, _, _⟩ := hr.2.2.1.1 hrbase
    have h := hr.1.2.2.1 hrbase
    rw [ho, he]
    rwa [hS] at h
  obtain ⟨hod, hov, _, _⟩ := hbase.2.1 (m + 1) (by omega) rfl
  obtain ⟨had, hav, _, _⟩ := halt.2.1 (m + 1) (by omega) rfl
  have he : (f r).tEven.dom = stairF (2 * (m : ℤ) + 3) ∧
      (∀ x ∈ (f r).tEven.dom, (f r).tEven.val x = paperStairValue (2 * (m : ℤ) + 3) x) := by
    cases m with
    | zero => exact (hprev.1 rfl).2.2
    | succ m => exact (hprev.2.1 (m + 1) (by omega) rfl).2.2
  exact ⟨hod, hov, he.1, he.2, had, hav⟩

end FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeValues
