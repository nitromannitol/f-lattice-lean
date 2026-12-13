import FLatticePaper.Construction.NearOneBaseCases
import FLatticePaper.Tiles.StandardTiles
import FLatticePaper.Tiles.EvenPlusPairs

/-! # The region identities of `HeadQBaseInput` at `w = 2^j 3`

The last head of the elongated `L(2^j)` and the adjacent Q copy (the even tile of `2^j`) agree up to a constant on their
overlap. With `d = 2j+1` (the head's alternate tile) and `dQ = 2j+2` (the even tile of `2^j`):

* plus sign: the head is `(x1+1, x2-2j-2)` in `paperNearStairAltTile d` and the Q point is `(x1+2j+4, x2+1)` in `nladderF dQ`;
  the difference of the values is `-2(j+1)`;
* minus sign: the same head, and the Q point is `(x1-2j-1, x2-4j)` in `nladderF dQ`; the difference is `-(2j+1)`.

The quadratic terms of the two values are equal (plus) or differ by an exact multiple of `4` (minus), so each identity reduces to
the `min`, `max` and indicator pieces, which are linear in the coordinates and in `j`. -/

namespace FLatticePaper.Tiles.HeadQRegion

open FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.Standard FLatticePaper.Tiles.EvenPlusPairs

/-- The indicator of `A ∪ B` of the near-ladder tile, at `(a, b)`. -/
theorem ind_LAB (d a b : ℤ) :
    (paperNearLadderA d ∪ paperNearLadderB d).indicator (fun _ => (1 : ℤ)) (a, b) =
      if (a = -1 ∧ b = 2 * d + 1) ∨ (a = d + 1 ∧ b = d - 1) ∨ (b - a = d ∧ 0 < a ∧ a < d) then 1 else 0 := by
  classical
  rw [Set.indicator_apply]
  simp only [paperNearLadderA, paperNearLadderB, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_setOf_eq, Prod.mk.injEq]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; tauto)

/-- The near-ladder value `paperNearLadderValue` at `(a, b)`, with the quadratic and the indicator explicit. -/
theorem nlv_eq (d a b : ℤ) :
    paperNearLadderValue d (a, b) =
      -((b - a) ^ 2 / 4) + min 0 (d - b) + min 0 (2 * d - b) + max ((b - a) - d) 0 +
        (if (a = -1 ∧ b = 2 * d + 1) ∨ (a = d + 1 ∧ b = d - 1) ∨ (b - a = d ∧ 0 < a ∧ a < d) then 1 else 0) := by
  unfold paperNearLadderValue
  dsimp only
  rw [ind_LAB]

/-- The explicit membership of the near-ladder tile `nladderF`. -/
theorem mem_nladderF_explicit (dq a b : ℤ) :
    (a, b) ∈ nladderF dq ↔
      ((-1 ≤ a ∧ a ≤ dq + 1) ∧ (1 ≤ b ∧ b ≤ 3 * dq - 1)) ∧
        ((a = -1 ∧ b = 2 * dq + 1 ∨ a = dq + 1 ∧ b = dq - 1 ∨ b - a = dq ∧ 0 < a ∧ a < dq ∨
          -1 ≤ a ∧ a ≤ dq + 1 ∧ 1 ≤ b ∧ b ≤ 3 * dq - 1 ∧ -1 ≤ b - a ∧ b - a ≤ 2 * dq + 1) ∧
          ¬((a = -1 ∧ b ≤ dq + 1) ∨ (a = dq + 1 ∧ 2 * dq - 1 ≤ b))) := by
  simp only [nladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
set_option maxHeartbeats 400000 in
theorem key_plus_h1_q1 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : -1 ≤ x1 + 1 ∧ x1 + 1 ≤ 0 ∧ x2 - 2 * j - 2 = 2 * d) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x1 + 2 * j + 4 = -1 ∧ x2 + 1 = 2 * dq + 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h1_q2 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : -1 ≤ x1 + 1 ∧ x1 + 1 ≤ 0 ∧ x2 - 2 * j - 2 = 2 * d) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x1 + 2 * j + 4 = dq + 1 ∧ x2 + 1 = dq - 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h1_q3 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : -1 ≤ x1 + 1 ∧ x1 + 1 ≤ 0 ∧ x2 - 2 * j - 2 = 2 * d) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x2 + 1 - (x1 + 2 * j + 4) = dq ∧ 0 < x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 < dq) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h1_q4 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : -1 ≤ x1 + 1 ∧ x1 + 1 ≤ 0 ∧ x2 - 2 * j - 2 = 2 * d) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : -1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1 ∧ 1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1 ∧ -1 ≤ x2 + 1 - (x1 + 2 * j + 4) ∧ x2 + 1 - (x1 + 2 * j + 4) ≤ 2 * dq + 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h2_q1 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : d ≤ x1 + 1 ∧ x1 + 1 ≤ d + 1 ∧ x2 - 2 * j - 2 = d - 2) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x1 + 2 * j + 4 = -1 ∧ x2 + 1 = 2 * dq + 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h2_q2 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : d ≤ x1 + 1 ∧ x1 + 1 ≤ d + 1 ∧ x2 - 2 * j - 2 = d - 2) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x1 + 2 * j + 4 = dq + 1 ∧ x2 + 1 = dq - 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h2_q3 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : d ≤ x1 + 1 ∧ x1 + 1 ≤ d + 1 ∧ x2 - 2 * j - 2 = d - 2) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x2 + 1 - (x1 + 2 * j + 4) = dq ∧ 0 < x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 < dq) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h2_q4 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : d ≤ x1 + 1 ∧ x1 + 1 ≤ d + 1 ∧ x2 - 2 * j - 2 = d - 2) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : -1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1 ∧ 1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1 ∧ -1 ≤ x2 + 1 - (x1 + 2 * j + 4) ∧ x2 + 1 - (x1 + 2 * j + 4) ≤ 2 * dq + 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h3_q1 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x2 - 2 * j - 2 - (x1 + 1) = d - 1 ∧ 0 < x1 + 1 ∧ x1 + 1 < d) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x1 + 2 * j + 4 = -1 ∧ x2 + 1 = 2 * dq + 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h3_q2 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x2 - 2 * j - 2 - (x1 + 1) = d - 1 ∧ 0 < x1 + 1 ∧ x1 + 1 < d) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x1 + 2 * j + 4 = dq + 1 ∧ x2 + 1 = dq - 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h3_q3 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x2 - 2 * j - 2 - (x1 + 1) = d - 1 ∧ 0 < x1 + 1 ∧ x1 + 1 < d) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x2 + 1 - (x1 + 2 * j + 4) = dq ∧ 0 < x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 < dq) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h3_q4 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x2 - 2 * j - 2 - (x1 + 1) = d - 1 ∧ 0 < x1 + 1 ∧ x1 + 1 < d) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : -1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1 ∧ 1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1 ∧ -1 ≤ x2 + 1 - (x1 + 2 * j + 4) ∧ x2 + 1 - (x1 + 2 * j + 4) ≤ 2 * dq + 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h4_q1 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = -1 ∧ d + 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x1 + 2 * j + 4 = -1 ∧ x2 + 1 = 2 * dq + 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h4_q2 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = -1 ∧ d + 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x1 + 2 * j + 4 = dq + 1 ∧ x2 + 1 = dq - 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h4_q3 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = -1 ∧ d + 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x2 + 1 - (x1 + 2 * j + 4) = dq ∧ 0 < x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 < dq) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h4_q4 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = -1 ∧ d + 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : -1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1 ∧ 1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1 ∧ -1 ≤ x2 + 1 - (x1 + 2 * j + 4) ∧ x2 + 1 - (x1 + 2 * j + 4) ≤ 2 * dq + 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h5_q1 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = d + 1 ∧ d - 2 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d - 3) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x1 + 2 * j + 4 = -1 ∧ x2 + 1 = 2 * dq + 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h5_q2 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = d + 1 ∧ d - 2 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d - 3) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x1 + 2 * j + 4 = dq + 1 ∧ x2 + 1 = dq - 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h5_q3 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = d + 1 ∧ d - 2 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d - 3) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x2 + 1 - (x1 + 2 * j + 4) = dq ∧ 0 < x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 < dq) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h5_q4 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = d + 1 ∧ d - 2 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d - 3) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : -1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1 ∧ 1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1 ∧ -1 ≤ x2 + 1 - (x1 + 2 * j + 4) ∧ x2 + 1 - (x1 + 2 * j + 4) ≤ 2 * dq + 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h6_q1 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : 0 ≤ x1 + 1 ∧ x1 + 1 ≤ d ∧ 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 3 * d - 3 ∧ -1 ≤ x2 - 2 * j - 2 - (x1 + 1) ∧ x2 - 2 * j - 2 - (x1 + 1) ≤ 2 * d - 1) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x1 + 2 * j + 4 = -1 ∧ x2 + 1 = 2 * dq + 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h6_q2 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : 0 ≤ x1 + 1 ∧ x1 + 1 ≤ d ∧ 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 3 * d - 3 ∧ -1 ≤ x2 - 2 * j - 2 - (x1 + 1) ∧ x2 - 2 * j - 2 - (x1 + 1) ≤ 2 * d - 1) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x1 + 2 * j + 4 = dq + 1 ∧ x2 + 1 = dq - 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h6_q3 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : 0 ≤ x1 + 1 ∧ x1 + 1 ≤ d ∧ 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 3 * d - 3 ∧ -1 ≤ x2 - 2 * j - 2 - (x1 + 1) ∧ x2 - 2 * j - 2 - (x1 + 1) ≤ 2 * d - 1) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : x2 + 1 - (x1 + 2 * j + 4) = dq ∧ 0 < x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 < dq) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_plus_h6_q4 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : 0 ≤ x1 + 1 ∧ x1 + 1 ≤ d ∧ 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 3 * d - 3 ∧ -1 ≤ x2 - 2 * j - 2 - (x1 + 1) ∧ x2 - 2 * j - 2 - (x1 + 1) ≤ 2 * d - 1) (_hR : (-1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1) ∧ (1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1)) (_hc : -1 ≤ x1 + 2 * j + 4 ∧ x1 + 2 * j + 4 ≤ dq + 1 ∧ 1 ≤ x2 + 1 ∧ x2 + 1 ≤ 3 * dq - 1 ∧ -1 ≤ x2 + 1 - (x1 + 2 * j + 4) ∧ x2 + 1 - (x1 + 2 * j + 4) ≤ 2 * dq + 1) (_hN : ¬((x1 + 2 * j + 4 = -1 ∧ x2 + 1 ≤ dq + 1) ∨ (x1 + 2 * j + 4 = dq + 1 ∧ 2 * dq - 1 ≤ x2 + 1))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 + 2 * j + 4, x2 + 1) = -2 * (j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  rw [show x2 - 2 * j - 2 - (x1 + 1) = x2 + 1 - (x1 + 2 * j + 4) by ring]
  generalize (x2 + 1 - (x1 + 2 * j + 4)) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h1_q1 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : -1 ≤ x1 + 1 ∧ x1 + 1 ≤ 0 ∧ x2 - 2 * j - 2 = 2 * d) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j = 2 * dq + 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h1_q2 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : -1 ≤ x1 + 1 ∧ x1 + 1 ≤ 0 ∧ x2 - 2 * j - 2 = 2 * d) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x1 - 2 * j - 1 = dq + 1 ∧ x2 - 4 * j = dq - 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h1_q3 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : -1 ≤ x1 + 1 ∧ x1 + 1 ≤ 0 ∧ x2 - 2 * j - 2 = 2 * d) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x2 - 4 * j - (x1 - 2 * j - 1) = dq ∧ 0 < x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 < dq) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h1_q4 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : -1 ≤ x1 + 1 ∧ x1 + 1 ≤ 0 ∧ x2 - 2 * j - 2 = 2 * d) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : -1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1 ∧ 1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1 ∧ -1 ≤ x2 - 4 * j - (x1 - 2 * j - 1) ∧ x2 - 4 * j - (x1 - 2 * j - 1) ≤ 2 * dq + 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h2_q1 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : d ≤ x1 + 1 ∧ x1 + 1 ≤ d + 1 ∧ x2 - 2 * j - 2 = d - 2) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j = 2 * dq + 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h2_q2 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : d ≤ x1 + 1 ∧ x1 + 1 ≤ d + 1 ∧ x2 - 2 * j - 2 = d - 2) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x1 - 2 * j - 1 = dq + 1 ∧ x2 - 4 * j = dq - 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h2_q3 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : d ≤ x1 + 1 ∧ x1 + 1 ≤ d + 1 ∧ x2 - 2 * j - 2 = d - 2) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x2 - 4 * j - (x1 - 2 * j - 1) = dq ∧ 0 < x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 < dq) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h2_q4 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : d ≤ x1 + 1 ∧ x1 + 1 ≤ d + 1 ∧ x2 - 2 * j - 2 = d - 2) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : -1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1 ∧ 1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1 ∧ -1 ≤ x2 - 4 * j - (x1 - 2 * j - 1) ∧ x2 - 4 * j - (x1 - 2 * j - 1) ≤ 2 * dq + 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h3_q1 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x2 - 2 * j - 2 - (x1 + 1) = d - 1 ∧ 0 < x1 + 1 ∧ x1 + 1 < d) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j = 2 * dq + 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h3_q2 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x2 - 2 * j - 2 - (x1 + 1) = d - 1 ∧ 0 < x1 + 1 ∧ x1 + 1 < d) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x1 - 2 * j - 1 = dq + 1 ∧ x2 - 4 * j = dq - 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h3_q3 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x2 - 2 * j - 2 - (x1 + 1) = d - 1 ∧ 0 < x1 + 1 ∧ x1 + 1 < d) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x2 - 4 * j - (x1 - 2 * j - 1) = dq ∧ 0 < x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 < dq) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h3_q4 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x2 - 2 * j - 2 - (x1 + 1) = d - 1 ∧ 0 < x1 + 1 ∧ x1 + 1 < d) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : -1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1 ∧ 1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1 ∧ -1 ≤ x2 - 4 * j - (x1 - 2 * j - 1) ∧ x2 - 4 * j - (x1 - 2 * j - 1) ≤ 2 * dq + 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h4_q1 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = -1 ∧ d + 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j = 2 * dq + 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h4_q2 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = -1 ∧ d + 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x1 - 2 * j - 1 = dq + 1 ∧ x2 - 4 * j = dq - 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h4_q3 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = -1 ∧ d + 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x2 - 4 * j - (x1 - 2 * j - 1) = dq ∧ 0 < x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 < dq) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h4_q4 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = -1 ∧ d + 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : -1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1 ∧ 1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1 ∧ -1 ≤ x2 - 4 * j - (x1 - 2 * j - 1) ∧ x2 - 4 * j - (x1 - 2 * j - 1) ≤ 2 * dq + 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h5_q1 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = d + 1 ∧ d - 2 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d - 3) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j = 2 * dq + 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h5_q2 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = d + 1 ∧ d - 2 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d - 3) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x1 - 2 * j - 1 = dq + 1 ∧ x2 - 4 * j = dq - 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h5_q3 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = d + 1 ∧ d - 2 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d - 3) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x2 - 4 * j - (x1 - 2 * j - 1) = dq ∧ 0 < x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 < dq) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h5_q4 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : x1 + 1 = d + 1 ∧ d - 2 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 2 * d - 3) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : -1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1 ∧ 1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1 ∧ -1 ≤ x2 - 4 * j - (x1 - 2 * j - 1) ∧ x2 - 4 * j - (x1 - 2 * j - 1) ≤ 2 * dq + 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h6_q1 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : 0 ≤ x1 + 1 ∧ x1 + 1 ≤ d ∧ 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 3 * d - 3 ∧ -1 ≤ x2 - 2 * j - 2 - (x1 + 1) ∧ x2 - 2 * j - 2 - (x1 + 1) ≤ 2 * d - 1) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j = 2 * dq + 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h6_q2 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : 0 ≤ x1 + 1 ∧ x1 + 1 ≤ d ∧ 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 3 * d - 3 ∧ -1 ≤ x2 - 2 * j - 2 - (x1 + 1) ∧ x2 - 2 * j - 2 - (x1 + 1) ≤ 2 * d - 1) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x1 - 2 * j - 1 = dq + 1 ∧ x2 - 4 * j = dq - 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h6_q3 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : 0 ≤ x1 + 1 ∧ x1 + 1 ≤ d ∧ 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 3 * d - 3 ∧ -1 ≤ x2 - 2 * j - 2 - (x1 + 1) ∧ x2 - 2 * j - 2 - (x1 + 1) ≤ 2 * d - 1) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : x2 - 4 * j - (x1 - 2 * j - 1) = dq ∧ 0 < x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 < dq) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
theorem key_minus_h6_q4 (j x1 x2 d dq : ℤ) (_hd : d = 2 * j + 1) (_hdq : dq = 2 * j + 2)
    (hH : 0 ≤ x1 + 1 ∧ x1 + 1 ≤ d ∧ 1 ≤ x2 - 2 * j - 2 ∧ x2 - 2 * j - 2 ≤ 3 * d - 3 ∧ -1 ≤ x2 - 2 * j - 2 - (x1 + 1) ∧ x2 - 2 * j - 2 - (x1 + 1) ≤ 2 * d - 1) (_hR : (-1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1) ∧ (1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1)) (_hc : -1 ≤ x1 - 2 * j - 1 ∧ x1 - 2 * j - 1 ≤ dq + 1 ∧ 1 ≤ x2 - 4 * j ∧ x2 - 4 * j ≤ 3 * dq - 1 ∧ -1 ≤ x2 - 4 * j - (x1 - 2 * j - 1) ∧ x2 - 4 * j - (x1 - 2 * j - 1) ≤ 2 * dq + 1) (_hN : ¬((x1 - 2 * j - 1 = -1 ∧ x2 - 4 * j ≤ dq + 1) ∨ (x1 - 2 * j - 1 = dq + 1 ∧ 2 * dq - 1 ≤ x2 - 4 * j))) :
    paperNearStairAltValue d (x1 + 1, x2 - 2 * j - 2) - paperNearLadderValue dq (x1 - 2 * j - 1, x2 - 4 * j) = -(2 * j + 1) - (x1 - x2) := by
  rw [nsav_eq, nlv_eq]
  have e1 : x2 - 2 * j - 2 - (x1 + 1) = x2 - x1 - 2 * j - 3 := by ring
  have e2 : x2 - 4 * j - (x1 - 2 * j - 1) = (x2 - x1 - 2 * j - 3) + 4 := by ring
  rw [e1, e2]
  have qq : (x2 - x1 - 2 * j - 3 + 4) ^ 2 / 4 = (x2 - x1 - 2 * j - 3) ^ 2 / 4 + 2 * (x2 - x1 - 2 * j - 3) + 4 := by
    have h4 : (x2 - x1 - 2 * j - 3 + 4) ^ 2 = (x2 - x1 - 2 * j - 3) ^ 2 + 4 * (2 * (x2 - x1 - 2 * j - 3) + 4) := by
      ring
    rw [h4, Int.add_mul_ediv_left _ _ (by norm_num)]
    ring
  rw [qq]
  generalize (x2 - x1 - 2 * j - 3) ^ 2 / 4 = Q0
  split_ifs <;> omega
set_option maxHeartbeats 400000 in
/-- The plus identity on the overlap: a case split of the two memberships, each case proved by one declaration above. -/
theorem key_plus (j x1 x2 : ℤ)
    (hH : (x1 + 1, x2 - 2 * j - 2) ∈ paperNearStairAltTile (2 * j + 1))
    (hQ : (x1 + 2 * j + 4, x2 + 1) ∈ nladderF (2 * j + 2)) :
    paperNearStairAltValue (2 * j + 1) (x1 + 1, x2 - 2 * j - 2) -
        paperNearLadderValue (2 * j + 2) (x1 + 2 * j + 4, x2 + 1) =
      -2 * (j + 1) - (x1 - x2) := by
  rw [mem_altTile_explicit] at hH
  rw [mem_nladderF_explicit] at hQ
  obtain ⟨hR, hP, hN⟩ := hQ
  rcases hH with h1 | h1 | h1 | h1 | h1 | h1
  · rcases hP with c1 | c1 | c1 | c1
    · exact key_plus_h1_q1 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h1_q2 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h1_q3 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h1_q4 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
  · rcases hP with c1 | c1 | c1 | c1
    · exact key_plus_h2_q1 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h2_q2 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h2_q3 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h2_q4 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
  · rcases hP with c1 | c1 | c1 | c1
    · exact key_plus_h3_q1 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h3_q2 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h3_q3 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h3_q4 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
  · rcases hP with c1 | c1 | c1 | c1
    · exact key_plus_h4_q1 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h4_q2 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h4_q3 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h4_q4 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
  · rcases hP with c1 | c1 | c1 | c1
    · exact key_plus_h5_q1 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h5_q2 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h5_q3 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h5_q4 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
  · rcases hP with c1 | c1 | c1 | c1
    · exact key_plus_h6_q1 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h6_q2 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h6_q3 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_plus_h6_q4 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN

set_option maxHeartbeats 400000 in
/-- The minus identity on the overlap: a case split of the two memberships, each case proved by one declaration above. -/
theorem key_minus (j x1 x2 : ℤ)
    (hH : (x1 + 1, x2 - 2 * j - 2) ∈ paperNearStairAltTile (2 * j + 1))
    (hQ : (x1 - 2 * j - 1, x2 - 4 * j) ∈ nladderF (2 * j + 2)) :
    paperNearStairAltValue (2 * j + 1) (x1 + 1, x2 - 2 * j - 2) -
        paperNearLadderValue (2 * j + 2) (x1 - 2 * j - 1, x2 - 4 * j) =
      -(2 * j + 1) - (x1 - x2) := by
  rw [mem_altTile_explicit] at hH
  rw [mem_nladderF_explicit] at hQ
  obtain ⟨hR, hP, hN⟩ := hQ
  rcases hH with h1 | h1 | h1 | h1 | h1 | h1
  · rcases hP with c1 | c1 | c1 | c1
    · exact key_minus_h1_q1 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h1_q2 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h1_q3 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h1_q4 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
  · rcases hP with c1 | c1 | c1 | c1
    · exact key_minus_h2_q1 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h2_q2 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h2_q3 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h2_q4 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
  · rcases hP with c1 | c1 | c1 | c1
    · exact key_minus_h3_q1 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h3_q2 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h3_q3 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h3_q4 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
  · rcases hP with c1 | c1 | c1 | c1
    · exact key_minus_h4_q1 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h4_q2 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h4_q3 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h4_q4 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
  · rcases hP with c1 | c1 | c1 | c1
    · exact key_minus_h5_q1 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h5_q2 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h5_q3 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h5_q4 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
  · rcases hP with c1 | c1 | c1 | c1
    · exact key_minus_h6_q1 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h6_q2 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h6_q3 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN
    · exact key_minus_h6_q4 j x1 x2 (2 * j + 1) (2 * j + 2) rfl rfl h1 hR c1 hN

/-- **The plus identity of `HeadQBaseInput`.** -/
theorem headQ_plus (j : ℤ) (x1 x2 : ℤ)
    (hH : (x1 + 1, x2 - 2 * j - 2) ∈ paperNearStairAltTile (2 * j + 1))
    (hQ : (x1 + 2 * j + 4, x2 + 1) ∈ nladderF (2 * j + 2)) :
    paperNearStairAltValue (2 * j + 1) (x1 + 1, x2 - 2 * j - 2) + ((j + 1) * x1 - (j + 2) * x2) =
      paperNearLadderValue (2 * j + 2) (x1 + 2 * j + 4, x2 + 1) + (j * x1 - (j + 1) * x2) - 2 * (j + 1) := by
  have k := key_plus j x1 x2 hH hQ
  linarith

/-- **The minus identity of `HeadQBaseInput`.** -/
theorem headQ_minus (j : ℤ) (x1 x2 : ℤ)
    (hH : (x1 + 1, x2 - 2 * j - 2) ∈ paperNearStairAltTile (2 * j + 1))
    (hQ : (x1 - 2 * j - 1, x2 - 4 * j) ∈ nladderF (2 * j + 2)) :
    paperNearStairAltValue (2 * j + 1) (x1 + 1, x2 - 2 * j - 2) + ((j + 1) * x1 - (j + 2) * x2) =
      paperNearLadderValue (2 * j + 2) (x1 - 2 * j - 1, x2 - 4 * j) + (j * x1 - (j + 1) * x2) - (2 * j + 1) := by
  have k := key_minus j x1 x2 hH hQ
  linarith

end FLatticePaper.Tiles.HeadQRegion
