import FLatticePaper.Construction.NearOneBaseCases
import FLatticePaper.Tiles.SurgicalOdometers
import FLatticePaper.Tiles.ZeroOneOdometers

/-! # Value identities for the left strings of `2^k` (the agreements behind `DoubleLeftBaseInput`)

The near-one ladder and stair values are a quadratic part `-((x₂-x₁)²/4)` plus a piecewise linear part. The quadratic
parts are compared exactly (`quad_aux`), and the piecewise linear parts are compared by a case analysis (`omega`). -/

namespace FLatticePaper.Tiles.DoubleLeftValues

open FLatticePaper.Construction FLatticePaper.Tiles

/-- The piecewise linear part of `paperNearLadderValue`. -/
noncomputable def ladRest (d x1 x2 : ℤ) : ℤ :=
  min 0 (d - x2) + min 0 (2 * d - x2) + max ((x2 - x1) - d) 0 +
    (paperNearLadderA d ∪ paperNearLadderB d).indicator (fun _ => (1 : ℤ)) (x1, x2)

/-- The piecewise linear part of `paperNearStairValue`. -/
def stairRest (d x1 x2 : ℤ) : ℤ :=
  min (d - x2) 0 + (if (x1, x2) = (0, d + 1) ∨ (x1, x2) = (d + 1, d - 1) then 1 else 0)

theorem ladder_eq (d x1 x2 : ℤ) :
    paperNearLadderValue d (x1, x2) = -((x2 - x1) ^ 2 / 4) + ladRest d x1 x2 := by
  unfold paperNearLadderValue ladRest
  ring

theorem stair_eq (d x1 x2 : ℤ) :
    paperNearStairValue d (x1, x2) = -((x2 - x1) ^ 2 / 4) + stairRest d x1 x2 := by
  unfold paperNearStairValue stairRest
  ring

/-- The quadratic part shifted by `2k`. -/
theorem quad_aux (u k : ℤ) : (u + 2 * k) ^ 2 / 4 = u ^ 2 / 4 + (u * k + k ^ 2) := by
  have e : (u + 2 * k) ^ 2 = u ^ 2 + 4 * (u * k + k ^ 2) := by ring
  rw [e]
  generalize u ^ 2 = A
  generalize u * k + k ^ 2 = B
  omega

/-- The piecewise parts of the second `S0`-copy of the double left string agree up to `1 - y₁`. -/
theorem rest_copy2 (m : ℕ) (y1 y2 : ℤ) (h1 : 0 ≤ y1) (h1' : y1 ≤ 1) (h2 : 0 ≤ y2) (h2' : y2 ≤ 2 * (m : ℤ) + 3) :
    ladRest (2 * (m : ℤ) + 4) (y1 - 1) (y2 + 2 * (m : ℤ) + 6) - stairRest (2 * (m : ℤ) + 3) y1 (y2 + 1) = 1 - y1 := by
  unfold ladRest stairRest
  simp only [Set.indicator_apply, Set.mem_union, paperNearLadderA, paperNearLadderB, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_setOf_eq, Prod.mk.injEq]
  split_ifs <;> omega

/-- The piecewise parts of the first `S0`-copy agree. -/
theorem rest_copy1 (m : ℕ) (y1 y2 : ℤ) (h1 : 0 ≤ y1) (h1' : y1 ≤ 1) (h2 : 0 ≤ y2) (h2' : y2 ≤ 2 * (m : ℤ) + 3) :
    ladRest (2 * (m : ℤ) + 4) y1 (y2 + 3) - stairRest (2 * (m : ℤ) + 3) y1 (y2 + 1) = 0 := by
  unfold ladRest stairRest
  simp only [Set.indicator_apply, Set.mem_union, paperNearLadderA, paperNearLadderB, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_setOf_eq, Prod.mk.injEq]
  split_ifs <;> omega

/-- The first copy: the ladder at `y + (0,2)` against the stair at `y`, with the affine factor `(1,-1)`. -/
theorem copy1_val (m : ℕ) (y1 y2 : ℤ) (h1 : 0 ≤ y1) (h1' : y1 ≤ 1) (h2 : 0 ≤ y2) (h2' : y2 ≤ 2 * (m : ℤ) + 3) :
    paperNearLadderValue (2 * (m : ℤ) + 4) (y1, y2 + 3) =
      paperNearStairValue (2 * (m : ℤ) + 3) (y1, y2 + 1) + (y1 - (y2 + 2)) := by
  have hr := rest_copy1 m y1 y2 h1 h1' h2 h2'
  have e1 : y2 + 3 - y1 = (y2 + 1 - y1) + 2 * 1 := by ring
  rw [ladder_eq, stair_eq, e1, quad_aux]
  linear_combination hr

/-- The second copy: the ladder at `y + (-1, 2m+5)` against the stair at `y`, with the affine factor
`(m+2, -(m+3))`, up to the constant `(m+2)(m+3)`. -/
theorem copy2_val (m : ℕ) (y1 y2 : ℤ) (h1 : 0 ≤ y1) (h1' : y1 ≤ 1) (h2 : 0 ≤ y2) (h2' : y2 ≤ 2 * (m : ℤ) + 3) :
    paperNearLadderValue (2 * (m : ℤ) + 4) (y1 - 1, y2 + 2 * (m : ℤ) + 6) =
      paperNearStairValue (2 * (m : ℤ) + 3) (y1, y2 + 1) +
        (((m : ℤ) + 2) * (y1 - 1) + (-((m : ℤ) + 3)) * (y2 + 2 * (m : ℤ) + 5)) + ((m : ℤ) + 2) * ((m : ℤ) + 3) := by
  have hr := rest_copy2 m y1 y2 h1 h1' h2 h2'
  have e1 : y2 + 2 * (m : ℤ) + 6 - (y1 - 1) = (y2 + 1 - y1) + 2 * ((m : ℤ) + 3) := by ring
  rw [ladder_eq, stair_eq, e1, quad_aux]
  linear_combination hr

/-- The values of the even ladder at the four sites of `T_{1/1}`, against `oneOdometer` (constant `0`). -/
theorem one_copy (m : ℕ) (a b : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    paperNearLadderValue (2 * (m : ℤ) + 4) (a, b + 1) = oneOdometer (a, b) := by
  rw [ladder_eq]
  unfold ladRest oneOdometer
  simp only [Set.indicator_apply, Set.mem_union, paperNearLadderA, paperNearLadderB, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_setOf_eq, Prod.mk.injEq]
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
    norm_num <;> split_ifs <;> omega

/-- The link identity at `(1,2)`, `(1,1)` against `(0,1)`, `(0,0)`. -/
theorem link_val (m : ℕ) :
    paperNearLadderValue (2 * (m : ℤ) + 4) (1, 3) - paperNearStairValue (2 * (m : ℤ) + 3) (0, 2) =
      paperNearLadderValue (2 * (m : ℤ) + 4) (1, 2) - paperNearStairValue (2 * (m : ℤ) + 3) (0, 1) := by
  rw [ladder_eq, ladder_eq, stair_eq, stair_eq]
  unfold ladRest stairRest
  simp only [Set.indicator_apply, Set.mem_union, paperNearLadderA, paperNearLadderB, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_setOf_eq, Prod.mk.injEq]
  norm_num
  split_ifs <;> omega

end FLatticePaper.Tiles.DoubleLeftValues
