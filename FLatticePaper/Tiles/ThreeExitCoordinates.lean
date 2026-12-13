import FLatticePaper.Tiles.BaseTileProps

/-! # Coordinates of mixed contacts at exits from a run of threes -/

namespace FLatticePaper.Tiles.ThreeExitCoordinates

open Standard (ladderF stairF)
open BaseTileProps (mem_ladderF_ab mem_stairF_ab)

/-- The first even mixed pair after exiting a three-run by `two`. -/
theorem even_two_vertical (d : ℤ) (hd : 4 ≤ d) (x y : ℤ) :
    ((x - (d - 1), y - 1) ∈ ladderF d ∧ (x, y) ∈ stairF (d - 1)) ↔
      (x = d - 1 ∧ y = 1) ∨ (1 ≤ x ∧ x ≤ d - 1 ∧ x + y = d + 1) ∨
      (x = 2 ∧ y = d) := by
  have hq : 3 ≤ d - 1 := by omega
  rw [mem_ladderF_ab d hd, mem_stairF_ab (d - 1) hq]
  omega

/-- The third even mixed pair after exiting a three-run by `two`. -/
theorem even_two_horizontal (d : ℤ) (hd : 4 ≤ d) (x y : ℤ) :
    ((x - (2 - d), y - d) ∈ ladderF d ∧ (x, y) ∈ stairF (d - 1)) ↔
      y = d ∧ 3 - d ≤ x ∧ x ≤ 1 := by
  have hq : 3 ≤ d - 1 := by omega
  rw [mem_ladderF_ab d hd, mem_stairF_ab (d - 1) hq]
  omega

/-- Both upper even standard odd-parent copies miss the origin even parent after exit `two`. -/
theorem even_two_above (d : ℤ) (hd : 4 ≤ d) (a b x y : ℤ) (hb : d < b)
    (hx : (x - a, y - b) ∈ ladderF d) : (x, y) ∉ stairF (d - 1) := by
  have hq : 3 ≤ d - 1 := by omega
  rw [mem_ladderF_ab d hd] at hx
  rw [mem_stairF_ab (d - 1) hq]
  omega

/-- The first two odd parent copies miss when the even copy is strictly to the right. -/
theorem odd_one_right_empty (d : ℤ) (hd : 4 ≤ d) (x y : ℤ)
    (hp : (x, y) ∈ ladderF d) : (x - (3 * d + 1), y - 3) ∉ stairF (d + 1) := by
  have hq : 3 ≤ d + 1 := by omega
  rw [mem_ladderF_ab d hd] at hp
  rw [mem_stairF_ab (d + 1) hq]
  omega

/-- The top row of the first odd parent against the third even copy after exit `one`. -/
theorem odd_one_horizontal_left (d : ℤ) (hd : 4 ≤ d) (x y : ℤ) :
    ((x, y) ∈ ladderF d ∧ (x - (1 - d), y - (d + 1)) ∈ stairF (d + 1)) ↔
      y = d + 1 ∧ 2 - d ≤ x ∧ x ≤ 2 := by
  have hq : 3 ≤ d + 1 := by omega
  rw [mem_ladderF_ab d hd, mem_stairF_ab (d + 1) hq]
  omega

/-- The top row of the first odd parent against the fourth even copy after exit `one`. -/
theorem odd_one_horizontal_right (d : ℤ) (hd : 4 ≤ d) (x y : ℤ) :
    ((x, y) ∈ ladderF d ∧ (x - 2, y - (d + 2)) ∈ stairF (d + 1)) ↔
      y = d + 2 ∧ 3 ≤ x ∧ x ≤ d + 2 := by
  have hq : 3 ≤ d + 1 := by omega
  rw [mem_ladderF_ab d hd, mem_stairF_ab (d + 1) hq]
  omega

/-- The origin even parent misses the first odd copy after exit `two`. -/
theorem odd_two_left_empty (d : ℤ) (hd : 4 ≤ d) (x y : ℤ)
    (hp : (x - (2 * d - 2), y - 2) ∈ ladderF d) : (x, y) ∉ stairF (d - 1) := by
  have hq : 3 ≤ d - 1 := by omega
  rw [mem_ladderF_ab d hd] at hp
  rw [mem_stairF_ab (d - 1) hq]
  omega

/-- The upper row of the first odd copy against the third even copy after exit `two`. -/
theorem odd_two_horizontal_left (d : ℤ) (hd : 4 ≤ d) (x y : ℤ) :
    ((x - (2 * d - 2), y - 2) ∈ ladderF d ∧
      (x - (d + 1), y - (d + 3)) ∈ stairF (d - 1)) ↔
      y = d + 3 ∧ d + 1 ≤ x ∧ x ≤ 2 * d := by
  have hq : 3 ≤ d - 1 := by omega
  rw [mem_ladderF_ab d hd, mem_stairF_ab (d - 1) hq]
  omega

/-- The upper row of the first odd copy against the fourth even copy after exit `two`. -/
theorem odd_two_horizontal_right (d : ℤ) (hd : 4 ≤ d) (x y : ℤ) :
    ((x - (2 * d - 2), y - 2) ∈ ladderF d ∧
      (x - 2 * d, y - (d + 4)) ∈ stairF (d - 1)) ↔
      y = d + 4 ∧ 2 * d + 1 ≤ x ∧ x ≤ 3 * d - 1 := by
  have hq : 3 ≤ d - 1 := by omega
  rw [mem_ladderF_ab d hd, mem_stairF_ab (d - 1) hq]
  omega

end FLatticePaper.Tiles.ThreeExitCoordinates
