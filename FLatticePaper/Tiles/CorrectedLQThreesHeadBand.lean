import FLatticePaper.Tiles.CorrectedCellsBands

/-! # Determinant tests for the even tile after an exit

When the two periods are `(u, v)` and `(v - u, u + v)` with `u ≥ 3v > 0`,
the four tests take a simple form in each parity class.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadBand

open FLatticePaper.Farey FLatticePaper.Tiles
open CorrectedCellsBands

/-- The four band inequalities at an even site. -/
theorem even_iff (u v x y : ℤ) (_hv : 0 < v) (hu : 3 * v ≤ u)
    (hp : oddSite (x, y) = false) :
    Band (u, v) (v - u, u + v) 0 0 (x, y) ↔
      v - u ≤ u * y - v * x ∧ u * y - v * x ≤ u ^ 2 + 2 * u * v - v ^ 2 - 2 * v ∧
      0 ≤ x * (u + v) - y * (v - u) ∧
      x * (u + v) - y * (v - u) ≤ u ^ 2 + 2 * u * v - v ^ 2 + 2 * v := by
  simp [Band, allowances, hp, probe, cross, mulI, hu]
  intro h
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;>
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The four band inequalities at an odd site. -/
theorem odd_iff (u v x y : ℤ) (hv : 0 < v) (hu : 3 * v ≤ u)
    (hp : oddSite (x, y) = true) :
    Band (u, v) (v - u, u + v) 0 0 (x, y) ↔
      -u ≤ u * y - v * x ∧ u * y - v * x ≤ u ^ 2 + 2 * u * v - v ^ 2 - v ∧
      3 * v - u ≤ x * (u + v) - y * (v - u) ∧
      x * (u + v) - y * (v - u) ≤ u ^ 2 + 2 * u * v - v ^ 2 + u - v := by
  have hprobe : ¬ 3 * (u - v) ≤ u + v := by omega
  simp [Band, allowances, hp, probe, cross, mulI, hprobe]
  intro h
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;>
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

end FLatticePaper.Tiles.CorrectedLQThreesHeadBand
