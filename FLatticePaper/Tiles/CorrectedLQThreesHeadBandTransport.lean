import FLatticePaper.Tiles.CorrectedLQThreesHeadBand
import FLatticePaper.Tiles.CorrectedLQThreesHeadPlacement

/-! # Transport of scalar head bounds to bands

The scalar tests use the parity of the base-head point. These lemmas transfer
them to the physical parity and expose the adjacent faces needed at the last
head.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadBandTransport

open FLatticePaper.Farey FLatticePaper.Tiles
open CorrectedCellsBands CorrectedLQThreesHeadBand

/-- Scalar determinant tests imply membership in the corresponding band. -/
theorem band_of (u v x y s m q l : ℤ) (hv : 0 < v) (hu : 3 * v ≤ u)
    (hp : (x + y) % 2 = s % 2) (hm : u ^ 2 + 2 * u * v - v ^ 2 = m)
    (hq : u * y - v * x = q) (hl : x * (u + v) - y * (v - u) = l)
    (he : s % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v)
    (ho : s % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v) :
    Band (u, v) (v - u, u + v) 0 0 (x, y) := by
  by_cases hs : s % 2 = 0
  · have hodd : oddSite (x, y) = false := by simp [oddSite, hp, hs]
    rw [even_iff u v x y hv hu hodd, hm, hq, hl]
    exact he hs
  · have hs' : s % 2 = 1 := by omega
    have hodd : oddSite (x, y) = true := by simp [oddSite, hp, hs']
    rw [odd_iff u v x y hv hu hodd, hm, hq, hl]
    exact ho hs'

/-- An even point in the band lies on the nonnegative side of the transverse face. -/
theorem adjacent_even_lower (u v x y : ℤ) (hv : 0 < v) (hu : 3 * v ≤ u)
    (hp : oddSite (x, y) = false) (hb : Band (u, v) (v - u, u + v) 0 0 (x, y)) :
    0 ≤ x * (u + v) - y * (v - u) := by
  exact ((even_iff u v x y hv hu hp).mp hb).2.2.1

/-- Either parity in the band satisfies the odd upper transverse bound. -/
theorem adjacent_upper (u v x y : ℤ) (hv : 0 < v) (hu : 3 * v ≤ u)
    (hb : Band (u, v) (v - u, u + v) 0 0 (x, y)) :
    x * (u + v) - y * (v - u) ≤ u ^ 2 + 2 * u * v - v ^ 2 + u - v := by
  cases hp : oddSite (x, y)
  · have h := ((even_iff u v x y hv hu hp).mp hb).2.2.2
    nlinarith
  · exact ((odd_iff u v x y hv hu hp).mp hb).2.2.2

end FLatticePaper.Tiles.CorrectedLQThreesHeadBandTransport
