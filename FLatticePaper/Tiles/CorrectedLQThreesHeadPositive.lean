import FLatticePaper.Tiles.CorrectedLQThreesHeadFrame

/-! # Positive placed heads after an exit from threes

The short heads satisfy the even-tile band. At the added head the corresponding
adjacent band supplies the boundary inequality needed for the same conclusion.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadPositive

open FLatticePaper.Farey FLatticePaper.Tiles
open Standard CorrectedCellsBands CorrectedLQThreesHeadBandTransport

/-- The positive placed head after the first exit lies in the band. -/
theorem exit_one (d n j a b : ℤ) (hd : 4 ≤ d) (hde : d % 2 = 0) (hn : 1 ≤ n)
    (hj : 1 ≤ j) (hj' : j ≤ 2 * n)
    (hz : (a, b) ∈ shift (PaperAltBase.ladderAltF d) (1, 1)) :
    let u := d + 1 + 2 * d * n
    let v := 1 + 2 * n
    let x := u + a - 2 * d + j * (1 - d)
    let y := v + b - 2 + j * (d + 1)
    (j = 2 * n → Band (u, v) (v - u, u + v) 0 0
      (x - u - (1 - d), y - v - (d + 1))) →
      Band (u, v) (v - u, u + v) 0 0 (x, y) := by
  dsimp only
  let u := d + 1 + 2 * d * n
  let v := 1 + 2 * n
  let f := 2 * d ^ 2 + 4 * d - 2
  let c := d ^ 2 + 3 * d + n * f
  let m := (2 * n + 1) * c + u + v
  let t := (d - 1) * (a + b) + 2 * a
  let x := u + a - 2 * d + j * (1 - d)
  let y := v + b - 2 + j * (d + 1)
  let q := u * (b - 2) - v * (a - 2 * d) + j * c
  let l := m + (2 * n + 1) * (t - f) + (a + b) - 2 * d - 2 + 2 * j
  let xa := x - u - (1 - d)
  let ya := y - v - (d + 1)
  change (j = 2 * n → Band (u, v) (v - u, u + v) 0 0 (xa, ya)) →
    Band (u, v) (v - u, u + v) 0 0 (x, y)
  intro hadj
  have hv : 0 < v := by dsimp only [v]; omega
  have hu : 3 * v ≤ u := by
    dsimp only [u, v]
    nlinarith [mul_nonneg (show 0 ≤ d - 4 by omega) (show 0 ≤ 2 * n + 1 by omega)]
  have hg := CorrectedLQThreesHeadPlacement.exit_one d n j a b
  dsimp only at hg
  obtain ⟨_, _, hm, hq, hl, ha, hp⟩ := hg
  change u * (u + v) - v * (v - u) = m at hm
  change u * y - v * x = q at hq
  change x * (u + v) - y * (v - u) = l at hl
  change xa * (u + v) - ya * (v - u) = l - m - 2 at ha
  change x + y = a + b - d + 2 * (n * (d + 1) + j) at hp
  have hm' : u ^ 2 + 2 * u * v - v ^ 2 = m := by nlinarith [hm]
  have hp' : (x + y) % 2 = (a + b) % 2 := by rw [hp]; omega
  have hs :
      ((a + b) % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v) ∧
      ((a + b) % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v) := by
    by_cases hlast : j = 2 * n
    · subst j
      have hface : (a + b) % 2 = 0 → 0 ≤ l - m - 2 := by
        intro he
        have hsum : xa + ya = a + b + 2 * (2 * n - d - 2) := by
          dsimp only [xa, ya, x, y, u, v]; ring
        have hpar : (xa + ya) % 2 = 0 := by rw [hsum]; omega
        have hodd : oddSite (xa, ya) = false := by simp [oddSite, hpar]
        have hb := adjacent_even_lower u v xa ya hv hu hodd (hadj rfl)
        omega
      have hs := CorrectedLQThreesHeadLastScalar.exit_one d n a b hd hde hn hz
      have hnorm : l = m + (2 * n + 1) * (t - f) + (a + b) - 2 * d - 2 + 4 * n := by
        dsimp only [l]
        ring
      rw [hnorm] at hface ⊢
      exact hs hface
    · have hs := CorrectedLQThreesHeadShortScalar.exit_one d n j a b hd hn hj (by omega) hz
      change ((a + b) % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v) ∧
        ((a + b) % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v) at hs
      exact hs
  exact band_of u v x y (a + b) m q l hv hu hp' hm' hq hl hs.1 hs.2

/-- The positive placed head after the second exit lies in the band. -/
theorem exit_two (d n j a b : ℤ) (hd : 4 ≤ d) (hn : 1 ≤ n)
    (hj : 1 ≤ j) (hj' : j ≤ 2 * n)
    (hz : (a, b) ∈ shift (PaperAltBase.ladderAltF d) (1, 1)) :
    let u := d - 1 + 2 * d * n
    let v := 1 + 2 * n
    let x := a + 1 + j * (1 - d)
    let y := b - 1 + j * (d + 1)
    (j = 2 * n → Band (u, v) (v - u, u + v) 0 0
      (x + u - (1 - d), y + v - (d + 1))) →
      Band (u, v) (v - u, u + v) 0 0 (x, y) := by
  dsimp only
  let u := d - 1 + 2 * d * n
  let v := 1 + 2 * n
  let f := 2 * d ^ 2 + 4 * d - 2
  let c := d ^ 2 + d - 2 + n * f
  let m := (2 * n + 1) * c - u - v
  let t := (d - 1) * (a + b) + 2 * a
  let x := a + 1 + j * (1 - d)
  let y := b - 1 + j * (d + 1)
  let q := u * (b - 1) - v * (a + 1) + j * c
  let l := (2 * n + 1) * (t + 2) - (a + b) - 2 * j
  let xa := x + u - (1 - d)
  let ya := y + v - (d + 1)
  change (j = 2 * n → Band (u, v) (v - u, u + v) 0 0 (xa, ya)) →
    Band (u, v) (v - u, u + v) 0 0 (x, y)
  intro hadj
  have hv : 0 < v := by dsimp only [v]; omega
  have hu : 3 * v ≤ u := by
    dsimp only [u, v]
    nlinarith [mul_nonneg (show 0 ≤ d - 4 by omega) (show 0 ≤ 2 * n + 1 by omega)]
  have hg := CorrectedLQThreesHeadPlacement.exit_two d n j a b
  dsimp only at hg
  obtain ⟨_, _, hm, hq, hl, ha, hp⟩ := hg
  change u * (u + v) - v * (v - u) = m at hm
  change u * y - v * x = q at hq
  change x * (u + v) - y * (v - u) = l at hl
  change xa * (u + v) - ya * (v - u) = l + m + 2 at ha
  change x + y = a + b + 2 * j at hp
  have hm' : u ^ 2 + 2 * u * v - v ^ 2 = m := by nlinarith [hm]
  have hp' : (x + y) % 2 = (a + b) % 2 := by rw [hp]; omega
  have hs :
      ((a + b) % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v) ∧
      ((a + b) % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v) := by
    by_cases hlast : j = 2 * n
    · subst j
      have hface : l + 2 ≤ u - v := by
        have hb := adjacent_upper u v xa ya hv hu (hadj rfl)
        omega
      have hs := CorrectedLQThreesHeadLastScalar.exit_two d n a b hd hn hz
      have hnorm : l = (2 * n + 1) * (t + 2) - (a + b) - 4 * n := by
        dsimp only [l]
        ring
      rw [hnorm] at hface ⊢
      exact hs hface
    · have hs := CorrectedLQThreesHeadShortScalar.exit_two d n j a b hd hn hj (by omega) hz
      change ((a + b) % 2 = 0 → v - u ≤ q ∧ q ≤ m - 2 * v ∧ 0 ≤ l ∧ l ≤ m + 2 * v) ∧
        ((a + b) % 2 = 1 → -u ≤ q ∧ q ≤ m - v ∧ 3 * v - u ≤ l ∧ l ≤ m + u - v) at hs
      exact hs
  exact band_of u v x y (a + b) m q l hv hu hp' hm' hq hl hs.1 hs.2

end FLatticePaper.Tiles.CorrectedLQThreesHeadPositive
