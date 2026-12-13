import FLatticePaper.Tiles.CorrectedLQThreesHeadLastScalar

/-! # Determinants of the placed heads over a base word of threes

These identities connect the scalar band inequalities with the periods,
head positions and adjacent translations at the two exits.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadPlacement

/-- Periods and determinants for the positive placement at the first exit. -/
theorem exit_one (d n j a b : ℤ) :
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
    (2 * n + 1) * (1 - d) - 1 = v - u ∧
      (2 * n + 1) * (d + 1) + 1 = u + v ∧
      u * (u + v) - v * (v - u) = m ∧
      u * y - v * x = q ∧
      x * (u + v) - y * (v - u) = l ∧
      (x - u - (1 - d)) * (u + v) - (y - v - (d + 1)) * (v - u) = l - m - 2 ∧
      x + y = a + b - d + 2 * (n * (d + 1) + j) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Periods and determinants for the positive placement at the second exit. -/
theorem exit_two (d n j a b : ℤ) :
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
    (2 * n + 1) * (1 - d) + 1 = v - u ∧
      (2 * n + 1) * (d + 1) - 1 = u + v ∧
      u * (u + v) - v * (v - u) = m ∧
      u * y - v * x = q ∧
      x * (u + v) - y * (v - u) = l ∧
      (x + u - (1 - d)) * (u + v) - (y + v - (d + 1)) * (v - u) = l + m + 2 ∧
      x + y = a + b + 2 * j := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end FLatticePaper.Tiles.CorrectedLQThreesHeadPlacement
