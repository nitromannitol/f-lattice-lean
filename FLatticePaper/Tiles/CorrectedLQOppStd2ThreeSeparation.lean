import FLatticePaper.Tiles.CorrectedLQOppStd2ThreeTarget

/-! # Scalar separation after an exit two from threes

The positive stems, bridge and heads exclude the four unselected pieces of an
even-first child. The head uses first coordinates at the near odd copies.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2ThreeSeparation

/-- Scalar exclusions for a positive short head. -/
theorem head (d k j a b : ℤ) (hd : 4 ≤ d) (hk : 1 ≤ k)
    (hj : 1 ≤ j) (hj' : j ≤ 2 * k + 1) (ha : a ≤ 2 * d - 1)
    (hK : (d - 1) * (a + b) + 2 * a ≤ 2 * d ^ 2 + 5 * d - 5)
    (hG : 2 * d * b - 2 * a ≤ 2 * d ^ 2 + 8 * d - 4) :
    let F := 2 * d ^ 2 + 4 * d - 2
    let X := a + 1 - 2 * d + (j - 1) * (1 - d)
    let Y := b - 3 + (j - 1) * (d + 1)
    let K := (d + 1) * X + (d - 1) * Y
    let G := 2 * d * Y - 2 * X
    let U1 := d - 1 + 2 * d * k
    K ≤ d - 1 ∧ K < (3 - d) * (d + 1) + F ∧ X ≤ 0 ∧
      X - U1 < 2 - d ∧ X - (U1 + 1 - d) < 2 - d ∧
      G < (2 * d ^ 2 + 2 * d - 4) + (2 * k + 1) * F - 2 * (d + 1) := by
  dsimp only
  have hF : 0 ≤ 2 * d ^ 2 + 4 * d - 2 := by nlinarith [sq_nonneg d]
  have hjB := mul_nonneg (show 0 ≤ j - 1 by omega) (show 0 ≤ d - 1 by omega)
  have hjF := mul_nonneg (show 0 ≤ 2 * k + 1 - j by omega) hF
  have hkD := mul_nonneg (show 0 ≤ k - 1 by omega) (show 0 ≤ d by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg d]

/-- Scalar exclusions for a positive stem at its dictionary offset. -/
theorem actual_stem (d k t a b : ℤ) (hd : 4 ≤ d) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hb : b ≤ d + 2) (hG : 2 * d * b - 2 * a ≤ 2 * d ^ 2 + 4 * d - 2) :
    let F := 2 * d ^ 2 + 4 * d - 2
    let X := a + (d - 1 + 2 * d * k) - (t + 1) * (2 * d) - (1 - d)
    let Y := b + (1 + 2 * k) - (t + 1) * 2 - (d + 1)
    let G := 2 * d * Y - 2 * X
    G < -2 * d + 2 * F ∧
      b - (t + 1) * 2 - (d + 1) < 0 ∧
      b - (t + 1) * 2 - 2 * (d + 1) < 0 ∧
      G < (2 * d ^ 2 + 2 * d - 4) + (2 * k + 1) * F - 2 * (d + 1) := by
  dsimp only
  have hF : 0 ≤ 2 * d ^ 2 + 4 * d - 2 := by nlinarith [sq_nonneg d]
  have hkF := mul_nonneg hk hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg d]

/-- Scalar exclusions for a positive bridge at its dictionary offset. -/
theorem actual_bridge (d k a b : ℤ) (hd : 4 ≤ d) (hk : 0 ≤ k)
    (hK : (d + 1) * a + (d - 1) * b ≤ 2 * d ^ 2 - d - 1)
    (hG : 2 * d * b - 2 * a ≤ 2 * d ^ 2 + 2 * d - 6) :
    let F := 2 * d ^ 2 + 4 * d - 2
    let X := a - 2 * d - (1 - d)
    let Y := b - 2 - (d + 1)
    let K := (d + 1) * X + (d - 1) * Y
    let G := 2 * d * Y - 2 * X
    K < 0 ∧ K < (3 - d) * (d + 1) + F ∧
      K < (3 - d) + (d ^ 2 + d - 2) + k * F ∧
      G < (2 * d ^ 2 + 2 * d - 4) + (2 * k + 1) * F - 2 * (d + 1) := by
  dsimp only
  have hF : 0 ≤ 2 * d ^ 2 + 4 * d - 2 := by nlinarith [sq_nonneg d]
  have hkF := mul_nonneg hk hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg d]

end FLatticePaper.Tiles.CorrectedLQOppStd2ThreeSeparation
