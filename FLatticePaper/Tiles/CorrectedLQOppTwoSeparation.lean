import FLatticePaper.Tiles.CorrectedLQOppTwoRegisters

/-! # Separation of positive pieces over a pure-two register

The scalar bounds select the first even-register copy for stems, bridges and
short heads after the first exit. The estimates include both zero parameters.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoSeparation

/-- The stem is to the right of the near odd copies and below the far copies. -/
theorem stem (d k t a b : ℤ) (hd : 3 ≤ d) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hg : (d + 1) * b - (d - 1) * a ≤ d ^ 2 + 2 * d - 1) :
    let F := d ^ 2 + 2 * d - 1
    let G0 := 2 * d ^ 2 + 2 * d - 6
    let X := a + (t + 1) * (d + 1) + 1
    let Y := b + (t + 1) * (d - 1) - d
    let G := (d + 1) * Y - (d - 1) * X
    G ≤ 0 ∧ d + 1 < X ∧ d + 1 < X + 1 ∧
      G < 2 * F - 2 * d ∧ G < G0 + 2 * k * F - 2 * d := by
  dsimp only
  have ht' := mul_nonneg ht (show 0 ≤ d + 1 by omega)
  have hF : 0 ≤ d ^ 2 + 2 * d - 1 := by nlinarith [sq_nonneg d]
  have hk' := mul_nonneg hk hF
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg d]

/-- The bridge is to the right of the near odd copies and below the far copies. -/
theorem bridge (d k a b : ℤ) (hd : 3 ≤ d) (hk : 0 ≤ k)
    (ha : -1 ≤ a) (hg : (d + 1) * b - (d - 1) * a ≤ 2 * d ^ 2 + 2 * d - 6) :
    let F := d ^ 2 + 2 * d - 1
    let G0 := 2 * d ^ 2 + 2 * d - 6
    let X := a + (k + 2) * (d + 1) + 1
    let Y := b + (k + 2) * (d - 1) - d
    let G := (d + 1) * Y - (d - 1) * X
    d + 1 < X ∧ d + 1 < X + 1 ∧
      G < 2 * F - 2 * d ∧ G < G0 + 2 * k * F - 2 * d := by
  dsimp only
  have hkD := mul_nonneg hk (show 0 ≤ d + 1 by omega)
  have hF : 0 ≤ d ^ 2 + 2 * d - 1 := by nlinarith [sq_nonneg d]
  have hkF := mul_nonneg hk hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg d]

/-- The short head is beyond the near pieces and to the right of the far odd copies. -/
theorem head (d k j a b : ℤ) (hd : 3 ≤ d) (hk : 0 ≤ k)
    (_hj : 1 ≤ j) (hj' : j ≤ 2 * k + 1) (ha : -1 ≤ a) (ht : 0 ≤ d * a + b) :
    let F := d ^ 2 + 2 * d - 1
    let C := d ^ 2 + d - 2
    let X := d + k * (d + 1) + (d + 1) + a - (j - 1)
    let Y := d - 2 + k * (d - 1) + (d - 1) + b + (j - 1) * d
    let K := d * X + Y
    let Xfar := X - (d + k * (d + 1) - 2 - 2 * k)
    C + k * F + 3 * d < K ∧ F + d - 1 < K ∧ d + 1 < Xfar ∧ d + 1 < Xfar + 1 := by
  dsimp only
  have hF : 0 ≤ d ^ 2 + 2 * d - 1 := by nlinarith [sq_nonneg d]
  have hkF := mul_nonneg hk hF
  have hfar : 0 ≤ 2 * k + 1 - j := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg d]

end FLatticePaper.Tiles.CorrectedLQOppTwoSeparation
