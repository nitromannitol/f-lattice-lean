import FLatticePaper.Tiles.CorrectedLQOppThreeStrips
import FLatticePaper.Tiles.CorrectedLQThreesHeadBounds

/-! # Separation of the positive pieces over a pure-three register

In the opposite even tile, the stems, bridge and short heads cannot reach any
of the five pieces other than the even-register copy at the first odd period.
The inequalities here are stated in scalar coordinates for later set transport.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppThreeSeparation

/-- The stem lies below the far pieces and to the right of the near odd copies. -/
theorem stem (d k t a b : ℤ) (hd : 4 ≤ d) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (ha : 2 - d ≤ a) (hg : 2 * d * b - 2 * a ≤ 2 * d ^ 2 + 4 * d - 2) :
    let F := 2 * d ^ 2 + 4 * d - 2
    let G0 := 2 * d ^ 2 + 6 * d - 2
    let X := a + (t + 1) * (2 * d) - (1 - d)
    let Y := b + (t + 1) * 2 - (d + 1)
    let G := 2 * d * Y - 2 * X
    G ≤ 0 ∧ 2 * d < X ∧ 2 * d < X - (1 - d) ∧
      G < 2 * F - 2 * (d + 1) ∧ G < G0 + 2 * k * F - 2 * (d + 1) := by
  dsimp only
  have ht' := mul_nonneg ht (show 0 ≤ d by omega)
  have hF : 0 ≤ 2 * d ^ 2 + 4 * d - 2 := by nlinarith [sq_nonneg d]
  have hk' := mul_nonneg hk hF
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg d]

/-- The bridge lies to the right of each odd copy and below the two far faces. -/
theorem bridge (d k a b : ℤ) (hd : 4 ≤ d) (hk : 0 ≤ k)
    (ha : 1 - d ≤ a) (hg : 2 * d * b - 2 * a ≤ 2 * d ^ 2 + 6 * d - 2) :
    let F := 2 * d ^ 2 + 4 * d - 2
    let G0 := 2 * d ^ 2 + 6 * d - 2
    let X := a + (k + 2) * (2 * d) - (1 - d)
    let Y := b + (k + 2) * 2 - (d + 1)
    let G := 2 * d * Y - 2 * X
    2 * d < X ∧ 2 * d < X - (1 - d) ∧
      G < 2 * F - 2 * (d + 1) ∧ G < G0 + 2 * k * F - 2 * (d + 1) := by
  dsimp only
  have hkD := mul_nonneg hk (show 0 ≤ d by omega)
  have hF : 0 ≤ 2 * d ^ 2 + 4 * d - 2 := by nlinarith [sq_nonneg d]
  have hkF := mul_nonneg hk hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg d]

/-- The head lies beyond the near pieces and to the right of the far odd copies. -/
theorem head (d k j a b : ℤ) (hd : 4 ≤ d) (hk : 0 ≤ k)
    (_hj : 1 ≤ j) (hj' : j ≤ 2 * k + 1) (ha : 2 - d ≤ a)
    (ht : 3 - d ≤ (d + 1) * a + (d - 1) * b) :
    let F := 2 * d ^ 2 + 4 * d - 2
    let C := d ^ 2 + 3 * d
    let M := d ^ 2 - 1
    let X := d + 1 + 2 * d * k + 2 * d + a + (j - 1) * (1 - d)
    let Y := 1 + 2 * k + 2 + b + (j - 1) * (d + 1)
    let K := (d + 1) * X + (d - 1) * Y
    let Xfar := X - (d + 1 + 2 * d * k + (-d + 2 * k * (1 - d)))
    C + k * F + M < K ∧ F + d - 1 < K ∧ 2 * d < Xfar ∧ 2 * d < Xfar - (1 - d) := by
  dsimp only
  have hF : 0 ≤ 2 * d ^ 2 + 4 * d - 2 := by nlinarith [sq_nonneg d]
  have hkF := mul_nonneg hk hF
  have hfar := mul_nonneg (show 0 ≤ 2 * k + 1 - j by omega) (show 0 ≤ d - 1 by omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg d]

end FLatticePaper.Tiles.CorrectedLQOppThreeSeparation
