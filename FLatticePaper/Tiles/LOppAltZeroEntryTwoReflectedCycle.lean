import FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedLeft

/-! # The reflected entry-two contact cycle

The standard odd half-turn and the even row increment give the two
remaining terms in the boundary-height calculation.
-/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedCycle

open FLatticePaper FLatticePaper.Construction FLatticePaper.Tiles JointFamily

/-- After multiplying by four, the common reflected boundary trace, the
standard even row increment and the standard odd half-turn cancel. -/
theorem contact_correction (n d k l : ℤ) (s : Site) :
    let Y : Site := (n - d, n + d)
    let A : Site := (2 * (d + l), 2 * (n + k))
    let B : Site := (n + k - (d + l), n + k + (d + l))
    let P : Site := (n, -d)
    let T : Site := (n + k, -(d + l))
    let e₁ : Site := (1, 0)
    let e₂ : Site := (0, 1)
    let e : Site := (1, -1)
    4 * (centeredQuarterTurnCorrection (Y + s) - centeredQuarterTurnCorrection (Y + e) +
      centeredQuarterTurnCorrection (B + e₁) - centeredQuarterTurnCorrection s +
      dotS (T + T) (s - e) + (3 * n + 2 * k) +
      dotS (T + T + P) (-e₂ - s)) + 2 * dotS T (A - B + e - (e₁ + e₁)) = 0 := by
  let Y : Site := (n - d, n + d)
  let B : Site := (n + k - (d + l), n + k + (d + l))
  let e₁ : Site := (1, 0)
  let e : Site := (1, -1)
  have hy := four_mul_centeredQuarterTurnCorrection (Y + s)
  have he := four_mul_centeredQuarterTurnCorrection (Y + e)
  have hb := four_mul_centeredQuarterTurnCorrection (B + e₁)
  have hs := four_mul_centeredQuarterTurnCorrection s
  have hypar : ((Y + s).1 + (Y + s).2) % 2 = (s.1 + s.2) % 2 := by
    dsimp [Y]
    omega
  have hepar : ((Y + e).1 + (Y + e).2) % 2 = 0 := by
    dsimp [Y, e]
    omega
  have hbpar : ((B + e₁).1 + (B + e₁).2) % 2 = 1 := by
    dsimp [B, e₁]
    omega
  simp only [hypar] at hy
  simp only [hepar] at he
  simp only [hbpar] at hb
  dsimp only [dotS, Y, B, e₁, e] at hy he hb ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at hy he hb ⊢
  nlinarith only [hy, he, hb, hs]

end FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedCycle
