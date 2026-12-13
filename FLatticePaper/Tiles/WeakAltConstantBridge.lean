import FLatticePaper.Tiles.AltShiftValues
import FLatticePaper.Tiles.ClosedPathAlt

/-! # Constants of the shifted even-register pair

The prescribed difference of the original copies `0,1` becomes the difference of copies `0,3` in the copy order. -/

namespace FLatticePaper.Tiles.WeakAltConstantBridge

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.ClosedPathAlt
open FLatticePaper.Tiles.ClosedPathSum (dot2)

/-- In the even-first phase the shifted positive pair has the prescribed relative constant. -/
theorem even_first_doubled_constant (w : Word) (hph : phase w ≠ 1) (c κ : ℕ → ℤ)
    (hκ : κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dot2 (affS w) (shiftQ w + 0) + c 0 - c 1) :
    κ 1 - κ 0 = -h0 (texV2 (parentsAt w).odd) - dot2 (affS w) (texV2 (parentsAt w).odd) + c 0 - c 1 := by
  rw [AltShiftValues.shiftQConstant_even_first w hph, (altEven_ef w hph).2.2.2] at hκ
  simp only [affS, offsetA, texV1Even, texV2, dotS, dot2, Prod.fst_add, Prod.snd_add,
    Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at hκ ⊢
  nlinarith

/-- In the odd-first phase the shifted positive pair has the prescribed relative constant. -/
theorem odd_first_doubled_constant (w : Word) (hph : phase w = 1) (c κ : ℕ → ℤ)
    (hκ : κ 1 - κ 0 = AltShiftValues.shiftQConstant w -
      dot2 (affS w) (shiftQ w + texV1Odd (parentsAt w).odd) + c 0 - c 1) :
    κ 1 - κ 0 = -h0 (texV2 (parentsAt w).odd) - dot2 (affS w) (texV2 (parentsAt w).odd) -
      dot2 (affS w) (texV1Even (parentsAt w).even) + c 0 - c 1 := by
  rw [AltShiftValues.shiftQConstant_odd_first w hph, (altEven_of w hph).2.2.2] at hκ
  simp only [affS, offsetA, texV1Odd, texV1Even, texV2, dot2, Prod.fst_add, Prod.snd_add] at hκ ⊢
  nlinarith

end FLatticePaper.Tiles.WeakAltConstantBridge
