import FLatticePaper.Tiles.EvenLCorrectionCells

/-! # The cells of the odd L-correction

The union of the placed pieces agrees with the odd L-correction defined from the four offset vectors.
-/

namespace FLatticePaper.Tiles.OddLCorrectionCells

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.LCorrecProps FLatticePaper.Tiles.LCorrecRecursion
open FLatticePaper.Tiles.PaperAltBase

private theorem odd_rel_eq (pre : Word) (k : ℕ) (odd plus elong : Bool) :
    oddLRel pre k odd plus elong =
      LCorrections.oddLCorrection k elong (!pre.isEmpty && pre.all (fun d => decide (d = Digit.three)))
        (stateAt pre).tOdd (stateAt pre).tEven (SurgicalAltTiles.altRegs paperAltBaseTiles pre).2
        (parentsAt pre).odd (parentsAt pre).even odd plus := by
  obtain ⟨hP, hQ⟩ := EvenLCorrectionCells.standard_regs pre
  have hp : bridgeO pre = (stateAt pre).tOdd := hP
  have hq : stemO pre = (stateAt pre).tEven := hQ
  have hh : headO pre = (SurgicalAltTiles.altRegs paperAltBaseTiles pre).2 :=
    (EvenLCorrectionCells.alternate_regs pre).2
  obtain ⟨h1, h2, h3, h4⟩ := oddKCoeff_spec odd plus (parentsAt pre).odd (parentsAt pre).even
  change altOff pre _ = _ at h1 h2 h3 h4
  unfold oddLRel LCorrections.oddLCorrection
  simp only [hq, hp, hh, altOff_add, altOff_smul, h1, h2, h3, h4, LCorrections.shiftCells]

/-- The placed odd L-pieces have exactly the cells of the vector-defined correction. -/
theorem odd_l_cells_eq_vector_form (w : Word) (plus elong : Bool) :
    let pre := stripTrailing Digit.two w
    let k := trailingCount Digit.two w
    oddLCells w plus elong =
      shift (LCorrections.oddLCorrection k elong (!pre.isEmpty && pre.all (fun d => decide (d = Digit.three)))
        (stateAt pre).tOdd (stateAt pre).tEven (SurgicalAltTiles.altRegs paperAltBaseTiles pre).2
        (parentsAt pre).odd (parentsAt pre).even (W1Odd pre) plus) (oddLInitOff w plus) := by
  have hW : W1Odd w = W1Odd (stripTrailing Digit.two w) := by
    conv_lhs => rw [← JointRot.strip_append_replicate Digit.two w]
    exact JointRot.W1Odd_append_replicate _ _ _ (by decide)
  rw [CorrectedCellsColumn.odd_column, odd_rel_eq, hW]

end FLatticePaper.Tiles.OddLCorrectionCells
