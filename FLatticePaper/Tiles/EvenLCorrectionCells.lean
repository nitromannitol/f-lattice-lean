import FLatticePaper.Tiles.CorrectedCellsColumn
import FLatticePaper.Tiles.WeakStepPaper
import FLatticePaper.Tiles.AltRotStep
import FLatticePaper.Tiles.JointRot

/-! # The cells of the even L-correction

The union of the placed pieces agrees with the even L-correction defined from the four offset vectors.
-/

namespace FLatticePaper.Tiles.EvenLCorrectionCells

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.LCorrecProps
open FLatticePaper.Tiles.LCorrecRecursion FLatticePaper.Tiles.PaperAltBase

/-- The standard registers used by the L-correction agree with the standard tile state. -/
theorem standard_regs (w : Word) :
    stemE w = (stateAt w).tOdd ∧ bridgeE w = (stateAt w).tEven := by
  obtain ⟨hs, h0, ht, h1⟩ := WeakStepPaper.regsAt_tiles w
  constructor
  · cases h : (regsAt w).1 with
    | none => simpa only [stemE, h, regOdo, cellData, domOdo] using (h0 h).symm
    | some u => simpa only [stemE, h, regOdo, domOdo] using (hs u h).symm
  · cases h : (regsAt w).2 with
    | none => simpa only [bridgeE, h, regOdo, cellData, domOdo] using (h1 h).symm
    | some u => simpa only [bridgeE, h, regOdo, domOdo] using (ht u h).symm

/-- The alternate registers used by the L-correction agree with the alternate tile state. -/
theorem alternate_regs (w : Word) :
    (regOdo cellData (fun u => domOdo (altOddT u)) (fun u => domOdo (altEvenT u)) (regsAt w).1 true).dom =
      (SurgicalAltTiles.altRegs paperAltBaseTiles w).1 ∧
    (regOdo cellData (fun u => domOdo (altOddT u)) (fun u => domOdo (altEvenT u)) (regsAt w).2 false).dom =
      (SurgicalAltTiles.altRegs paperAltBaseTiles w).2 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton v d ih =>
    rw [WeakStepPaper.regsAt_snoc, AltRotStep.altRegs_snoc]
    cases d
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, ih.2⟩
    · exact ⟨ih.1, rfl⟩

private theorem even_rel_eq (pre : Word) (k : ℕ) (odd plus elong : Bool) :
    evenLRel pre k odd plus elong =
      LCorrections.evenLCorrection k elong (!pre.isEmpty && pre.all (fun d => decide (d = Digit.two)))
        (stateAt pre).tOdd (stateAt pre).tEven (SurgicalAltTiles.altRegs paperAltBaseTiles pre).1
        (SiteStrings.baseSites Letter.q true).toFinset (parentsAt pre).odd (parentsAt pre).even odd plus
        (decide (pre.getLast? = some Digit.two)) := by
  obtain ⟨hP, hQ⟩ := standard_regs pre
  have hH : headE pre = (SurgicalAltTiles.altRegs paperAltBaseTiles pre).1 := (alternate_regs pre).1
  obtain ⟨h1, h2, h3, h4⟩ := evenKCoeff_spec odd plus (decide (pre.getLast? = some Digit.two))
    (parentsAt pre).odd (parentsAt pre).even
  change altOff pre _ = _ at h1 h2 h3 h4
  unfold evenLRel LCorrections.evenLCorrection
  simp only [hP, hQ, hH, altOff_add, altOff_smul, h1, h2, h3, h4, LCorrections.shiftCells]
  cases (!pre.isEmpty && pre.all (fun d => decide (d = Digit.two))) <;>
    cases (!odd && !plus) <;> simp [tileShape, SiteStrings.baseSites, Finset.union_assoc]

/-- The placed even L-pieces have exactly the cells of the vector-defined correction. -/
theorem even_l_cells_eq_even_cell (w : Word) (plus elong : Bool) :
    evenLCells w plus elong = evenCell paperAltBaseTiles evenLInitOff elong w plus := by
  have hW : W1Odd w = W1Odd (stripTrailing Digit.three w) := by
    conv_lhs => rw [← JointRot.strip_append_replicate Digit.three w]
    exact JointRot.W1Odd_append_replicate _ _ _ (by decide)
  rw [CorrectedCellsColumn.even_column, even_rel_eq]
  unfold evenCell
  rw [hW]
  rfl

end FLatticePaper.Tiles.EvenLCorrectionCells
