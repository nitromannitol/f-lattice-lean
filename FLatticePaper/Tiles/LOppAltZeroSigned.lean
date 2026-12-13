import FLatticePaper.Tiles.CorrectedLQOppFamK0Glue
import FLatticePaper.Tiles.TileHalfTurnLRot

/-! # The signs of the alternate zero-run opposite pair

A half turn transports the positive elongated L comparison to the negative
entry and its opposite standard copy. -/

namespace FLatticePaper.Tiles.LOppAltZeroSigned

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly TileCompatInputs LCorrecProps CorrectedHeadColumn CorrectedHeadHeights

/-- Under the zero-run guards, the positive opposite pair implies the
negative opposite pair. -/
theorem negative_of_positive (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (u : Word)
    (hg : GoodBelow D f (u ++ [Digit.three]).length)
    (hn : ¬ IsBase (u ++ [Digit.three])) (hdef : EvenLDefined u)
    (_h3 : u.getLast? ≠ some Digit.three)
    (hp : PairCompat (aEP D f (u ++ [Digit.three])) 0 2) :
    PairCompat (aEP D f (u ++ [Digit.three])) 3 1 := by
  let w : Word := u ++ [Digit.three]
  change PairCompat (aEP D f w) 3 1
  have hu : u.length < w.length := by simp [w]
  have hgU : GoodBelow D f (u.length + 1) := by
    simpa [w, List.length_append] using hg
  have hr2 : (regsAt w).2 = some u := ConnectedAltL.regs_snoc_three u
  obtain ⟨⟨v, hr1⟩, -⟩ := JointRot.regs_some w hn
  have hr : regsAt w = (some v, some u) := Prod.ext hr1 hr2
  have hv : v.length < w.length := regsAt_lt w v (Or.inl hr1)
  have hparent : (parentsAt w).even = (parentsAt u).current .even :=
    (WeakStepAssembly.regsAt_parents w).2 u hr2
  have hcross := TileHalfTurnLRot.lHalfTurn_even_rot D f u hgU hdef false true
  simp only [Bool.not_false] at hcross
  rw [← hparent] at hcross
  have hraw := TileHalfTurnInput.raw_reg_even D hS hA f w.length hg w u hr2 hu
  obtain ⟨hLminus, hQplus⟩ := CorrectedLQ.aEP_entries D f u v hr hv false
  obtain ⟨hLplus, hQminus⟩ := CorrectedLQ.aEP_entries D f u v hr hv true
  simp only [Bool.false_eq_true, if_false] at hLminus hQplus
  simp only [if_true] at hLplus hQminus
  apply CorrectedLQOppFamK0Glue.pairCompat_of_halfturn (aEP D f w) 3 1 0 2
    _ _ _ _ (altD w false) (altE w) hLminus hQminus hLplus hQplus
  · exact TileHalfTurnCorr.cross_pair _ _ _ _ hcross _ _ _ _ _ _
      (TileHalfTurnAlt.flip_off (TileHalfTurnAlt.offE_03 w))
      ((add_comm _ _).trans (TileHalfTurnAlt.affE_03 w))
  · exact TileHalfTurnGlue.std_pair _ _ _ hraw _ _ _ _ _ _
      (TileHalfTurnAlt.offE_12 w) (TileHalfTurnAlt.affE_12 w)
  · exact hp

/-- A positive opposite comparison supplies either sign under the original
zero-run guards. -/
theorem signed_of_positive (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (u : Word)
    (hg : GoodBelow D f (u ++ [Digit.three]).length)
    (hn : ¬ IsBase (u ++ [Digit.three])) (hdef : EvenLDefined u)
    (h3 : u.getLast? ≠ some Digit.three)
    (hp : PairCompat (aEP D f (u ++ [Digit.three])) 0 2) (plus : Bool) :
    PairCompat (aEP D f (u ++ [Digit.three])) (if plus then 0 else 3) (if plus then 2 else 1) := by
  cases plus
  · exact negative_of_positive D hS hA f u hg hn hdef h3 hp
  · exact hp

end FLatticePaper.Tiles.LOppAltZeroSigned
