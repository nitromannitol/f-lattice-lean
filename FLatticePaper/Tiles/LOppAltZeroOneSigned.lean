import FLatticePaper.Tiles.LOppAltZeroOneEmptyPositive
import FLatticePaper.Tiles.LOppAltZeroOneTwosPositive
import FLatticePaper.Tiles.LOppAltZeroOneThreesPositive
import FLatticePaper.Tiles.LOppAltZeroSigned

/-! # The signed alternate opposite pair after a one

The physical half-turn transports the positive comparison to the negative
comparison at the corresponding entries of the alternate decomposition.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneSigned

open FLatticePaper.Farey FLatticePaper.Tiles Standard
open JointFamily JointInduction SurgicalWeak TileStepAssembly TileCompatInputs

set_option maxHeartbeats 400000 in
/-- A positive alternate opposite comparison after a one gives both signs. -/
theorem signed_of_positive (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f ((v ++ [Digit.one]) ++ [Digit.three]).length)
    (hplus : PairCompat (aEP D f ((v ++ [Digit.one]) ++ [Digit.three])) 0 2)
    (plus : Bool) :
    PairCompat (aEP D f ((v ++ [Digit.one]) ++ [Digit.three]))
      (if plus then 0 else 3) (if plus then 2 else 1) := by
  let u := v ++ [Digit.one]
  have hn : ¬ IsBase (u ++ [Digit.three]) := by
    rintro (he | hthree | htwo)
    · simp [u] at he
    · exact (by decide : Digit.one ≠ Digit.three) (hthree Digit.one (by simp [u]))
    · exact (by decide : Digit.one ≠ Digit.two) (htwo Digit.one (by simp [u]))
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  exact LOppAltZeroSigned.signed_of_positive D hS hA f u hg hn hdef (by simp [u]) hplus plus

set_option maxHeartbeats 400000 in
/-- Both signed opposite comparisons after a base predecessor and one. -/
theorem base_signed_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : Standard.IsBase v)
    (hg : GoodBelow D f ((v ++ [Digit.one]) ++ [Digit.three]).length) (plus : Bool) :
    PairCompat (aEP D f ((v ++ [Digit.one]) ++ [Digit.three]))
      (if plus then 0 else 3) (if plus then 2 else 1) := by
  apply signed_of_positive D hS hA f v hg
  rcases CorrectedTriple.base_cases v hv with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · cases j with
    | zero => simpa using LOppAltZeroOneEmptyPositive.positive_pair D hS hA hB f hg
    | succ j =>
      simpa using LOppAltZeroOneTwosPositive.positive_pair D hS hA hB f j hg
  · exact LOppAltZeroOneThreesPositive.positive_pair D hS hA hB f j hg

end FLatticePaper.Tiles.LOppAltZeroOneSigned
