import FLatticePaper.Tiles.LOppAltZeroTwoPureTwos

/-! # The exit-two alternate opposite branch

The nonbase and pure-two predecessors leave only the nonempty pure-three
predecessor family.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoDispatch

open FLatticePaper.Farey FLatticePaper.Tiles
open JointFamily JointInduction TileStepAssembly TileCompatInputs

/-- The signed exit-two branch follows from the positive comparisons after
nonempty pure-three predecessors. -/
theorem exit_two_of_threes_positive (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice)
    (hthree : ∀ j : ℕ,
      GoodBelow D f ((List.replicate (j + 1) Digit.three ++ [Digit.two]) ++ [Digit.three]).length →
      PairCompat (aEP D f ((List.replicate (j + 1) Digit.three ++ [Digit.two]) ++ [Digit.three])) 0 2)
    (u : Word) (hg : GoodBelow D f (u ++ [Digit.three]).length)
    (hlast : u.getLast? = some Digit.two) (plus : Bool) :
    PairCompat (aEP D f (u ++ [Digit.three]))
      (if plus then 0 else 3) (if plus then 2 else 1) := by
  exact LOppAltZeroTwoSigned.exit_two_of_base_positive D hS hA hB hAnc hlS f
    (fun j hj => LOppAltZeroTwoPureTwos.positive_pair D hS hA hB hlS f j hj) hthree u hg hlast plus

end FLatticePaper.Tiles.LOppAltZeroTwoDispatch
