import FLatticePaper.Tiles.LOppAltZeroTwoThreePositive
import FLatticePaper.Tiles.LOppAltZeroTwoDispatch

/-! # Both signs of the alternate opposite pair after a two

The nonbase, pure-two, and nonempty pure-three predecessors cover the
exit-two branch of the alternate opposite comparison.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoAll

open FLatticePaper.Farey FLatticePaper.Tiles
open JointFamily JointInduction TileStepAssembly TileCompatInputs

/-- Both signed comparisons after a nonempty run of threes and a two. -/
theorem pure_threes_signed (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.two]) ++ [Digit.three]).length)
    (plus : Bool) :
    PairCompat (aEP D f ((List.replicate (m + 1) Digit.three ++ [Digit.two]) ++ [Digit.three]))
      (if plus then 0 else 3) (if plus then 2 else 1) :=
  LOppAltZeroTwoSigned.signed_after_two D hS hA f (List.replicate (m + 1) Digit.three) hg
    (LOppAltZeroTwoThreePositive.positive_pair D hS hA hB hlS f m hg) plus

/-- The signed exit-two branch for every predecessor. -/
theorem exit_two (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (u : Word) (hg : GoodBelow D f (u ++ [Digit.three]).length)
    (hlast : u.getLast? = some Digit.two) (plus : Bool) :
    PairCompat (aEP D f (u ++ [Digit.three]))
      (if plus then 0 else 3) (if plus then 2 else 1) :=
  LOppAltZeroTwoDispatch.exit_two_of_threes_positive D hS hA hB hAnc hlS f
    (fun m hm => LOppAltZeroTwoThreePositive.positive_pair D hS hA hB hlS f m hm)
    u hg hlast plus

end FLatticePaper.Tiles.LOppAltZeroTwoAll
