import FLatticePaper.Tiles.AltParentLowerContact
import FLatticePaper.Tiles.MixedOrientedCoverage
import FLatticePaper.Tiles.CorrectedAlternateFirstExits

/-! The complete lower even-grandparent comparison at every non-base two exit. -/

namespace FLatticePaper.Tiles.AltParentLower

open FLatticePaper.Farey FLatticePaper.Tiles Standard JointFamily JointInduction TileCompatInputs

/-- The head against the first positive even copy, over the given family on shorter words. -/
theorem at_two_exit (D : JointData) (hS : D.S=WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (v++[Digit.two]).length) (hn : ¬ IsBase v) :
    let w := v++[Digit.two]
    PairCompat (tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
      (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w) 6 0 :=
  AltParentLowerContact.two_exit D hS hB f v hg hn
    (CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first MixedOrientedCoverage.mixed v hn false)

end FLatticePaper.Tiles.AltParentLower
