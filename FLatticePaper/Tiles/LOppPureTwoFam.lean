import FLatticePaper.Tiles.CorrectedLQOppFamK0Minus
import FLatticePaper.Tiles.LOppPureTwoFamReduction

/-! # Standard opposite compatibility for pure-two prefixes -/

namespace FLatticePaper.Tiles.LOppPureTwoFam

open JointFamily

/-- The standard opposite comparison after a nonempty pure-two prefix and any run of threes. -/
theorem opp_fam (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D) :
    CorrectedLQOddAll.OppFamInput D := by
  apply LOppPureTwoFamReduction.opp_fam_of_zero_case D hS hA hB
  intro f m hg plus
  have hg' : JointInduction.GoodBelow D f (HeadQPieces.hqWord (m + 1)).length := by
    simpa only [LOppPureTwoGeometry.word, LBaseHeads.twos, List.replicate_zero, List.append_nil,
      HeadQPieces.hqWord] using hg
  simpa only [LOppPureTwoGeometry.word, LBaseHeads.twos, List.replicate_zero, List.append_nil,
    HeadQPieces.hqWord] using CorrectedLQOppFamK0Minus.opp_k0 D hS hA f m hg' plus

end FLatticePaper.Tiles.LOppPureTwoFam
