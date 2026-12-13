import FLatticePaper.Tiles.CorrectedCompatLQ
import FLatticePaper.Tiles.CorrectedCompatBase
import FLatticePaper.Tiles.CorrectedLQAltAll
import FLatticePaper.Tiles.CorrectedLQAll
import FLatticePaper.Tiles.CorrectedLQAdjSideStdAssembly
import FLatticePaper.Tiles.CorrectedLQAdjSideAltAssembly
import FLatticePaper.Tiles.CorrectedLQOppStdAssembly
import FLatticePaper.Tiles.CorrectedLQOppStd2Assembly
import FLatticePaper.Tiles.CorrectedLQOppTwoInput
import FLatticePaper.Tiles.LOppPureTwoFam
import FLatticePaper.Tiles.LAdjacencyPaper
import FLatticePaper.Tiles.LStepBasePrefix
import FLatticePaper.Tiles.JointFamilyPaper

/-! # Compatibility of corrected decompositions

The standard and alternate Q comparisons and the two L-correction
comparisons give the corrected compatibility input, subject to the zero-run
alternate opposite comparison.
-/

namespace FLatticePaper.Tiles.CorrectedCompatFinal

open FLatticePaper.Farey FLatticePaper.Tiles Standard JointFamily
open JointInduction TileStepAssembly TileCompatInputs

/-- The long L entries of a corrected even alternate decomposition are
compatible in both orders. -/
theorem long_l_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (u : Word) (hg : GoodBelow D f (u ++ [Digit.three]).length)
    (hn : ¬ IsBase (u ++ [Digit.three])) :
    PairCompat (aEP D f (u ++ [Digit.three])) 0 3 ∧
      PairCompat (aEP D f (u ++ [Digit.three])) 3 0 := by
  have hchild : CorrectedAfterThree (u ++ [Digit.three]) := ⟨hn, by simp⟩
  obtain ⟨w, one, hpre⟩ := CorrectedCompatAssembly.exit_split u hchild
  by_cases hb : IsBase w
  · have h := CorrectedCompatBase.lPairBaseInput_paper D hS hB hA f u w one true hpre hb hg
    simpa [CorrectedCompatAssembly.cps, CorrectedCompatAssembly.posIdx,
      CorrectedCompatAssembly.negIdx] using h
  · exact CorrectedRegularHeads.L_pair D hS hB f u w one true hpre hb hg

/-- The corrected L/Q comparisons follow from the zero-run alternate
opposite comparison and the paper data. -/
theorem correctedLQInput_of_zero (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (hzero : CorrectedLQAltAll.AltOppZeroInput D) :
    CorrectedLQ.CorrectedLQInput D := by
  have htwo : CorrectedLQOddAll.OppTwoInput D :=
    CorrectedLQOppTwoInput.opp_two_input D hS hA hB hlS
  have hfam : CorrectedLQOddAll.OppFamInput D := LOppPureTwoFam.opp_fam D hS hA hB
  have halt : CorrectedLQAll.AltOppInput D := by
    intro f w hg hc
    refine CorrectedLQAltAll.alt_opp D hS hA hB hlS CorrectedLQOppAlt.opp_outside
      CorrectedLQHeadContact.opp_tie CorrectedLQOppStdAssembly.opp_sub_std
      CorrectedLQOppStd2Assembly.opp_sub_std2 htwo hfam
      CorrectedLQAdjSideAltAssembly.adj_side_alt CorrectedLQAdjSideAlt.adj_side_alt_fam
      CorrectedLQLastHeadSub.last_head_sub hzero ?_ f w hg hc
    intro f' u hg' hn' _
    exact long_l_pair D hS hA hB f' u hg' hn'
  exact CorrectedLQAll.correctedLQInput_of D hS hA hB hlS
    CorrectedLQAdjSideStdAssembly.adj_side_std CorrectedLQAdjSideAltAssembly.adj_side_alt
    CorrectedLQAdjSideAlt.adj_side_alt_fam CorrectedLQLastHeadSub.last_head_sub
    CorrectedLQOppStdAssembly.opp_sub_std CorrectedLQOppStd2Assembly.opp_sub_std2
    htwo hfam halt

/-- The corrected compatibility input follows from the zero-run alternate
opposite comparison and the paper data. -/
theorem correctedCompatInput_of_zero (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (hzero : CorrectedLQAltAll.AltOppZeroInput D) :
    CorrectedCompatInput D := by
  apply CorrectedCompatAssembly.correctedCompatInput_paper D hS hA hB
    (LAdjacencyPaper.lAdjacencyInput D) (LStepBasePrefix.basePrefixAgree_paper D hS hA)
    (CorrectedCompatBase.lPairBaseInput_paper D)
  exact CorrectedCompatLQ.lQCompatInput_of D (correctedLQInput_of_zero D hS hA hB hlS hzero)

/-- For the concrete paper data, the only remaining input is the zero-run
alternate opposite comparison. -/
theorem correctedCompatInput_paper
    (hzero : CorrectedLQAltAll.AltOppZeroInput JointFamilyPaper.paperJointData) :
    CorrectedCompatInput JointFamilyPaper.paperJointData :=
  correctedCompatInput_of_zero JointFamilyPaper.paperJointData JointFamilyPaper.paper_S
    JointFamilyPaper.paper_altBase JointFamilyPaper.paper_altBdry JointFamilyPaper.paper_lSides hzero

end FLatticePaper.Tiles.CorrectedCompatFinal
