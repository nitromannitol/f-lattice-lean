import FLatticePaper.Tiles.LOppAltZeroOneAssembly
import FLatticePaper.Tiles.LOppAltZeroEntryTwoCorrected
import FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedCalibration
import FLatticePaper.Tiles.CorrectedCompatFinal

/-! # The alternate opposite comparison for the paper data

The two phases of the nonbase exit by one give the shared physical
comparison used by the signed zero-run assembly.
-/

namespace FLatticePaper.Tiles.LOppAltZeroPaper

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly TileCompatInputs CorrectedHeadHeights
open LOppAltZeroStemHeadFrame LOppAltZeroEntryTwoContact

/-- Both phases use the actual row and entry-two schedules with one
comparison constant on their intersections with the correction. -/
theorem nonbase_one_comparison (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := physicalRow f v
    let R := physicalEntryTwo f v
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ,
        (∀ z ∈ Q.placed,
          (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed ∨ z ∈ (H 1).placed) →
            pieceVal L z - pieceVal P z = C) ∧
        ∀ z ∈ (H 1).placed, z ∈ R.placed → pieceVal L z - pieceVal P z = C := by
  cases hp : W1Odd v
  · obtain ⟨he2, he4, heL, heP, _, _, C, _, _, _, _, _, _, _, hrow, _, hhead⟩ :=
      LOppAltZeroEntryTwoReflectedCalibration.reflected_same_constant D hS hA hB hAnc hlS f v hv hg hp
    exact ⟨he2, he4, heL, heP, C, hrow, hhead⟩
  · exact LOppAltZeroEntryTwoCorrected.direct_entry_two_comparison D hS hA hB hAnc hlS f v hv hg hp

/-- The nonbase exit by one has the positive opposite pair compatibility. -/
theorem nonbase_one_positive_pair (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    PairCompat (aEP D f ((v ++ [Digit.one]) ++ [Digit.three])) 0 2 := by
  obtain ⟨_, _, heL, heP, C, hrow, hhead⟩ :=
    nonbase_one_comparison D hS hA hB hAnc hlS f v hv hg
  exact LOppAltZeroOneAssembly.positive_pair_of_comparison D hS hB f v hv hg
    ⟨heL, heP, C, hrow, hhead⟩

/-- The zero-run alternate opposite comparison holds in both signs. -/
theorem alt_opp_zero_input (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) :
    CorrectedLQAltAll.AltOppZeroInput D :=
  LOppAltZeroOneAssembly.zero_of_nonbase_one D hS hA hB hAnc hlS
    (fun f v hv hg => nonbase_one_positive_pair D hS hA hB hAnc hlS f v hv hg)

/-- The corrected compatibility input holds for the paper data. -/
theorem corrected_compat_input_paper :
    CorrectedCompatInput JointFamilyPaper.paperJointData :=
  CorrectedCompatFinal.correctedCompatInput_paper
    (alt_opp_zero_input JointFamilyPaper.paperJointData JointFamilyPaper.paper_S
      JointFamilyPaper.paper_altBase JointFamilyPaper.paper_altBdry
      JointFamilyPaper.paper_anc JointFamilyPaper.paper_lSides)

end FLatticePaper.Tiles.LOppAltZeroPaper
