import FLatticePaper.Tiles.JointInduction
import FLatticePaper.Tiles.SwapWeakStepPaper
import FLatticePaper.Tiles.ConnectedL
import FLatticePaper.Tiles.WeakAltStepPaper
import FLatticePaper.Tiles.AltCorrectedRespects
import FLatticePaper.Tiles.TileStepAssembly
import FLatticePaper.Tiles.UncorrectedPieces
import FLatticePaper.Tiles.StdPairCompatPaper
import FLatticePaper.Tiles.CorrectedDomainsFamily
import FLatticePaper.Tiles.CorrectedLatticePaper
import FLatticePaper.Tiles.TileHalfTurnLRot
import FLatticePaper.Tiles.AltLatticeInputPaper
import FLatticePaper.Tiles.BaseWeakAltInputPaper
import FLatticePaper.Tiles.AltShiftFamily
import FLatticePaper.Tiles.AltGlueRespectsPaper
import FLatticePaper.Tiles.TileWalkZeroPaper
import FLatticePaper.Tiles.LStepAssembly
import FLatticePaper.Tiles.LSidesOddAssembly
import FLatticePaper.Tiles.LSidesEvenAssembly
import FLatticePaper.Tiles.LSidesEvenVDR
import FLatticePaper.Tiles.BaseAltLeft
import FLatticePaper.Tiles.DoubleLeftBaseInput
import FLatticePaper.Tiles.AltParentCompatGeneral
import FLatticePaper.Tiles.LPiecesAgreeAssembly
import FLatticePaper.Tiles.CorrectedRespectsAlt
import FLatticePaper.Tiles.LStepBasePrefix
import FLatticePaper.Tiles.TileOdometerNormalization
import FLatticePaper.Tiles.OddBasePrefixPlus
import FLatticePaper.Tiles.OddBasePrefixMinus
import FLatticePaper.Tiles.AltOriginPiece

/-! # The joint family of the text (`lemma:tile-odometer-existence`)

The data of the text are the weak data `WeakStepPaper.paperS`, the printed alternate tiles over the base alternates
`PaperAltBase.paperAltBaseTiles`, the base alternate odometers `SurgicalAlt.PaperAltBaseCond`, the anchors `c(T̂) = 0` and the
sides `paperLSides` of the L-corrections (`paperJointData`). For these data the five steps of the joint induction
(`JointInduction.joint_family_exists`) are assembled from the proved inputs, and a joint family of weak, alternate, tile and
L-corrected odometers exists (`joint_family_paper`), given the compatibility of the copies with the L-corrections at the
corrected children (`TileCompatInputs.CorrectedCompatInput`). The L-correction pieces agree by `lPiecesAgreeInput_paper`.
The corrected tile odometers respect the strings of their children by `CorrectedRespectsAlt.correctedRespects_paper`. -/

namespace FLatticePaper.Tiles.JointFamilyPaper

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)

/-! ### The data of the text -/

/-- **The joint data of the text.** The alternate boundary tile of an absent register is empty; no statement reads it. -/
def paperJointData : JointData where
  S := WeakStepPaper.paperS
  altBdry := fun ow b => match ow with
    | some w => if b then SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w
        else SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w
    | none => ∅
  altBase := SurgicalAlt.PaperAltBaseCond
  anc := ⟨fun _ _ => 0⟩
  lSides := paperLSides

theorem paper_S : paperJointData.S = WeakStepPaper.paperS := rfl

theorem paper_altBase : paperJointData.altBase = SurgicalAlt.PaperAltBaseCond := rfl

theorem paper_altBdry : PaperAltBdry paperJointData := fun _ => ⟨rfl, rfl⟩

theorem paper_anc : PaperAltAnc paperJointData := fun _ => ⟨rfl, rfl⟩

theorem paper_lSides : paperJointData.lSides = paperLSides := rfl

/-! ### The sides of the L-corrections -/

/-- **The vertical sides of the elongated even L-corrections in the double case** `2^{j+1} 3^k` (`EvenLVertDoubleInput`), from
the left strings of the base words (`BaseAltLeft.baseAltLeftInput`, `DoubleLeftBaseInput.double_left_base_input`). -/
theorem evenLVertDouble_paper (D : JointData) : LSidesEvenAssembly.EvenLVertDoubleInput D :=
  fun hS hA hAB hAnc hlS f j k hgood _ _ _ _ _ _ _ _ hW hT hTP κp κm hagp hagm =>
    ⟨LSidesEvenVD.evenL_left_double BaseAltLeft.baseAltLeftInput DoubleLeftBaseInput.double_left_base_input D hS hA hAB
        hAnc hlS f j k hgood _ _ _ _ _ _ _ _ hW hT κp hagp,
      LSidesEvenVDR.evenL_right_double BaseAltLeft.baseAltLeftInput DoubleLeftBaseInput.double_left_base_input D hS hA
        hAB hAnc hlS f j k hgood _ _ _ _ _ _ _ _ hW hT hTP κp κm hagp hagm⟩

/-- **The sides of the L-corrections** (`LSidesInput`), the odd conjunct `LSidesOddAssembly.oddLSides` and the even conjunct
`LSidesEvenAssembly.evenLSides`. -/
theorem lSidesInput_paper (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D)
    (hlS : D.lSides = paperLSides) (hag : LStepAssembly.LPiecesAgreeInput D) : LStepAssembly.LSidesInput D :=
  fun f w wo we wao wae tod tev aod aev hgood hW hWA hT hTP plus elong κ =>
    ⟨fun hd hg => LSidesOddAssembly.oddLSides D hS hA hAB hAnc hlS hag f w wo we wao wae tod tev aod aev hgood hW hWA hT
        hTP plus elong κ hd hg,
      fun hd hg => LSidesEvenAssembly.evenLSides D hS hA hAB hAnc hlS hag BaseAltLeft.baseAltLeftInput
        (evenLVertDouble_paper D) f w wo we wao wae tod tev aod aev hgood hW hWA hT hTP plus elong κ hd hg⟩

/-- The L-correction pieces agree for both parities, signs and lengths, including every base prefix. -/
theorem lPiecesAgreeInput_paper (D : JointData) : LStepAssembly.LPiecesAgreeInput D := by
  apply LPiecesAgreeAssembly.lPiecesAgree_of
  intro plus elong
  refine ⟨?_, fun hS hA _ => LStepBasePrefix.evenBasePrefix_paper D hS hA plus elong⟩
  cases plus
  · exact OddBasePrefixMinus.odd_base_prefix_agree_minus D elong
  · exact OddBasePrefixPlus.odd_base_prefix_agree_plus D elong

/-- The L-correction step of the joint induction for the printed data. -/
theorem lStepInput_paper (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D)
    (hlS : D.lSides = paperLSides) : JointInduction.LStepInput D :=
  let hag := lPiecesAgreeInput_paper D
  LStepAssembly.lStep_of_inputs D hS hA hAB hag (lSidesInput_paper D hS hA hAB hAnc hlS hag)

/-! ### The joint family -/

/-- The paper joint induction carries an additional property of its chosen weak odometers. -/
theorem joint_family_paper_with (P : Word → PartialOdometer → PartialOdometer → Prop)
    (hW : JointInduction.WeakStepInputWith paperJointData P)
    (hcc : TileCompatInputs.CorrectedCompatInput paperJointData) :
    ∃ f : Word → JSlice, IsJointFamily paperJointData f ∧ ∀ w, P w (f w).wOdd (f w).wEven := by
  let D := paperJointData
  have hS : D.S = WeakStepPaper.paperS := paper_S
  have hA : D.altBase = SurgicalAlt.PaperAltBaseCond := paper_altBase
  have hAB : PaperAltBdry D := paper_altBdry
  have hAnc : PaperAltAnc D := paper_anc
  have hlS : D.lSides = paperLSides := paper_lSides
  have hres : TileStepAssembly.CorrectedRespectsInput D := CorrectedRespectsAlt.correctedRespects_paper D hS hA hAnc hlS
  have hWA : JointInduction.WeakAltStepInput D :=
    WeakAltStepPaper.weakAltStep_paper D hS hA hAB hAnc hlS (BaseWeakAltInputPaper.baseWeakAltInput_paper D)
      (AltParentCompatGeneral.altParentCompatInput D hS hA hAB hlS) (AltShiftFamily.altShiftCompatInput_paper D)
      (AltGlueRespectsPaper.altGlueRespectsInput_paper D)
      (AltCorrectedRespects.altCorrectedWeakInput_paper D)
  have hT : JointInduction.TileStepInput D :=
    TileStepAssembly.tileStep_paper D hS hA hAB hlS (UncorrectedPieces.uncorrectedPiecesInput D) hcc
      (StdPairCompatPaper.stdPairCompat_paper D hS hA) (TileWalkZeroPaper.tileWalkZero_paper_full D hS hA hlS hAB hcc)
      (CorrectedDomainsFamily.correctedDomainInput_paper D hS hAB) hres (CorrectedLatticePaper.correctedLattice_paper D hS)
      (TileHalfTurnLRot.halfTurnInput_paper_full D hS hA hlS) (AltLatticeInputPaper.altLatticeInput_paper D hS hA hAB hlS)
  have hL : JointInduction.LStepInput D := lStepInput_paper D hS hA hAB hAnc hlS
  have hR : JointInduction.RotStepInput D := ConnectedL.rotStepInput_paper_full D hS hA hlS
  exact JointInduction.joint_family_exists_with D P hAB hW hWA hT hL hR

/-- **The joint family of the text exists** (`lemma:tile-odometer-existence`, Sections 7 and 8 as one induction over the word):
for the data of the text there is a family of weak, alternate, tile and L-corrected odometers at every word, with the
properties of the joint induction. The weak, weak alternate, L-correction and rotation steps hold for the data of the text.
The tile step takes `CorrectedCompatInput`. -/
theorem joint_family_paper (hcc : TileCompatInputs.CorrectedCompatInput paperJointData) :
    ∃ f : Word → JSlice, IsJointFamily paperJointData f := by
  have hW : JointInduction.WeakStepInputWith paperJointData (fun _ _ _ => True) := by
    intro f w hgood
    obtain ⟨wo, we, hp, hq⟩ :=
      SwapWeakStepPaper.weakStepInput_paper paperJointData paper_S paper_altBase f w hgood
    exact ⟨wo, we, hp, hq, True.intro⟩
  obtain ⟨f, hf, -⟩ := joint_family_paper_with (fun _ _ _ => True) hW hcc
  exact ⟨f, hf⟩

/-! ### The statements of `lemma:tile-odometer-existence` at every word -/

/-- The joint family satisfying the tile odometer clauses at every word `w`.
The joint-family predicate carries the recursive decompositions. The tile odometers live on the tiles of the children,
the standard ones respect their strings, and lattice adjacent alternate odometers are compatible. The translation,
half-turn and rotation identities all use the normalization at the origin. For the recursive alternate decompositions,
the normalization agrees with the entire zero-affine subtile at the origin. -/
theorem tile_odometers_paper (hcc : TileCompatInputs.CorrectedCompatInput paperJointData) :
    ∃ f : Word → JSlice, IsJointFamily paperJointData f ∧ ∀ w : Word,
      ((f w).tOdd.dom = Standard.oddTile w ∧
        (f w).tEven.dom = Standard.evenTile w ∧
        (f w).aOdd.dom = SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w ∧
        (f w).aEven.dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) ∧
      SurgicalWeak.RespectsAnchored (f w).tOdd.dom (hWordOf w false) (vWordOf w false) (f w).tOdd.val ∧
      SurgicalWeak.RespectsAnchored (f w).tEven.dom (hWordOf w true) (vWordOf w true) (f w).tEven.val ∧
      AltLatticeSelfCompat w (f w).aOdd (f w).aEven ∧
      TileOdometerNormalization.Identities f w ∧
      (¬ Standard.IsBase w →
        AltOriginPiece.HasOriginPiece (f w).aOdd
          (tileAltOddPieces paperJointData.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
            (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w) ∧
        AltOriginPiece.HasOriginPiece (f w).aEven
          (tileAltEvenPieces paperJointData.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
            (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w)) := by
  obtain ⟨f, hf⟩ := joint_family_paper hcc
  refine ⟨f, hf, fun w => ?_⟩
  obtain ⟨⟨-, -, hT, -⟩, -, -, -, -, hAL⟩ := hf w
  obtain ⟨-, -, -, -, hRo, hRe, -, -, hdo, hde, hdao, hdae⟩ := hT
  exact ⟨⟨hdo, hde, hdao.trans (paper_altBdry w).1, hdae.trans (paper_altBdry w).2⟩, hRo, hRe, hAL,
    TileOdometerNormalization.identities_of_family paperJointData paper_S paper_altBase f hf w,
    AltOriginPiece.alt_origin_pieces_of_family paperJointData paper_S paper_altBase f hf w⟩

end FLatticePaper.Tiles.JointFamilyPaper
