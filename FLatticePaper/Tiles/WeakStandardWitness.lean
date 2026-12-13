import FLatticePaper.Tiles.SwapWeakStepPaper
import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.WeakCorrectedLatticeV1
import FLatticePaper.Tiles.WeakCorrectedCornersOdd
import FLatticePaper.Tiles.WeakCorrectedCornersEven
import FLatticePaper.Tiles.WeakCorrectedLatticeV2
import FLatticePaper.Tiles.WeakEvenSideFields
import FLatticePaper.Tiles.WeakCorrectedEvenV2

/-! # Weak standard properties for the paper joint family -/

namespace FLatticePaper.Tiles.WeakStandardWitness

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase oddTile evenTile)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.SurgicalWeak (regsAt RespectsAnchored)
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.WeakStepAssembly FLatticePaper.Tiles.JointFamilyPaper

/-- The corner-affine identities and both lattice compatibilities of the actual weak pair. -/
def WeakStandardProperties (w : Word) (wo we : PartialOdometer) : Prop :=
  let p := fracOdd w
  let q := fracEven w
  let co := cornerTiles (hWordOf w false) (vWordOf w false) 0
  let ce := cornerTiles (hWordOf w true) (vWordOf w true) 0
  (tileAffine wo.val co.2.1 - tileAffine wo.val co.1 = 0 ∧
    tileAffine wo.val co.2.2.1 - tileAffine wo.val co.2.2.2 = ((-1 : ℚ), (0 : ℚ)) ∧
    tileAffine wo.val co.2.2.1 - tileAffine wo.val co.2.1 = ((p.num : ℚ) - 1, 1 - (p.den : ℚ))) ∧
  (tileAffine we.val ce.2.1 - tileAffine we.val ce.1 = 0 ∧
    tileAffine we.val ce.2.2.1 - tileAffine we.val ce.2.2.2 = ((-1 : ℚ), (0 : ℚ)) ∧
    tileAffine we.val ce.2.2.1 - tileAffine we.val ce.2.1 = ((q.num : ℚ) - 1, 1 - (q.den : ℚ))) ∧
  WeakProps w wo we

/-- The odd corner identities follow from anchored respect. -/
theorem odd_corners_of_respects (w : Word) (o : PartialOdometer)
    (hr : RespectsAnchored o.dom (hWordOf w false) (vWordOf w false) o.val) :
    CornerAffineStatement (hWordOf w false) (vWordOf w false) (fracOdd w).num (fracOdd w).den o.val := by
  have h12 := corner_affine_12 (hWordOf w false) (vWordOf w false) o.val
    (hWordOf_head_last w false).1 (hWordOf_head_last w false).2 hr.2.1 hr.2.2.1
  have h3 := corner_3_family_of w o.dom o.val hr
  exact ⟨h12.1, h12.2, h3⟩

/-- The even corner identities follow from anchored respect. -/
theorem even_corners_of_respects (w : Word) (o : PartialOdometer)
    (hr : RespectsAnchored o.dom (hWordOf w true) (vWordOf w true) o.val) :
    CornerAffineStatement (hWordOf w true) (vWordOf w true) (fracEven w).num (fracEven w).den o.val := by
  have h12 := corner_affine_12 (hWordOf w true) (vWordOf w true) o.val
    (hWordOf_head_last w true).1 (hWordOf_head_last w true).2 hr.2.1 hr.2.2.1
  have h3 := corner_3_family_even_of w o.dom o.val hr
  exact ⟨h12.1, h12.2, h3⟩

/-- Base weak odometers with anchored respect and both lattice compatibilities satisfy the witness property. -/
theorem properties_of_respects (w : Word) (wo we : PartialOdometer)
    (hro : RespectsAnchored wo.dom (hWordOf w false) (vWordOf w false) wo.val)
    (hre : RespectsAnchored we.dom (hWordOf w true) (vWordOf w true) we.val)
    (hwp : WeakProps w wo we) : WeakStandardProperties w wo we := by
  change CornerAffineStatement (hWordOf w false) (vWordOf w false) (fracOdd w).num (fracOdd w).den wo.val ∧
    CornerAffineStatement (hWordOf w true) (vWordOf w true) (fracEven w).num (fracEven w).den we.val ∧
      WeakProps w wo we
  exact ⟨odd_corners_of_respects w wo hro, even_corners_of_respects w we hre, hwp⟩

/-- The actual nonbase glue satisfies the full weak standard corner and lattice properties. -/
theorem paper_properties_of_glue (f : Word → JSlice) (w u1 u2 : Word)
    (hgood : GoodBelow paperJointData f w.length) (_hw : ¬ IsBase w)
    (hreg : regsAt w = (some u1, some u2)) (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge)
    (hRo : ¬ CorrectedAfterThree w → RespectsAnchored (oddTile w) (hWordOf w false) (vWordOf w false) go)
    (hRe : ¬ CorrectedAfterTwo w → RespectsAnchored (evenTile w) (hWordOf w true) (vWordOf w true) ge)
    (hWp : WeakPropsU w ⟨oddTile w, go⟩ ⟨evenTile w, ge⟩) :
    WeakStandardProperties w ⟨oddTile w, go⟩ ⟨evenTile w, ge⟩ := by
  have hco : CornerAffineStatement (hWordOf w false) (vWordOf w false) (fracOdd w).num (fracOdd w).den go := by
    by_cases hc : CorrectedAfterThree w
    · exact WeakCorrectedCornersOdd.corner_affine_paper f w u1 u2 hgood hreg κo κe go ge hglue
    · exact odd_corners_of_respects w ⟨oddTile w, go⟩ (hRo hc)
  have hce : CornerAffineStatement (hWordOf w true) (vWordOf w true) (fracEven w).num (fracEven w).den ge := by
    by_cases hc : CorrectedAfterTwo w
    · exact WeakCorrectedCornersEven.corner_affine_paper f w u1 u2 hgood hreg κo κe go ge hglue
    · exact even_corners_of_respects w ⟨evenTile w, ge⟩ (hRe hc)
  have ho : LatticeSelfCompatible ⟨oddTile w, go⟩ (texV1Odd (fracOdd w)) 0 ∧
      LatticeSelfCompatible ⟨oddTile w, go⟩ (texV2 (fracOdd w))
        (offsetA (fracOdd w).num (fracOdd w).den true) := by
    by_cases hc : CorrectedAfterThree w
    · exact ⟨WeakCorrectedLatticeV1.odd_lattice_v1_paper f w u1 u2 hgood hc hreg κo κe go ge hglue,
        WeakCorrectedLatticeV2.odd_lattice_v2_paper f w u1 u2 hgood hc hreg κo κe go ge hglue⟩
    · exact hWp.1 hc
  have he : LatticeSelfCompatible ⟨evenTile w, ge⟩ (texV1Even (fracEven w)) 0 ∧
      LatticeSelfCompatible ⟨evenTile w, ge⟩ (texV2 (fracEven w))
        (offsetA (fracEven w).num (fracEven w).den true) := by
    by_cases hc : CorrectedAfterTwo w
    · exact ⟨WeakEvenSideFields.even_lattice_v1_paper f w u1 u2 hgood hc hreg κo κe go ge hglue,
        WeakCorrectedEvenV2.even_lattice_v2_paper f w u1 u2 hgood hc hreg κo κe go ge hglue⟩
    · exact hWp.2 hc
  change CornerAffineStatement (hWordOf w false) (vWordOf w false) (fracOdd w).num (fracOdd w).den go ∧
    CornerAffineStatement (hWordOf w true) (vWordOf w true) (fracEven w).num (fracEven w).den ge ∧
      WeakProps w ⟨oddTile w, go⟩ ⟨evenTile w, ge⟩
  exact ⟨hco, hce, ⟨ho.1, ho.2, he.1, he.2⟩⟩

/-- The paper joint family with the full weak standard identities on its chosen weak odometers. -/
theorem joint_family_paper_with_weak_standard
    (hcc : TileCompatInputs.CorrectedCompatInput paperJointData) :
    ∃ f : Word → JSlice, IsJointFamily paperJointData f ∧
      ∀ w, WeakStandardProperties w (f w).wOdd (f w).wEven := by
  have hW : WeakStepInputWith paperJointData WeakStandardProperties :=
    SwapWeakStepPaper.weakStepInput_paper_with paperJointData WeakStandardProperties paper_S paper_altBase
      (by
        intro w wo we _ _ _ _ hro hre hwp
        exact properties_of_respects w wo we hro hre hwp)
      (by
        intro f w u1 u2 hgood hw hreg κo κe go ge hglue hRo hRe hWp
        exact paper_properties_of_glue f w u1 u2 hgood hw hreg κo κe go ge hglue hRo hRe hWp)
  exact joint_family_paper_with WeakStandardProperties hW hcc

end FLatticePaper.Tiles.WeakStandardWitness
