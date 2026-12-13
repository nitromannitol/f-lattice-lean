import FLatticePaper.Tiles.WeakStandardWitness
import FLatticePaper.Tiles.WeakStandardCornerRestrictionsCore

/-! The corner restrictions of the actual weak odometers in the joint family. -/

namespace FLatticePaper.Tiles.WeakStandardCornerWitness

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper
open WeakStandardWitness WeakStandardCornerRestrictionsCore
open Standard (IsBase)

/-- The full restrictions interpreting the corner-affine identities. -/
def WeakStandardCornerRestrictions (w : Word) (wo we : PartialOdometer) : Prop :=
  CornerRestrictions w false wo.val ∧ CornerRestrictions w true we.val

/-- The same paper joint witness has the corner equations, the entire corner
restrictions, and both lattice compatibilities of its weak standard fields. -/
theorem joint_family_paper_with_weak_standard_corners
    (hcc : TileCompatInputs.CorrectedCompatInput paperJointData) :
    ∃ f : Word → JSlice, IsJointFamily paperJointData f ∧ ∀ w,
      WeakStandardProperties w (f w).wOdd (f w).wEven ∧
      WeakStandardCornerRestrictions w (f w).wOdd (f w).wEven := by
  let P (w : Word) (wo we : PartialOdometer) :=
    WeakStandardProperties w wo we ∧ WeakStandardCornerRestrictions w wo we
  have hW : WeakStepInputWith paperJointData P :=
    SwapWeakStepPaper.weakStepInput_paper_with paperJointData P paper_S paper_altBase
      (by
        intro w wo we _ _ _ _ hro hre hwp
        exact ⟨properties_of_respects w wo we hro hre hwp,
          corner_restrictions_of_respects w false wo.dom wo.val hro,
          corner_restrictions_of_respects w true we.dom we.val hre⟩)
      (by
        intro f w u1 u2 hgood hw hreg κo κe go ge hglue hRo hRe hWp
        refine ⟨paper_properties_of_glue f w u1 u2 hgood hw hreg κo κe go ge hglue hRo hRe hWp,
          ?_, ?_⟩
        · by_cases hc : CorrectedAfterThree w
          · exact (WeakCorrectedCornersOdd.corner_affine_and_restrictions_paper
              f w u1 u2 hgood hreg κo κe go ge hglue).2
          · exact corner_restrictions_of_respects w false _ go (hRo hc)
        · by_cases hc : CorrectedAfterTwo w
          · exact (WeakCorrectedCornersEven.corner_affine_and_restrictions_paper
              f w u1 u2 hgood hreg κo κe go ge hglue).2
          · exact corner_restrictions_of_respects w true _ ge (hRe hc))
  exact joint_family_paper_with P hW hcc

end FLatticePaper.Tiles.WeakStandardCornerWitness
