import FLatticePaper.Tiles.SwapBaseInputAssembly
import FLatticePaper.Tiles.BaseWeakInputPaper
import FLatticePaper.Tiles.TileSlopeZeroPaper
import FLatticePaper.Tiles.MixedCompatGeneral
import FLatticePaper.Tiles.GlueColumns
import FLatticePaper.Tiles.SwapContainPaper
import FLatticePaper.Tiles.SwapVacuousTerm

/-! # The weak step for the text data, from the vacuous families

`WeakStepInput D` for the paper data, chaining `WeakStepAssembly.weakStep_paper` with the paper-data named inputs:
`BaseWeakInput` (`BaseWeakInputPaper.baseWeakInput_paper`), `TileSlopeZero` (`TileSlopeZeroPaper.tileSlopeZero_paper`),
`MixedCompatInput` (`MixedCompatGeneral.mixedCompatInput`), `GlueRespectsInput` and `GlueLatticeInput` (`GlueColumns`), and
`GlueFullInput` from `SameParentInput` (`GlueFull.glueFullInput_of`, `GlueFull.sameParent_of`). The only remaining input is the
vacuous families `SwapVacuous`, through `SwapBaseInput` (`SwapBaseInputAssembly.swapBaseInput_of`). -/

namespace FLatticePaper.Tiles.SwapWeakStepPaper

open FLatticePaper.Farey FLatticePaper.Construction
open FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.Standard (IsBase oddTile evenTile)

/-- A property of the base weak odometers supplied by the base construction. -/
def BaseWeakProperty (P : Word → PartialOdometer → PartialOdometer → Prop) : Prop :=
  ∀ (w : Word) (wo we : PartialOdometer), IsBase w →
    wo.dom = oddTile w → we.dom = evenTile w → PaperBaseCond w wo we →
    RespectsAnchored wo.dom (hWordOf w false) (vWordOf w false) wo.val →
    RespectsAnchored we.dom (hWordOf w true) (vWordOf w true) we.val → WeakProps w wo we → P w wo we

/-- A property of the weak odometers supplied by the kept-part glue. -/
def GluedWeakProperty (D : JointData) (P : Word → PartialOdometer → PartialOdometer → Prop) : Prop :=
  ∀ (f : Word → JSlice) (w u1 u2 : Word), GoodBelow D f w.length → ¬ IsBase w →
    regsAt w = (some u1, some u2) → ∀ (κo κe : ℕ → ℤ) (go ge : Site → ℤ),
      WeakStepAssembly.GluedChildren f w u1 u2 κo κe go ge →
      (¬ CorrectedAfterThree w → RespectsAnchored (oddTile w) (hWordOf w false) (vWordOf w false) go) →
      (¬ CorrectedAfterTwo w → RespectsAnchored (evenTile w) (hWordOf w true) (vWordOf w true) ge) →
      WeakPropsU w ⟨oddTile w, go⟩ ⟨evenTile w, ge⟩ → P w ⟨oddTile w, go⟩ ⟨evenTile w, ge⟩

/-- The weak step with an additional property of the selected weak odometers. -/
theorem weakStepInput_paper_with_of (V : SwapVacuousSpec.SwapVacuous) (D : JointData)
    (P : Word → PartialOdometer → PartialOdometer → Prop)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hbase : BaseWeakProperty P) (hglueP : GluedWeakProperty D P) : WeakStepInputWith D P := by
  have hsl : WeakStepAssembly.TileSlopeZero D := TileSlopeZeroPaper.tileSlopeZero_paper D hS hA
  have hmc : WeakStepAssembly.MixedCompatInput D := MixedCompatGeneral.mixedCompatInput D hS hA
  have hgr : WeakStepAssembly.GlueRespectsInput D := GlueColumns.glueRespectsInput_paper D hS
  have hgl : WeakStepAssembly.GlueLatticeInput D := GlueColumns.glueLatticeInput_paper D hS hsl
  have hsp : GlueFull.SameParentInput D :=
    GlueFull.sameParent_of D hS (GlueFull.sameDisjoint_paper D) (SwapContainPaper.swapContain_paper D)
      (SwapBaseInputAssembly.swapBaseInput_of V D)
  have hgf : WeakStepAssembly.GlueFullInput D := GlueFull.glueFullInput_of D hS hsl hsp
  exact WeakStepAssembly.weakStep_paper_with D P hS BaseWeakInputPaper.baseWeakInput_paper hsl hmc hgr hgl hgf
    hbase hglueP

/-- The weak step with an additional property, using the proved vacuous families. -/
theorem weakStepInput_paper_with (D : JointData) (P : Word → PartialOdometer → PartialOdometer → Prop)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hbase : BaseWeakProperty P) (hglueP : GluedWeakProperty D P) : WeakStepInputWith D P :=
  weakStepInput_paper_with_of SwapVacuousTerm.swapVacuous_term D P hS hA hbase hglueP

/-- The weak step of the joint induction for the paper data, from the vacuous families `V`, with the paper weak data `hS` and
the paper alternate base `hA` (the inputs of `weakStep_paper` that depend on them). -/
theorem weakStepInput_paper_of (V : SwapVacuousSpec.SwapVacuous) (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) :
    JointInduction.WeakStepInput D := by
  intro f w hgood
  obtain ⟨wo, we, hp, hq, -⟩ :=
    weakStepInput_paper_with_of V D (fun _ _ _ => True) hS hA
      (by intro _ _ _ _ _ _ _ _ _ _; exact True.intro)
      (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact True.intro) f w hgood
  exact ⟨wo, we, hp, hq⟩

/-- **The weak step for the paper data, with no vacuity input.** The vacuous families are `SwapVacuousTerm.swapVacuous_term`
(the seven vacuity fields, proved in `SwapVacuousTerm` and `SwapVacuousV27`). -/
theorem weakStepInput_paper (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) : JointInduction.WeakStepInput D :=
  weakStepInput_paper_of SwapVacuousTerm.swapVacuous_term D hS hA

end FLatticePaper.Tiles.SwapWeakStepPaper
