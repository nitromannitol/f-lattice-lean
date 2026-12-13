import FLatticePaper.Tiles.AltCorrectedNodeEven
import FLatticePaper.Tiles.WeakAltStepAssembly

/-! # Route (B): `AltCorrectedWeakInput` at the corrected alternate children

At a corrected child the node is the glued odometer of its six copies (`AltCorrectedNodeOdd.altOddNode_corrected`,
`AltCorrectedNodeEven.altEvenNode_corrected`). The only inputs left are the respects clauses, which are the named hypotheses
`AltOddGlueRespects` and `AltEvenGlueRespects`: for any odometer on the alternate tile whose values on the kept parts are the placed
values of the six copies (with constants), the half string is respected. They have the same paper preconditions as
`AltCorrectedWeakInput`, and they are stated for the glued odometer only, not for every node of the child. -/

namespace FLatticePaper.Tiles.AltCorrectedWeakRoute

open FLatticePaper.Farey
open FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SurgicalAlt (altRevVAnchor altFwdHAnchor RespectsHalfV RespectsHalfH)
open FLatticePaper.Tiles.SurgicalWeak (regsAt keptPart)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.SurgicalAltTiles (altOddTile altEvenTile)
open FLatticePaper.Tiles.ClosedPathAlt (placedAltOdd placedAltEven)

/-- **The respects clause at a corrected odd child** (named hypothesis, the glued odometer of the six copies respects the half string
at the vertical anchor). The six copies are in the order of `copies6O`: the kept parts are those of `oddCopies` with the partners
`(0,3)`, `(1,2)`, and the placed values are indexed by `oddCopyIdx`. -/
def AltOddGlueRespects (D : JointData) : Prop :=
  D.S = WeakStepPaper.paperS → D.altBase = SurgicalAlt.PaperAltBaseCond → PaperAltBdry D → PaperAltAnc D →
    D.lSides = paperLSides → ∀ (f : Word → JSlice) (w : Word) (o : PartialOdometer), GoodBelow D f w.length →
      ¬ IsBase w → w.getLast? = some Digit.two → o.dom = altOddTile PaperAltBase.paperAltBaseTiles w →
      (∃ (u1 u2 : Word) (κ : ℕ → ℤ), regsAt w = (some u1, some u2) ∧
        ∀ i < 6, ∀ x ∈ keptPart (AltCorrectedNodeOdd.oddCopies w u1 u2) (fun i => decide (4 ≤ i))
          (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i,
          o.val x = placedAltOdd w (below f w u1).tOdd.val (below f w u2).tEven.val (fun _ => 0)
            (AltCorrectedNodeOdd.oddCopyIdx i) x + κ i) →
      RespectsHalfV (altRevVAnchor D.anc w) (vWordOf w false) o.val

/-- **The respects clause at a corrected even child** (named hypothesis, the glued odometer of the six copies respects the half string
at the horizontal anchor). The six copies are in the order of `copies6E`: the kept parts are those of `evenCopies` with the partners
`(0,3)`, `(1,2)`, and the placed values are indexed by `evenCopyIdx`. -/
def AltEvenGlueRespects (D : JointData) : Prop :=
  D.S = WeakStepPaper.paperS → D.altBase = SurgicalAlt.PaperAltBaseCond → PaperAltBdry D → PaperAltAnc D →
    D.lSides = paperLSides → ∀ (f : Word → JSlice) (w : Word) (o : PartialOdometer), GoodBelow D f w.length →
      ¬ IsBase w → w.getLast? = some Digit.three → o.dom = altEvenTile PaperAltBase.paperAltBaseTiles w →
      (∃ (u1 u2 : Word) (κ : ℕ → ℤ), regsAt w = (some u1, some u2) ∧
        ∀ i < 6, ∀ x ∈ keptPart (AltCorrectedNodeEven.evenCopies w u1 u2) (fun i => decide (4 ≤ i))
          (fun i j => (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)) i,
          o.val x = placedAltEven w (below f w u1).tOdd.val (below f w u2).tEven.val (fun _ => 0)
            (AltCorrectedNodeEven.evenCopyIdx i) x + κ i) →
      RespectsHalfH (altFwdHAnchor D.anc w) (hWordOf w true) o.val

/-- **`AltCorrectedWeakInput` from the glued nodes.** At the corrected children the domain and the node come from the glued
odometers, and the respects clauses are the named hypotheses. -/
theorem altCorrectedWeakInput_of (D : JointData) (hO : AltOddGlueRespects D) (hE : AltEvenGlueRespects D) :
    WeakAltStepAssembly.AltCorrectedWeakInput D := by
  intro hS hA hAB hAnc hlS f w hg
  refine ⟨fun hc2 => ?_, fun hc3 => ?_⟩
  · obtain ⟨hw, hc⟩ := hc2
    obtain ⟨wao, hd, hn, u1, u2, κ, hreg, hk⟩ :=
      AltCorrectedNodeOdd.altOddNode_corrected D hS hA f w hg hw hc
    exact ⟨wao, hd, hn, hO hS hA hAB hAnc hlS f w wao hg hw hc hd ⟨u1, u2, κ, hreg, hk⟩⟩
  · obtain ⟨hw, hc⟩ := hc3
    obtain ⟨wae, hd, hn, u1, u2, κ, hreg, hk⟩ :=
      AltCorrectedNodeEven.altEvenNode_corrected D hS hA f w hg hw hc
    exact ⟨wae, hd, hn, hE hS hA hAB hAnc hlS f w wae hg hw hc hd ⟨u1, u2, κ, hreg, hk⟩⟩

end FLatticePaper.Tiles.AltCorrectedWeakRoute
