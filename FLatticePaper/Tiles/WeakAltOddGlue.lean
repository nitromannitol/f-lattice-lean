import FLatticePaper.Tiles.WeakAltSelectedGlue
import FLatticePaper.Tiles.WeakAltOddRotationRespects
import FLatticePaper.Tiles.WeakAltRotationLattice
import FLatticePaper.Tiles.CorrectedCellRotation

/-! The same selected even field supplies the rotated odd witness. -/

namespace FLatticePaper.Tiles.WeakAltOddGlue

open FLatticePaper.Farey FLatticePaper.Construction
open Standard (IsBase swapW)
open JointFamily JointInduction JointFamilyPaper
open SurgicalWeak (regsAt)
open SurgicalAltTiles (altOddTile altEvenTile)
open PaperAltBase (paperAltBaseTiles)
open SiteStrings (vWordOf)
open WeakAltSelectedGlue WeakAltOddRotationRespects WeakAltSelectedRespects

/-- The rotated odd field on the exact normalized odd alternate tile. -/
def oddPullback (w : Word) (o : PartialOdometer) : PartialOdometer :=
  ⟨altOddTile paperAltBaseTiles (swapW w), rotatedField w o.val⟩

/-- The selected even odometer and its odd pullback satisfy the exact raw rotation. -/
theorem oddPullback_raw (w : Word) (o : PartialOdometer)
    (hd : o.dom = altEvenTile paperAltBaseTiles w) :
    JointRot.RawRot o (oddPullback w o) (altCf w false).1 (altCf w false).2 := by
  refine ⟨0, fun x hx => ⟨?_, ?_⟩⟩
  · rw [hd]
    exact (CorrectedCellRotation.alt_even w x).1 hx
  · simp [oddPullback, rotatedField]

/-- Both generators and the printed vertical half-string hold for the same odd pullback. -/
theorem paper_rotated_odd_properties (f : Word → JSlice) (w u1 u2 : Word)
    (hg : GoodBelow paperJointData f w.length) (hw : ¬ IsBase w)
    (hr : regsAt w = (some u1, some u2)) (o : PartialOdometer) (κ : ℕ → ℤ)
    (hd : o.dom = altEvenTile paperAltBaseTiles w)
    (hsel : SelectedValues w u1 u2 (f u1).tOdd (f u2).tEven κ o.val)
    (hlat : AltLatticeEven w o) :
    AltLatticeOdd (swapW w) (oddPullback w o) ∧
      SurgicalAlt.RespectsHalfV (SurgicalAlt.altRevVAnchor paperJointData.anc (swapW w))
        (vWordOf (swapW w) false) (oddPullback w o).val := by
  exact ⟨JointAltV1.odd_lattice_of_even_raw_rotation w o (oddPullback w o) _ _
    (oddPullback_raw w o hd) hlat,
    paper_rotated_respectsHalfV f w u1 u2 o.val κ hg hw hr hsel⟩

/-- A single even selected witness gives the marked weak fields in both parities. -/
theorem paper_selected_even_and_odd (f : Word → JSlice) (v u1 u2 : Word)
    (hw : ¬ IsBase (v ++ [Digit.three]))
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2)) :
    let w := v ++ [Digit.three]
    ∃ (o : PartialOdometer) (κ : ℕ → ℤ),
      o.dom = altEvenTile paperAltBaseTiles w ∧
      RequiredValues w u2 (f u1).tOdd (f u2).tEven κ o.val ∧
      SelectedValues w u1 u2 (f u1).tOdd (f u2).tEven κ o.val ∧
      AltLatticeEven w o ∧ AltLatticeOdd (swapW w) (oddPullback w o) ∧
      SurgicalAlt.RespectsHalfH (SurgicalAlt.altFwdHAnchor paperJointData.anc w)
        (SiteStrings.hWordOf w true) o.val ∧
      SurgicalAlt.RespectsHalfV (SurgicalAlt.altRevVAnchor paperJointData.anc (swapW w))
        (vWordOf (swapW w) false) (oddPullback w o).val := by
  obtain ⟨o, κ, hd, hreq, hsel, hlat, hh⟩ := paper_even_selected_glue f v u1 u2 hw hg hr
  obtain ⟨hlatR, hv⟩ :=
    paper_rotated_odd_properties f _ u1 u2 hg hw hr o κ hd hsel hlat
  exact ⟨o, κ, hd, hreq, hsel, hlat, hlatR, hh, hv⟩

end FLatticePaper.Tiles.WeakAltOddGlue
