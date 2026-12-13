import FLatticePaper.Section9.PlaneFields
import FLatticePaper.Section9.EvenReduction
import FLatticePaper.Section9.Odometers
import FLatticePaper.Plane.AlternatePeriods

/-! # The per-word target of Section 9

The four tile odometers of a word (standard and alternate, odd and even child) are asked to have plane fields with binary
heights and no forbidden finite set, the criterion (9.1). Together with the distinctness of the plane fields of the two even
tile odometers, this gives `theorem:odometers` by the reduction to the even children of the non-base words. -/

namespace FLatticePaper.Section9

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.StandardClause
  FLatticePaper.Tiles.CommonExtFamily FLatticePaper.Tiles.SiteStrings

/-- A plane field of `O` with binary heights `1 + Δg ∈ {0, 1}` and no forbidden finite set (the criterion (9.1)). -/
def RecurrentPlaneField (F : Fraction) (T : Set Site) (O : PartialOdometer) : Prop :=
  ∃ g : Field, IsPlaneField F T O g ∧ BinaryHeight g ∧ NoForbidden g

/-- **The per-word target of Section 9**: the four tile odometers of the word (both children, standard and alternate)
have plane fields satisfying the criterion (9.1). -/
def WordTarget (f : Word → JointFamily.JSlice) (w : Word) : Prop :=
  RecurrentPlaneField (fracOdd w) (↑(Standard.oddTile w) : Set Site) (f w).tOdd ∧
  RecurrentPlaneField (fracEven w) (↑(Standard.evenTile w) : Set Site) (f w).tEven ∧
  RecurrentPlaneField (fracOdd w) (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) : Set Site)
    (f w).aOdd ∧
  RecurrentPlaneField (fracEven w) (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set Site)
    (f w).aEven

/-- The plane fields of the standard and the alternate even tile odometer of the word do not differ by an integer affine
function. -/
def EvenPairDistinct (f : Word → JointFamily.JSlice) (w : Word) : Prop :=
  ∀ gS gA : Field, IsPlaneField (fracEven w) (↑(Standard.evenTile w) : Set Site) (f w).tEven gS →
    IsPlaneField (fracEven w) (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set Site)
      (f w).aEven gA →
    ¬ IntegerAffine (fun x => gA x - gS x)

/-- **The odometer theorem from the per-word target** (conditional): if at every non-base word the four plane fields
satisfy the criterion (9.1) and the even pair is distinct, then `theorem:odometers` holds. The distinctness is proved for
every paper joint family (`evenPairDistinct`), so the intended entry is `odometersTheorem_of_wordTargets_family`
(`Section9/Distinct.lean`), conditional only on the per-word target. -/
theorem odometersTheorem_of_wordTargets (f : Word → JointFamily.JSlice)
    (htarget : ∀ w : Word, ¬ Standard.IsBase w → WordTarget f w)
    (hdistinct : ∀ w : Word, ¬ Standard.IsBase w → EvenPairDistinct f w) : OdometersTheorem := by
  apply odometersTheorem_of_nonbase_even
  intro w hw
  obtain ⟨-, ⟨gS, hSf, hSb, hSn⟩, -, ⟨gA, hAf, hAb, hAn⟩⟩ := htarget w hw
  exact odometersTheoremAt_of_binary_periodicity hSb hSn hAb hAn hSf.2.1 hAf.2.1 hSf.2.2 hAf.2.2
    (hdistinct w hw gS gA hSf hAf)

end FLatticePaper.Section9
