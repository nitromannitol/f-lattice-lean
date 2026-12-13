import FLatticePaper.Tiles.CorrectedLQThreesHeadPositive
import FLatticePaper.Tiles.AltPieces
import FLatticePaper.Tiles.TileHalfTurnL
import FLatticePaper.Tiles.StdHalfTurnCentre

/-! # Reflection of placed even heads

The two signs at the same index are exchanged by the half-turn of the even
tile. The adjacent alternate displacements are exchanged by negation.
-/

namespace FLatticePaper.Tiles.CorrectedLQThreesHeadReflect

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps ConnectedAltL CorrectedLQ

private theorem reflect_even (w : Word) (y : Site) (hy : y ∈ evenTile w) :
    TileHalfTurnStd.cEven (SiteInduction.curE w) - y ∈ evenTile w := by
  have h := MarksIn.halfTurn_evenTile w y hy
  change SiteStrings.halfTurnCentre (evenTile w) - y ∈ evenTile w at h
  rw [StdHalfTurnCentre.stdCentre_even] at h
  exact h

private theorem reflect_head (w : Word) (z : Site) (hz : z ∈ altOddT w) :
    altD w true - z ∈ altOddT w := by
  have hc : altD w true = AltPieces.centreOdd (W1Odd w) (parentsAt w).odd (parentsAt w).even := by
    cases h : W1Odd w <;> apply Prod.ext <;>
      simp [altD, AltPieces.centreOdd, h, vP1, vP2, vQ1, vQ2, texV1Odd, texV1Even, texV2] <;> ring
  rw [hc]
  exact (AltPieces.altOdd_halfTurn w z).mp hz

/-- A point in a negative head reflects into the positive head at the same index. -/
theorem positive_of_negative (w v : Word) (s : Digit) (hs : s ≠ Digit.three)
    (hpre : stripTrailing Digit.three w = v ++ [s]) (i : ℕ) (y : Site)
    (hy : y - eHeadPos w false i ∈ altOddT v) :
    TileHalfTurnStd.cEven (SiteInduction.curE w) - y - eHeadPos w true i ∈ altOddT v := by
  have h := reflect_head v (y - eHeadPos w false i) hy
  rw [TileHalfTurnL.eHead_rel w v s hs hpre i] at h
  convert h using 1
  abel

/-- A positive short-head containment implies the same containment for both signs. -/
theorem short_of_positive (w v : Word) (s : Digit) (hs : s ≠ Digit.three)
    (hpre : stripTrailing Digit.three w = v ++ [s]) (i : ℕ)
    (hplus : ∀ y : Site, y - eHeadPos w true i ∈ altOddT v → y ∈ evenTile w)
    (plus : Bool) (y : Site) (hy : y - eHeadPos w plus i ∈ altOddT v) : y ∈ evenTile w := by
  cases plus
  · have h := hplus _ (positive_of_negative w v s hs hpre i y hy)
    have h' := reflect_even w _ h
    convert h' using 1
    abel
  · exact hplus y hy

/-- A positive adjacent last-head containment implies the same result for both signs. -/
theorem adjacent_of_positive (w v : Word) (s : Digit) (hs : s ≠ Digit.three)
    (hpre : stripTrailing Digit.three w = v ++ [s]) (i : ℕ)
    (hplus : ∀ y : Site, y - eHeadPos w true i ∈ altOddT v →
      y - adjAlt (w ++ [Digit.three]) true ∈ evenTile w → y ∈ evenTile w)
    (plus : Bool) (y : Site) (hy : y - eHeadPos w plus i ∈ altOddT v)
    (hadj : y - adjAlt (w ++ [Digit.three]) plus ∈ evenTile w) : y ∈ evenTile w := by
  cases plus
  · have hhead := positive_of_negative w v s hs hpre i y hy
    have hface := reflect_even w _ hadj
    have he : TileHalfTurnStd.cEven (SiteInduction.curE w) - y - adjAlt (w ++ [Digit.three]) true =
        TileHalfTurnStd.cEven (SiteInduction.curE w) - (y - adjAlt (w ++ [Digit.three]) false) := by
      simp [adjAlt]
      abel
    rw [← he] at hface
    have h := hplus _ hhead hface
    have h' := reflect_even w _ h
    convert h' using 1
    abel
  · exact hplus y hy hadj

end FLatticePaper.Tiles.CorrectedLQThreesHeadReflect
