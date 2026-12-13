import FLatticePaper.Tiles.PseudoSquareGeneral
import FLatticePaper.Tiles.VerticalRight

/-! # The general item (ii) at the odd standard tile

`PseudoSquareGeneral.pseudoSquare_closed_walks` applied to the odd standard tile of a word, with every hypothesis discharged
by the facts already proved for the standard tiles: the boundary word and the admissibility (`StandardBoundary`), simplicity and
the two packing inputs (`StandardAll`), the site-level corner facts (`PointNonNeighbour`) and the almost palindromes of the
standard words. This recovers `closed_walks_odd` for any odometer on the odd standard tile that respects its strings. -/

namespace FLatticePaper.Tiles.PseudoSquareStandardCheck

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
  FLatticePaper.Tiles.CommonExtFamily
open FLatticePaper.Tiles.SurgicalWeak (RespectsAnchored)
open FLatticePaper.Tiles.StandardClause (cellTileOf fracOdd)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.Standard (oddTile)
open FLatticePaper.Tiles.StandardBoundary (oddBottom oddRight)

/-- **Item (ii) at the odd standard tile, from the general statement.** -/
theorem closed_walks_odd_general (w : Word) (g : GInt → ℤ)
    (hR : RespectsAnchored (oddTile w) (hWordOf w false) (vWordOf w false) g) :
    ∃ κ : ℤ × ℤ → ℤ, ∀ (u : ℤ × ℤ)
      (wk : (overlapGraph (dom (↑(oddTile w) : Set (ℤ × ℤ)) (texV1Odd (fracOdd w)) (texV2 (fracOdd w)))).Walk u u),
      walkSum (offFam κ (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) (0, 0) ((fracOdd w).num, -(fracOdd w).den)) wk = 0 := by
  have e1 : gH (hWordOf w false) = oddBottom w := (RegisterLink.oddBottom_eq_gH w).symm
  have e2 : gV (vWordOf w false) = oddRight w := (VerticalRight.oddRight_eq_gV w).symm
  have hv1e : almostV₁ (gH (hWordOf w false)) = texV1Odd (fracOdd w) := by
    rw [e1, StandardBoundary.sum_oddBottom]
  have hv2e : almostV₂ (gV (vWordOf w false)) = texV2 (fracOdd w) := by
    rw [e2, StandardBoundary.sum_oddRight]
  have hnd := SiteHullOdd.curO_pos_lt w
  have hvw : vWordOf w false = vertWord w := rfl
  obtain ⟨κ, hκ⟩ := PseudoSquareGeneral.pseudoSquare_closed_walks (oddTile w) (hWordOf w false) (vWordOf w false)
    (fracOdd w).num (fracOdd w).den (hWordOf_head_last w false).1 (hWordOf_head_last w false).2
    (by rw [hvw]; exact (StringCorners.vertWord_head_last w).1) (by rw [hvw]; exact (StringCorners.vertWord_head_last w).2)
    (standard_hWord_almostPalindrome w) (standard_vWord_almostPalindrome w) (StandardAll.simpleOdd_all w)
    (by rw [e1, e2]; exact OverlapSides.boundary_odd w) (by rw [e1]; exact (StandardBoundary.admissible_oddStandard w).1)
    (by rw [e2]; exact (StandardBoundary.admissible_oddStandard w).2) (Standard.oddTile_hcc w) hnd
    (Or.inr (by rw [hv1e]; rfl)) (by rw [hv2e]; rfl)
    (by rw [e1, e2]; exact (StandardAll.packOdd_all w).1) (by rw [e1, e2]; exact (StandardAll.packOdd_all w).2)
    (by
      rw [hv1e]
      exact ⟨fun k k' hns z hz => PointNonNeighbour.oddTile_nonneighbour w k k' hns z hz,
        fun z hz => ⟨(PointNonNeighbour.oddTile_diagonal_disjoint w).1 z hz,
          (PointNonNeighbour.oddTile_diagonal_disjoint w).2.1 z hz,
          (PointNonNeighbour.oddTile_diagonal_disjoint w).2.2.1 z hz,
          (PointNonNeighbour.oddTile_diagonal_disjoint w).2.2.2 z hz⟩⟩)
    g hR
  rw [hv1e] at hκ
  exact ⟨κ, hκ⟩

end FLatticePaper.Tiles.PseudoSquareStandardCheck
