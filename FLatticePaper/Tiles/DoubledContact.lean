import FLatticePaper.Tiles.WeakCorrectedLatticeV2
import FLatticePaper.Tiles.WeakEvenSideFields
import FLatticePaper.Tiles.AltItem5

/-! # Doubled-parent shared boundary vertices -/

namespace FLatticePaper.Tiles.DoubledContact

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings

/-- At a second-vector doubled odd parent, every shared boundary vertex has
the same forward and reversed horizontal strings. -/
theorem odd_parent_horizontal (u : Word) (c z : Site)
    (hz : z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) c)
      (shift (cellTileOf (oddTile u)) (c + texV2 (fracOdd u)))) :
    z - (c + texV2 (fracOdd u)) ∈ placedSites (hStringAt (hWordOf u false) 0) ∧
      z - c ∈ placedSites (hRevStringAt (hWordOf u false).reverse
        (lastPosOf (vRevStringAt (vWordOf u false).reverse 0))) := by
  obtain ⟨hfirst, hsecond⟩ := AltItem5.sharedVerts_mem _ _ _ _ z hz
  have hx : z - (c + texV2 (fracOdd u)) ∈ oddTile u := Standard.mem_shift.mp hsecond
  have hxv : z - (c + texV2 (fracOdd u)) + texV2 (fracOdd u) ∈ oddTile u := by
    have h : z - (c + texV2 (fracOdd u)) + texV2 (fracOdd u) = z - c := by abel
    rw [h]
    exact Standard.mem_shift.mp hfirst
  have h := WeakCorrectedLatticeV2.horizontal_overlap_in_strings u
    (z - (c + texV2 (fracOdd u))) hx hxv
  have heq : z - (c + texV2 (fracOdd u)) + texV2 (fracOdd u) = z - c := by abel
  simpa only [heq] using h

/-- At a first-vector doubled even parent, every shared boundary vertex has
the same reversed and forward vertical strings. -/
theorem even_parent_vertical (v : Word) (c z : Site)
    (hz : z ∈ AltItem5.sharedVerts (shift (cellTileOf (evenTile v)) c)
      (shift (cellTileOf (evenTile v)) (c + texV1Even (fracEven v)))) :
    z - (c + texV1Even (fracEven v)) ∈
        placedSites (vRevStringAt (vWordOf v true).reverse 0) ∧
      z - c ∈ placedSites
        (vStringAt (vWordOf v true) (lastPosOf (hStringAt (hWordOf v true) 0))) := by
  obtain ⟨hfirst, hsecond⟩ := AltItem5.sharedVerts_mem _ _ _ _ z hz
  have hx : z - (c + texV1Even (fracEven v)) ∈ evenTile v := Standard.mem_shift.mp hsecond
  have hxv : z - (c + texV1Even (fracEven v)) + texV1Even (fracEven v) ∈ evenTile v := by
    have h : z - (c + texV1Even (fracEven v)) + texV1Even (fracEven v) = z - c := by abel
    rw [h]
    exact Standard.mem_shift.mp hfirst
  have h := WeakEvenSideFields.even_first_overlap_in_strings v
    (z - (c + texV1Even (fracEven v))) hx hxv
  have heq : z - (c + texV1Even (fracEven v)) + texV1Even (fracEven v) = z - c := by abel
  simpa only [heq] using h

/-- Second-vector copies of the odd parent have disjoint cells. -/
theorem odd_parent_cells_disjoint (u : Word) (c : Site) :
    Disjoint (shift (cellTileOf (oddTile u)) c)
      (shift (cellTileOf (oddTile u)) (c + texV2 (fracOdd u))) := by
  apply Finset.disjoint_left.mpr
  intro z hfirst hsecond
  rw [Standard.mem_shift] at hfirst hsecond
  apply odd_hdisj_neg2 u (z - (c + texV2 (fracOdd u))) hsecond
  have he : z - (c + texV2 (fracOdd u)) - (-texV2 (fracOdd u)) = z - c := by abel
  rw [he]
  exact hfirst

/-- First-vector copies of the even parent have disjoint cells. -/
theorem even_parent_cells_disjoint (v : Word) (c : Site) :
    Disjoint (shift (cellTileOf (evenTile v)) c)
      (shift (cellTileOf (evenTile v)) (c + texV1Even (fracEven v))) := by
  apply Finset.disjoint_left.mpr
  intro z hfirst hsecond
  rw [Standard.mem_shift] at hfirst hsecond
  apply OverlapStrings.even_hdisj v (z - c) hfirst
  have he : z - c - texV1Even (fracEven v) = z - (c + texV1Even (fracEven v)) := by abel
  rw [he]
  exact hsecond

end FLatticePaper.Tiles.DoubledContact
