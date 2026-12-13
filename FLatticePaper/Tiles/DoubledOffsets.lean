import FLatticePaper.Tiles.DoubledContact
import FLatticePaper.Tiles.ChildGlue

/-! # Period-separated doubled pairs in the standard children -/

namespace FLatticePaper.Tiles.DoubledOffsets

open FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause SiteStrings SurgicalWeak ChildGlue MixedPieces

/-- Both doubled odd-parent pairs in the even child are separated by its second vector. -/
theorem even_pair (w : Word) (i : Fin 2) :
    (evenP w).getD (2 * i.val + 1) 0 =
      (evenP w).getD (2 * i.val) 0 + texV2 (parentsAt w).odd := by
  fin_cases i <;> simp only [evenP, pOffsetsEven] <;> split <;> simp

/-- Both doubled even-parent pairs in the odd child are separated by its first vector. -/
theorem odd_pair (w : Word) (i : Fin 2) :
    (oddQ w).getD (2 * i.val + 1) 0 =
      (oddQ w).getD (2 * i.val) 0 + texV1Even (parentsAt w).even := by
  fin_cases i <;> simp only [oddQ, qOffsetsOdd] <;> split <;> simp

/-- The actual doubled odd-parent interfaces lie on the specified horizontal strings. -/
theorem even_child_doubled (w u v : Word) (hr : regsAt w = (some u, some v)) (i : Fin 2)
    (z : Site) (hz : z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile u)) ((evenP w).getD (2 * i.val) 0))
      (shift (cellTileOf (oddTile u)) ((evenP w).getD (2 * i.val + 1) 0))) :
    z - (evenP w).getD (2 * i.val + 1) 0 ∈ placedSites (hStringAt (hWordOf u false) 0) ∧
      z - (evenP w).getD (2 * i.val) 0 ∈ placedSites (hRevStringAt (hWordOf u false).reverse
        (lastPosOf (vRevStringAt (vWordOf u false).reverse 0))) := by
  have hp := (WeakStepAssembly.regsAt_parents w).1 u (by rw [hr])
  have he := even_pair w i
  rw [hp] at he
  rw [he] at hz ⊢
  exact DoubledContact.odd_parent_horizontal u _ z hz

/-- The actual doubled even-parent interfaces lie on the specified vertical strings. -/
theorem odd_child_doubled (w u v : Word) (hr : regsAt w = (some u, some v)) (i : Fin 2)
    (z : Site) (hz : z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (evenTile v)) ((oddQ w).getD (2 * i.val) 0))
      (shift (cellTileOf (evenTile v)) ((oddQ w).getD (2 * i.val + 1) 0))) :
    z - (oddQ w).getD (2 * i.val + 1) 0 ∈
        placedSites (vRevStringAt (vWordOf v true).reverse 0) ∧
      z - (oddQ w).getD (2 * i.val) 0 ∈
        placedSites (vStringAt (vWordOf v true) (lastPosOf (hStringAt (hWordOf v true) 0))) := by
  have hq := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  have he := odd_pair w i
  rw [hq] at he
  rw [he] at hz ⊢
  exact DoubledContact.even_parent_vertical v _ z hz

/-- Each named doubled odd-parent pair in the even child has disjoint cells. -/
theorem even_child_cells_disjoint (w u v : Word) (hr : regsAt w = (some u, some v)) (i : Fin 2) :
    Disjoint (shift (cellTileOf (oddTile u)) ((evenP w).getD (2 * i.val) 0))
      (shift (cellTileOf (oddTile u)) ((evenP w).getD (2 * i.val + 1) 0)) := by
  have hp := (WeakStepAssembly.regsAt_parents w).1 u (by rw [hr])
  rw [even_pair, hp]
  exact DoubledContact.odd_parent_cells_disjoint u _

/-- Each named doubled even-parent pair in the odd child has disjoint cells. -/
theorem odd_child_cells_disjoint (w u v : Word) (hr : regsAt w = (some u, some v)) (i : Fin 2) :
    Disjoint (shift (cellTileOf (evenTile v)) ((oddQ w).getD (2 * i.val) 0))
      (shift (cellTileOf (evenTile v)) ((oddQ w).getD (2 * i.val + 1) 0)) := by
  have hq := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  rw [odd_pair, hq]
  exact DoubledContact.even_parent_cells_disjoint v _

end FLatticePaper.Tiles.DoubledOffsets
