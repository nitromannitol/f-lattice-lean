import FLatticePaper.Tiles.LiteralOneTwo.Terra1EvenOneTwoCompleteDispatcher
import FLatticePaper.Tiles.AltItem5
import FLatticePaper.Tiles.BoundaryWalks

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace FLatticePaper.Tiles.Terra1OddOneTwoFourTranslations
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak ChildGlue BoundaryWalks ThreeOneOddOrderedDispatch

abbrev node : Word := [Digit.one, Digit.two]
def oddI (k : Fin 4) : Fin 2 := ![0,0,1,1] k
def oddJ (k : Fin 4) : Fin 4 := ![0,2,1,3] k
def evenI (k : Fin 4) : Fin 4 := k
def evenJ (k : Fin 4) : Fin 2 := ![0,1,0,1] k
def delta (k : Fin 4) : Site := ![((0,0) : Site),(3,-7),(3,1),(6,-6)] k

/-- Both actual odd-child offsets are the named even-child offsets plus the same shift. -/
theorem placement_offsets (k : Fin 4) :
    (oddP node).getD (oddI k).val 0 = (evenP node).getD (evenI k).val 0 + delta k ∧
    (oddQ node).getD (oddJ k).val 0 = (evenQ node).getD (evenJ k).val 0 + delta k := by
  fin_cases k <;> decide +kernel

abbrev targetOddCells (k : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile [Digit.one])) ((oddP node).getD (oddI k).val 0)
abbrev targetEvenCells (k : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile [])) ((oddQ node).getD (oddJ k).val 0)

/-- The four actual pairs are common translates of the established even-child pairs. -/
theorem placement_cells (k : Fin 4) :
    targetOddCells k = shift (Terra1EvenOneTwoCompleteDispatcher.oddCells (evenI k)) (delta k) ∧
    targetEvenCells k = shift (Terra1EvenOneTwoCompleteDispatcher.evenCells (evenJ k)) (delta k) := by
  change shift (cellTileOf (oddTile [Digit.one])) ((oddP node).getD (oddI k).val 0) =
      shift (shift (cellTileOf (oddTile [Digit.one])) ((evenP node).getD (evenI k).val 0)) (delta k) ∧
    shift (cellTileOf (evenTile [])) ((oddQ node).getD (oddJ k).val 0) =
      shift (shift (cellTileOf (evenTile [])) ((evenQ node).getD (evenJ k).val 0)) (delta k)
  rw [(placement_offsets k).1, (placement_offsets k).2, shift_shift, shift_shift]
  exact ⟨rfl, rfl⟩

def oddBlock (k : Fin 4) : List (Site × Site) :=
  (Terra1EvenOneTwoCompleteDispatcher.oddBlock (evenI k) (evenJ k)).map (transE (delta k))
def evenBlock (k : Fin 4) : List (Site × Site) :=
  (Terra1EvenOneTwoCompleteDispatcher.evenBlock (evenI k) (evenJ k)).map (transE (delta k))

/-- Translation commutes with reversing edge order and direction. -/
theorem reverse_order (k : Fin 4) : evenBlock k = reverseEdges (oddBlock k) := by
  simp [evenBlock, oddBlock, Terra1EvenOneTwoCompleteDispatcher.evenBlock,
    reverseEdges, List.map_reverse, List.map_map, Function.comp_def, edgeRev, transE]

private theorem mem_map_transE (xs : List (Site × Site)) (v : Site) (e : Site × Site) :
    e ∈ xs.map (transE v) ↔ (e.1 - v,e.2 - v) ∈ xs := by
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    have h : (e.1 - v,e.2 - v) = a := by
      rw [← he]
      cases a
      simp [transE]
    exact h ▸ ha
  · intro h
    refine ⟨(e.1 - v,e.2 - v), h, ?_⟩
    cases e
    simp [transE]

/-- Exact odd-directed physical membership for every target edge. -/
theorem odd_physical_iff (k : Fin 4) (e : Site × Site) :
    e ∈ oddBlock k ↔ e ∈ (targetOddCells k).boundaryEdges ∧
      (e.2,e.1) ∈ (targetEvenCells k).boundaryEdges := by
  let t : Site := delta k
  let i : Fin 4 := evenI k
  let j : Fin 2 := evenJ k
  let A : CellTile := Terra1EvenOneTwoCompleteDispatcher.oddCells i
  let B : CellTile := Terra1EvenOneTwoCompleteDispatcher.evenCells j
  let L : List (Site × Site) := Terra1EvenOneTwoCompleteDispatcher.oddBlock i j
  let z : Site × Site := (e.1 - t, e.2 - t)
  have hlist : e ∈ oddBlock k ↔ z ∈ L := by
    change e ∈ L.map (transE t) ↔ (e.1 - t, e.2 - t) ∈ L
    exact mem_map_transE L t e
  have hsource : z ∈ L ↔ z ∈ CellTile.boundaryEdges A ∧
      (z.2,z.1) ∈ CellTile.boundaryEdges B :=
    Terra1EvenOneTwoCompleteDispatcher.odd_physical_iff i j z
  have hodd : e ∈ CellTile.boundaryEdges (shift A t) ↔
      z ∈ CellTile.boundaryEdges A := by
    exact AltItem5.mem_boundaryEdges_shift A t e
  have heven : (e.2,e.1) ∈ CellTile.boundaryEdges (shift B t) ↔
      (z.2,z.1) ∈ CellTile.boundaryEdges B := by
    change (e.2,e.1) ∈ CellTile.boundaryEdges (shift B t) ↔
      (e.2 - t,e.1 - t) ∈ CellTile.boundaryEdges B
    exact AltItem5.mem_boundaryEdges_shift B t (e.2,e.1)
  change e ∈ oddBlock k ↔ e ∈ CellTile.boundaryEdges (targetOddCells k) ∧
    (e.2,e.1) ∈ CellTile.boundaryEdges (targetEvenCells k)
  rw [(placement_cells k).1, (placement_cells k).2]
  exact hlist.trans (hsource.trans (and_congr hodd heven).symm)

/-- Exact even-directed physical membership, with the reversed list. -/
theorem even_physical_iff (k : Fin 4) (e : Site × Site) :
    e ∈ evenBlock k ↔ e ∈ (targetEvenCells k).boundaryEdges ∧
      (e.2,e.1) ∈ (targetOddCells k).boundaryEdges := by
  rw [reverse_order, mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- Both actual physical directions and their exact reverse order. -/
theorem physical_dispatch (k : Fin 4) :
    evenBlock k = reverseEdges (oddBlock k) ∧
    (∀ e, e ∈ oddBlock k ↔ e ∈ (targetOddCells k).boundaryEdges ∧
      (e.2,e.1) ∈ (targetEvenCells k).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock k ↔ e ∈ (targetEvenCells k).boundaryEdges ∧
      (e.2,e.1) ∈ (targetOddCells k).boundaryEdges) :=
  ⟨reverse_order k, odd_physical_iff k, even_physical_iff k⟩

end FLatticePaper.Tiles.Terra1OddOneTwoFourTranslations
