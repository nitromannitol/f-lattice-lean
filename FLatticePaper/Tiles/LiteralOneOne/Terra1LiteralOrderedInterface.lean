import FLatticePaper.Tiles.LiteralOneOne.Terra1PhaseZeroLiteralOddBottom
import FLatticePaper.Tiles.LiteralOneOne.Terra1PhaseZeroLiteralEvenTop
import FLatticePaper.Tiles.LiteralOneOne.SolPlacedCanonicalBottom
import FLatticePaper.Tiles.LiteralOneOne.Terra1PlacedCanonicalTop
import FLatticePaper.Tiles.OppositeHorizontalOrder

set_option maxRecDepth 4096

namespace FLatticePaper.Tiles.Terra1LiteralOrderedInterface

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks ChildGlue
open Terra1PhaseZeroLiteral Terra1PhaseZeroLiteralOddBottom Terra1PhaseZeroLiteralEvenTop
open OppositeHorizontalOrder ThreeOneOddOrderedDispatch

/-- Odd-bottom edges filtered by the reversed physical even-boundary edge. -/
def sharedOddEdges : List (GInt × GInt) :=
  (edgesFrom p (oddBottom parent)).filter (fun e =>
    decide ((e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q)))

/-- Any edge on the placed odd bottom belongs to its physical boundary. -/
theorem odd_bottom_physical {e : GInt × GInt} (h : e ∈ edgesFrom p (oddBottom parent)) :
    e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p) := by
  have hw := OverlapSides.boundary_odd parent
  have hf := ((isBoundaryWordAt_iff _ 0 _).mp hw).2
  have hp : IsBoundaryFrom (shift (cellTileOf (oddTile parent)) p) p
      (boundaryWordOf (oddBottom parent) (oddRight parent)) := by
    simpa only [shift, zero_add] using
      isBoundaryFrom_translate (cellTileOf (oddTile parent)) 0 p _ hf
  exact SeamBase.mem_boundary_of_prefix hp h

/-- The filtered list contains exactly the actual shared directed boundary edges. -/
theorem mem_sharedOddEdges (e : GInt × GInt) :
    e ∈ sharedOddEdges ↔
      e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q) := by
  simp only [sharedOddEdges, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hb,he⟩
    exact ⟨odd_bottom_physical hb,he⟩
  · rintro ⟨ho,he⟩
    have hx : e.1 ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile parent)) p)
        (shift (cellTileOf (evenTile parent)) q) := ⟨e,ho,he,Or.inl rfl⟩
    have hy : e.2 ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile parent)) p)
        (shift (cellTileOf (evenTile parent)) q) := ⟨e,ho,he,Or.inr rfl⟩
    have hb := SolPlacedCanonicalBottom.odd_bottom_edge parent p ho
      (literal_odd_bottom e.1 hx) (literal_odd_bottom e.2 hy)
    exact ⟨hb,he⟩

/-- Reversing the filtered physical shared edges preserves their order on the even top. -/
theorem shared_reversed_sublist :
    (reverseEdges sharedOddEdges).Sublist
      (edgesFrom (q + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent))
        ((evenBottom parent).map Unit4.neg)) := by
  apply oppositeHorizontalReverseSublist p
    (q + F2Word.sum (evenBottom parent) + F2Word.sum (evenRight parent))
    (oddBottom parent) ((evenBottom parent).map Unit4.neg) sharedOddEdges
  · exact StandardSimple.oddBottom_letters parent
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    rcases StandardSimple.evenBottom_letters parent t ht with h | h <;> subst t <;> decide
  · exact List.filter_sublist
  · intro e he
    obtain ⟨ho,hrev⟩ := (mem_sharedOddEdges e).1 he
    have hx : e.1 ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile parent)) p)
        (shift (cellTileOf (evenTile parent)) q) := ⟨e,ho,hrev,Or.inl rfl⟩
    have hy : e.2 ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile parent)) p)
        (shift (cellTileOf (evenTile parent)) q) := ⟨e,ho,hrev,Or.inr rfl⟩
    exact Terra1PlacedCanonicalTop.even_top_edge parent q hrev
      (literal_even_top e.2 hy) (literal_even_top e.1 hx)

#print axioms OppositeHorizontalOrder.oppositeHorizontalReverseSublist
#print axioms odd_bottom_physical
#print axioms mem_sharedOddEdges
#print axioms shared_reversed_sublist

end FLatticePaper.Tiles.Terra1LiteralOrderedInterface
