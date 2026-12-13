import FLatticePaper.Tiles.StandardAll
import FLatticePaper.Tiles.SurgicalAltTiles
import FLatticePaper.Tiles.PaperAltBase
import FLatticePaper.Tiles.CommonExtension

/-! # Neighbor reductions for alternate deck coverage

A containment of a standard child in three specified translates of its paper alternate child
implies the printed alternate covering statement. The translates use the child's modified deck.
-/

namespace FLatticePaper.Tiles.AltItem2NeighborCover

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles.Standard
open FLatticePaper.Tiles.StandardClause FLatticePaper.Tiles.SurgicalAltTiles
open FLatticePaper.Tiles.PaperAltBase

/-- The three phase-dependent translates of the odd paper alternate tile. -/
def oddNeighbors (w : Word) : Finset Site :=
  let d := (fracOdd w).modifiedDeck
  let T := altOddTile paperAltBaseTiles w
  if phase w = 0 then
    shift T (d.combine 0 (-1)) ∪ shift T (d.combine 0 0) ∪ shift T (d.combine 1 0)
  else
    shift T (d.combine 0 0) ∪ shift T (d.combine 1 (-1)) ∪ shift T (d.combine 1 0)

/-- The three phase-dependent translates of the even paper alternate tile. -/
def evenNeighbors (w : Word) : Finset Site :=
  let d := (fracEven w).modifiedDeck
  let T := altEvenTile paperAltBaseTiles w
  if phase w = 0 then
    shift T (d.combine 0 0) ∪ shift T (d.combine 0 1) ∪ shift T (d.combine 1 0)
  else
    shift T (d.combine (-1) 0) ∪ shift T (d.combine 0 0) ∪ shift T (d.combine 0 1)

/-- The odd standard child lies in the three alternate neighbors. -/
def OddNeighborContainment (w : Word) : Prop := oddTile w ⊆ oddNeighbors w

/-- The even standard child lies in the three alternate neighbors. -/
def EvenNeighborContainment (w : Word) : Prop := evenTile w ⊆ evenNeighbors w

private theorem shift_representative (d : PeriodDeck) (T : Finset Site) (i j : ℤ) {x : Site}
    (hx : x ∈ shift T (d.combine i j)) : ∃ y ∈ T, x - y ∈ d.span := by
  have hy : x - d.combine i j ∈ T := (mem_shift.mp hx)
  refine ⟨x - d.combine i j, hy, i, j, ?_⟩
  abel

private theorem covers_of_three (d : PeriodDeck) (S T : Finset Site)
    (i₁ j₁ i₂ j₂ i₃ j₃ : ℤ) (hcover : d.Covers S)
    (hsub : S ⊆ shift T (d.combine i₁ j₁) ∪ shift T (d.combine i₂ j₂) ∪
      shift T (d.combine i₃ j₃)) : d.Covers T := by
  apply DeckCoverage.covers_of_removed d hcover
  intro x hx _
  have hm := hsub hx
  rcases Finset.mem_union.mp hm with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact shift_representative d T i₁ j₁ h
    · exact shift_representative d T i₂ j₂ h
  · exact shift_representative d T i₃ j₃ h

private theorem covers_to_item2 (f : Fraction) (T : Finset Site) (h : f.modifiedDeck.Covers T) :
    AltItem2Covers T f.num f.den := by
  intro x
  obtain ⟨y, hy, hxy⟩ := h x
  refine ⟨y, hy, x - y, ?_, ?_⟩
  · rw [paperLattice_eq_combine]
    exact hxy
  · abel

/-- Odd alternate coverage follows from the odd three-neighbor containment. -/
theorem odd_covers_of_neighbor_containment (w : Word) (h : OddNeighborContainment w) :
    AltItem2Covers (altOddTile paperAltBaseTiles w)
      ((parentsAt w).current .odd).num ((parentsAt w).current .odd).den := by
  apply covers_to_item2 (fracOdd w)
  by_cases hp : phase w = 0
  · apply covers_of_three (fracOdd w).modifiedDeck (oddTile w) (altOddTile paperAltBaseTiles w)
      0 (-1) 0 0 1 0 (StandardAll.deck_covers_odd_all w)
    simpa [OddNeighborContainment, oddNeighbors, hp] using h
  · apply covers_of_three (fracOdd w).modifiedDeck (oddTile w) (altOddTile paperAltBaseTiles w)
      0 0 1 (-1) 1 0 (StandardAll.deck_covers_odd_all w)
    simpa [OddNeighborContainment, oddNeighbors, hp] using h

/-- Even alternate coverage follows from the even three-neighbor containment. -/
theorem even_covers_of_neighbor_containment (w : Word) (h : EvenNeighborContainment w) :
    AltItem2Covers (altEvenTile paperAltBaseTiles w)
      ((parentsAt w).current .even).num ((parentsAt w).current .even).den := by
  apply covers_to_item2 (fracEven w)
  by_cases hp : phase w = 0
  · apply covers_of_three (fracEven w).modifiedDeck (evenTile w) (altEvenTile paperAltBaseTiles w)
      0 0 0 1 1 0 (StandardAll.deck_covers_even_all w)
    simpa [EvenNeighborContainment, evenNeighbors, hp] using h
  · apply covers_of_three (fracEven w).modifiedDeck (evenTile w) (altEvenTile paperAltBaseTiles w)
      (-1) 0 0 0 0 1 (StandardAll.deck_covers_even_all w)
    simpa [EvenNeighborContainment, evenNeighbors, hp] using h

end FLatticePaper.Tiles.AltItem2NeighborCover
