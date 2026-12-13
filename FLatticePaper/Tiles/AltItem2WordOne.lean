import FLatticePaper.Tiles.AltItem2NeighborCover

/-! # Alternate coverage at the word one

The odd and even standard children lie in their selected alternate neighbors. -/

namespace FLatticePaper.Tiles.AltItem2WordOne

open FLatticePaper.Farey
open FLatticePaper.Tiles.AltItem2NeighborCover
open FLatticePaper.Tiles.SurgicalAltTiles FLatticePaper.Tiles.PaperAltBase

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem odd_one_neighbor_containment : OddNeighborContainment [Digit.one] := by
  unfold OddNeighborContainment
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem even_one_neighbor_containment : EvenNeighborContainment [Digit.one] := by
  unfold EvenNeighborContainment
  decide

theorem odd_one_alt_item2 :
    AltItem2Covers (altOddTile paperAltBaseTiles [Digit.one])
      ((parentsAt [Digit.one]).current .odd).num ((parentsAt [Digit.one]).current .odd).den :=
  odd_covers_of_neighbor_containment [Digit.one] odd_one_neighbor_containment

theorem even_one_alt_item2 :
    AltItem2Covers (altEvenTile paperAltBaseTiles [Digit.one])
      ((parentsAt [Digit.one]).current .even).num ((parentsAt [Digit.one]).current .even).den :=
  even_covers_of_neighbor_containment [Digit.one] even_one_neighbor_containment


end FLatticePaper.Tiles.AltItem2WordOne
