import FLatticePaper.Tiles.LAdjacencyProof
import FLatticePaper.Tiles.LBaseHeads

/-! # The adjacency of the L pieces for every joint data

The heads at the prefixes `2^j 1` (`LBaseHeads.baseHeads`) give the named premise `LAdjacency.LAdjacencyBaseHeadsInput`, and with
it `LAdjacencyProof.lAdjacency_of` gives `LAdjacency.LAdjacencyInput`. -/

namespace FLatticePaper.Tiles.LAdjacencyPaper

open FLatticePaper.Tiles.JointFamily

theorem lAdjacencyBaseHeads (D : JointData) : LAdjacency.LAdjacencyBaseHeadsInput D :=
  fun hS hA _ f w hg plus elong _ hj m m2 p q hpair hp hq => LBaseHeads.baseHeads D hS hA f w hg plus elong hj m m2 p q hpair hp hq

/-- **The adjacency of the L pieces.** -/
theorem lAdjacencyInput (D : JointData) : LAdjacency.LAdjacencyInput D :=
  LAdjacencyProof.lAdjacency_of D (lAdjacencyBaseHeads D)

end FLatticePaper.Tiles.LAdjacencyPaper
