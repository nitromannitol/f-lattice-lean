import FLatticePaper.Section9.IdentLeafRead

/-!
# Placements by tile and source type

`PlacementInPart ts ss` is `PlacementPart ts ss` (the placements inside the part of the child),
kept under this name for `identificationStatement_of_rest`; the four parts give
`PlacementStatement`.
-/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause

/-- The placements inside the part of the child for the tile types satisfying `ts` and the
sources of types satisfying `ss`: the same as `PlacementPart ts ss`. -/
abbrev PlacementInPart (ts ss : TileType → Prop) : Prop := PlacementPart ts ss

/-- The four parts give the placements inside the part of the child. -/
theorem placementStatement_of_parts
    (h1 : PlacementPart ChartOneType StdType)
    (h2 : PlacementPart ChartOneType (fun t => ¬ StdType t))
    (h3 : PlacementPart (fun t => ¬ ChartOneType t) StdType)
    (h4 : PlacementPart (fun t => ¬ ChartOneType t) (fun t => ¬ StdType t)) :
    PlacementStatement := by
  intro f hf w hw hb t _ l hl u t' hs _
  by_cases ht : ChartOneType t <;> by_cases hs' : StdType t'
  · exact h1 f hf w hw hb t ht l hl u t' hs hs'
  · exact h2 f hf w hw hb t ht l hl u t' hs hs'
  · exact h3 f hf w hw hb t ht l hl u t' hs hs'
  · exact h4 f hf w hw hb t ht l hl u t' hs hs'

end FLatticePaper.Section9.Ident
