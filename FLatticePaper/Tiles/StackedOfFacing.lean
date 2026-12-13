import FLatticePaper.Tiles.StackedStringConnected
import FLatticePaper.Tiles.StackedPaths

/-! # The stacked-string statement for facing words (a named proposition, no proof)

For a binary word `b` (a facing word: nonempty, head `q`, last letter `p`), `B(b) = Bp b` is its boundary path and `D(b) = Dp b`
its reversed path (`StackedPaths`). The stacked string of `b` is `stackedSites o b` (`StackedStringConnected`). The statement says
that every site lying on `B(b)` and on `D(b) + (0,1)` belongs to the stacked string of `b`. This is the induction hypothesis used in
Step 3 of `lemma:standard_tile_properties` (the sentence "x ∈ B(b) ∩ (D(b)+1), part of the stacked string for b"). -/

namespace FLatticePaper.Tiles.StackedOfFacing

open FLatticePaper.Tiles

/-- The sites of the walk of a boundary path `c` from the origin. -/
def walkSites (c : F2Word) : Set GInt := {z | z ∈ F2Word.walk (0, 0) c}

/-- **The stacked-string statement for facing words** (a named proposition; the induction that proves it is to be supplied). For every
facing word `b` (nonempty, head `q`, last letter `p`) and every site `x` on `B(b)` and on `D(b) + (0,1)`, the site `x` lies in the
horizontal stacked string `stackedSites .horizontal b`. The orientation is fixed to horizontal, the one Step 3 uses: in the vertical
orientation the claim fails (`b = q q q p`, `x = (3,2)`, see `StackedOrientCheck`). -/
def StackedOfFacingStatement : Prop :=
  ∀ (b : BinaryWord), b ≠ [] → b.head? = some Letter.q → b.getLast? = some Letter.p →
    ∀ x : Site, x ∈ walkSites (StackedPaths.Bp b) → x - (0, 1) ∈ walkSites (StackedPaths.Dp b) →
      x ∈ stackedSites Orientation.horizontal b

end FLatticePaper.Tiles.StackedOfFacing
