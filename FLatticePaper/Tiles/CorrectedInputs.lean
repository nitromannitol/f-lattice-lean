import FLatticePaper.Tiles.TileStepAssembly
import FLatticePaper.Tiles.ClosedPathAssembly

/-! # Condition (C) at the corrected decompositions: the named inputs on the L-corrections

Two statements about the L-corrections inside the corrected decompositions after a `3` (`tOP`, `aEP`), used with the boundary
theorems (`CorrectedStdOdd`, `CorrectedAltEven`) to give their edge constants:
* `CorrectedLDisjointInput`: each L-correction does not meet the copy of the odd register `T(p_1)` that is not next to it (the
  full copy at the place of the L-correction does not meet it, `CorrectedStdOdd.opt_disjoint_three`,
  `ClosedPathAlt.altExclEven_of`; the L-correction itself is not inside that full copy, its heads straddle the copies of the
  register tile);
* `CorrectedChordInput`: the interior interfaces of `aEP`, of each L-correction with the copy of `T(q_1)` opposite to it: a point
  common to both L-corrections and that copy.
Numerics (words up to length 6): both hold at every word, in both orientations. -/

namespace FLatticePaper.Tiles.CorrectedInputs

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.StandardClause FLatticePaper.Tiles.ClosedPathAssembly
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.ChildGlue
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.TileStepAssembly
open FLatticePaper.Tiles.JointGlue (pieceVal)

/-- The pairs (L-entry, copy of the other register not next to it) of the odd standard decomposition after a `3`. -/
def lNonAdjOdd (w : Word) : List (ℕ × ℕ) := if W1Odd w then [(2, 1), (5, 0)] else [(3, 1), (4, 0)]

/-- The pairs (L-entry, copy of the other register not next to it) of the even alternate decomposition after a `3`. -/
def lNonAdjAltEven : List (ℕ × ℕ) := [(0, 5), (3, 4)]

/-- **The L-corrections do not meet the copies of the other register opposite to them**, in the two corrected decompositions
after a `3`, for the paper data (numerics: 179/179 words per orientation up to length 6). -/
def CorrectedLDisjointInput (D : JointData) : Prop :=
  D.S = WeakStepPaper.paperS → PaperAltBdry D → D.altBase = SurgicalAlt.PaperAltBaseCond →
  ∀ (f : Word → JSlice) (w : Word), GoodBelow D f w.length → CorrectedAfterThree w →
    (∀ e ∈ lNonAdjOdd w, ∀ p q : Piece, (tOP D f w)[e.1]? = some p → (tOP D f w)[e.2]? = some q →
      ∀ x ∈ p.placed, x ∉ q.placed) ∧
    (∀ e ∈ lNonAdjAltEven, ∀ p q : Piece, (aEP D f w)[e.1]? = some p → (aEP D f w)[e.2]? = some q →
      ∀ x ∈ p.placed, x ∉ q.placed)

/-- **The interior interfaces of the corrected even alternate decomposition after a `3`**: the two L-corrections and the copy of
`T(q_1)` opposite to each of them have a common point (numerics 179/179 per orientation up to length 6). With the cross half-turn
of the L-corrections and the doubled partners this fixes the constants of the two interfaces of an L-correction with the copy
opposite to it; those of the odd standard decomposition follow from them (`CorrectedEdges`). -/
def CorrectedChordInput (D : JointData) : Prop :=
  D.S = WeakStepPaper.paperS → PaperAltBdry D → D.altBase = SurgicalAlt.PaperAltBaseCond →
  ∀ (f : Word → JSlice) (w : Word), GoodBelow D f w.length → CorrectedAfterThree w →
    ∀ (a b c : ℕ), (a, b, c) = (0, 3, 2) ∨ (a, b, c) = (3, 0, 1) → ∀ p q r : Piece, (aEP D f w)[a]? = some p →
      (aEP D f w)[b]? = some q → (aEP D f w)[c]? = some r → ∃ z ∈ p.placed, z ∈ q.placed ∧ z ∈ r.placed

end FLatticePaper.Tiles.CorrectedInputs
