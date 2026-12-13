import FLatticePaper.Tiles.LStepAssembly
import FLatticePaper.Tiles.LAgree

/-! # The adjacency of the pieces of the L-corrected decompositions (a named input)

`LAdjacencyInput`: at a prefix that is not a base word, two pieces of the L-corrected decomposition (`oddPs`, `evenPs`) meet only
if they are consecutive stems, consecutive heads, or two of the last stem, the bridge and the first head (`LAgree.LEdge`). The
proof of `lemma:l_correct_existence` states that tiles in each part that are not consecutive are disjoint and that every closed
path of overlapping pieces lies in the triangle. Checked numerically for every word of length at most 5, both signs and
elongations (`tmp-w7/lor/lgraph.py`). -/

namespace FLatticePaper.Tiles.LAdjacency

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase)

/-- **The adjacency of the L pieces**, at prefixes that are not base words, for the text data. -/
def LAdjacencyInput (D : JointData) : Prop :=
  D.S = WeakStepPaper.paperS → D.altBase = SurgicalAlt.PaperAltBaseCond → PaperAltBdry D →
    ∀ (f : Word → JSlice) (w : Word), GoodBelow D f w.length → ∀ plus elong : Bool,
      (OddLDefined w → ¬ IsBase (stripTrailing Digit.two w) →
        ∀ (i j : ℕ) (p q : Piece), i < j → (LStepAssembly.oddPs D f w plus elong)[i]? = some p →
          (LStepAssembly.oddPs D f w plus elong)[j]? = some q → ∀ x, x ∈ p.placed → x ∈ q.placed →
            LAgree.LEdge (trailingCount Digit.two w) i j) ∧
      (EvenLDefined w → ¬ IsBase (stripTrailing Digit.three w) →
        ∀ (i j : ℕ) (p q : Piece), i < j → (LStepAssembly.evenPs D f w plus elong)[i]? = some p →
          (LStepAssembly.evenPs D f w plus elong)[j]? = some q → ∀ x, x ∈ p.placed → x ∈ q.placed →
            LAgree.LEdge (trailingCount Digit.three w) i j)

/-- The two kinds of pairs of `evenLPieces` at the prefixes `2^j 1` that the bound of the t-coordinate does not separate: the
bridge (index `k + 1`) and a head after the first (index at least `k + 3`), and two heads at least two apart. -/
def BaseHeadPair (k m m' : ℕ) : Prop := (m = k + 1 ∧ k + 3 ≤ m') ∨ (k + 2 ≤ m ∧ m + 2 ≤ m')

/-- **The heads at the prefixes `2^j 1`** (for the even L-corrections): the base alternate odd tile of `2^j` has t-width `2T + 1`,
so these pairs meet the same t-level at one point, and their disjointness needs the explicit base alternate tiles. The same pairs
of the odd L-corrections at `3^j 1` follow by the rotation. -/
def LAdjacencyBaseHeadsInput (D : JointData) : Prop :=
  D.S = WeakStepPaper.paperS → D.altBase = SurgicalAlt.PaperAltBaseCond → PaperAltBdry D →
    ∀ (f : Word → JSlice) (w : Word), GoodBelow D f w.length → ∀ plus elong : Bool, EvenLDefined w →
      (∃ j : ℕ, stripTrailing Digit.three w = List.replicate j Digit.two ++ [Digit.one]) →
      ∀ (m m' : ℕ) (p q : Piece), BaseHeadPair (trailingCount Digit.three w) m m' →
        (LStepAssembly.evenPs D f w plus elong)[m]? = some p → (LStepAssembly.evenPs D f w plus elong)[m']? = some q →
        ∀ x, x ∈ p.placed → x ∉ q.placed

end FLatticePaper.Tiles.LAdjacency
