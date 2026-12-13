import FLatticePaper.Tiles.Even211GapPartition
import FLatticePaper.Tiles.Even211RealizationFromComplement
import FLatticePaper.Tiles.SolBoundedComplement

/-! Unconditional simple-tile realization at the literal even [two,one,one] word. -/
namespace FLatticePaper.Tiles.Even211SimpleRealization
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open ConnectedRowSegments Even211RowConnectivity AlternateEvenTwoOneOneCoverCondition
open SolEven211ComplementGaps Even211GapPartition Even211CandidateBounds
open Even211RealizationFromComplement

set_option maxRecDepth 8192 in
/-- The gap union is the candidate complement inside the exact padded box. -/
theorem gap_membership (z : GInt) : z ∈ rowUnion gaps ↔
    -21 ≤ z.1 ∧ z.1 ≤ 27 ∧ -1 ≤ z.2 ∧ z.2 ≤ 53 ∧ z ∉ candidate := by
  rw [gaps_iff_padded_complement, candidate_eq_rows]

set_option maxRecDepth 8192 in
/-- The actual candidate has a connected complement in the full integer plane. -/
theorem exterior_connected :
    ∀ x ∉ candidate, ∀ y ∉ candidate, Relation.ReflTransGen
      (fun a b : GInt => a ∉ candidate ∧ b ∉ candidate ∧ CellAdj a b) x y := by
  apply SolBoundedComplement.complement_connected_of_box
    (T := candidate) (U := rowUnion gaps) (lx := -21) (ux := 27) (ly := -1) (uy := 53)
  · intro z hz
    have hb := candidate_bounds z hz
    omega
  · norm_num
  · norm_num
  · exact gap_membership
  · exact gap_union_connected

/-- The actual even [two,one,one] alternate boundary piece has a simple cell realization. -/
theorem even_two_one_one_simple : ∃ T : CellTile, IsSimpleTile T ∧
    T.vertices ∩ JointFamilyPaper.paperJointData.altBdry (some [Digit.two, Digit.one, Digit.one]) false =
      AlternateBoundaryIntersection.evenBoundaryPiece [Digit.two, Digit.one, Digit.one] :=
  even_two_one_one_of_complement exterior_connected

end FLatticePaper.Tiles.Even211SimpleRealization
