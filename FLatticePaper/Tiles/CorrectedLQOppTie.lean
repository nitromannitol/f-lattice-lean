import FLatticePaper.Tiles.CorrectedLQOppAlt
import FLatticePaper.Tiles.CorrectedLQFam

/-! # A common site of the opposite overlaps

The last elongated head of one sign is the second head of the other sign in the
alternate even decomposition. A point of that last head in its adjacent copy can
therefore compare the two overlap constants, because the second head belongs to
the short correction after a trailing three. -/

namespace FLatticePaper.Tiles.CorrectedLQOppTie

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily CorrectedLQ CorrectedLQFam LCorrecProps

private abbrev eHead :=
  JointRot.eHead cellData (fun v => domOdo (oddTile v)) (fun v => domOdo (evenTile v))
    (fun v => domOdo (altOddT v)) (fun v => domOdo (altEvenT v))

private theorem head_off (u : Word) (b : Bool) :
    (eHead u b (lastIdx u)).off + offL (u ++ [Digit.three]) b =
      (eHead u (!b) 1).off + offL (u ++ [Digit.three]) (!b) := by
  have h := CorrectedHeadColumn.last_even_head_off u b
  have hi : 2*(trailingCount Digit.three u+1) - 1 = lastIdx u := by unfold lastIdx; omega
  change (eHead u b (2*(trailingCount Digit.three u+1)-1)).off + offL (u ++ [Digit.three]) b =
      (eHead u (!b) 1).off + offL (u ++ [Digit.three]) (!b) at h
  rwa [hi] at h

/-- A contact of the opposite last head with its adjacent copy gives a common site for the comparison. -/
theorem tie_of_last_head (u : Word) (h3 : u.getLast? = some Digit.three) (plus : Bool) (y : Site)
    (hy : y ∈ lastHeadCells u (!plus)) (hQ : y - adjAlt (u ++ [Digit.three]) (!plus) ∈ evenTile u) :
    ∃ z ∈ evenLCells u plus false,
      z + offL (u ++ [Digit.three]) plus - offQ (u ++ [Digit.three]) (!plus) ∈ evenTile u ∧
      z + offL (u ++ [Digit.three]) plus - offL (u ++ [Digit.three]) (!plus) ∈ evenLCells u (!plus) true := by
  let w := u ++ [Digit.three]
  let z := y + offL w (!plus) - offL w plus
  have hc : 0 < trailingCount Digit.three u := by
    have h := List.dropLast_append_getLast? _ h3
    nth_rw 1 [← h]
    rw [JointRot.trailingCount_snoc]
    simp
  refine ⟨z, ?_, ?_, ?_⟩
  · unfold evenLCells
    rw [JointRot.evenLPieces_split]
    refine JointGlue.mem_pieceUnion.mpr
      ⟨eHead u plus 1, List.mem_append_right _ (List.mem_map.mpr ⟨1, List.mem_range.mpr ?_, rfl⟩), ?_⟩
    · simp only [Bool.false_eq_true, if_false]
      omega
    · have hoff := head_off u (!plus)
      rw [Bool.not_not] at hoff
      have hloc : z - (eHead u plus 1).off = y - (eHead u (!plus) (lastIdx u)).off := by
        dsimp [z,w]
        rw [sub_sub, add_comm (offL (u ++ [Digit.three]) plus), ← hoff]
        abel
      rw [JointRot.mem_placed, hloc]
      exact JointRot.mem_placed.mp hy
  · rw [offQ_eq]
    have he : z + offL w plus - (offL w (!plus) + adjAlt w (!plus)) =
        y - adjAlt w (!plus) := by dsimp [z]; abel
    exact he.symm ▸ hQ
  · have he : z + offL w plus - offL w (!plus) = y := by dsimp [z]; abel
    rw [he]
    unfold evenLCells
    rw [JointRot.evenLPieces_split]
    exact JointGlue.mem_pieceUnion.mpr
      ⟨eHead u (!plus) (lastIdx u), List.mem_append_right _
        (List.mem_map.mpr ⟨lastIdx u, List.mem_range.mpr (by simp [lastIdx]; omega), rfl⟩), hy⟩

end FLatticePaper.Tiles.CorrectedLQOppTie
