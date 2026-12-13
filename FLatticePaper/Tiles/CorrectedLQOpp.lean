import FLatticePaper.Tiles.CorrectedLQFam
import FLatticePaper.Tiles.CorrectedLAdjacentP
import FLatticePaper.Tiles.CorrectedHeadHeights

/-! # The L entries of the odd standard decomposition against the opposite Q copies (after `1 3^k 3`, `k ≥ 1`)

In the odd standard decomposition of `w = u 3` with `u = v 3`, the short even L-correction `L` of `u` (an entry, at
`evenOff u`) meets the copy of `T(q_1) = evenTile u` on the other side of its slot. The alternate odometer `G` of `u` is a
common extension: every piece of `L` is a piece of the flattened decomposition `aEP` of `u` moved by one translation `t` and one
affine change `α` (the first stem is the odd copy, the next pieces those of the elongated L-correction of `v` of the same sign
(`CorrectedLAdjacentP.snoc_three`), and the last head is the first head of the other sign, `column_end`), so `L = G(· - t) + c`
up to `α` (`lShort_ext`). When the word before the run of threes ends with a `1`, the overlap with the opposite copy lies in its
sub-copy `Q^±` of `T(q_1)` (`OppSubStd`, a statement about sets), which is the same translate of the Q entry of `aEP` of `u`
adjacent to the other L entry (`opp_off`, `opp_aff`); so the two entries differ by a constant on their overlap (`opp_std`). -/

namespace FLatticePaper.Tiles.CorrectedLQOpp

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.JointGlue (pieceVal)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase oddTile evenTile)
open FLatticePaper.Tiles.TileCompatInputs (PairCompat)
open FLatticePaper.Tiles.TileStepAssembly (aEP tOP tEP)
open FLatticePaper.Tiles.LCorrecProps (evenLCells cellData domOdo)
open FLatticePaper.Tiles.CorrectedHeadColumn (evenOff)
open FLatticePaper.Tiles.CorrectedEvenRows (start)
open FLatticePaper.Tiles.CorrectedHeadHeights (outerAff)
open FLatticePaper.Tiles.CorrectedLAdjacentP (startAff moved)
open FLatticePaper.Tiles.CorrectedLQ (offQ affQ aEP_entries)

/-! ### The offsets -/

private theorem snoc1 (v : Word) :
    stripTrailing Digit.three v ++ List.replicate (trailingCount Digit.three v + 1) Digit.three = v ++ [Digit.three] := by
  rw [List.replicate_succ', ← List.append_assoc, JointRot.strip_append_replicate]

private theorem snoc2 (v : Word) :
    stripTrailing Digit.three v ++ List.replicate (trailingCount Digit.three v + 2) Digit.three =
      v ++ [Digit.three] ++ [Digit.three] := by
  rw [List.replicate_succ', ← List.append_assoc, snoc1]

set_option maxHeartbeats 400000 in
/-- **The heads of `v 3` are those of `v` moved** by the translation and the affine change of `snoc_three`. -/
theorem head_moved (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer) (v : Word) (plus : Bool) (i : ℕ) :
    (JointRot.eHead S pO pE aO aE (v ++ [Digit.three]) plus i).off =
        (JointRot.eHead S pO pE aO aE v plus i).off +
          (evenLInitOff (v ++ [Digit.three]) plus - start v plus true + evenOff v plus true) ∧
    (JointRot.eHead S pO pE aO aE (v ++ [Digit.three]) plus i).aff =
        (JointRot.eHead S pO pE aO aE v plus i).aff +
          (evenLInitAff (v ++ [Digit.three]) plus - startAff v plus true + outerAff v plus true) := by
  have p0 := (JointRot.strip_append_replicate Digit.three v) ▸
    JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v)
  have p1 := snoc1 v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 1)
  have o1 : W1Odd (v ++ [Digit.three]) = W1Odd v := ConnectedAltL.W1Odd_snoc_three v
  have s1 : stripTrailing Digit.three (v ++ [Digit.three]) = stripTrailing Digit.three v := by
    rw [JointRot.stripTrailing_snoc]; rfl
  have t1 : trailingCount Digit.three (v ++ [Digit.three]) = trailingCount Digit.three v + 1 := by
    rw [JointRot.trailingCount_snoc]; rfl
  simp only [JointRot.eHead, JointRot.eK, s1, t1, o1, start, startAff, evenOff, outerAff, evenLInitOff, evenLInitAff,
    q0Off, q0Aff, altOff, altAff, vP1, vP2, vQ1, vQ2, aP2, p0, p1]
  cases plus <;> cases h : W1Odd v <;> cases s : decide ((stripTrailing Digit.three v).getLast? = some Digit.two)
  all_goals constructor <;> apply Prod.ext
  all_goals simp [evenKCoeff, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts, SurgicalDict.offsetQ0, SurgicalAlt.coeffOff,
    SurgicalAlt.coeffAffine, pairAffine, offsetA, texV1Odd, texV1Even, texV2]
  all_goals ring

set_option maxHeartbeats 400000 in
/-- **The ends of the head column** in the elongated L entries of `aEP` of `v 3`: the head `2(k + 1)` of one sign, placed with
its entry, is the head `0` of the other sign placed with its entry. -/
theorem column_end (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer) (v : Word) (plus : Bool) :
    (JointRot.eHead S pO pE aO aE v plus (2 * (trailingCount Digit.three v + 1))).off + evenOff v plus true =
        (JointRot.eHead S pO pE aO aE v (!plus) 0).off + evenOff v (!plus) true ∧
    (JointRot.eHead S pO pE aO aE v plus (2 * (trailingCount Digit.three v + 1))).aff + outerAff v plus true =
        (JointRot.eHead S pO pE aO aE v (!plus) 0).aff + outerAff v (!plus) true := by
  have p0 := (JointRot.strip_append_replicate Digit.three v) ▸
    JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v)
  have p1 := snoc1 v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 1)
  have o1 : W1Odd (v ++ [Digit.three]) = W1Odd v := ConnectedAltL.W1Odd_snoc_three v
  simp only [JointRot.eHead, JointRot.eK, o1, evenOff, outerAff, evenLInitOff, evenLInitAff, q0Off, q0Aff, altOff, altAff,
    vP1, vP2, vQ1, vQ2, aP2, p0, p1]
  cases plus <;> cases h : W1Odd v <;> cases s : decide ((stripTrailing Digit.three v).getLast? = some Digit.two)
  all_goals constructor <;> apply Prod.ext
  all_goals simp [evenKCoeff, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts, SurgicalDict.offsetQ0, SurgicalAlt.coeffOff,
    SurgicalAlt.coeffAffine, pairAffine, offsetA, texV1Odd, texV1Even, texV2]
  all_goals ring

/-- The offset of the Q copy of `tOP` of `w` opposite to the slot of `L^±`. -/
def oppOff (w : Word) (plus : Bool) : Site :=
  if plus then p0Off w .q1DMinus + (if W1Odd w then 0 else vQ1 w) else p0Off w .q1DPlus + (if W1Odd w then vQ1 w else 0)

/-- Its affine factor. -/
def oppAff (w : Word) (plus : Bool) : Site := p0Aff w (if plus then .q1DMinus else .q1DPlus)

/-- The sub-copy of `T(q_1)` in `tEP` of `u` that the opposite copy shows to `L^±`. -/
def oppSub (plus : Bool) : SurgicalDict.Q0Piece := if plus then .q1Plus else .q1Minus

set_option maxHeartbeats 400000 in
/-- **The opposite sub-copy is a translate of the Q entry of `aEP` of `v 3`** adjacent to the other L entry, by the translation
of the L-correction (offsets). -/
theorem opp_off (v : Word) (plus : Bool) :
    q0Off (v ++ [Digit.three]) (oppSub plus) + oppOff (v ++ [Digit.three] ++ [Digit.three]) plus =
      offQ (v ++ [Digit.three]) (!plus) +
        (evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - start v plus true)) := by
  have p1 := snoc1 v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 1)
  have p2 := snoc2 v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 2)
  have o1 : W1Odd (v ++ [Digit.three]) = W1Odd v := ConnectedAltL.W1Odd_snoc_three v
  have o2 : W1Odd (v ++ [Digit.three] ++ [Digit.three]) = W1Odd v := by rw [ConnectedAltL.W1Odd_snoc_three, o1]
  simp only [oppSub, oppOff, offQ, evenOff, start, evenLInitOff, q0Off, p0Off, altOff, vP1, vP2, vQ1, vQ2, o1, o2, p1,
    p2]
  cases plus <;> cases h : W1Odd v
  all_goals apply Prod.ext
  all_goals simp [SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts, SurgicalDict.offsetQ0, SurgicalDict.offsetP0,
    SurgicalAlt.coeffOff, texV1Odd, texV1Even, texV2]
  all_goals ring

set_option maxHeartbeats 400000 in
/-- **The opposite sub-copy is a translate of the Q entry of `aEP` of `v 3`** (affine factors). -/
theorem opp_aff (v : Word) (plus : Bool) :
    q0Aff (v ++ [Digit.three]) (oppSub plus) + oppAff (v ++ [Digit.three] ++ [Digit.three]) plus =
      affQ (v ++ [Digit.three]) (!plus) +
        (outerAff (v ++ [Digit.three]) plus false + (evenLInitAff (v ++ [Digit.three]) plus - startAff v plus true)) := by
  have p1 := snoc1 v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 1)
  have p2 := snoc2 v ▸ JointRot.parents_append_threes (stripTrailing Digit.three v) (trailingCount Digit.three v + 2)
  have o1 : W1Odd (v ++ [Digit.three]) = W1Odd v := ConnectedAltL.W1Odd_snoc_three v
  have o2 : W1Odd (v ++ [Digit.three] ++ [Digit.three]) = W1Odd v := by rw [ConnectedAltL.W1Odd_snoc_three, o1]
  simp only [oppSub, oppAff, affQ, outerAff, startAff, evenLInitAff, q0Aff, p0Aff, altAff, aP2, o1, o2, p1, p2]
  cases plus <;> cases h : W1Odd v
  all_goals apply Prod.ext
  all_goals simp [SurgicalAlt.altQ0Coeff, SurgicalAlt.coeffAffine, pairAffine, offsetA]
  all_goals ring

end FLatticePaper.Tiles.CorrectedLQOpp
