import FLatticePaper.Tiles.LOppTestsPlus
import FLatticePaper.Tiles.LOppTestsMinus
import FLatticePaper.Tiles.LSlotShort

/-! # The short even L-correction against the opposite copy of its even tile

At `v = w 1 3^k` with `w` not a base word, a point of the short even L-correction of `v` that lies in the copy of `T(q_0)`
opposite to it in the odd standard child of `v 3` lies in one sub-copy of that copy: the even register tile of `v` at
the offset `q0Off v (q₁^±)` (`OppSubStd`). In the corrected diagram this is a register implication between a piece
of the L entry, the opposite full copy and the sub-copy (`LOppFrame.physical` with `LOppTests*`). -/

namespace FLatticePaper.Tiles.LOppShort

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps LCorrecRecursion SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedColumnRuns CorrectedHeadColumn CorrectedEvenPlacement CorrectedPlacementFrames CorrectedPlacedDiagram
open CorrectedPlacedSources
open FLatticePaper.Tiles.LSlotShort (pieces_in prefix_nonbase)
open FLatticePaper.Tiles.CorrectedCellsBands (Band horizontal_iff vertical_iff)
open FLatticePaper.Tiles.ConnectedAltL (eStemPos)
open FLatticePaper.Tiles.TileHalfTurnL (eBridgePos)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)

private abbrev O (w : Word) := domOdo (oddTile w)
private abbrev E (w : Word) := domOdo (evenTile w)
private abbrev AO (w : Word) := domOdo (altOddT w)
private abbrev AE (w : Word) := domOdo (altEvenT w)
private abbrev eHead := JointRot.eHead cellData O E AO AE
private abbrev ePre (v : Word) := stripTrailing Digit.three v

/-! ### The offsets -/

set_option hygiene false in
local macro "offsets" : tactic => `(tactic| (
  have ev : ePre v++List.replicate (trailingCount Digit.three v) .three = v := JointRot.strip_append_replicate _ _
  obtain ⟨a,b,c,d⟩ := ev ▸ three_periods (ePre v) (trailingCount Digit.three v)
  have ew : ePre v++List.replicate (trailingCount Digit.three v+1) .three = v++[.three] := by
    rw [List.replicate_succ',←List.append_assoc,ev]
  obtain ⟨a',b',c',d'⟩ := ew ▸ three_periods (ePre v) (trailingCount Digit.three v+1)
  have hw : W1Odd (v++[.three])=W1Odd v := JointRot.phase_snoc_three v))

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
/-- The full copy opposite to the L entry of sign `plus` in the common frame. -/
theorem opp_offset (v : Word) (plus : Bool) :
    evenOff v plus false+(periods v).origin (W1Odd v) false+
      (if plus then p0Off (v++[Digit.three]) .q1DMinus-p0Off (v++[Digit.three]) .q1DPlus
        else p0Off (v++[Digit.three]) .q1DPlus-p0Off (v++[Digit.three]) .q1DMinus) =
      (periods v).full (W1Odd v) (!plus) false := by
  offsets
  cases h : W1Odd v <;> cases plus
  all_goals apply Prod.ext
  all_goals simp [evenOff,Periods.origin,Periods.full,periods,p0Off,offsetP0,length,stemPrefix,hw,h,
    a,b,c,d,a',b',c',d']
  all_goals ring

set_option linter.unusedSimpArgs false in
/-- The sub-copy `q₁^±` of the even standard decomposition of `v` in the common frame. -/
theorem sub_offset (v : Word) (plus : Bool) :
    q0Off v (if plus then .q1Plus else .q1Minus) =
      (if plus then (if W1Odd v then (periods v).a else 0)
        else (if W1Odd v then (periods v).b+(periods v).b else (periods v).a+(periods v).b+(periods v).b)) := by
  offsets
  cases h : W1Odd v <;> cases plus <;> simp [q0Off,offsetQ0,periods,stemPrefix,h,a,b]

/-- The periods of the even register of `v`. -/
theorem sub_periods (v : Word) :
    (periods v).fullU-(periods v).a = vQ1 v ∧ (periods v).fullV-(periods v).b-(periods v).b = vQ2 v := by
  offsets
  constructor
  · rw [c]; simp only [periods, length, stemPrefix]; push_cast
    rw [add_smul, one_smul]; abel
  · rw [d]; simp only [periods, length, stemPrefix]; push_cast
    rw [show (2*((trailingCount Digit.three v : ℤ)+1)) = 2*(trailingCount Digit.three v : ℤ)+1+1 by ring,
      add_smul, add_smul, one_smul]; abel

theorem arith (plus : Bool) : LOppFrame.Arith true plus := by
  cases plus
  · exact LOppTestsMinus.arith
  · exact LOppTestsPlus.arith

/-- **The short L entry meets the opposite copy inside its sub-copy** (`OppSubStd` at a word whose head register
is not a base word; `oppStd` and `oppSub` written out). -/
theorem opp_sub (x : Digit) (xs v : Word) (base : ¬ IsBase (x::xs)) (pre : stemPrefix v=(x::xs)++[exit true])
    (plus : Bool) (y : Site) (hy : y ∈ evenLCells v plus false)
    (hd : y-(if plus then p0Off (v++[Digit.three]) .q1DMinus-p0Off (v++[Digit.three]) .q1DPlus
        else p0Off (v++[Digit.three]) .q1DPlus-p0Off (v++[Digit.three]) .q1DMinus) ∈ evenTile v) :
    y-(if plus then p0Off (v++[Digit.three]) .q1DMinus-p0Off (v++[Digit.three]) .q1DPlus
        else p0Off (v++[Digit.three]) .q1DPlus-p0Off (v++[Digit.three]) .q1DMinus)-
      q0Off v (if plus then .q1Plus else .q1Minus) ∈
      (regOdo cellData (fun x => domOdo (oddTile x)) (fun x => domOdo (evenTile x)) (regsAt v).2 false).dom := by
  have phase : decide (CorrectedRegisterDiagram.orientation true (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even)≠1)
      = W1Odd v := by
    rw [orientation_phase v (x::xs) true pre]; cases W1Odd v <;> decide
  have so := opp_offset v plus
  generalize hD : (if plus then p0Off (v++[Digit.three]) .q1DMinus-p0Off (v++[Digit.three]) .q1DPlus
        else p0Off (v++[Digit.three]) .q1DPlus-p0Off (v++[Digit.three]) .q1DMinus) = D at hd so ⊢
  obtain ⟨i,hi⟩ := pieces_in x xs v base true pre plus y hy
  have h4 : (LOppFrame.block (periods v) (length v) true (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even)
      (decide (CorrectedRegisterDiagram.orientation true (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even)≠1))
      plus 4).mem (y+evenOff v plus false+(periods v).origin (W1Odd v) false) := by
    cases plus
    all_goals
      simp only [LOppFrame.block, diagram, phase, Bool.false_eq_true, if_false, if_true, Bool.not_true,
        Bool.not_false, Block.mem] at so ⊢
      rw [← so, show ∀ A B C : Site, A+B+C-(B+C+D) = A-D from fun A B C => by abel, ← full_band]
      exact hd
  have h5 := LOppFrame.physical x xs v base true plus pre (arith plus)
    (y+evenOff v plus false+(periods v).origin (W1Odd v) false) i (by
      rw [phase]
      show (LOppFrame.block _ _ _ _ _ _ i.val).mem _
      fin_cases i <;> exact hi) h4
  have one_mem : Digit.one ∈ v := by
    have h := JointRot.strip_append_replicate Digit.three v
    rw [← h]; change Digit.one ∈ stemPrefix v ++ _; rw [pre]; simp [exit]
  have hv : ¬ IsBase v := by
    rintro (h|h|h)
    · rw [h] at one_mem; simp at one_mem
    · exact absurd (h _ one_mem) (by decide)
    · exact absurd (h _ one_mem) (by decide)
  obtain ⟨-,⟨V,hV⟩⟩ := JointRot.regs_some v hv
  have hq : SiteInduction.curE V = _ := (JointRot.parents_of_regs v).2 V hV
  rw [hV]
  change _ ∈ evenTile V
  rw [CorrectedCellsBands.even_band, hq]
  change Band (vQ1 v) (vQ2 v) 0 0 _
  rw [← (sub_periods v).1, ← (sub_periods v).2]
  have sq := sub_offset v plus
  cases plus
  all_goals
    simp only [LOppFrame.block, diagram, phase, Bool.false_eq_true, if_false, if_true, Bool.not_true,
      Bool.not_false, Block.mem] at h5 so sq ⊢
    rw [← so, show ∀ A B C O : Site, A+B+C-(B+C+D+O) = A-D-O from fun A B C O => by abel] at h5
    rw [sq]
    exact h5

end FLatticePaper.Tiles.LOppShort
