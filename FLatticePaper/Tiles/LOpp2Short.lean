import FLatticePaper.Tiles.LOpp2TestsPlus
import FLatticePaper.Tiles.LOpp2TestsMinus
import FLatticePaper.Tiles.LOppShort

/-! # The short even L-correction against the opposite copy of its even tile, after a `2`

At `v = w 2 3^k` with `k ≥ 1` and `w` not a base word, a point of the short even L-correction of `v` that lies in the copy
of `T(q_0)` opposite to it in the odd standard child of `v 3` lies in the even register tile of `v` at `q0Off v (q₁^±)` or
in the odd register tile at `pSubOff v ±` (`OppSubStd2`, the set part), by the register implication
`LOpp2Frame.physical` with `LOpp2Tests*`. -/

namespace FLatticePaper.Tiles.LOpp2Short

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps LCorrecRecursion SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedColumnRuns CorrectedHeadColumn CorrectedEvenPlacement CorrectedPlacementFrames CorrectedPlacedDiagram
open CorrectedPlacedSources
open FLatticePaper.Tiles.LSlotShort (pieces_in prefix_nonbase)
open FLatticePaper.Tiles.LOppShort (opp_offset sub_offset sub_periods)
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

theorem arith (plus : Bool) : LOpp2Frame.Arith false plus := by
  cases plus
  · exact LOpp2TestsMinus.arith
  · exact LOpp2TestsPlus.arith

set_option linter.unusedSimpArgs false in
/-- The odd sub-copy `pSubOff v ±` of the even standard decomposition of `v` in the common frame. -/
theorem psub_offset (v : Word) (plus : Bool) :
    (if plus then q0Off v .p1DMinus else q0Off v .p1DPlus+vP2 v) =
      (if plus then (if W1Odd v then ((periods v).fullU-(periods v).a)+((periods v).fullV-(periods v).b-(periods v).b)
          else (periods v).fullV-(periods v).b-(periods v).b)
        else (if W1Odd v then 0 else (periods v).fullU-(periods v).a)+(periods v).b) := by
  have ev := JointRot.strip_append_replicate Digit.three v
  obtain ⟨_,b,_,_⟩ := ev ▸ three_periods (stemPrefix v) (trailingCount Digit.three v)
  have eb : vP2 v = (periods v).b := b
  obtain ⟨h1,h2⟩ := sub_periods v
  cases hw : W1Odd v <;> cases plus <;>
    simp only [q0Off,offsetQ0,hw,← h1,← h2,eb,if_true,if_false,Bool.false_eq_true,zero_add]

/-- **The short L entry meets the opposite copy inside one of its two sub-copies** (the set part of `OppSubStd2` at
a word whose head register is not a base word; `oppStd`, `oppSub` and `pSubOff` written out). -/
theorem opp_sub2 (x : Digit) (xs v : Word) (base : ¬ IsBase (x::xs)) (pre : stemPrefix v=(x::xs)++[exit false])
    (plus : Bool) (y : Site) (hy : y ∈ evenLCells v plus false)
    (hd : y-(if plus then p0Off (v++[Digit.three]) .q1DMinus-p0Off (v++[Digit.three]) .q1DPlus
        else p0Off (v++[Digit.three]) .q1DPlus-p0Off (v++[Digit.three]) .q1DMinus) ∈ evenTile v) :
    y-(if plus then p0Off (v++[Digit.three]) .q1DMinus-p0Off (v++[Digit.three]) .q1DPlus
        else p0Off (v++[Digit.three]) .q1DPlus-p0Off (v++[Digit.three]) .q1DMinus)-
      q0Off v (if plus then .q1Plus else .q1Minus) ∈
      (regOdo cellData (fun x => domOdo (oddTile x)) (fun x => domOdo (evenTile x)) (regsAt v).2 false).dom ∨
    y-(if plus then p0Off (v++[Digit.three]) .q1DMinus-p0Off (v++[Digit.three]) .q1DPlus
        else p0Off (v++[Digit.three]) .q1DPlus-p0Off (v++[Digit.three]) .q1DMinus)-
      (if plus then q0Off v .p1DMinus else q0Off v .p1DPlus+vP2 v) ∈
      (regOdo cellData (fun x => domOdo (oddTile x)) (fun x => domOdo (evenTile x)) (regsAt v).1 true).dom := by
  have phase : decide (CorrectedRegisterDiagram.orientation false (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even)≠1)
      = W1Odd v := by
    rw [orientation_phase v (x::xs) false pre]; cases W1Odd v <;> decide
  have so := opp_offset v plus
  generalize hD : (if plus then p0Off (v++[Digit.three]) .q1DMinus-p0Off (v++[Digit.three]) .q1DPlus
        else p0Off (v++[Digit.three]) .q1DPlus-p0Off (v++[Digit.three]) .q1DMinus) = D at hd so ⊢
  obtain ⟨i,hi⟩ := pieces_in x xs v base false pre plus y hy
  have h4 : (LOpp2Frame.block (periods v) (length v) false (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even)
      (decide (CorrectedRegisterDiagram.orientation false (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even)≠1))
      plus 4).mem (y+evenOff v plus false+(periods v).origin (W1Odd v) false) := by
    cases plus
    all_goals
      simp only [LOpp2Frame.block, diagram, phase, Bool.false_eq_true, if_false, if_true, Bool.not_true,
        Bool.not_false, Block.mem] at so ⊢
      rw [← so, show ∀ A B C : Site, A+B+C-(B+C+D) = A-D from fun A B C => by abel, ← full_band]
      exact hd
  have h56 := LOpp2Frame.physical x xs v base false plus pre (arith plus)
    (y+evenOff v plus false+(periods v).origin (W1Odd v) false) i (by
      rw [phase]
      show (LOpp2Frame.block _ _ _ _ _ _ i.val).mem _
      fin_cases i <;> exact hi) h4
  have hv : ¬ IsBase v := by
    have two_mem : Digit.two ∈ v := by
      have h := JointRot.strip_append_replicate Digit.three v
      rw [← h]; change Digit.two ∈ stemPrefix v ++ _; rw [pre]; simp [exit]
    have one_or : ∃ d ∈ v, d ≠ Digit.two := by
      obtain ⟨d,hd',hne⟩ : ∃ d ∈ x::xs, d ≠ Digit.two := by
        by_contra hc
        exact base (Or.inr (Or.inr fun d hd => by by_contra hne; exact hc ⟨d, hd, hne⟩))
      refine ⟨d, ?_, hne⟩
      have h := JointRot.strip_append_replicate Digit.three v
      rw [← h]
      change d ∈ stemPrefix v ++ _
      rw [pre]
      exact List.mem_append_left _ (List.mem_append_left _ hd')
    rintro (h|h|h)
    · rw [h] at two_mem; simp at two_mem
    · exact absurd (h _ two_mem) (by decide)
    · obtain ⟨d,hd',hne⟩ := one_or; exact hne (h d hd')
  obtain ⟨⟨U,hU⟩,⟨V,hV⟩⟩ := JointRot.regs_some v hv
  have hp : SiteInduction.curO U = _ := (JointRot.parents_of_regs v).1 U hU
  have hq : SiteInduction.curE V = _ := (JointRot.parents_of_regs v).2 V hV
  rw [hU, hV]
  change _ ∈ evenTile V ∨ _ ∈ oddTile U
  rw [CorrectedCellsBands.even_band, hq, CorrectedCellsBands.odd_band, hp]
  change Band (vQ1 v) (vQ2 v) 0 0 _ ∨ Band (vP1 v) (vP2 v) 0 0 _
  rw [← (sub_periods v).1, ← (sub_periods v).2]
  have ev := JointRot.strip_append_replicate Digit.three v
  obtain ⟨ea,eb,_,_⟩ := ev ▸ three_periods (stemPrefix v) (trailingCount Digit.three v)
  rw [ea, eb]
  change Band _ _ 0 0 _ ∨ Band (periods v).a (periods v).b 0 0 _
  have sq := sub_offset v plus
  have sp := psub_offset v plus
  rw [eb] at sp
  cases plus
  all_goals
    simp only [LOpp2Frame.block, diagram, phase, Bool.false_eq_true, if_false, if_true, Bool.not_true,
      Bool.not_false, Block.mem] at h56 so sq sp ⊢
    rw [← so, show ∀ A B C O : Site, A+B+C-(B+C+D+O) = A-D-O from fun A B C O => by abel,
      show ∀ A B C O : Site, A+B+C-(B+C+D+O) = A-D-O from fun A B C O => by abel] at h56
    rw [sq, sp]
    exact h56

/-- The bridge of the short correction is disjoint from the opposite
full even copy, for either sign and every length of the following three-run. -/
theorem bridge_disjoint (x : Digit) (xs v : Word) (base : ¬ IsBase (x :: xs))
    (pre : stemPrefix v = (x :: xs) ++ [exit false]) (plus : Bool) (y : Site)
    (hy : y - eBridgePos v plus ∈ bridgeE (stemPrefix v)) :
    y - (if plus then p0Off (v ++ [Digit.three]) .q1DMinus -
        p0Off (v ++ [Digit.three]) .q1DPlus else
        p0Off (v ++ [Digit.three]) .q1DPlus - p0Off (v ++ [Digit.three]) .q1DMinus) ∉ evenTile v := by
  have phase : decide (CorrectedRegisterDiagram.orientation false
      (-(parentsAt (x :: xs)).odd.det (parentsAt (x :: xs)).even) ≠ 1) = W1Odd v := by
    rw [orientation_phase v (x :: xs) false pre]
    cases W1Odd v <;> decide
  have hbase : ¬ IsBase (stemPrefix v) := prefix_nonbase v (x :: xs) false pre base
  let e := -(parentsAt (x :: xs)).odd.det (parentsAt (x :: xs)).even
  let z := y + evenOff v plus false + (periods v).origin (W1Odd v) false
  have hb : (LOpp2Frame.block (periods v) (length v) false e
      (decide (CorrectedRegisterDiagram.orientation false e ≠ 1)) plus 1).mem z := by
    change (LSlotFrame.block (periods v) (length v) false e
      (decide (CorrectedRegisterDiagram.orientation false e ≠ 1)) plus 1).mem z
    have heq : LSlotFrame.block (periods v) (length v) false e
        (decide (CorrectedRegisterDiagram.orientation false e ≠ 1)) plus 1 =
        ⟨(periods v).bridge (decide (CorrectedRegisterDiagram.orientation false e ≠ 1)) plus false,
          (periods v).u, (periods v).v, 0, 0⟩ := by
      cases plus <;> rfl
    rw [heq, phase]
    simp only [Block.mem]
    rw [← (LSlotShort.registers v hbase _).2]
    have he : eBridgePos v plus + evenOff v plus false = bridgeOffset v plus false := rfl
    have h := LSlotShort.member (p := (· ∈ bridgeE (stemPrefix v)))
      (E := evenOff v plus false) (C := (periods v).origin (W1Odd v) false)
      (R := (periods v).bridge (W1Odd v) plus false) (t := 0) hy
      (by rw [add_zero, he]; exact bridge_offset v plus false)
    simpa only [z, sub_zero] using h
  intro hD
  have so := LOppShort.opp_offset v plus
  generalize hDval : (if plus then p0Off (v ++ [Digit.three]) .q1DMinus -
      p0Off (v ++ [Digit.three]) .q1DPlus else p0Off (v ++ [Digit.three]) .q1DPlus -
      p0Off (v ++ [Digit.three]) .q1DMinus) = D at hD so
  have h4 : (LOpp2Frame.block (periods v) (length v) false e
      (decide (CorrectedRegisterDiagram.orientation false e ≠ 1)) plus 4).mem z := by
    dsimp only [z, e]
    cases plus
    all_goals
      simp only [LOpp2Frame.block, diagram, phase, Bool.false_eq_true, if_false, if_true,
        Bool.not_true, Bool.not_false, Block.mem] at so ⊢
      rw [← so, show ∀ A B C : Site, A + B + C - (B + C + D) = A - D from
        fun A B C => by abel, ← full_band]
      exact hD
  have harith : LOpp2Frame.BridgeArith false plus := by
    cases plus
    · exact LOpp2TestsMinus.bridge_arith
    · exact LOpp2TestsPlus.bridge_arith
  exact LOpp2Frame.bridge_physical x xs v base false plus pre harith z hb h4

end FLatticePaper.Tiles.LOpp2Short
