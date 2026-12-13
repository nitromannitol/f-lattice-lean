import FLatticePaper.Tiles.LAltTestsOnePlus
import FLatticePaper.Tiles.LAltTestsOneMinus
import FLatticePaper.Tiles.LAltTestsTwoPlus
import FLatticePaper.Tiles.LAltTestsTwoMinus
import FLatticePaper.Tiles.LSlotShort

/-! # The elongated even L-correction against the alternate translate of its even tile

At `v = w s 3^k` with `w` not a base word, a point of the elongated even L-correction `T^{L,±}(q_0)` of `v` whose translate
by the alternate shift `adjAlt` lies in `T(q_0)` lies on the vertical side of `T(q_0)` kept by the correction: in the
elongated corrected diagram of `v 3` such a point lies in the replaced copy and in its standard translate
(`LAltFrame.physical` with the register certificates `LAltTests*`), and the overlap of `T(q_0)` with its standard translate
lies on that side (`LSlotShort.right_side`, `LSlotShort.left_side`). -/

namespace FLatticePaper.Tiles.LAltShort

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps LCorrecRecursion SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedColumnRuns CorrectedHeadColumn CorrectedEvenPlacement CorrectedPlacementFrames CorrectedPlacedDiagram
open CorrectedPlacedSources
open FLatticePaper.Tiles.LSlotShort (registers bounds prefix_nonbase not_double two_flag member right_side left_side)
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

/-! ### The offsets in the common frame of the elongated diagram -/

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
theorem stem_offset (v : Word) (plus : Bool) (j : ℕ) :
    eStemPos v plus j+evenOff v plus true+(periods v).origin (W1Odd v) true =
      (periods v).row (W1Odd v) plus true +
        (if W1Odd v == plus then ((j : ℤ)+1) • (periods v).a else ((length v : ℤ)-1-j) • (periods v).a) := by
  offsets
  cases h : W1Odd v <;> cases plus
  all_goals apply Prod.ext
  all_goals simp [eStemPos,evenOff,Periods.origin,Periods.row,Periods.center,periods,evenKCoeff,evenLInitOff,
    q0Off,p0Off,offsetQ0,offsetP0,altQ0Coeff,altShifts,altOff,coeffOff,length,stemPrefix,hw,h,a,b,c,d,a',b',c',d']
  all_goals ring

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem head_offset (v : Word) (plus : Bool) (i : ℕ) :
    (eHead v plus i).off+evenOff v plus true+(periods v).origin (W1Odd v) true =
      (periods v).head (W1Odd v) (decide ((stemPrefix v).getLast?=some Digit.two)) +
        (if plus then (i : ℤ) • (periods v).b else (2*(length v : ℤ)-i) • (periods v).b) := by
  offsets
  cases h : W1Odd v <;> cases plus <;> cases s : decide ((ePre v).getLast? = some Digit.two)
  all_goals apply Prod.ext
  all_goals simp [eHead,JointRot.eHead,JointRot.eK,evenOff,Periods.origin,Periods.head,periods,evenKCoeff,
    evenLInitOff,q0Off,p0Off,offsetQ0,offsetP0,altQ0Coeff,altShifts,altOff,coeffOff,length,stemPrefix,hw,h,s,
    a,b,c,d,a',b',c',d']
  all_goals ring

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem slot_offset (v : Word) (plus : Bool) :
    evenOff v plus true+(periods v).origin (W1Odd v) true = LAltFrame.slotCorner (periods v) (W1Odd v) plus := by
  offsets
  cases h : W1Odd v <;> cases plus
  all_goals apply Prod.ext
  all_goals simp [evenOff,Periods.origin,LAltFrame.slotCorner,periods,altQ0Coeff,altShifts,altOff,coeffOff,length,
    stemPrefix,hw,h,a,b,c,d,a',b',c',d']
  all_goals ring

/-- The side `v_{q_0,1}` of `T(q_0)` is the full horizontal period of the diagram. -/
theorem fullU_eq (v : Word) : (periods v).fullU = texV1Even ((parentsAt v).current .even) := by
  have ev := JointRot.strip_append_replicate Digit.three v
  have ew : stemPrefix v++List.replicate (length v) .three=v++[.three] := by
    rw [length,List.replicate_succ',←List.append_assoc,ev]
  have h := (ew ▸ three_periods (stemPrefix v) (length v)).2.2.1
  change vQ1 (v++[.three]) = (periods v).fullU at h
  rw [← h]
  simp only [vQ1,parentsAt_append_singleton,Parents.step]

/-- The alternate shift of `v 3` is the translate of the slot in the diagram. -/
theorem shift_eq (v : Word) (plus : Bool) :
    (if plus then (altShifts (W1Odd (v++[Digit.three])) (vP2 (v++[Digit.three])) (vQ1 (v++[Digit.three]))).2
      else -(altShifts (W1Odd (v++[Digit.three])) (vP2 (v++[Digit.three])) (vQ1 (v++[Digit.three]))).2) =
      LAltFrame.shiftAlt (periods v) (W1Odd v) plus := by
  have ev := JointRot.strip_append_replicate Digit.three v
  have ew : stemPrefix v++List.replicate (length v) .three=v++[.three] := by
    rw [length,List.replicate_succ',←List.append_assoc,ev]
  obtain ⟨_,b,c,_⟩ := ew ▸ three_periods (stemPrefix v) (length v)
  have hw : W1Odd (v++[.three])=W1Odd v := JointRot.phase_snoc_three v
  rw [hw, b, c]
  cases W1Odd v <;> cases plus <;> rfl

/-! ### The certificates -/

theorem arith (one plus : Bool) : LAltFrame.Arith one plus := by
  cases one <;> cases plus
  · exact LAltTestsTwoMinus.arith
  · exact LAltTestsTwoPlus.arith
  · exact LAltTestsOneMinus.arith
  · exact LAltTestsOnePlus.arith

/-! ### The pieces in the blocks -/

private theorem block_stem (g : Periods) (N : ℕ) (one : Bool) (e : ℤ) (odd plus : Bool) :
    LAltFrame.block g N one e odd plus 0 =
      ⟨g.row (decide (CorrectedRegisterDiagram.orientation one e ≠ 1)) plus true+
        (if plus then (if odd then g.a else 0) else (if odd then 0 else g.a)),g.a,g.b,N-1,0⟩ := by
  cases plus <;> rfl

private theorem block_bridge (g : Periods) (N : ℕ) (one : Bool) (e : ℤ) (odd plus : Bool) :
    LAltFrame.block g N one e odd plus 1 =
      ⟨g.bridge (decide (CorrectedRegisterDiagram.orientation one e ≠ 1)) plus true,g.u,g.v,0,0⟩ := by
  cases plus <;> rfl

private theorem block_head (g : Periods) (N : ℕ) (one : Bool) (e : ℤ) (odd plus : Bool) :
    LAltFrame.block g N one e odd plus 2 =
      ⟨g.head (decide (CorrectedRegisterDiagram.orientation one e ≠ 1)) (!one)+(if plus then 0 else g.b),
        sibling g one,g.b,0,2*N-1⟩ := by
  cases plus <;> rfl

private theorem block_head' (g : Periods) (N : ℕ) (one : Bool) (e : ℤ) (odd plus : Bool) :
    LAltFrame.block g N one e odd plus 3 =
      ⟨g.head (decide (CorrectedRegisterDiagram.orientation one e ≠ 1)) (!one)+(if one then g.v-g.b else g.b-g.v)+
        e • (if one then g.a-g.u else g.u)+(if plus then 0 else g.b),sibling g one,g.b,0,2*N-1⟩ := by
  cases plus <;> rfl

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
/-- **A point of a piece of the elongated L entry whose alternate translate lies in `T(q_0)`** lies in `T(q_0)` and in
its standard translate. -/
theorem alt_inside (x : Digit) (xs v : Word) (base : ¬ IsBase (x::xs)) (one : Bool)
    (pre : stemPrefix v=(x::xs)++[exit one]) (plus : Bool) (y : Site) (hy : y ∈ evenLCells v plus true)
    (hd : y-LAltFrame.shiftAlt (periods v) (W1Odd v) plus ∈ evenTile v) :
    y ∈ evenTile v ∧ y-LAltFrame.shiftStd (periods v) (W1Odd v) plus ∈ evenTile v := by
  have hn := prefix_nonbase v (x::xs) one pre base
  have phase : decide (CorrectedRegisterDiagram.orientation one (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even)≠1)
      = W1Odd v := by
    rw [orientation_phase v (x::xs) one pre]; cases W1Odd v <;> decide
  obtain ⟨detA,detS,widthS,widthB,parA,parB⟩ := bounds v (x::xs) one pre
  have reg := registers v hn
  obtain ⟨phys,std⟩ := LAltFrame.physical x xs v base one plus pre (arith one plus)
    (y+evenOff v plus true+(periods v).origin (W1Odd v) true)
  rw [phase] at phys std
  have so := slot_offset v plus
  -- the slot and its translates
  have b4 : ∀ t : Site, (⟨LAltFrame.slotCorner (periods v) (W1Odd v) plus+t,(periods v).fullU,(periods v).fullV,0,0⟩ :
      Block).mem (y+evenOff v plus true+(periods v).origin (W1Odd v) true) ↔ y-t ∈ evenTile v := by
    intro t
    simp only [Block.mem]
    rw [full_band, add_assoc y, so]
    have e : y+LAltFrame.slotCorner (periods v) (W1Odd v) plus-(LAltFrame.slotCorner (periods v) (W1Odd v) plus+t) =
        y-t := by abel
    rw [e]
  have h5 : (LAltFrame.block (periods v) (length v) one (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even) (W1Odd v) plus 5).mem
      (y+evenOff v plus true+(periods v).origin (W1Odd v) true) := (b4 _).mpr hd
  have h4 : (LAltFrame.block (periods v) (length v) one (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even) (W1Odd v) plus 4).mem
      (y+evenOff v plus true+(periods v).origin (W1Odd v) true) → y ∈ evenTile v := by
    intro h
    have := (b4 0).mp (by rw [add_zero]; exact h)
    simpa only [sub_zero] using this
  have h6 : (LAltFrame.block (periods v) (length v) one (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even) (W1Odd v) plus 6).mem
      (y+evenOff v plus true+(periods v).origin (W1Odd v) true) →
      y-LAltFrame.shiftStd (periods v) (W1Odd v) plus ∈ evenTile v := (b4 _).mp
  suffices hs : (LAltFrame.block (periods v) (length v) one
      (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even) (W1Odd v) plus 4).mem
      (y+evenOff v plus true+(periods v).origin (W1Odd v) true) by exact ⟨h4 hs, h6 (std hs h5)⟩
  -- the pieces
  unfold evenLCells at hy
  rw [JointRot.evenLPieces_split, JointGlue.mem_pieceUnion] at hy
  obtain ⟨r,hr,hyr⟩ := hy
  rw [JointRot.mem_placed] at hyr
  simp only [List.mem_append,List.mem_map,List.mem_range] at hr
  rcases hr with (⟨j,hj,rfl⟩|hm)|⟨i,hi,rfl⟩
  · -- a stem
    refine phys 0 ?_ h5
    have so := stem_offset v plus j
    change y-eStemPos v plus j ∈ stemE (stemPrefix v) at hyr
    show (LAltFrame.block _ _ _ _ _ _ 0).mem _
    rw [block_stem, phase]
    simp only [Block.mem]
    rw [← horizontal_iff _ _ _ parA detA widthB]
    obtain ⟨t,ht⟩ : ∃ t : ℕ, t+j+1 = length v := ⟨length v-j-1, by simp only [length] at hj ⊢; omega⟩
    refine ⟨if W1Odd v == plus then j else t, by split <;> omega, ?_⟩
    rw [← (reg _).1]
    apply member (p := (· ∈ stemE (stemPrefix v))) hyr
    rw [so]
    have htz : (t : ℤ) = (length v : ℤ)-1-j := by omega
    cases ho : W1Odd v <;> cases plus <;>
      simp only [ho, beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.not_false, if_true,
        if_false, Bool.false_eq_true, add_smul, one_smul, add_zero, htz]
    all_goals abel
  · -- the bridge
    refine phys 1 ?_ h5
    have hd := not_double v (x::xs) one pre base
    unfold JointRot.eMid at hm
    simp only [hd,Bool.false_and,Bool.false_eq_true,if_false,List.append_nil,List.mem_singleton] at hm
    subst hm
    have so := bridge_offset v plus true
    change y-eBridgePos v plus ∈ bridgeE (stemPrefix v) at hyr
    show (LAltFrame.block _ _ _ _ _ _ 1).mem _
    rw [block_bridge, phase]
    simp only [Block.mem]
    rw [← (reg _).2]
    have e : eBridgePos v plus+evenOff v plus true = bridgeOffset v plus true := rfl
    have := member (p := (· ∈ bridgeE (stemPrefix v))) (E := evenOff v plus true)
      (C := (periods v).origin (W1Odd v) true) (R := (periods v).bridge (W1Odd v) plus true) (t := 0) hyr
      (by rw [add_zero, e]; exact so)
    simpa only [sub_zero] using this
  · -- a head
    have pair := CorrectedAlternatePolygons.head v (x::xs) one pre
      (CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first MixedOrientedCoverage.mixed (x::xs)
        base false)
    have so := head_offset v plus i
    rw [two_flag v (x::xs) one pre] at so
    change y-(eHead v plus i).off ∈ headE (stemPrefix v) at hyr
    obtain ⟨t,ht⟩ : ∃ t : ℕ, t+i+1 = 2*length v := ⟨2*length v-i-1, by simp at hi; simp only [length]; omega⟩
    have htz : (t : ℤ) = 2*(length v : ℤ)-1-i := by omega
    have hpos : (if plus then (i : ℤ) • (periods v).b else (2*(length v : ℤ)-i) • (periods v).b) =
        (if plus then 0 else (periods v).b)+((if plus then i else t : ℕ) : ℤ) • (periods v).b := by
      cases plus <;> simp only [Bool.false_eq_true, if_false, if_true, zero_add, htz]
      simp only [sub_smul, one_smul]; abel
    rw [hpos] at so
    rcases (pair _).mp hyr with h1|h2
    · refine phys 2 ?_ h5
      show (LAltFrame.block _ _ _ _ _ _ 2).mem _
      rw [block_head, phase]
      simp only [Block.mem]
      rw [← vertical_iff _ _ _ parB detS widthS]
      refine ⟨if plus then i else t, by split <;> omega, ?_⟩
      exact member (p := Band (sibling (periods v) one) (periods v).b 0 0) h1 (by rw [so, add_assoc])
    · refine phys 3 ?_ h5
      show (LAltFrame.block _ _ _ _ _ _ 3).mem _
      rw [block_head', phase]
      simp only [Block.mem]
      rw [← vertical_iff _ _ _ parB detS widthS]
      refine ⟨if plus then i else t, by split <;> omega, ?_⟩
      refine member (p := Band (sibling (periods v) one) (periods v).b 0 0)
        (P := (eHead v plus i).off+gap (periods v) one (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even))
        (by rw [← sub_sub]; exact h2) ?_
      rw [show ∀ A G E C : Site, A+G+E+C = (A+E+C)+G from fun A G E C => by abel, so]
      simp only [gap]; abel

set_option linter.unusedSimpArgs false in
/-- The elongated L entry meets its adjacent Q copy on the kept vertical side at a non-base head register. -/
theorem adj_side_alt (u : Word) (x : Digit) (xs : Word) (one : Bool) (pre : stemPrefix u=(x::xs)++[exit one])
    (base : ¬ IsBase (x::xs)) (plus : Bool) (y : Site) (hy : y ∈ evenLCells u plus true)
    (hd : y-(if plus then (altShifts (W1Odd (u++[Digit.three])) (vP2 (u++[Digit.three])) (vQ1 (u++[Digit.three]))).2
      else -(altShifts (W1Odd (u++[Digit.three])) (vP2 (u++[Digit.three])) (vQ1 (u++[Digit.three]))).2) ∈ evenTile u) :
    y ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 (if plus == W1Odd u then .vPlus else .vMinus)) := by
  rw [shift_eq] at hd
  obtain ⟨hT,hS⟩ := alt_inside x xs u base one pre plus y hy hd
  simp only [LAltFrame.shiftStd, fullU_eq] at hS
  cases ho : W1Odd u <;> cases plus <;> simp only [ho, Bool.false_eq_true, if_false, if_true, sub_neg_eq_add,
    beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.not_false] at hS ⊢
  · exact right_side u y hT hS
  · exact left_side u y hT hS
  · exact left_side u y hT hS
  · exact right_side u y hT hS

end FLatticePaper.Tiles.LAltShort
