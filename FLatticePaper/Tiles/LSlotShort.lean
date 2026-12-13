import FLatticePaper.Tiles.LSlotTestsOnePlus
import FLatticePaper.Tiles.LSlotTestsOneMinus
import FLatticePaper.Tiles.LSlotTestsTwoPlus
import FLatticePaper.Tiles.LSlotTestsTwoMinus
import FLatticePaper.Tiles.CorrectedRegularHeads
import FLatticePaper.Tiles.VerticalH2
import FLatticePaper.Tiles.ReflectedCoverConverse
import FLatticePaper.Tiles.TileHalfTurnL

/-! # The short even L-correction lies in its even tile at a non-base head register

At `v = w s 3^k` with `w` not a base word, every point of the short even L-correction `T^{L,±}(q_0)` of `v` lies in
`T(q_0) = evenTile v`: in the corrected diagram of `v 3` the stems, the bridge and the heads of the L entry lie in the full
copy of `T(q_0)` that the entry replaces (`LSlotFrame.physical` with the register certificates `LSlotTests*`). The offsets
of the pieces in the common frame are those of `CorrectedEvenPlacement` and `CorrectedHeadColumn`. -/

namespace FLatticePaper.Tiles.LSlotShort

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps LCorrecRecursion SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedColumnRuns CorrectedHeadColumn CorrectedEvenPlacement CorrectedPlacementFrames CorrectedPlacedDiagram
open CorrectedPlacedSources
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

/-! ### The offsets in the common frame -/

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
/-- The stem `j` of the short L entry in the common frame: the completed row read positively, without its odd copy. -/
theorem stem_offset (v : Word) (plus : Bool) (j : ℕ) :
    eStemPos v plus j+evenOff v plus false+(periods v).origin (W1Odd v) false =
      (periods v).row (W1Odd v) plus false +
        (if W1Odd v == plus then ((j : ℤ)+1) • (periods v).a else ((length v : ℤ)-1-j) • (periods v).a) := by
  offsets
  cases h : W1Odd v <;> cases plus
  all_goals apply Prod.ext
  all_goals simp [eStemPos,evenOff,Periods.origin,Periods.row,Periods.center,periods,evenKCoeff,evenLInitOff,
    q0Off,p0Off,offsetQ0,offsetP0,altQ0Coeff,altShifts,altOff,coeffOff,length,stemPrefix,hw,h,a,b,c,d,a',b',c',d']
  all_goals ring

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
/-- The head `i` of the short L entry in the common frame: the head column read from its first copy. -/
theorem head_offset (v : Word) (plus : Bool) (i : ℕ) :
    (eHead v plus i).off+evenOff v plus false+(periods v).origin (W1Odd v) false =
      (periods v).head (W1Odd v) (decide ((stemPrefix v).getLast?=some Digit.two)) +
        (if plus then (i : ℤ) • (periods v).b else (2*(length v : ℤ)-1-i) • (periods v).b) := by
  offsets
  cases h : W1Odd v <;> cases plus <;> cases s : decide ((ePre v).getLast? = some Digit.two)
  all_goals apply Prod.ext
  all_goals simp [eHead,JointRot.eHead,JointRot.eK,evenOff,Periods.origin,Periods.head,periods,evenKCoeff,
    evenLInitOff,q0Off,p0Off,offsetQ0,offsetP0,altQ0Coeff,altShifts,altOff,coeffOff,length,stemPrefix,hw,h,s,
    a,b,c,d,a',b',c',d']
  all_goals ring

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
/-- The replaced full copy in the common frame. -/
theorem slot_offset (v : Word) (plus : Bool) :
    evenOff v plus false+(periods v).origin (W1Odd v) false = LSlotFrame.slotCorner (periods v) (W1Odd v) plus := by
  offsets
  cases h : W1Odd v <;> cases plus
  all_goals apply Prod.ext
  all_goals simp [evenOff,Periods.origin,LSlotFrame.slotCorner,periods,p0Off,offsetP0,length,stemPrefix,hw,h,
    a,b,c,d,a',b',c',d']
  all_goals ring

/-! ### The registers as bands (as in `CorrectedPlacedSources`) -/

theorem registers (v : Word) (hn : ¬ IsBase (stemPrefix v)) (z : Site) :
    let g := periods v
    (z ∈ stemE (stemPrefix v) ↔ Band g.a g.b 0 0 z) ∧
    (z ∈ bridgeE (stemPrefix v) ↔ Band g.u g.v 0 0 z) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := JointRot.regs_some _ hn
  have H := JointRot.parents_of_regs (stemPrefix v)
  have o := H.1 x hx
  have e := H.2 y hy
  simp only [stemE,bridgeE,hx,hy,regOdo,domOdo]
  change (z ∈ oddTile x ↔ Band (texV1Odd _) (texV2 _) 0 0 z) ∧
    (z ∈ evenTile y ↔ Band (texV1Even _) (texV2 _) 0 0 z)
  rw [CorrectedCellsBands.odd_band,CorrectedCellsBands.even_band]
  simp only [SiteInduction.curO,SiteInduction.curE,o,e,and_self]

theorem bounds (v w : Word) (one : Bool) (pre : stemPrefix v=w++[exit one]) :
    let g := periods v
    let s := sibling g one
    0 ≤ CorrectedCellsBands.cross g.a g.b ∧ 0 ≤ CorrectedCellsBands.cross s g.b ∧ s.2 ≤ s.1 ∧ -g.b.1 ≤ g.b.2 ∧
      (g.a.1+g.a.2)%2=0 ∧ (g.b.1+g.b.2)%2=0 := by
  let P := parentsAt w
  obtain ⟨pd,pn,ph⟩ := (parentsAt_valid w).odd_bounds
  obtain ⟨qd,qn,qh⟩ := (parentsAt_valid w).even_bounds
  change 0<P.odd.den at pd
  change 0<P.even.den at qd
  change 0≤P.odd.num at pn
  change 0≤P.even.num at qn
  change P.odd.num≤P.odd.den at ph
  change P.even.num≤P.even.den at qh
  dsimp only [P] at pd pn ph qd qn qh
  let g := periods v
  let s := sibling g one
  have H : 0 ≤ g.a.1 ∧ 0 ≤ g.a.2 ∧ 0 ≤ s.1 ∧ 0 ≤ s.2 ∧ g.b.1 ≤ 0 ∧ 0 ≤ g.b.2 ∧
      s.2 ≤ s.1 ∧ -g.b.1 ≤ g.b.2 ∧ (g.a.1+g.a.2)%2=0 ∧ (g.b.1+g.b.2)%2=0 := by
    cases one <;>
      simp [s,g,sibling,periods,vP1,vP2,vQ1,pre,parentsAt_append_singleton,exit,Parents.step,Parents.current,
        Parents.combine,texV1Odd,texV1Even,texV2] <;> omega
  obtain ⟨a₀,a₁,s₀,s₁,b₀,b₁,ws,wb,pa,pb⟩ := H
  have det {a : Site} (x : 0≤a.1) (y : 0≤a.2) : 0 ≤ CorrectedCellsBands.cross a g.b :=
    sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos y b₀).trans (mul_nonneg x b₁))
  exact ⟨det a₀ a₁,det s₀ s₁,ws,wb,pa,pb⟩

/-! ### The register certificates of all four cases -/

theorem arith (one plus : Bool) : LSlotFrame.Arith one plus := by
  cases one <;> cases plus
  · exact LSlotTestsTwoMinus.arith
  · exact LSlotTestsTwoPlus.arith
  · exact LSlotTestsOneMinus.arith
  · exact LSlotTestsOnePlus.arith

/-! ### The pieces in the blocks -/

theorem prefix_nonbase (v w : Word) (one : Bool) (pre : stemPrefix v=w++[exit one]) (h : ¬ IsBase w) :
    ¬ IsBase (stemPrefix v) := by
  rw [pre]
  rintro (e|all|all)
  · simp at e
  · exact h (Or.inr (Or.inl (fun d hd => all d (List.mem_append_left _ hd))))
  · exact h (Or.inr (Or.inr (fun d hd => all d (List.mem_append_left _ hd))))

theorem not_double (v w : Word) (one : Bool) (pre : stemPrefix v=w++[exit one]) (h : ¬ IsBase w) :
    (!(stripTrailing Digit.three v).isEmpty &&
      (stripTrailing Digit.three v).all (fun d => decide (d = Digit.two))) = false := by
  have hn := prefix_nonbase v w one pre h
  cases hd : (!(stripTrailing Digit.three v).isEmpty &&
      (stripTrailing Digit.three v).all (fun d => decide (d = Digit.two)))
  · rfl
  · exfalso; apply hn; right; right
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hd
    exact hd.2

theorem two_flag (v w : Word) (one : Bool) (pre : stemPrefix v=w++[exit one]) :
    decide ((stemPrefix v).getLast?=some Digit.two) = !one := by
  rw [pre]; cases one <;> simp [exit]

/-- The blocks, unfolded. -/
private theorem block_stem (g : Periods) (N : ℕ) (one : Bool) (e : ℤ) (odd plus : Bool) :
    LSlotFrame.block g N one e odd plus 0 =
      ⟨g.row (decide (CorrectedRegisterDiagram.orientation one e ≠ 1)) plus false+
        (if plus then (if odd then g.a else 0) else (if odd then 0 else g.a)),g.a,g.b,N-1,0⟩ := by
  cases plus <;> rfl

private theorem block_bridge (g : Periods) (N : ℕ) (one : Bool) (e : ℤ) (odd plus : Bool) :
    LSlotFrame.block g N one e odd plus 1 =
      ⟨g.bridge (decide (CorrectedRegisterDiagram.orientation one e ≠ 1)) plus false,g.u,g.v,0,0⟩ := by
  cases plus <;> rfl

private theorem block_head (g : Periods) (N : ℕ) (one : Bool) (e : ℤ) (odd plus : Bool) :
    LSlotFrame.block g N one e odd plus 2 =
      ⟨g.head (decide (CorrectedRegisterDiagram.orientation one e ≠ 1)) (!one)+(if plus then 0 else g.b),
        sibling g one,g.b,0,2*N-2⟩ := by
  cases plus <;> rfl

private theorem block_head' (g : Periods) (N : ℕ) (one : Bool) (e : ℤ) (odd plus : Bool) :
    LSlotFrame.block g N one e odd plus 3 =
      ⟨g.head (decide (CorrectedRegisterDiagram.orientation one e ≠ 1)) (!one)+(if one then g.v-g.b else g.b-g.v)+
        e • (if one then g.a-g.u else g.u)+(if plus then 0 else g.b),sibling g one,g.b,0,2*N-2⟩ := by
  cases plus <;> rfl

private theorem block_slot (g : Periods) (N : ℕ) (one : Bool) (e : ℤ) (odd plus : Bool) :
    LSlotFrame.block g N one e odd plus 4 = ⟨LSlotFrame.slotCorner g odd plus,g.fullU,g.fullV,0,0⟩ :=
  rfl

/-- A point of a piece at `P`, read at `R + t` in the common frame. -/
theorem member {p : Site → Prop} {y P E C R t : Site} (hy : p (y-P)) (h : P+E+C = R+t) : p (y+E+C-R-t) := by
  have : y+E+C-R-t = y-P := by rw [sub_sub, ← h]; abel
  rw [this]; exact hy

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
/-- **Every point of the short L entry lies in one of its four blocks** of the corrected diagram, at a non-base head
register. -/
theorem pieces_in (x : Digit) (xs v : Word) (base : ¬ IsBase (x::xs)) (one : Bool)
    (pre : stemPrefix v=(x::xs)++[exit one]) (plus : Bool) (y : Site) (hy : y ∈ evenLCells v plus false) :
    ∃ i : Fin 4, (LSlotFrame.block (periods v) (length v) one (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even)
      (W1Odd v) plus i.val).mem (y+evenOff v plus false+(periods v).origin (W1Odd v) false) := by
  have hn := prefix_nonbase v (x::xs) one pre base
  have phase : decide (CorrectedRegisterDiagram.orientation one (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even)≠1)
      = W1Odd v := by
    rw [orientation_phase v (x::xs) one pre]; cases W1Odd v <;> decide
  obtain ⟨detA,detS,widthS,widthB,parA,parB⟩ := bounds v (x::xs) one pre
  have reg := registers v hn
  -- the pieces
  unfold evenLCells at hy
  rw [JointRot.evenLPieces_split, JointGlue.mem_pieceUnion] at hy
  obtain ⟨r,hr,hyr⟩ := hy
  rw [JointRot.mem_placed] at hyr
  simp only [List.mem_append,List.mem_map,List.mem_range] at hr
  rcases hr with (⟨j,hj,rfl⟩|hm)|⟨i,hi,rfl⟩
  · -- a stem
    refine ⟨0, ?_⟩
    have so := stem_offset v plus j
    change y-eStemPos v plus j ∈ stemE (stemPrefix v) at hyr
    show (LSlotFrame.block _ _ _ _ _ _ 0).mem _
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
    refine ⟨1, ?_⟩
    have hd := not_double v (x::xs) one pre base
    unfold JointRot.eMid at hm
    simp only [hd,Bool.false_and,Bool.false_eq_true,if_false,List.append_nil,List.mem_singleton] at hm
    subst hm
    have so := bridge_offset v plus false
    change y-eBridgePos v plus ∈ bridgeE (stemPrefix v) at hyr
    show (LSlotFrame.block _ _ _ _ _ _ 1).mem _
    rw [block_bridge, phase]
    simp only [Block.mem]
    rw [← (reg _).2]
    have e : eBridgePos v plus+evenOff v plus false = bridgeOffset v plus false := rfl
    have := member (p := (· ∈ bridgeE (stemPrefix v))) (E := evenOff v plus false)
      (C := (periods v).origin (W1Odd v) false) (R := (periods v).bridge (W1Odd v) plus false) (t := 0) hyr
      (by rw [add_zero, e]; exact so)
    simpa only [sub_zero] using this
  · -- a head
    have pair := CorrectedAlternatePolygons.head v (x::xs) one pre
      (CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first MixedOrientedCoverage.mixed (x::xs)
        base false)
    have so := head_offset v plus i
    rw [two_flag v (x::xs) one pre] at so
    change y-(eHead v plus i).off ∈ headE (stemPrefix v) at hyr
    obtain ⟨t,ht⟩ : ∃ t : ℕ, t+i+1 = 2*length v-1 := ⟨2*length v-1-i-1, by simp at hi; simp only [length]; omega⟩
    have htz : (t : ℤ) = 2*(length v : ℤ)-1-1-i := by omega
    have hpos : (if plus then (i : ℤ) • (periods v).b else (2*(length v : ℤ)-1-i) • (periods v).b) =
        (if plus then 0 else (periods v).b)+((if plus then i else t : ℕ) : ℤ) • (periods v).b := by
      cases plus <;> simp only [Bool.false_eq_true, if_false, if_true, zero_add, htz]
      simp only [sub_smul, one_smul]; abel
    rw [hpos] at so
    rcases (pair _).mp hyr with h1|h2
    · refine ⟨2, ?_⟩
      show (LSlotFrame.block _ _ _ _ _ _ 2).mem _
      rw [block_head, phase]
      simp only [Block.mem]
      rw [← vertical_iff _ _ _ parB detS widthS]
      refine ⟨if plus then i else t, by split <;> omega, ?_⟩
      exact member (p := Band (sibling (periods v) one) (periods v).b 0 0) h1 (by rw [so, add_assoc])
    · refine ⟨3, ?_⟩
      show (LSlotFrame.block _ _ _ _ _ _ 3).mem _
      rw [block_head', phase]
      simp only [Block.mem]
      rw [← vertical_iff _ _ _ parB detS widthS]
      refine ⟨if plus then i else t, by split <;> omega, ?_⟩
      refine member (p := Band (sibling (periods v) one) (periods v).b 0 0)
        (P := (eHead v plus i).off+gap (periods v) one (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even))
        (by rw [← sub_sub]; exact h2) ?_
      rw [show ∀ A G E C : Site, A+G+E+C = (A+E+C)+G from fun A G E C => by abel, so]
      simp only [gap]; abel

/-- **The short even L-correction lies in its even tile** at a non-base head register. -/
theorem short_inside (x : Digit) (xs v : Word) (base : ¬ IsBase (x::xs)) (one : Bool)
    (pre : stemPrefix v=(x::xs)++[exit one]) (plus : Bool) : ∀ y ∈ evenLCells v plus false, y ∈ evenTile v := by
  intro y hy
  have phase : decide (CorrectedRegisterDiagram.orientation one (-(parentsAt (x::xs)).odd.det (parentsAt (x::xs)).even)≠1)
      = W1Odd v := by
    rw [orientation_phase v (x::xs) one pre]; cases W1Odd v <;> decide
  obtain ⟨i,hi⟩ := pieces_in x xs v base one pre plus y hy
  have hs := LSlotFrame.physical x xs v base one plus pre (arith one plus)
    (y+evenOff v plus false+(periods v).origin (W1Odd v) false) i (by rw [phase]; exact hi)
  apply (full_band v y).mpr
  rw [block_slot, phase] at hs
  simp only [Block.mem] at hs
  rwa [add_assoc, slot_offset v plus, add_sub_cancel_right] at hs

/-! ### The overlap of `T(q_0)` with its translate by `± v_{q_0,1}` -/

/-- A site of `T(q_0)` whose translate by `- v_{q_0,1}` lies in `T(q_0)` is on its forward vertical string. -/
theorem right_side (u : Word) (y : Site) (h1 : y ∈ evenTile u)
    (h2 : y-texV1Even ((parentsAt u).current .even) ∈ evenTile u) :
    y ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 .vPlus) :=
  (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers _ _).mpr
    (VerticalCover.S3_even u y (OverlapSides.even_right_of_overlap u y h1 h2))

/-- A site of `T(q_0)` whose translate by `+ v_{q_0,1}` lies in `T(q_0)` is on its reversed vertical string: its half-turn
is on the forward one. -/
theorem left_side (u : Word) (y : Site) (h1 : y ∈ evenTile u)
    (h2 : y+texV1Even ((parentsAt u).current .even) ∈ evenTile u) :
    y ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 .vMinus) := by
  let c := SiteStrings.halfTurnCentre (evenTile u)
  have x1 : c-y ∈ evenTile u := MarksIn.halfTurn_evenTile u y h1
  have x2 : c-y-texV1Even ((parentsAt u).current .even) ∈ evenTile u := by
    have := MarksIn.halfTurn_evenTile u _ h2
    convert this using 1
    simp only [SiteStrings.halfTurn, c]
    ext <;> simp <;> ring
  have := (ReflectedCoverConverse.vFwd_halfTurn_even u (c-y)).mp (right_side u (c-y) x1 x2)
  simp only [c, sub_sub_cancel] at this
  exact this

/-- The short L entry meets its adjacent Q copy on the kept vertical side at a non-base head register. -/
theorem adj_side_std (u : Word) (x : Digit) (xs : Word) (one : Bool) (pre : stemPrefix u=(x::xs)++[exit one])
    (base : ¬ IsBase (x::xs)) (plus : Bool) (y : Site) (hy : y ∈ evenLCells u plus false)
    (hd : y-(if plus == W1Odd u then texV1Even ((parentsAt u).current .even)
      else -texV1Even ((parentsAt u).current .even)) ∈ evenTile u) :
    y ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 (if plus == W1Odd u then .vPlus else .vMinus)) := by
  have hT := short_inside x xs u base one pre plus y hy
  cases h : (plus == W1Odd u)
  · simp only [h, Bool.false_eq_true, if_false, sub_neg_eq_add] at hd ⊢
    exact left_side u y hT hd
  · simp only [h, if_true] at hd ⊢
    exact right_side u y hT hd

end FLatticePaper.Tiles.LSlotShort
