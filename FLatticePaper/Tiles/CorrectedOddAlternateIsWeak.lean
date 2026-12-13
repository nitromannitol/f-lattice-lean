import FLatticePaper.Tiles.CorrectedEvenAlternateIsWeak
import FLatticePaper.Tiles.WeakAltOddNodeFromMarks
import FLatticePaper.Tiles.CorrectedRespectsAlt

/-! # The corrected odd alternate tile is weak

The elongated L-corrections give the marked values of the weak doubled
pieces of the actual odd alternate tile odometer. -/

namespace FLatticePaper.Tiles.CorrectedOddAlternateIsWeak

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper ClosedPathAlt
open SurgicalWeak SurgicalAlt SurgicalDict
open Standard (IsBase oddTile evenTile stateAt)
open SurgicalAltTiles (altOddTile)
open PaperAltBase (paperAltBaseTiles)
open SiteStrings (hWordOf vWordOf)
open AltCorrectedGlueOdd AltCorrectedNodeOdd
open WeakAltEvenShiftedDoublings WeakAltOddShiftedDoublings
open WeakAltOddSelectedRespects WeakAltOddNodeFromMarks
open CorrectedEvenAlternateIsWeak

/-- The two phase-selected odd partial sides are in the printed elongated
L-side lists, with the L signs opposite to the weak doubled-piece signs. -/
theorem printed_sides_for_child (v : Word) (s : Side) :
    (s = .hPlus ∨ s = plusVertical (v ++ [Digit.two]) →
      s ∈ paperLSides true (W1Odd v) false true) ∧
    (s = .hMinus ∨ s = minusVertical (v ++ [Digit.two]) →
      s ∈ paperLSides true (W1Odd v) true true) := by
  have hphase : phase (v ++ [Digit.two]) = phase v := by
    simp [phase, List.count_append]
  constructor
  · intro hs
    rcases hs with rfl | rfl <;> by_cases hp : phase v = 1 <;>
      simp [paperLSides, W1Odd, plusVertical, hphase, hp]
  · intro hs
    rcases hs with rfl | rfl <;> by_cases hp : phase v = 1 <;>
      simp [paperLSides, W1Odd, minusVertical, hphase, hp]

/-- The canonical corrected odd alternate tile odometer has a weak node,
with both partial-copy domains taken to be the full standard register. -/
theorem corrected_odd_tile_is_weak (f : Word → JSlice) (v u1 u2 : Word)
    (hf : IsJointFamily paperJointData f)
    (hw : ¬ IsBase (v ++ [Digit.two]))
    (hr : regsAt (v ++ [Digit.two]) = (some u1, some u2)) :
    ∃ κ : ℕ → ℤ,
      PaperCorrectedOddNode (v ++ [Digit.two]) u1 (f (v ++ [Digit.two])).aOdd
        (f u1).tOdd (f u2).tEven κ := by
  let w := v ++ [Digit.two]
  let P := (f u1).tOdd
  let Q := (f u2).tEven
  let child := (f w).aOdd
  let Lp := (f u1).lOdd true true
  let Lm := (f u1).lOdd false true
  let ps := tileAltOddPieces paperJointData.S
    (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven)
    (fun u => (below f w u).lOdd) w
  change regsAt w = (some u1, some u2) at hr
  have hl1 : u1.length < w.length := regsAt_lt w u1 (Or.inl (by rw [hr]))
  have hl2 : u2.length < w.length := regsAt_lt w u2 (Or.inr (by rw [hr]))
  have hb1 := JointRot.below_of_lt f w u1 hl1
  have hb2 := JointRot.below_of_lt f w u2 hl2
  have h2 : w.getLast? = some Digit.two := by simp [w]
  have hu1 : u1 = v := by
    have h := ConnectedAltL.regs_pre_fst v Digit.two (by decide)
    rw [hr] at h
    exact Option.some.inj h
  have hdrop : w.dropLast = u1 := by simp [w, hu1]
  have hdef : OddLDefined u1 := by
    rw [← hdrop]
    exact JointRot.oddLDefined_dropLast hw h2
  have htile := (hf w).1.2.2.1
  obtain ⟨-, hpieces, -, -, -, -, -, -, -, -, hdom, -⟩ := htile
  have hR : RespectsPieces child ps := (hpieces hw).2.2.1
  have hchild : child.dom = altOddTile paperAltBaseTiles w :=
    hdom.trans ((paper_altBdry w).1)
  have hp : P.dom = oddTile u1 := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u1 (hf u1).1).1, paper_S]
    rfl
  have hq : Q.dom = evenTile u2 := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u2 (hf u2).1).2, paper_S]
    rfl
  have hRP : RespectsAnchored P.dom (hWordOf u1 false) (vWordOf u1 false) P.val :=
    (WeakStepAssembly.slice_respects paperJointData f u1 (hf u1).1).1
  have hP : (stateAt w).tOdd = oddTile u1 := (WeakStepPaper.regsAt_tiles w).1 u1 (by rw [hr])
  have hQ : (stateAt w).tEven = evenTile u2 := (WeakStepPaper.regsAt_tiles w).2.2.1 u2 (by rw [hr])
  have hLp := ((hf u1).1.2.2.2).1 true true hdef
  have hLm := ((hf u1).1.2.2.2).1 false true hdef
  rw [paper_lSides] at hLp hLm
  obtain ⟨-, cp, hcp⟩ := hLp.2
  obtain ⟨-, cm, hcm⟩ := hLm.2
  have m0 : stdPiece P (oddOffset w 0) ((altOddAff w).getD 0 0) ∈ ps := by
    simp [ps, tileAltOddPieces, hr, regOdo, h2, hdrop, hb1, hb2, P,
      oddOffset, altOddD, altOddAff, altOff, altAff, W1Odd, vP1, vP2, vQ1, vQ2]
  have m1 : stdPiece Lm (oddOffset w 1) ((altOddAff w).getD 1 0) ∈ ps := by
    simp [ps, tileAltOddPieces, hr, regOdo, h2, hdrop, hb1, hb2, Lm,
      oddOffset, altOddD, altOddAff, altOff, altAff, W1Odd, vP1, vP2, vQ1, vQ2,
      shiftP, affS, aP2, add_comm]
  have m2 : stdPiece Lp (oddOffset w 2) ((altOddAff w).getD 2 0) ∈ ps := by
    simp [ps, tileAltOddPieces, hr, regOdo, h2, hdrop, hb1, hb2, Lp,
      oddOffset, altOddD, altOddAff, altOff, altAff, W1Odd, vP1, vP2, vQ1, vQ2]
  have m3 : stdPiece P (oddOffset w 3) ((altOddAff w).getD 3 0) ∈ ps := by
    simp [ps, tileAltOddPieces, hr, regOdo, h2, hdrop, hb1, hb2, P,
      oddOffset, altOddD, altOddAff, altOff, altAff, W1Odd, vP1, vP2, vQ1, vQ2,
      shiftP, affS, aP2, add_comm]
  have m4 : stdPiece Q (oddOffset w 4) ((altOddAff w).getD 4 0) ∈ ps := by
    simp [ps, tileAltOddPieces, hr, regOdo, h2, hdrop, hb1, hb2, Q,
      oddOffset, altOddR, altOddAff, altOff, altAff, W1Odd, vP1, vP2, vQ1, vQ2]
  have m5 : stdPiece Q (oddOffset w 5) ((altOddAff w).getD 5 0) ∈ ps := by
    simp [ps, tileAltOddPieces, hr, regOdo, h2, hdrop, hb1, hb2, Q,
      oddOffset, altOddR, altOddAff, altOff, altAff, W1Odd, vP1, vP2, vQ1, vQ2]
  obtain ⟨b0, h0⟩ := WeakAltNode.std_at hR m0
  obtain ⟨b1, h1⟩ := WeakAltNode.std_at hR m1
  obtain ⟨b2, h2v⟩ := WeakAltNode.std_at hR m2
  obtain ⟨b3, h3⟩ := WeakAltNode.std_at hR m3
  obtain ⟨b4, h4⟩ := WeakAltNode.std_at hR m4
  obtain ⟨b5, h5⟩ := WeakAltNode.std_at hR m5
  let κ : ℕ → ℤ := fun i => [b0, b1 + cm, b2 + cp, b3, b4, b5].getD i 0
  have hplusSide : ∀ s, s = .hPlus ∨ s = plusVertical w →
      PhysicalSide child P (hWordOf u1 false) (vWordOf u1 false) s
        (oddOffset w 1) ((altOddAff w).getD 1 0) (κ 1) := by
    intro s hs
    have hm : s ∈ paperLSides true (W1Odd u1) false true := by
      rw [hu1]
      exact (printed_sides_for_child v s).1 hs
    have ha := physical_side_of_L child Lm P (hWordOf u1 false) (vWordOf u1 false) s
      (oddOffset w 1) ((altOddAff w).getD 1 0) b1 cm h1 (hcm s hm)
    simpa [κ] using ha
  have hminusSide : ∀ s, s = .hMinus ∨ s = minusVertical w →
      PhysicalSide child P (hWordOf u1 false) (vWordOf u1 false) s
        (oddOffset w 2) ((altOddAff w).getD 2 0) (κ 2) := by
    intro s hs
    have hm : s ∈ paperLSides true (W1Odd u1) true true := by
      rw [hu1]
      exact (printed_sides_for_child v s).2 hs
    have ha := physical_side_of_L child Lp P (hWordOf u1 false) (vWordOf u1 false) s
      (oddOffset w 2) ((altOddAff w).getD 2 0) b2 cp h2v (hcp s hm)
    simpa [κ] using ha
  have hplusFull : PhysicalFull child P (oddOffset w 0) ((altOddAff w).getD 0 0) (κ 0) := by
    simpa [κ] using physical_full_of_piece child P _ _ b0 h0
  have hminusFull : PhysicalFull child P (oddOffset w 3) ((altOddAff w).getD 3 0) (κ 3) := by
    simpa [κ] using physical_full_of_piece child P _ _ b3 h3
  have hvalues : OddDoublingValues w u1 child P κ :=
    ⟨hplusSide, hminusSide, hplusFull, hminusFull⟩
  have hgeom : OddFullGeometry w child P Q := by
    intro x
    have hc := altOdd_cover w u1 u2 h2 hw hP hQ x
    simpa only [hchild, mem_shiftS_odd_iff, mem_shiftS_even_iff, ← hp, ← hq] using hc
  obtain ⟨hD0, hD2⟩ := doubled_domains w child P Q hgeom
  have hdbl : OddShiftedDoublings w u1 child P κ :=
    odd_shifted_doublings_of_values w u1 child P κ hRP hvalues hD0 hD2
  have hplain4 : PlainAtConstant child Q (oddOffset w 4) ((altOddAff w).getD 4 0) (κ 4) := by
    refine ⟨fun z hz => (h4 z hz).1, ?_⟩
    intro z hz
    simpa [κ] using (h4 z hz).2
  have hplain5 : PlainAtConstant child Q (oddOffset w 5) ((altOddAff w).getD 5 0) (κ 5) := by
    refine ⟨fun z hz => (h5 z hz).1, ?_⟩
    intro z hz
    simpa [κ] using (h5 z hz).2
  have htype : altTypeOf w = some Digit.two := by simpa [altTypeOf] using h2
  exact ⟨κ, hchild, hgeom, hdbl, hplain4, hplain5, htype, final_two_parent_omitted w⟩

/-- The actual corrected odd tile has a weak node at its actual register words. -/
theorem corrected_odd_tile_is_weak_at (f : Word → JSlice) (w : Word)
    (hf : IsJointFamily paperJointData f) (hc : CorrectedAfterTwo w) :
    ∃ u1 u2 κ, regsAt w = (some u1, some u2) ∧
      PaperCorrectedOddNode w u1 (f w).aOdd (f u1).tOdd (f u2).tEven κ := by
  obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.mp hc.2
  obtain ⟨u1, u2, hr⟩ := WeakStepAssembly.regsAt_nonbase _ hc.1
  obtain ⟨κ, hn⟩ := corrected_odd_tile_is_weak f v u1 u2 hf hc.1 hr
  exact ⟨u1, u2, κ, hr, hn⟩

end FLatticePaper.Tiles.CorrectedOddAlternateIsWeak
