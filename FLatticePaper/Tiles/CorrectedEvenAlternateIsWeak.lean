import FLatticePaper.Tiles.WeakAltEvenNodeFromMarks
import FLatticePaper.Tiles.CorrectedRespectsAlt

/-! # The corrected even alternate tile is weak

The elongated L-corrections give the marked values of the weak doubled
pieces of the actual alternate tile odometer. -/

namespace FLatticePaper.Tiles.CorrectedEvenAlternateIsWeak

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper ClosedPathAlt
open SurgicalWeak SurgicalAlt SurgicalDict
open Standard (IsBase oddTile evenTile stateAt)
open SurgicalAltTiles (altEvenTile)
open PaperAltBase (paperAltBaseTiles)
open SiteStrings (hWordOf vWordOf)
open AltCorrectedNodeEven WeakAltCoherentHalfTurn WeakAltReflectedUse WeakAltSelection
open WeakAltEvenShiftedDoublings WeakAltEvenNodeFromMarks

/-- On the printed sides the outer L-piece constant and its side-agreement
constant add to the physical standard-parent constant. -/
theorem physical_side_of_L (child L Q : PartialOdometer) (wh wv : BinaryWord)
    (s : Side) (off aff : Site) (b c : ℤ)
    (hplaced : ∀ x ∈ L.dom.image (· + off),
      x ∈ child.dom ∧ child.val x = L.val (x - off) + dotS aff x + b)
    (hside : ∀ y ∈ placedSites (sideString wh wv 0 s),
      y ∈ L.dom ∧ y ∈ Q.dom ∧ L.val y = Q.val y + c) :
    PhysicalSide child Q wh wv s off aff (b + c) := by
  intro t ht x hx
  let y := x + t.2
  have hy : y ∈ placedSites (sideString wh wv 0 s) := side_site wh wv s t ht x hx
  obtain ⟨hyL, -, hyval⟩ := hside y hy
  have hp := (hplaced (y + off) (Finset.mem_image.2 ⟨y, hyL, rfl⟩)).2
  simp only [add_sub_cancel_right] at hp
  change child.val (y + off) = Q.val y + dotS aff (y + off) + (b + c)
  rw [hp, hyval]
  ring

/-- A full placed standard piece gives its physical value. -/
theorem physical_full_of_piece (child Q : PartialOdometer) (off aff : Site) (b : ℤ)
    (hplaced : ∀ x ∈ Q.dom.image (· + off),
      x ∈ child.dom ∧ child.val x = Q.val (x - off) + dotS aff x + b) :
    PhysicalFull child Q off aff b := by
  intro y hy
  have h := (hplaced (y + off) (Finset.mem_image.2 ⟨y, hy, rfl⟩)).2
  simpa using h

/-- The phase chosen by the child is the phase in the printed L-side list. -/
theorem printed_sides_for_child (v : Word) (s : Side) :
    (s = .hPlus ∨ s = plusSide (v ++ [Digit.three]) →
      s ∈ paperLSides false (W1Odd v) true true) ∧
    (s = .hMinus ∨ s = minusSide (v ++ [Digit.three]) →
      s ∈ paperLSides false (W1Odd v) false true) := by
  have hphase : W1Odd (v ++ [Digit.three]) = W1Odd v := by
    simpa [W1Odd] using JointRot.phase_snoc_three v
  have hphase' : phase (v ++ [Digit.three]) = 1 ↔ phase v = 1 := by
    simpa [W1Odd] using hphase
  by_cases hp : phase v = 1
  · have hc := hphase'.2 hp
    simp [W1Odd, paperLSides, printedEvenSides, plusSide, minusSide,
      DoublingRespect.doublingSide, hp, hc]
  · have hc : phase (v ++ [Digit.three]) ≠ 1 := fun h => hp (hphase'.1 h)
    cases hb : (phase v == 1) with
    | false =>
      simp [W1Odd, paperLSides, printedEvenSides, plusSide, minusSide,
        DoublingRespect.doublingSide, hb, hc]
    | true =>
      have he : phase v = 1 := by simpa using hb
      exact False.elim (hp he)

/-- The canonical corrected even alternate tile odometer has a weak node,
with both partial-copy domains taken to be the full standard register. -/
theorem corrected_even_tile_is_weak (f : Word → JSlice) (v u1 u2 : Word)
    (hf : IsJointFamily paperJointData f)
    (hw : ¬ IsBase (v ++ [Digit.three]))
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2)) :
    ∃ κ : ℕ → ℤ,
      PaperCorrectedEvenNode (v ++ [Digit.three]) u2 (f (v ++ [Digit.three])).aEven
        (f u1).tOdd (f u2).tEven κ := by
  let w := v ++ [Digit.three]
  let P := (f u1).tOdd
  let Q := (f u2).tEven
  let child := (f w).aEven
  let Lp := (f u2).lEven true true
  let Lm := (f u2).lEven false true
  let ps := tileAltEvenPieces paperJointData.S
    (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven)
    (fun u => (below f w u).lEven) w
  change regsAt w = (some u1, some u2) at hr
  have hl1 : u1.length < w.length := regsAt_lt w u1 (Or.inl (by rw [hr]))
  have hl2 : u2.length < w.length := regsAt_lt w u2 (Or.inr (by rw [hr]))
  have hb1 := JointRot.below_of_lt f w u1 hl1
  have hb2 := JointRot.below_of_lt f w u2 hl2
  have h3 : w.getLast? = some Digit.three := by simp [w]
  have hu2 : u2 = v := by
    have h := ConnectedAltL.regs_pre_snd v Digit.three (by decide)
    rw [hr] at h
    exact Option.some.inj h
  have hdrop : w.dropLast = u2 := by simp [w, hu2]
  have hdef : EvenLDefined u2 := by
    rw [← hdrop]
    exact JointRot.evenLDefined_dropLast hw h3
  have htile := (hf w).1.2.2.1
  obtain ⟨-, hpieces, -, -, -, -, -, -, -, -, -, hdom⟩ := htile
  have hR : RespectsPieces child ps := (hpieces hw).2.2.2
  have hchild : child.dom = altEvenTile paperAltBaseTiles w :=
    hdom.trans ((paper_altBdry w).2)
  have hp : P.dom = oddTile u1 := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u1 (hf u1).1).1, paper_S]
    rfl
  have hq : Q.dom = evenTile u2 := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u2 (hf u2).1).2, paper_S]
    rfl
  have hRQ : RespectsAnchored Q.dom (hWordOf u2 true) (vWordOf u2 true) Q.val :=
    (WeakStepAssembly.slice_respects paperJointData f u2 (hf u2).1).2
  have hP : (stateAt w).tOdd = oddTile u1 := (WeakStepPaper.regsAt_tiles w).1 u1 (by rw [hr])
  have hQ : (stateAt w).tEven = evenTile u2 := (WeakStepPaper.regsAt_tiles w).2.2.1 u2 (by rw [hr])
  have hLp := ((hf u2).1.2.2.2).2 true true hdef
  have hLm := ((hf u2).1.2.2.2).2 false true hdef
  rw [paper_lSides] at hLp hLm
  obtain ⟨-, cp, hcp⟩ := hLp.2
  obtain ⟨-, cm, hcm⟩ := hLm.2
  have m0 : stdPiece Lp (plusOffset w) (plusAffine w) ∈ ps := by
    simp [ps, tileAltEvenPieces, hr, regOdo, h3, hdrop, hb1, hb2, Lp,
      plusOffset, plusAffine, altOff, altAff, W1Odd, vP1, vP2, vQ1, vQ2]
  have m1 : stdPiece Q (shiftQ w + plusOffset w) (plusAffine w + affS w) ∈ ps := by
    simp [ps, tileAltEvenPieces, hr, regOdo, h3, hdrop, hb1, hb2, Q,
      plusOffset, plusAffine, altOff, altAff, W1Odd, vP1, vP2, vQ1, vQ2,
      shiftQ, affS, aP2, add_comm]
  have m2 : stdPiece Q (minusOffset w) (minusAffine w) ∈ ps := by
    simp [ps, tileAltEvenPieces, hr, regOdo, h3, hdrop, hb1, hb2, Q,
      minusOffset, minusAffine, altOff, altAff, W1Odd, vP1, vP2, vQ1, vQ2]
  have m3 : stdPiece Lm (shiftQ w + minusOffset w) (minusAffine w + affS w) ∈ ps := by
    simp [ps, tileAltEvenPieces, hr, regOdo, h3, hdrop, hb1, hb2, Lm,
      minusOffset, minusAffine, altOff, altAff, W1Odd, vP1, vP2, vQ1, vQ2,
      shiftQ, affS, aP2, add_comm]
  have m4 : stdPiece P (cofW w (altQ0Coeff (phase w == 1) .p1Plus))
      (cafW w (altQ0Coeff (phase w == 1) .p1Plus)) ∈ ps := by
    simp [ps, tileAltEvenPieces, hr, regOdo, h3, hdrop, hb1, hb2, P,
      altOff, altAff, W1Odd, vP1, vP2, vQ1, vQ2]
  have m5 : stdPiece P (cofW w (altQ0Coeff (phase w == 1) .p1Minus))
      (cafW w (altQ0Coeff (phase w == 1) .p1Minus)) ∈ ps := by
    simp [ps, tileAltEvenPieces, hr, regOdo, h3, hdrop, hb1, hb2, P,
      altOff, altAff, W1Odd, vP1, vP2, vQ1, vQ2]
  obtain ⟨b0, h0⟩ := WeakAltNode.std_at hR m0
  obtain ⟨b1, h1⟩ := WeakAltNode.std_at hR m1
  obtain ⟨b2, h2⟩ := WeakAltNode.std_at hR m2
  obtain ⟨b3, h3v⟩ := WeakAltNode.std_at hR m3
  obtain ⟨b4, h4⟩ := WeakAltNode.std_at hR m4
  obtain ⟨b5, h5⟩ := WeakAltNode.std_at hR m5
  let κ : ℕ → ℤ := fun i => [b0 + cp, b1, b2, b3 + cm, b4, b5].getD i 0
  have hplusSide : ∀ s, s = .hPlus ∨ s = plusSide w →
      PhysicalSide child Q (hWordOf u2 true) (vWordOf u2 true) s
        (plusOffset w) (plusAffine w) (κ 0) := by
    intro s hs
    have hm : s ∈ paperLSides false (W1Odd u2) true true := by
      rw [hu2]
      exact (printed_sides_for_child v s).1 hs
    have ha := physical_side_of_L child Lp Q (hWordOf u2 true) (vWordOf u2 true) s
      (plusOffset w) (plusAffine w) b0 cp h0 (hcp s hm)
    simpa [κ] using ha
  have hminusSide : ∀ s, s = .hMinus ∨ s = minusSide w →
      PhysicalSide child Q (hWordOf u2 true) (vWordOf u2 true) s
        (shiftQ w + minusOffset w) (minusAffine w + affS w) (κ 3) := by
    intro s hs
    have hm : s ∈ paperLSides false (W1Odd u2) false true := by
      rw [hu2]
      exact (printed_sides_for_child v s).2 hs
    have ha := physical_side_of_L child Lm Q (hWordOf u2 true) (vWordOf u2 true) s
      (shiftQ w + minusOffset w) (minusAffine w + affS w) b3 cm h3v (hcm s hm)
    simpa [κ] using ha
  have hplusFull : PhysicalFull child Q (shiftQ w + plusOffset w)
      (plusAffine w + affS w) (κ 1) := by
    simpa [κ] using physical_full_of_piece child Q _ _ b1 h1
  have hminusFull : PhysicalFull child Q (minusOffset w) (minusAffine w) (κ 2) := by
    simpa [κ] using physical_full_of_piece child Q _ _ b2 h2
  have hcopies (i : Fin 6) : fullDomains w P Q i ⊆ child.dom := by
    rw [hchild]
    exact full_copy_subset v u1 u2 P Q hw hp hq hP hQ i
  have d0 : Q.dom.image (· + plusOffset w) ⊆ child.dom := by
    simpa [fullDomains, keptParent, placedParent, keptOffset, placedOffset, evenCopyIdx,
      altEvenD, plusOffset] using hcopies (⟨0, by decide⟩ : Fin 6)
  have d1 : Q.dom.image (· + minusOffset w) ⊆ child.dom := by
    simpa [fullDomains, keptParent, placedParent, keptOffset, placedOffset, evenCopyIdx,
      altEvenD, minusOffset] using hcopies (⟨1, by decide⟩ : Fin 6)
  have d2 : Q.dom.image (· + (shiftQ w + minusOffset w)) ⊆ child.dom := by
    simpa [fullDomains, keptParent, placedParent, keptOffset, placedOffset, evenCopyIdx,
      altEvenD, minusOffset] using hcopies (⟨2, by decide⟩ : Fin 6)
  have d3 : Q.dom.image (· + (shiftQ w + plusOffset w)) ⊆ child.dom := by
    simpa [fullDomains, keptParent, placedParent, keptOffset, placedOffset, evenCopyIdx,
      altEvenD, plusOffset] using hcopies (⟨3, by decide⟩ : Fin 6)
  have hplusDom : (Q.dom ∪ Q.dom.image (· + shiftQ w)).image (· + plusOffset w) ⊆ child.dom := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 hy with hy | hy
    · exact d0 (Finset.mem_image.2 ⟨y, hy, rfl⟩)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact d3 (Finset.mem_image.2 ⟨z, hz, by abel⟩)
  have hminusDom : (Q.dom ∪ Q.dom.image (· + shiftQ w)).image (· + minusOffset w) ⊆ child.dom := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 hy with hy | hy
    · exact d1 (Finset.mem_image.2 ⟨y, hy, rfl⟩)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact d2 (Finset.mem_image.2 ⟨z, hz, by abel⟩)
  have hdbl : PaperEvenShiftedDoublings w u2 child Q Q.dom Q.dom κ :=
    paper_even_shifted_doublings_of_values w u2 child Q Q.dom Q.dom κ hRQ
      (fun s _ => WeakStepPaper.side_inside Q.dom _ _ Q.val hRQ s)
      (fun s _ => WeakStepPaper.side_inside Q.dom _ _ Q.val hRQ s)
      hplusSide hminusSide hplusFull hminusFull hplusDom hminusDom
  have hplain4 : PlainAtConstant child P (cofW w (altQ0Coeff (phase w == 1) .p1Plus))
      (cafW w (altQ0Coeff (phase w == 1) .p1Plus)) (κ 4) := by
    refine ⟨fun z hz => (h4 z hz).1, ?_⟩
    intro z hz
    simpa [κ] using (h4 z hz).2
  have hplain5 : PlainAtConstant child P (cofW w (altQ0Coeff (phase w == 1) .p1Minus))
      (cafW w (altQ0Coeff (phase w == 1) .p1Minus)) (κ 5) := by
    refine ⟨fun z hz => (h5 z hz).1, ?_⟩
    intro z hz
    simpa [κ] using (h5 z hz).2
  exact ⟨κ, hchild, hdbl, hplain4, hplain5, final_three_parent_omitted v⟩

/-- The actual corrected tile has a weak node at its actual register words. -/
theorem corrected_even_tile_is_weak_at (f : Word → JSlice) (w : Word)
    (hf : IsJointFamily paperJointData f) (hc : CorrectedAfterThree w) :
    ∃ u1 u2 κ, regsAt w = (some u1, some u2) ∧
      PaperCorrectedEvenNode w u2 (f w).aEven (f u1).tOdd (f u2).tEven κ := by
  obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.mp hc.2
  obtain ⟨u1, u2, hr⟩ := WeakStepAssembly.regsAt_nonbase _ hc.1
  obtain ⟨κ, hn⟩ := corrected_even_tile_is_weak f v u1 u2 hf hc.1 hr
  exact ⟨u1, u2, κ, hr, hn⟩

end FLatticePaper.Tiles.CorrectedEvenAlternateIsWeak
