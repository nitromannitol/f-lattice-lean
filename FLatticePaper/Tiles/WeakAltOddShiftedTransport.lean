import FLatticePaper.Tiles.WeakAltOddRotationRespects
import FLatticePaper.Tiles.WeakAltSelectedGlue

/-! # Shifted odd alternate copy values

The marked and full values are transported together from the selected even field. -/

namespace FLatticePaper.Tiles.WeakAltOddShiftedTransport

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper ClosedPathAlt
open Standard (swapW IsBase)
open StandardClause (fracEven fracOdd)
open SurgicalWeak (regsAt)
open SurgicalAlt
open SiteStrings (hWordOf vWordOf)
open JointRot (RawRot)
open AltCorrectedNodeEven WeakAltCoherentHalfTurn WeakAltReflectedUse
open WeakAltSelectedV1 WeakAltSelectedGlue WeakAltSelectedRespects
open WeakAltExpandedMasks WeakAltExpandedCross WeakAltExpandedContactAssembly
open WeakAltPartialPairBridge WeakAltRotatedSideSites WeakAltTwoParityMarkRotation
open WeakAltOddSelectedRespects WeakAltOddRotationRespects

/-- The even kept-order index corresponding to an ordinary odd-copy index. -/
def keptIndex (w : Word) (j : ℕ) : ℕ :=
  (if phase w = 1 then [3, 0, 2, 1, 5, 4] else [1, 2, 0, 3, 4, 5]).getD j 0

theorem kept_index_chart (w : Word) (j : ℕ) (hj : j < 6) :
    weakAltTurnIndex w j = evenCopyIdx (keptIndex w j) := by
  by_cases hp : phase w = 1 <;> interval_cases j <;>
    simp [keptIndex, weakAltTurnIndex, W1Odd, evenCopyIdx, hp]

theorem kept_index_lt (w : Word) (j : ℕ) (hj : j < 6) : keptIndex w j < 6 := by
  by_cases hp : phase w = 1 <;> interval_cases j <;> simp [keptIndex, hp]

theorem partial_kept_index (w : Word) (j : ℕ) (hj : j = 1 ∨ j = 2) :
    keptIndex w j = selectedKeptIndex w j := by
  by_cases hp : phase w = 1 <;> rcases hj with rfl | rfl <;>
    simp [keptIndex, selectedKeptIndex, hp]

theorem full_kept_index (w : Word) (j : ℕ)
    (hj : j = 0 ∨ j = 3 ∨ j = 4 ∨ j = 5) :
    keptIndex w j ≠ 0 ∧ keptIndex w j ≠ 2 := by
  by_cases hp : phase w = 1 <;> rcases hj with rfl | rfl | rfl | rfl <;>
    simp [keptIndex, hp]

/-- Rotation sends the actual odd parent domain into the corresponding actual
placed even parent domain. -/
theorem rotated_parent_domain (w : Word) (P Q PR QR : PartialOdometer)
    (hp : RawRot P QR (vP1 w - (0, 1)) 0)
    (hq : RawRot Q PR (vQ1 w - (0, 1)) 0)
    (j : ℕ) (hj : j < 6) (x : Site)
    (hx : x - oddOffset (swapW w) j ∈ (if j < 4 then PR else QR).dom) :
    InPlaced w P Q (keptIndex w j) (mulI x + (altCf w false).1) := by
  obtain ⟨hidx, hoff, -, -⟩ := weak_alt_turn_placements w j hj
  have hrot : RawRot (if j < 4 then Q else P) (if j < 4 then PR else QR)
      ((if j < 4 then vQ1 w else vP1 w) - (0, 1)) 0 := by
    split_ifs <;> assumption
  obtain ⟨_, hrot⟩ := hrot
  have hx' : x - weakAltCopyOffset (altOddD (swapW w)) (altOddR (swapW w)) j ∈
      (if j < 4 then PR else QR).dom := by
    simpa [oddOffset, weakAltCopyOffset] using hx
  have hmem := (hrot _ hx').1
  have he := turn_add_offset x
    (weakAltCopyOffset (altOddD (swapW w)) (altOddR (swapW w)) j)
    (altCf w false).1 ((if j < 4 then vQ1 w else vP1 w) - (0, 1))
    (weakAltCopyOffset (altEvenD w) (altEvenR w) (weakAltTurnIndex w j)) hoff
  have hpos : mulI x + (altCf w false).1 -
      weakAltCopyOffset (altEvenD w) (altEvenR w) (weakAltTurnIndex w j) =
      mulI (x - weakAltCopyOffset (altOddD (swapW w)) (altOddR (swapW w)) j) +
        ((if j < 4 then vQ1 w else vP1 w) - (0, 1)) := by rw [he]; abel
  have hi := kept_index_chart w j hj
  have hcoord : mulI x + (altCf w false).1 - keptOffset w (keptIndex w j) =
      mulI (x - weakAltCopyOffset (altOddD (swapW w)) (altOddR (swapW w)) j) +
        ((if j < 4 then vQ1 w else vP1 w) - (0, 1)) := by
    simpa [keptOffset, placedOffset, ← hi, weakAltCopyOffset] using hpos
  change mulI x + (altCf w false).1 - keptOffset w (keptIndex w j) ∈
    (keptParent P Q (keptIndex w j)).dom
  rw [hcoord]
  by_cases hj4 : j < 4
  · have hi4 : weakAltTurnIndex w j < 4 := hidx.mpr hj4
    simpa [keptParent, placedParent, ← hi, hj4, hi4] using hmem
  · have hi4 : ¬ weakAltTurnIndex w j < 4 := fun h => hj4 (hidx.mp h)
    simpa [keptParent, placedParent, ← hi, hj4, hi4] using hmem

/-- The odd horizontal marks in the local odd-parent coordinates. -/
def horizontalSide (j : ℕ) : Side := if j = 1 then .hPlus else .hMinus

/-- Every site of a marked tile belongs to the corresponding placed side. -/
theorem side_tile_site (wh wv : BinaryWord) (s : Side)
    (t : ZTile × Site) (ht : t ∈ sideString wh wv 0 s)
    (x : Site) (hx : x ∈ tileShape t.1) :
    x + t.2 ∈ placedSites (sideString wh wv 0 s) := by
  unfold placedSites
  exact List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- The phase-dependent vertical marks in the local odd-parent coordinates. -/
def verticalSide (w : Word) (j : ℕ) : Side :=
  if phase w = 1 then (if j = 1 then .vMinus else .vPlus)
  else (if j = 1 then .vPlus else .vMinus)

/-- A horizontal odd-parent mark rotates into the correct expanded mask. -/
theorem horizontal_mask (w u : Word) (hu : (regsAt w).2 = some u)
    (j : ℕ) (hj : j = 1 ∨ j = 2) (z : Site)
    (hz : z ∈ placedSites (sideString (hWordOf (swapW u) false)
      (vWordOf (swapW u) false) 0 (horizontalSide j))) :
    if keptIndex w j = 0 then registerTurn u z ∈ expandedFirstMask w u
    else centre w - registerTurn u z ∈ expandedFirstMask w u := by
  have hright : j = 1 → registerTurn u z ∈ rightMarks u := by
    intro h
    subst j
    refine ⟨z, ?_, rfl⟩
    simpa [horizontalSide, sideString] using hz
  have hleft : j = 2 → registerTurn u z ∈ leftMarks u := by
    intro h
    subst j
    rw [(expanded_charts w u hu).2]
    exact ⟨z, by simpa [horizontalSide, sideString] using hz, rfl⟩
  by_cases hp : phase w = 1
  · rcases hj with rfl | rfl
    · simp only [keptIndex, hp, if_true]
      exact Or.inr (by simpa [hp] using hright rfl)
    · simp only [keptIndex, hp, if_true, List.getD_cons_succ, List.getD_cons_zero]
      have h := (left_marks_reflection w u hu (centre w - registerTurn u z)).1
        (by simpa using hleft rfl)
      exact Or.inr (by simpa [hp] using h)
  · rcases hj with rfl | rfl
    · simp only [keptIndex, hp, if_false, List.getD_cons_succ, List.getD_cons_zero]
      exact Or.inr (by simpa [hp] using (left_marks_reflection w u hu _).2 (hright rfl))
    · simp only [keptIndex, hp, if_false, List.getD_cons_succ, List.getD_cons_zero]
      exact Or.inr (by simpa [hp] using hleft rfl)

/-- The physical quarter-turn of a marked odd horizontal side is required of
the corresponding even partial copy. -/
theorem horizontal_required (w u : Word) (hu : (regsAt w).2 = some u)
    (j : ℕ) (hj : j = 1 ∨ j = 2) (z : Site)
    (hz : z ∈ placedSites (sideString (hWordOf (swapW u) false)
      (vWordOf (swapW u) false) 0 (horizontalSide j))) :
    OnRequired w u (keptIndex w j)
      (mulI (z + oddOffset (swapW w) j) + (altCf w false).1) := by
  have hj6 : j < 6 := by rcases hj with rfl | rfl <;> decide
  have hj4 : j < 4 := by rcases hj with rfl | rfl <;> decide
  have hi := kept_index_chart w j hj6
  have hq := (WeakStepAssembly.regsAt_parents w).2 u hu
  have hoff : keptOffset w (keptIndex w j) =
      mulI (oddOffset (swapW w) j) + (altCf w false).1 -
        (texV1Even (fracEven u) - (0, 1)) := by
    have hh := (weak_alt_turn_placements w j hj6).2.1
    simpa [keptOffset, placedOffset, weakAltCopyOffset, oddOffset, ← hi, hj4, vQ1, hq] using hh
  have he := turn_add_offset (z + oddOffset (swapW w) j) (oddOffset (swapW w) j)
    (altCf w false).1 (texV1Even (fracEven u) - (0, 1))
    (keptOffset w (keptIndex w j)) hoff
  have hpos : mulI (z + oddOffset (swapW w) j) + (altCf w false).1 -
      keptOffset w (keptIndex w j) = registerTurn u z := by
    rw [he]
    simp only [add_sub_cancel_right]
    simp only [registerTurn]
    abel
  have hm := horizontal_mask w u hu j hj z hz
  by_cases hp : phase w = 1 <;> rcases hj with rfl | rfl <;>
    simp only [keptIndex, hp, if_true, if_false, List.getD_cons_zero,
      List.getD_cons_succ] at hpos hm ⊢
  · change _ ∈ firstPhysical w u
    change _ - copyOffset w 0 ∈ expandedFirstMask w u
    simpa [← hpos, keptOffset, placedOffset, copyOffset, evenCopyIdx] using hm
  · change _ ∈ oppositePhysical w u
    rw [oppositePhysical_iff]
    simpa [← hpos, keptOffset, placedOffset, copyOffset, evenCopyIdx] using hm
  · change _ ∈ oppositePhysical w u
    rw [oppositePhysical_iff]
    simpa [← hpos, keptOffset, placedOffset, copyOffset, evenCopyIdx] using hm
  · change _ ∈ firstPhysical w u
    change _ - copyOffset w 0 ∈ expandedFirstMask w u
    simpa [← hpos, keptOffset, placedOffset, copyOffset, evenCopyIdx] using hm

/-- A local vertical mark becomes the existing translated selected block. -/
theorem vertical_to_selected (w u1 u2 : Word) (j : ℕ) (hj : j = 1 ∨ j = 2)
    (z : Site) (hz : z ∈ placedSites (sideString (hWordOf (swapW u2) false)
      (vWordOf (swapW u2) false) 0 (verticalSide w j))) :
    z + oddOffset (swapW w) j ∈ oddSelectedBlock w u1 u2 j := by
  have hfwd : z ∈ placedSites (sideString (hWordOf (swapW u2) false)
      (vWordOf (swapW u2) false) 0 .vPlus) →
      z + oddOffset (swapW w) j ∈ WeakAltOddSelectedRespects.pForward (swapW w) (swapW u2) j := by
    intro h
    have ha : lastPosOf (hStringAt (hWordOf (swapW u2) false) 0) =
        texV1Odd (fracOdd (swapW u2)) - (1, 1) := by
      change lastPosOf (hStringAt (hWordOf (swapW u2) false) (0, 0)) = _
      exact StdCornerAnchors.stdAnchorX_odd _
    have h' : z ∈ placedSites (vStringAt (vWordOf (swapW u2) false)
        (texV1Odd (fracOdd (swapW u2)) - (1, 1))) := by
      simpa [sideString, ha] using h
    change z + oddOffset (swapW w) j ∈ placedSites (vStringAt _ (_ + _))
    rw [← GlueChain.vStringAt_shift, GlueRespectsAll.ps_map_shift]
    exact List.mem_map.2 ⟨z, h', rfl⟩
  have hrev : z ∈ placedSites (sideString (hWordOf (swapW u2) false)
      (vWordOf (swapW u2) false) 0 .vMinus) →
      z + oddOffset (swapW w) j ∈ WeakAltOddSelectedRespects.pReverse (swapW w) (swapW u2) j := by
    intro h
    have h' : z ∈ placedSites (vRevStringAt (vWordOf (swapW u2) false).reverse 0) := by
      simpa [sideString] using h
    change z + oddOffset (swapW w) j ∈ placedSites (vRevStringAt _ (oddOffset (swapW w) j))
    rw [show oddOffset (swapW w) j = 0 + oddOffset (swapW w) j by simp,
      ← GlueChain.vRevStringAt_shift, GlueRespectsAll.ps_map_shift]
    exact List.mem_map.2 ⟨z, h', by simp⟩
  by_cases hp : phase w = 1 <;> rcases hj with rfl | rfl <;>
    simp only [verticalSide, oddSelectedBlock, hp, if_true, if_false] at hz ⊢
  · exact hrev hz
  · exact hfwd hz
  · exact hfwd hz
  · exact hrev hz

/-- One ordinary constant vector supplies both marked sides of the two partial
odd copies and all values of the other four actual odd copies. -/
theorem paper_odd_shifted_values (f : Word → JSlice) (w u1 u2 : Word)
    (g : Site → ℤ) (κ : ℕ → ℤ)
    (hg : GoodBelow paperJointData f w.length) (hn : ¬ IsBase w)
    (hr : regsAt w = (some u1, some u2))
    (hrequired : RequiredValues w u2 (f u1).tOdd (f u2).tEven κ g)
    (hselected : SelectedValues w u1 u2 (f u1).tOdd (f u2).tEven κ g) :
    ∃ κR : ℕ → ℤ,
      (∀ j, (j = 0 ∨ j = 3 ∨ j = 4 ∨ j = 5) → ∀ x,
        x - oddOffset (swapW w) j ∈
          (if j < 4 then (f (swapW u2)).tOdd else (f (swapW u1)).tEven).dom →
        rotatedField w g x = oddField (swapW w) (f (swapW u2)).tOdd
          (f (swapW u1)).tEven κR j x) ∧
      (∀ j, (j = 1 ∨ j = 2) → ∀ z,
        z ∈ placedSites (sideString (hWordOf (swapW u2) false)
          (vWordOf (swapW u2) false) 0 (horizontalSide j)) →
        rotatedField w g (z + oddOffset (swapW w) j) =
          oddField (swapW w) (f (swapW u2)).tOdd (f (swapW u1)).tEven κR j
            (z + oddOffset (swapW w) j)) ∧
      (∀ j, (j = 1 ∨ j = 2) → ∀ z,
        z ∈ placedSites (sideString (hWordOf (swapW u2) false)
          (vWordOf (swapW u2) false) 0 (verticalSide w j)) →
        rotatedField w g (z + oddOffset (swapW w) j) =
          oddField (swapW w) (f (swapW u2)).tOdd (f (swapW u1)).tEven κR j
            (z + oddOffset (swapW w) j)) := by
  obtain ⟨hp, hq⟩ := paper_parent_rotations f w u1 u2 hg hn hr
  obtain ⟨κR, hκR⟩ := rotated_copy_constants w (f u1).tOdd (f u2).tEven
    (f (swapW u2)).tOdd (f (swapW u1)).tEven g κ hp hq
  have hu : (regsAt w).2 = some u2 := by rw [hr]
  have hl : u2.length < w.length := regsAt_lt w u2 (Or.inr hu)
  have hls : (swapW u2).length < w.length := by simpa [JointRot.length_swapW] using hl
  have hR := (WeakStepAssembly.slice_respects paperJointData f (swapW u2) (hg _ hls).1).1
  have hsite := selectedSiteTransport_paper f w u1 u2 hg hr
  refine ⟨κR, ?_, ?_, ?_⟩
  · intro j hj x hx
    have hj6 : j < 6 := by rcases hj with rfl | rfl | rfl | rfl <;> decide
    have hdom := rotated_parent_domain w _ _ _ _ hp hq j hj6 x hx
    have hfull := full_kept_index w j hj
    have hreq : OnRequired w u2 (keptIndex w j) (mulI x + (altCf w false).1) := by
      simp [OnRequired, hfull.1, hfull.2]
    have hv := hrequired (keptIndex w j) (kept_index_lt w j hj6) _ hdom hreq
    apply hκR j hj6 x hx
    simpa [keptField, ← kept_index_chart w j hj6] using hv
  · intro j hj z hz
    have hj6 : j < 6 := by rcases hj with rfl | rfl <;> decide
    have hj4 : j < 4 := by rcases hj with rfl | rfl <;> decide
    have hzdom : z ∈ (f (swapW u2)).tOdd.dom :=
      LSidesOddV.side_mem_dom hR (horizontalSide j) hz
    have hx : (z + oddOffset (swapW w) j) - oddOffset (swapW w) j ∈
        (if j < 4 then (f (swapW u2)).tOdd else (f (swapW u1)).tEven).dom := by
      simpa [hj4] using hzdom
    have hdom := rotated_parent_domain w _ _ _ _ hp hq j hj6 _ hx
    have hreq := horizontal_required w u2 hu j hj z hz
    have hv := hrequired (keptIndex w j) (kept_index_lt w j hj6) _ hdom hreq
    apply hκR j hj6 _ hx
    simpa [keptField, ← kept_index_chart w j hj6] using hv
  · intro j hj z hz
    have hj' : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 := by rcases hj with rfl | rfl <;> simp
    have hj6 : j < 6 := by rcases hj with rfl | rfl <;> decide
    have hm := vertical_to_selected w u1 u2 j hj z hz
    obtain ⟨hdom, hmem⟩ := hsite j hj' _ hm
    have hv := selected_even_value w u1 u2 _ _ κ g hselected j hj' _ hmem
    apply hκR j hj6 _ hdom
    simpa [keptField, ← selected_index_chart w j hj'] using hv

end FLatticePaper.Tiles.WeakAltOddShiftedTransport
