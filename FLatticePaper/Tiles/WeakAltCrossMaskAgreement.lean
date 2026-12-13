import FLatticePaper.Tiles.WeakAltSingletonValue
import FLatticePaper.Tiles.WeakAltPartialPairBridge
import FLatticePaper.Tiles.TileSlopeZeroPaper
import FLatticePaper.Tiles.TileHalfTurnStd
import FLatticePaper.Tiles.WeakAltHOriginBridge
import FLatticePaper.Tiles.WeakAltSmallParent
import FLatticePaper.Tiles.WeakAltMaskBounds
import FLatticePaper.Tiles.WeakAltVerticalWindow
import FLatticePaper.Tiles.WeakAltCentralContacts

/-! Forward and reflected even-register cross-mask contacts. -/

namespace FLatticePaper.Tiles.WeakAltCrossMaskAgreement

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.JointFamilyPaper FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.ClosedPathAlt FLatticePaper.Tiles.WeakAltPartialPairBridge
open FLatticePaper.Tiles.WeakAltSingletonValue

/-- A forward horizontal contact forces the even-first singleton family and point. -/
theorem horizontal_contact (v u : Word) (hw : ¬ Standard.IsBase (v ++ [Digit.three]))
    (hu : (SurgicalWeak.regsAt (v ++ [Digit.three])).2 = some u) (z : Site)
    (hz : z ∈ placedSites (hStringAt (hWordOf u true) 0))
    (hQ : SiteInduction.InH (parentsAt (v ++ [Digit.three])).even
      (z - (if phase (v ++ [Digit.three]) = 1 then
        texV2 (parentsAt (v ++ [Digit.three])).odd - texV1Odd (parentsAt (v ++ [Digit.three])).odd
      else texV1Odd (parentsAt (v ++ [Digit.three])).odd + texV2 (parentsAt (v ++ [Digit.three])).odd))) :
    ∃ k : ℕ, v ++ [Digit.three] = chain (k + 2) ∧ u = chain (k + 1) ∧ z = (5, 5) := by
  let w := v ++ [Digit.three]
  let δ := if phase w = 1 then texV2 (parentsAt w).odd - texV1Odd (parentsAt w).odd
    else texV1Odd (parentsAt w).odd + texV2 (parentsAt w).odd
  have hp := (WeakStepAssembly.regsAt_parents w).2 u hu
  have hX := WeakAltMaskBounds.horizontal_grade_lower u z hz
  change -2 * ((StandardClause.fracEven u).num + (StandardClause.fracEven u).den) <
    SiteInduction.tCo (StandardClause.fracEven u) z at hX
  rw [← hp] at hX
  have hsmall := WeakAltSmallParent.small_parent_of_horizontal_contact w hw z hX hQ
  have hQ' : SiteInduction.InH (SiteInduction.curE u) (z - δ) := by
    change SiteInduction.InH (StandardClause.fracEven u) (z - δ)
    rw [← hp]
    exact hQ
  have hcopy : z - δ ∈ Standard.evenTile u := (SubEvenCopy.mem_evenTile_iff u _).2 hQ'
  obtain ⟨m, hm | hm⟩ := WeakAltSmallParent.word_of_odd_den_two w hsmall
  · cases m with
    | zero =>
      have hl : w.getLast? = some Digit.three := by simp [w]
      rw [hm] at hl
      simp at hl
    | succ r =>
      have hm' : w = Digit.one :: List.replicate (r + 1) Digit.three := by simpa using hm
      have hr := WeakAltSmallParentRegisters.even_register_one_three r
      rw [← hm', hu] at hr
      have hu' : u = Digit.one :: List.replicate r Digit.three := Option.some.inj hr
      have hd : δ = (-5, 1) := by
        dsimp [δ]
        rw [hm', WeakAltSmallParentRegisters.phase_one_three, if_pos rfl]
        exact WeakAltSmallParentRegisters.offset_one_three (r + 1)
      rw [hu'] at hz hcopy
      rw [hd] at hcopy
      exact False.elim (WeakAltHOriginBridge.odd_h_contact_of_tile r z hz hcopy)
  · cases m with
    | zero =>
      have hl : w.getLast? = some Digit.three := by simp [w]
      rw [hm] at hl
      simp at hl
    | succ r =>
      have hm' : w = Digit.two :: List.replicate (r + 1) Digit.three := by simpa using hm
      have hr := WeakAltSmallParentRegisters.even_register_two_three r
      rw [← hm', hu] at hr
      have hu' : u = Digit.two :: List.replicate r Digit.three := Option.some.inj hr
      have hd : δ = (3, 5) := by
        dsimp [δ]
        rw [hm', WeakAltSmallParentRegisters.phase_two_three, if_neg (by decide)]
        exact WeakAltSmallParentRegisters.offset_two_three (r + 1)
      rw [hu'] at hz hcopy
      rw [hd] at hcopy
      have hz5 := WeakAltHOriginBridge.even_h_contact_of_tile r z hz hcopy
      cases r with
      | zero =>
        subst z
        have hnot : ((5, 5) : Site) ∉ placedSites (hStringAt (hWordOf [Digit.two] true) 0) := by
          change ((5, 5) : Site) ∉ placedSites (hStringAt (hWordOf [Digit.two] true) (0, 0))
          rw [StdPseudoAnchoredSets.placed_hStringAt_iff]
          norm_num [hWordOf, quadAt, initialQuad, WordQuad.step, childWords,
            stringSites, origins, startPos, dxdy, baseSites, List.count_cons, List.count_nil,
            show Digit.two ≠ Digit.one from by decide,
            show Letter.q ≠ Letter.p from by decide,
            show Letter.p ≠ Letter.q from by decide]
        exact False.elim (hnot (by simpa using hz))
      | succ k =>
        refine ⟨k, ?_, ?_, hz5⟩
        · simpa [chain, Nat.succ_eq_add_one, Nat.add_assoc] using hm'
        · simpa [chain, Nat.succ_eq_add_one] using hu'

/-- For either phase, an actual first-mask/full-register contact is the forward singleton. -/
theorem first_mask_contact (v u : Word) (hw : ¬ Standard.IsBase (v ++ [Digit.three]))
    (hu : (SurgicalWeak.regsAt (v ++ [Digit.three])).2 = some u) (z : Site)
    (hz : z ∈ firstMask (v ++ [Digit.three]) u)
    (hQ : SiteInduction.InH (parentsAt (v ++ [Digit.three])).even
      (z - (if phase (v ++ [Digit.three]) = 1 then
        texV2 (parentsAt (v ++ [Digit.three])).odd - texV1Odd (parentsAt (v ++ [Digit.three])).odd
      else texV1Odd (parentsAt (v ++ [Digit.three])).odd + texV2 (parentsAt (v ++ [Digit.three])).odd))) :
    ∃ k : ℕ, v ++ [Digit.three] = chain (k + 2) ∧ u = chain (k + 1) ∧ z = (5, 5) := by
  rcases hz with hh | hv
  · exact horizontal_contact v u hw hu z hh hQ
  · by_cases hph : phase (v ++ [Digit.three]) = 1
    · simp only [if_pos hph] at hv hQ
      exact False.elim (WeakAltVerticalWindow.right_window_excluded _ _ hw hu hph z hv hQ)
    · simp only [if_neg hph] at hv hQ
      exact False.elim (WeakAltVerticalWindow.left_window_excluded _ _ hw hu hph z hv hQ)

/-- At the forward singleton, the canonical closed-path constants have difference three. -/
theorem singleton_constant_of_closed_path (f : Word → JSlice) (u1 u2 : Word) (k : ℕ)
    (hgood : GoodBelow paperJointData f (chain (k + 2)).length)
    (hreg : SurgicalWeak.regsAt (chain (k + 2)) = (some u1, some u2))
    (κ : ℕ → ℤ)
    (hA : WeakAltCentralContacts.EvenAgreement (chain (k + 2)) u1 u2
      (f u1).tOdd (f u2).tEven κ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant (chain (k + 2)) -
      ClosedPathSum.dot2 (affS (chain (k + 2))) (shiftQ (chain (k + 2)) + 0)) :
    κ 2 - κ 0 = 3 := by
  let v := chain (k + 2)
  have hph : phase v ≠ 1 := by simp [v, chain, phase, List.count_replicate]
  have hr1 : (SurgicalWeak.regsAt v).1 = some u1 := by rw [hreg]
  have hr2 : (SurgicalWeak.regsAt v).2 = some u2 := by rw [hreg]
  have hp := (WeakStepAssembly.regsAt_parents v).1 u1 hr1
  have hq := (WeakStepAssembly.regsAt_parents v).2 u2 hr2
  obtain ⟨βP, βQ, hP, hQ, -, -⟩ :=
    WeakAltCentralContacts.parent_data_of_goodBelow paperJointData paper_S paper_altBase
      f v u1 u2 hgood hreg
  have h03' := WeakAltConstantBridge.even_first_doubled_constant v hph (fun _ => 0) κ
    (by simpa using h01)
  have h13' := WeakAltCentralContacts.even_first_central_difference v u1 u2 hph hp hq
    (f u1).tOdd (f u2).tEven βP βQ hP hQ κ hA h01
  have hp0 : (parentsAt v).odd = (⟨1, 2⟩ : Fraction) := by
    simpa [v, chain] using congrArg Parents.odd
      (WeakAltSmallParentRegisters.parents_two_three (k + 2))
  have h03 : κ 1 - κ 0 = -h0 (-1, 3) - dotS (1, -2) (-1, 3) := by
    simpa [hp0, affS, offsetA, texV2, ClosedPathSum.dot2, dotS] using h03'
  have h13 : κ 2 - κ 1 = -dotS (1, -2)
      ((4, 2) + texV1Even (parentsAt v).even) := by
    simpa [hp0, texV1Odd, ClosedPathSum.dot2, dotS] using h13'
  exact singleton_constants (k + 2) (κ 0) (κ 2) (κ 1) h03 h13

/-- Exact relative displacement of kept-order Q copies `0` and `1`. -/
theorem forward_copy_offset (w : Word) : copyOffset w 1 - copyOffset w 0 =
    if phase w = 1 then texV2 (parentsAt w).odd - texV1Odd (parentsAt w).odd
    else texV1Odd (parentsAt w).odd + texV2 (parentsAt w).odd := by
  by_cases hph : phase w = 1
  · obtain ⟨hD, -, -, -⟩ := altEven_of w hph
    simp [copyOffset, AltCorrectedNodeEven.evenCopyIdx, hD, hph]
  · obtain ⟨hD, -, -, -⟩ := altEven_ef w hph
    simp [copyOffset, AltCorrectedNodeEven.evenCopyIdx, hD, hph]

/-- Forward first-mask/full-copy agreement with the canonical closed-path constants. -/
theorem forward_cross_mask_agree (f : Word → JSlice) (v u1 u2 : Word)
    (hw : ¬ Standard.IsBase (v ++ [Digit.three]))
    (hgood : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hreg : SurgicalWeak.regsAt (v ++ [Digit.three]) = (some u1, some u2))
    (κ : ℕ → ℤ)
    (hA : WeakAltCentralContacts.EvenAgreement (v ++ [Digit.three]) u1 u2
      (f u1).tOdd (f u2).tEven κ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant (v ++ [Digit.three]) -
      ClosedPathSum.dot2 (affS (v ++ [Digit.three]))
        (shiftQ (v ++ [Digit.three]) + if phase (v ++ [Digit.three]) = 1 then
          texV1Odd (parentsAt (v ++ [Digit.three])).odd else 0))
    (x : Site)
    (hm : x - copyOffset (v ++ [Digit.three]) 0 ∈ firstMask (v ++ [Digit.three]) u2)
    (hcopy : x - copyOffset (v ++ [Digit.three]) 1 ∈ (f u2).tEven.dom) :
    placedAltEven (v ++ [Digit.three]) (f u1).tOdd.val (f u2).tEven.val (fun _ => 0) 0 x + κ 0 =
      placedAltEven (v ++ [Digit.three]) (f u1).tOdd.val (f u2).tEven.val (fun _ => 0) 2 x + κ 2 := by
  let w := v ++ [Digit.three]
  let z := x - copyOffset w 0
  let δ := if phase w = 1 then texV2 (parentsAt w).odd - texV1Odd (parentsAt w).odd
    else texV1Odd (parentsAt w).odd + texV2 (parentsAt w).odd
  have hu : (SurgicalWeak.regsAt w).2 = some u2 := by rw [hreg]
  have hp := (WeakStepAssembly.regsAt_parents w).2 u2 hu
  have hlu := regsAt_lt w u2 (Or.inr hu)
  have hdom : (f u2).tEven.dom = Standard.evenTile u2 := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u2 (hgood u2 hlu).1).2, paper_S]
    rfl
  rw [hdom] at hcopy
  have hoff : copyOffset w 1 - copyOffset w 0 = δ := forward_copy_offset w
  have he : z - δ = x - copyOffset w 1 := by dsimp [z]; rw [← hoff]; abel
  have hQ : SiteInduction.InH (parentsAt w).even (z - δ) := by
    rw [he]
    have ht := (SubEvenCopy.mem_evenTile_iff u2 _).1 hcopy
    change SiteInduction.InH (StandardClause.fracEven u2) _ at ht
    rwa [← hp] at ht
  obtain ⟨k, hwk, huk, hzk⟩ := first_mask_contact v u2 hw hu z hm hQ
  have hκ : κ 2 - κ 0 = 3 := by
    rw [hwk] at hgood hreg hA h01
    have hphk : phase (chain (k + 2)) ≠ 1 := by
      simp [chain, phase, List.count_replicate]
    have h01' : κ 1 - κ 0 = AltShiftValues.shiftQConstant (chain (k + 2)) -
        ClosedPathSum.dot2 (affS (chain (k + 2))) (shiftQ (chain (k + 2)) + 0) := by
      simpa [hphk] using h01
    exact singleton_constant_of_closed_path f u1 u2 k hgood hreg κ hA h01'
  have hg : GoodBelow paperJointData f (chain (k + 2)).length := by simpa [hwk] using hgood
  have hv := (forward_singleton_agree f k hg (κ 0) (κ 2) hκ).2.2
  have hph : phase w ≠ 1 := by
    change phase (v ++ [Digit.three]) ≠ 1
    rw [hwk]
    simp [chain, phase, List.count_replicate]
  obtain ⟨hD, -, hAf, -⟩ := altEven_ef w hph
  have ha : copyOffset w 0 = 0 := by simp [copyOffset, AltCorrectedNodeEven.evenCopyIdx, hD]
  have hx : x = (5, 5) := by simpa [z, ha] using hzk
  have hodd : (parentsAt w).odd = (⟨1, 2⟩ : Fraction) := by
    change (parentsAt (v ++ [Digit.three])).odd = _
    rw [hwk]
    simpa [chain] using congrArg Parents.odd
      (WeakAltSmallParentRegisters.parents_two_three (k + 2))
  rw [← huk] at hv
  subst x
  change placedAltEven w (f u1).tOdd.val (f u2).tEven.val (fun _ => 0) 0 (5, 5) + κ 0 =
    placedAltEven w (f u1).tOdd.val (f u2).tEven.val (fun _ => 0) 2 (5, 5) + κ 2
  simpa [placedAltEven, hD, hAf, hodd, texV1Odd, texV2, ClosedPathSum.dot2, dotS] using hv

end FLatticePaper.Tiles.WeakAltCrossMaskAgreement
