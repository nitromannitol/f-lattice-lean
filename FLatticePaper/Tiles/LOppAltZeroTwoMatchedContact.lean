import FLatticePaper.Tiles.LOppAltZeroTwoThirdEntry

/-! # A matched retained-side contact

Both ends of the chosen transverse contact lie on the retained side. The
same correction normalization therefore applies there and on entry three.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoMatchedContact

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights SiteStrings
open LOppAltZeroTwoThirdEntry

/-- Both ends of the selected transverse segment are on the side retained
by the positive short odd correction. -/
theorem retained_corners (v : Word) :
    let u := v ++ [Digit.two]
    let t : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
    let side := if W1Odd v then Side.vPlus else Side.vMinus
    t ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) ∧
      t + vP2 u ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) := by
  dsimp only
  let u := v ++ [Digit.two]
  let t : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
  let side := if W1Odd v then Side.vPlus else Side.vMinus
  change t ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) ∧
    t + vP2 u ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side)
  cases ho : W1Odd v
  · constructor
    · simpa [t, side, ho] using (ConnectedAltL.odd_side_corners v).2.2.2.1
    · simpa [t, side, u, ho, add_comm] using (ConnectedAltL.odd_side_corners v).2.2.2.2.1
  · constructor
    · simpa [t, side, u, ho] using (ConnectedAltL.odd_side_corners v).2.2.2.2.2
    · have hminus := (ConnectedAltL.odd_side_corners v).2.2.2.1
      have hrefl : halfTurnCentre (oddTile v) -
          (vP1 u - ((0 : ℤ), (1 : ℤ)) + vP2 u) = ((1 : ℤ), (0 : ℤ)) := by
        rw [StdHalfTurnCentre.stdCentre_odd, (ConnectedAltL.fracOdd_snoc_two v).1,
          (ConnectedAltL.fracOdd_snoc_two v).2]
        dsimp [u]
        ext <;> simp
        all_goals omega
      have hplus : vP1 u - ((0 : ℤ), (1 : ℤ)) + vP2 u ∈
          placedSites (sideString (hWordOf v false) (vWordOf v false) 0 .vPlus) := by
        apply (ReflectedCoverConverse.vFwd_halfTurn_odd v _).mpr
        rw [hrefl]
        exact hminus
      simpa [t, side, ho] using hplus

/-- The same retained-side normalization applies at both contact corners
and at every actual entry-three overlap point. -/
theorem matched_contact (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let t : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
      (q0Aff u .p1DMinus + aP2 u)
    ∃ c : ℤ,
      t ∈ ((f v).lOdd true false).dom ∧ t ∈ (f v).tOdd.dom ∧
      ((f v).lOdd true false).val t = (f v).tOdd.val t + c ∧
      t + vP2 u ∈ ((f v).lOdd true false).dom ∧
      t + vP2 u ∈ (f v).tOdd.dom ∧
      ((f v).lOdd true false).val (t + vP2 u) = (f v).tOdd.val (t + vP2 u) + c ∧
      ∀ z ∈ H.placed, z - C ∈ P.placed →
        let x := z - (C + (q0Off u .p1DMinus + vP2 u))
        x ∈ ((f v).lOdd true false).dom ∧ x ∈ (f v).tOdd.dom ∧
        ((f v).lOdd true false).val x = (f v).tOdd.val x + c := by
  dsimp only
  let u := v ++ [Digit.two]
  let t : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
  let side := if W1Odd v then Side.vPlus else Side.vMinus
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let H := head D f u true true 1
  let P := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
    (q0Aff u .p1DMinus + aP2 u)
  obtain ⟨_, c, _, _, hc, _, _⟩ :=
    CorrectedLQOppTwoNonbase.positive_kept_contact D hS hlS f v hv n hg hlen
  have hcorners := retained_corners v
  change t ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) ∧
    t + vP2 u ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) at hcorners
  obtain ⟨htL, htT, htV⟩ := hc t hcorners.1
  obtain ⟨htBL, htBT, htBV⟩ := hc (t + vP2 u) hcorners.2
  refine ⟨c, htL, htT, htV, htBL, htBT, htBV, ?_⟩
  intro z hz hp
  have hside := third_entry_retained_side D hS hB f v hv n hg hlen z hz hp
  exact hc _ hside.2.1

end FLatticePaper.Tiles.LOppAltZeroTwoMatchedContact
