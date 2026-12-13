import FLatticePaper.Tiles.CorrectedLQOppTwo
import FLatticePaper.Tiles.CorrectedLQOppStd2
import FLatticePaper.Tiles.LOpp2Short
import FLatticePaper.Tiles.CorrectedSixCopyAlternates

/-! # Opposite subcopies after a nonbase word and a two

The opposite overlap is covered by the two selected register domains.  The
selected odd entry of the even child is a corrected odometer.  Its retained
vertical side contains a point of the selected even entry in either phase.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoNonbase

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps TileStepAssembly SiteStrings

/-- The set cover at the zero-length run, for both signs. -/
theorem opposite_cover (v : Word) (hv : ¬ IsBase v) (plus : Bool) (y : Site)
    (hy : y ∈ evenLCells (v ++ [Digit.two]) plus false)
    (hx : y - CorrectedLQOppStd.oppStd ((v ++ [Digit.two]) ++ [Digit.three]) plus ∈
      evenTile (v ++ [Digit.two])) :
    y - CorrectedLQOppStd.oppStd ((v ++ [Digit.two]) ++ [Digit.three]) plus -
        q0Off (v ++ [Digit.two]) (CorrectedLQOpp.oppSub plus) ∈
      (regOdo cellData (fun w => domOdo (oddTile w)) (fun w => domOdo (evenTile w))
        (regsAt (v ++ [Digit.two])).2 false).dom ∨
    y - CorrectedLQOppStd.oppStd ((v ++ [Digit.two]) ++ [Digit.three]) plus -
        CorrectedLQOppStd2.pSubOff (v ++ [Digit.two]) plus ∈
      (regOdo cellData (fun w => domOdo (oddTile w)) (fun w => domOdo (evenTile w))
        (regsAt (v ++ [Digit.two])).1 true).dom := by
  cases v with
  | nil => exact (hv (Or.inl rfl)).elim
  | cons d ds =>
    have hp : CorrectedEvenPlacement.stemPrefix ((d :: ds) ++ [Digit.two]) =
        (d :: ds) ++ [CorrectedPlacementFrames.exit false] := by
      change stripTrailing Digit.three ((d :: ds) ++ [Digit.two]) = (d :: ds) ++ [Digit.two]
      rw [JointRot.stripTrailing_snoc]
      rfl
    simpa only [CorrectedLQOppStd.oppStd, CorrectedLQOpp.oppSub,
      CorrectedLQOppStd2.pSubOff] using
      LOpp2Short.opp_sub2 d ds ((d :: ds) ++ [Digit.two]) hv hp plus y hy
        (by simpa only [CorrectedLQOppStd.oppStd] using hx)

/-- The selected P entries really are the short corrected odd odometers. -/
theorem corrected_entries (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    (tEP D f u)[2]? = some (stdPiece ((f v).lOdd true false)
      (CorrectedLQOppStd2.pSubOff u true) (CorrectedLQOppStd2.pSubAff u true)) ∧
    (tEP D f u)[1]? = some (stdPiece ((f v).lOdd false false)
      (CorrectedLQOppStd2.pSubOff u false) (CorrectedLQOppStd2.pSubAff u false)) := by
  dsimp only
  have hv : v.length < (v ++ [Digit.two]).length := by simp
  have hb := JointRot.below_of_lt f (v ++ [Digit.two]) v hv
  constructor <;> simp [tEP, tileEvenPieces, hb, CorrectedLQOppStd2.pSubOff,
    CorrectedLQOppStd2.pSubAff]

/-- The retained vertical side of the positive corrected P entry meets the
selected Q entry, with one common correction constant along that side. -/
theorem positive_kept_contact (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let side := if W1Odd v then Side.vPlus else Side.vMinus
    let t : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
    let z := CorrectedLQOppStd2.pSubOff u true + t
    ∃ q : Word, ∃ c : ℤ,
      (regsAt u).2 = some q ∧
      t ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) ∧
      (∀ x ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side),
        x ∈ ((f v).lOdd true false).dom ∧ x ∈ (f v).tOdd.dom ∧
        ((f v).lOdd true false).val x = (f v).tOdd.val x + c) ∧
      z - q0Off u (CorrectedLQOpp.oppSub true) ∈ (f q).tEven.dom ∧
      (f q).tEven.dom = evenTile q := by
  dsimp only
  let u := v ++ [Digit.two]
  let side := if W1Odd v then Side.vPlus else Side.vMinus
  let t : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
  let z := CorrectedLQOppStd2.pSubOff u true + t
  change ∃ q : Word, ∃ c : ℤ, (regsAt u).2 = some q ∧
    t ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) ∧
    (∀ x ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side),
      x ∈ ((f v).lOdd true false).dom ∧ x ∈ (f v).tOdd.dom ∧
      ((f v).lOdd true false).val x = (f v).tOdd.val x + c) ∧
    z - q0Off u (CorrectedLQOpp.oppSub true) ∈ (f q).tEven.dom ∧
    (f q).tEven.dom = evenTile q
  have hvl : v.length < n := by
    have h : v.length < (v ++ [Digit.two]).length := by simp
    exact lt_trans h hlen
  have hu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hdef : OddLDefined v := by
    apply JointRot.oddLDefined_of_mem
    by_contra h
    apply hv
    right; right
    intro d hd
    by_contra hn
    exact h ⟨d, hd, hn⟩
  have hs : t ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) := by
    cases hp : W1Odd v
    · simpa [t, side, hp] using (ConnectedAltL.odd_side_corners v).2.2.2.1
    · simpa [t, side, u, hp] using (ConnectedAltL.odd_side_corners v).2.2.2.2.2
  have hkeep : side ∈ paperLSides true (W1Odd v) true false := by
    cases hp : W1Odd v <;> simp [side, paperLSides, hp]
  have hL := ((hg v hvl).1.2.2.2).1 true false hdef
  rw [hlS] at hL
  obtain ⟨_, c, hc⟩ := hL.2
  obtain ⟨_, ⟨q, hq⟩⟩ := JointRot.regs_some u hu
  have hql : q.length < u.length := JointInduction.regsAt_lt u q (Or.inr hq)
  have hqdom : (f q).tEven.dom = evenTile q := by
    rw [(WeakStepAssembly.slice_domains D f q (hg q (lt_trans hql hlen)).1).2, hS]
    rfl
  have corners := (JointRot.stdCorners_reg D f u hu
    (fun w hw => (hg w (lt_trans hw hlen)).1)).2
  rw [hq] at corners
  change JointRot.StdCorners (below f u q).tEven (vQ1 u) (vQ2 u) at corners
  rw [JointRot.below_of_lt f u q hql] at corners
  have hqc : z - q0Off u (CorrectedLQOpp.oppSub true) ∈ (f q).tEven.dom := by
    cases hp : W1Odd v
    · have hcoord : z - q0Off u (CorrectedLQOpp.oppSub true) = vQ2 u + (1, 0) := by
        simp [z, t, u, CorrectedLQOppStd2.pSubOff, CorrectedLQOpp.oppSub,
          q0Off, offsetQ0, ConnectedAltL.W1Odd_snoc_two, hp]
      rw [hcoord]
      exact corners.cY1
    · have hcoord : z - q0Off u (CorrectedLQOpp.oppSub true) = vQ1 u + vQ2 u + (0, -1) := by
        simp [z, t, u, CorrectedLQOppStd2.pSubOff, CorrectedLQOpp.oppSub,
          q0Off, offsetQ0, ConnectedAltL.W1Odd_snoc_two, hp]
        abel
      rw [hcoord]
      exact corners.cD1
  exact ⟨q, c, hq, hs, hc side hkeep, hqc, hqdom⟩

end FLatticePaper.Tiles.CorrectedLQOppTwoNonbase
