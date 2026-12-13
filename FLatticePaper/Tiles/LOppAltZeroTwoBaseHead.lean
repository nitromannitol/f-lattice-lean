import FLatticePaper.Tiles.LOppAltZeroTwoBaseShort
import FLatticePaper.Tiles.CorrectedLQBase
import FLatticePaper.Tiles.CorrectedBaseHeads

/-! # The added positive head after a pure-two predecessor

The added head is the explicit final head of the pure-two base correction,
placed in the alternate child frame.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoBaseHead

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedHeadHeights

/-- The added head after `2^j 2` is the explicit fifth pure-two piece. -/
theorem added_head (D : JointData) (f : Word → JSlice) (j : ℕ) :
    head D f (List.replicate (j + 1) Digit.two) true true 1 =
      EvenPlusBase.PP4 (fun v => (below f (List.replicate (j + 1) Digit.two) v).aOdd) j := by
  let u : Word := List.replicate (j + 1) Digit.two
  let H := JointRot.eHead D.S (fun v => (below f u v).tOdd) (fun v => (below f u v).tEven)
    (fun v => (below f u v).aOdd) (fun v => (below f u v).aEven) u true 1
  have hH : H = EvenPlusBase.PP4 (fun v => (below f u v).aOdd) j := by
    exact HeadQPlusHead.eHead_two_plus D.S _ _ _ _ j
  have hW : W1Odd (u ++ [Digit.three]) = false := HeadQPieces.hqW1Odd (j + 1)
  have hOff : CorrectedHeadColumn.evenOff u true true = 0 := by
    simp [CorrectedHeadColumn.evenOff, hW, altOff, altQ0Coeff, coeffOff]
  have hAff : outerAff u true true = 0 := by
    simp [outerAff, hW, altAff, altQ0Coeff, coeffAffine]
  change stdPiece H.odo (H.off + CorrectedHeadColumn.evenOff u true true)
    (H.aff + outerAff u true true) = EvenPlusBase.PP4 (fun v => (below f u v).aOdd) j
  rw [hH, hOff, hAff]
  simp [EvenPlusBase.PP4, stdPiece]

set_option maxHeartbeats 400000 in
/-- The added head has no exception, so the elongated correction reads it
with a single additive constant, including for a pure-two prefix. -/
theorem added_head_reading (D : JointData) (f : Word → JSlice) (v : Word)
    (hJ : IsJointSlice D f (v ++ [Digit.two])) :
    let u := v ++ [Digit.two]
    ∃ c : ℤ, ∀ z ∈ (head D f u true true 1).placed,
      pieceVal (outer f u true true) z = pieceVal (head D f u true true 1) z + c := by
  let u := v ++ [Digit.two]
  let p := JointRot.eHead D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
    (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u true 1
  let o := CorrectedHeadColumn.evenOff u true true
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hR := (hJ.2.2.2.2 true true hdef).1
  have hp : p ∈ evenLPieces D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
      (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u true true := by
    rw [JointRot.evenLPieces_split]
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨1, List.mem_range.mpr (by simp [hcount]), rfl⟩
  obtain ⟨c, hc⟩ := hR.2 p hp
  have hexc : p.exc = ∅ := by
    simp [p, JointRot.eHead]
  refine ⟨c - dotS p.aff o, ?_⟩
  intro z hz
  have hlocal : z - o ∈ p.placed := by
    apply JointRot.mem_placed.mpr
    have h := JointRot.mem_placed.mp hz
    change z - (p.off + o) ∈ p.odo.dom at h
    rwa [show z - o - p.off = z - (p.off + o) by abel]
  have hval := hc (z - o) hlocal (by simp [hexc])
  change ((f u).lEven true true).val (z - o) = _ at hval
  change ((f u).lEven true true).val (z - o) + dotS (outerAff u true true) z =
    p.odo.val (z - (p.off + o)) + dotS (p.aff + outerAff u true true) z + (c - dotS p.aff o)
  rw [hval, show z - o - p.off = z - (p.off + o) by abel]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

end FLatticePaper.Tiles.LOppAltZeroTwoBaseHead
