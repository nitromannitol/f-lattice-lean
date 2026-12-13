import FLatticePaper.Tiles.LOppAltZeroTwoThreeHeadReading

/-! # The short comparison constant after threes

An actual stem point fixes the short comparison in terms of the shared
base-ladder normalizations.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoThreeAnchor

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedHeadHeights CorrectedLQOppStd2ThreeSelect

set_option maxHeartbeats 400000 in
/-- The short comparison constant agrees with the normalized stem and
unshifted even-register readings. -/
theorem short_constant (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (n m : ℕ)
    (hg : GoodBelow D f n) (hm : m + 2 < n)
    (cS cQ δ cShort : ℤ)
    (hstem : let v := List.replicate (m + 1) Digit.three
      let u := v ++ [Digit.two]
      let d : ℤ := 2 * (m + 1 : ℕ) + 2
      ∀ z ∈ (f v).tOdd.dom, z + U d 0 ∈ ((f u).lEven true false).dom ∧
        ((f u).lEven true false).val (z + U d 0) = paperLadderValue d z + cS)
    (hQ : let r := List.replicate m Digit.three
      let u := List.replicate (m + 1) Digit.three ++ [Digit.two]
      let d : ℤ := 2 * (m + 1 : ℕ) + 2
      ∀ x ∈ (f r).tEven.dom, x ∈ (f u).tEven.dom ∧
        (f u).tEven.val x = paperStairValue (d - 1) x + cQ)
    (helong : let u := List.replicate (m + 1) Digit.three ++ [Digit.two]
      ∀ y ∈ ((f u).lEven true false).dom,
        ((f u).lEven true true).val y = ((f u).lEven true false).val y + δ)
    (hshort : let u := List.replicate (m + 1) Digit.three ++ [Digit.two]
      let L := outer f u true true
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
      ∀ z, z - L.off ∈ ((f u).lEven true false).dom → z - C ∈ (f u).tEven.dom →
        pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = cShort) :
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    cShort = cS - cQ + 1 - d * (d + 3) / 2 + δ - dotS (1, -d) (A d + B d) := by
  dsimp only at *
  let v := List.replicate (m + 1) Digit.three
  let r := List.replicate m Digit.three
  let u := v ++ [Digit.two]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let y : Site := (d + 2, d + 3)
  have hd : 4 ≤ d := by dsimp [d]; omega
  have hb := CorrectedLQOppTwoBaseThreeValues.family_base_values D hS hA f n m hg (by omega)
  have hp : ((3, d + 2) : Site) ∈ (f v).tOdd.dom := by
    rw [hb.1, mem_ladderF (by omega)]
    omega
  have hrd : (f r).tEven.dom = stairF (d - 1) := by
    have he : d - 1 = 2 * (m : ℤ) + 3 := by dsimp [d]; ring
    rw [he]
    exact hb.2.2.1
  have hq : ((1, 0) : Site) ∈ (f r).tEven.dom := by
    rw [hrd, mem_stairF (by omega)]
    omega
  have hs := hstem (3, d + 2) hp
  have hy : ((3, d + 2) : Site) + U d 0 = y := by
    apply Prod.ext <;> simp [y, U] <;> ring
  rw [hy] at hs
  have hqread := hQ (1, 0) hq
  have hf := LOppAltZeroTwoThreeFrame.frame D f m
  have hO : CorrectedHeadColumn.evenOff u true true = 0 := hf.2.2.2.1
  have hA0 : outerAff u true true = 0 := hf.2.2.2.2.1
  have hC : CorrectedLQ.offQ (u ++ [Digit.three]) false = A d + B d := hf.2.2.2.2.2.1
  have ha : CorrectedLQ.affQ (u ++ [Digit.three]) false = (1, -d) := hf.2.2.2.2.2.2
  have hyq : y - (A d + B d) = ((1, 0) : Site) := by
    apply Prod.ext <;> simp [y, A, B] <;> ring
  have houterDom : y - (outer f u true true).off ∈ ((f u).lEven true false).dom := by
    have hoff : (outer f u true true).off = 0 := hO
    rw [hoff, sub_zero]
    exact hs.1
  have hQDom : y - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ (f u).tEven.dom := by
    rw [hC, hyq]
    exact hqread.1
  have hshorty := hshort y houterDom hQDom
  change pieceVal (outer f u true true) y -
    ((f u).tEven.val (y - CorrectedLQ.offQ (u ++ [Digit.three]) false) +
      dotS (CorrectedLQ.affQ (u ++ [Digit.three]) false) y) = cShort at hshorty
  have hlong : ((f u).lEven true true).val y = ((f u).lEven true false).val y + δ :=
    helong y hs.1
  have hsval : ((f u).lEven true false).val y = paperLadderValue d (3, d + 2) + cS := hs.2
  have hQval : (f u).tEven.val (1, 0) = paperStairValue (d - 1) (1, 0) + cQ := hqread.2
  have hout : pieceVal (outer f u true true) y = ((f u).lEven true true).val y := by
    simp [outer, stdPiece, pieceVal, hO, hA0, dotS]
  rw [hout, hlong, hsval, hC, hyq, hQval, ha] at hshorty
  have hv := CorrectedLQOppTwoBaseThreeValues.stem_comparison d 3 hd (by omega) (by omega)
  change paperLadderValue d (3, d + 2) - (paperStairValue (d - 1) (1, 0) + 1) =
    1 - d * (d + 3) / 2 at hv
  have hdot : dotS (1, -d) y = dotS (1, -d) (A d + B d) + 1 := by
    simp [dotS, y, A, B]
    ring
  change cShort = cS - cQ + 1 - d * (d + 3) / 2 + δ - dotS (1, -d) (A d + B d)
  linarith only [hshorty, hv, hdot]

end FLatticePaper.Tiles.LOppAltZeroTwoThreeAnchor
