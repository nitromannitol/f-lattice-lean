import FLatticePaper.Tiles.AltStdLeft

/-! # The odd-register period difference at an exit by two -/

namespace FLatticePaper.Tiles.LOppAltZeroTwoPeriodDifference

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict SiteStrings

/-- The two reversed vertical corners compare the transverse periods of the
actual alternate and standard odd registers in the same chart. -/
theorem period_difference (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D) (hAnc : PaperAltAnc D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : v.length < n) (Kalt Kstd : ℤ)
    (halt : ∀ x ∈ (f v).aOdd.dom, x + vP2 (v ++ [Digit.two]) ∈ (f v).aOdd.dom →
      (f v).aOdd.val (x + vP2 (v ++ [Digit.two])) - (f v).aOdd.val x -
        dotS (aP2 (v ++ [Digit.two])) x = Kalt)
    (hstd : ∀ x ∈ (f v).tOdd.dom, x + vP2 (v ++ [Digit.two]) ∈ (f v).tOdd.dom →
      (f v).tOdd.val (x + vP2 (v ++ [Digit.two])) - (f v).tOdd.val x -
        dotS (aP2 (v ++ [Digit.two])) x = Kstd) :
    Kalt - Kstd = if W1Odd v then dotS (aP2 (v ++ [Digit.two])) (vQ1 (v ++ [Digit.two])) else 0 := by
  let u := v ++ [Digit.two]
  let B := vP2 u
  let S := altOffsetS v
  let y : Site := (1, 0)
  obtain ⟨d, hd⟩ := AltStdLeft.alt_std_left D hS hA hB hAnc hlS f n hg v hlen hv
  have hy : y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) :=
    (ConnectedAltL.odd_side_corners v).2.2.2.1
  have hyB : y + B ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) := by
    rw [add_comm]
    exact (ConnectedAltL.odd_side_corners v).2.2.2.2.1
  obtain ⟨hay, hsy, hval⟩ := hd y hy
  obtain ⟨hayB, hsyB, hvalB⟩ := hd (y + B) hyB
  have he : y + S + B = y + B + S := by abel
  have ha := halt (y + S) hay (he.symm ▸ hayB)
  have hs := hstd y hsy hsyB
  change (f v).aOdd.val (y + S + B) - (f v).aOdd.val (y + S) -
    dotS (aP2 u) (y + S) = Kalt at ha
  change (f v).tOdd.val (y + B) - (f v).tOdd.val y - dotS (aP2 u) y = Kstd at hs
  rw [he] at ha
  have hshift : S = if W1Odd v then vP2 v - vQ1 u else 0 := by
    have hq : vQ1 u = vQ1 v := by simp [u, vQ1, parentsAt_append_singleton, Parents.step]
    rw [hq]
    cases hp : W1Odd v
    · have hp' : (phase v == 1) = false := hp
      simp [S, altOffsetS, hp']
    · have hp' : (phase v == 1) = true := hp
      apply Prod.ext <;> simp [S, altOffsetS, hp', vP2, vQ1, sub_eq_add_neg, add_comm]
  have hsym : dotS (aP2 v) B = dotS (aP2 u) (vP2 v) := by
    simp [dotS, B, aP2, vP2, offsetA, texV2]
    ring
  change (f v).aOdd.val (y + S) = (f v).tOdd.val y +
    (if W1Odd v then dotS (aP2 v) y else 0) + d at hval
  change (f v).aOdd.val (y + B + S) = (f v).tOdd.val (y + B) +
    (if W1Odd v then dotS (aP2 v) (y + B) else 0) + d at hvalB
  change Kalt - Kstd = if W1Odd v then dotS (aP2 u) (vQ1 u) else 0
  cases hp : W1Odd v
  · simp only [hp, Bool.false_eq_true, if_false] at hshift hval hvalB ⊢
    simp only [hshift, add_zero] at ha hval hvalB
    linarith only [ha, hs, hval, hvalB]
  · simp only [hp, if_true] at hshift hval hvalB ⊢
    have hdot : dotS (aP2 u) S = dotS (aP2 u) (vP2 v) - dotS (aP2 u) (vQ1 u) := by
      rw [hshift]
      simp only [dotS, Prod.fst_sub, Prod.snd_sub, mul_sub]
      ring
    have hsum (a x z : Site) : dotS a (x + z) = dotS a x + dotS a z := by
      simp only [dotS, Prod.fst_add, Prod.snd_add, mul_add]
      ring
    rw [hsum] at ha hvalB
    linarith only [ha, hs, hval, hvalB, hsym, hdot]

end FLatticePaper.Tiles.LOppAltZeroTwoPeriodDifference
