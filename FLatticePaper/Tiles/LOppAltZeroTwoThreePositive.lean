import FLatticePaper.Tiles.LOppAltZeroTwoThreeAnchor
import FLatticePaper.Tiles.LOppAltZeroTwoPositivePair

/-! # The alternate opposite pair after threes

The added head is compared on its boundary segment and isolated corner,
using the normalized corrected and plain odd copies of the even child.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoThreePositive

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly TileCompatInputs LCorrecProps CorrectedHeadHeights
open CorrectedLQOppStd2ThreeSelect SiteStrings

set_option maxHeartbeats 400000 in
/-- The positive alternate opposite pair after a nonempty pure-three
predecessor. -/
theorem positive_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.two]) ++ [Digit.three]).length) :
    PairCompat (aEP D f ((List.replicate (m + 1) Digit.three ++ [Digit.two]) ++ [Digit.three])) 0 2 := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.two]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let H := head D f u true true 1
  let L := outer f u true true
  let C := CorrectedLQ.offQ w false
  let a := CorrectedLQ.affQ w false
  let n := w.length
  let z0 : Site := (2, 2 * d + 3)
  have hd : 4 ≤ d := by dsimp [d]; omega
  have hm : m + 2 < n := by simp [n, w, u, v]
  have hlu : u.length < n := by simp [n, w]
  have hg' : GoodBelow D f n := by simpa [n, w, u, v] using hg
  have hframe := LOppAltZeroTwoThreeFrame.frame D f m
  change H.odo = (f v).aOdd ∧ H.off = ((1, -1) : Site) + B d + B d ∧
    H.aff = ((1, 1 - d) : Site) + (1, -d) ∧
    CorrectedHeadColumn.evenOff u true true = 0 ∧ outerAff u true true = 0 ∧
    C = A d + B d ∧ a = (1, -d) at hframe
  obtain ⟨hodo, hoff, haff, hO, hA0, hC, ha⟩ := hframe
  have hap : aP2 u = ((1, -d) : Site) := by
    have hvp := BaseTileProps.parents_three (m + 1)
    change parentsAt v = _ at hvp
    rw [show u = v ++ [Digit.two] from rfl, aP2, parentsAt_append_singleton, hvp]
    apply Prod.ext
    · rfl
    · simp only [Parents.step, Parents.current, Parents.combine, offsetA, one_mul]
      dsimp [d]
      omega
  obtain ⟨cS, δ, hstem, hhead, helong⟩ :=
    LOppAltZeroTwoThreeHeadReading.added_head_values D hS hA f n m hg' hm
  obtain ⟨cQ, hQ, hV, hP⟩ :=
    LOppAltZeroTwoThreeSide.even_plain_reading D hS hA hlS f n m hg' hm
  obtain ⟨c, hc⟩ := LOppAltZeroTwoBaseShort.exit_two_short D hS hA hB hlS f v hg
  have hconstant := LOppAltZeroTwoThreeAnchor.short_constant D hS hA f n m hg' hm
    cS cQ δ c hstem hQ helong hc
  change c = cS - cQ + 1 - d * (d + 3) / 2 + δ -
    dotS (1, -d) (A d + B d) at hconstant
  rw [← hC] at hconstant
  have hb := CorrectedLQOppTwoBaseThreeValues.family_base_values D hS hA f n m hg' (by omega)
  have hAlt : (f v).aOdd.dom = altOddT v := by
    ext t
    rw [hb.2.2.2.2.1, LDisjointBase.head_shape_threes (m + 1) (by omega), mem_shift,
      PaperAltDomains.ladderAltF_iff d (by omega)]
  have hcover := LOppAltZeroTwoPositivePair.elongated_cover D f v n hg' hlu
  have hcomparison : ∀ z ∈ L.placed, z - C ∈ (f u).tEven.dom →
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c := by
    intro z hz hqz
    rcases hcover z hz with hshort | hzH
    · exact hc z hshort hqz
    · have ht : z - H.off ∈ (f v).aOdd.dom := by
        have h := JointRot.mem_placed.mp hzH
        rwa [hodo] at h
      have htAlt : z - H.off ∈ altOddT v := by rwa [← hAlt]
      have hpos : z - H.off + ((1, -1) : Site) + B d - A d = z - C := by
        rw [hoff, hC]
        abel
      have hchart := (LOppAltZeroTwoThreeChart.added_head_overlap m (z - H.off) htAlt).1
        (by rw [hpos]; simpa [CorrectedLQOppStd2ThreeRegisters.word, u, v] using
          ((CorrectedLQFam.tEven_dom D hS f u (hg' u hlu).1) ▸ hqz))
      have hread : pieceVal L z =
          paperLadderAltValue d (z - H.off - (1, 1)) +
            dotS (((1, 1 - d) : Site) + (1, -d)) z +
            (cS + (d * (d - 1) / 2 - 1) + δ +
              (paperLadderAltValue d (d - 1, d + 2) -
                paperLadderAltValue d (2 * d - 2, 1) - dotS (1, -d) z0)) := hhead z hzH
      rcases htxy : z - H.off with ⟨x, y⟩
      simp only [htxy] at hchart
      rcases hchart with hseg | hcorner
      · obtain ⟨hsum, hy, hy'⟩ := hseg
        have hx : x = 2 * d + 3 - y := by omega
        have hzEq : z = ((6 - y, 2 * d + 1 + y) : Site) := by
          have he : z = ((x, y) : Site) + H.off := by rw [← htxy]; abel
          rw [he, hoff, hx]
          apply Prod.ext <;> simp [B] <;> ring
        have hchartEq : z - H.off - (1, 1) = ((2 * d + 2 - y, y - 1) : Site) := by
          rw [htxy]
          apply Prod.ext
          · change x - 1 = 2 * d + 2 - y
            omega
          · rfl
        have hsideEq : z - C - V d 0 = ((3 - y, y - 2) : Site) := by
          rw [hzEq, hC]
          apply Prod.ext <;> simp [A, B, V] <;> ring
        have hside : z - C - V d 0 ∈
            placedSites (vRevStringAt (vWordOf v false).reverse 0) := by
          rw [hsideEq]
          have h := LOppAltZeroTwoThreeSide.segment_on_left m (y - 1) (by omega) (by dsimp [d] at *; omega)
          change ((2 - (y - 1), y - 1 - 1) : Site) ∈
            placedSites (vRevStringAt (vWordOf v false).reverse 0) at h
          rw [show 2 - (y - 1) = 3 - y by ring, show y - 1 - 1 = y - 2 by ring] at h
          exact h
        have hval : (f u).tEven.val (z - C) =
            paperLadderValue d (z - C - V d 0) +
              dotS (1, 1 - d) (z - C) + (cQ + (d * (d - 1) / 2 - 1)) :=
          (hV (z - C) hside).2
        rw [hsideEq] at hval
        rw [hchartEq] at hread
        rw [ha] at ⊢
        have hs := LOppAltZeroTwoThreeValues.segment_difference d (y - 1) hd (by omega) (by omega)
        rw [show 2 * d + 1 - (y - 1) = 2 * d + 2 - y by ring,
          show 2 - (y - 1) = 3 - y by ring,
          show y - 1 - 1 = y - 2 by ring] at hs
        have hn := LOppAltZeroTwoThreeValues.segment_normalization d hd
        rw [← hC] at hn
        change -1 + dotS (1, 1 - d) C +
          (paperLadderAltValue d (d - 1, d + 2) -
            paperLadderAltValue d (2 * d - 2, 1) - dotS (1, -d) z0) =
          1 - d * (d + 3) / 2 - dotS (1, -d) C at hn
        have hdot : dotS (((1, 1 - d) : Site) + (1, -d)) z -
            dotS (1, 1 - d) (z - C) - dotS (1, -d) z =
              dotS (1, 1 - d) C := by
          simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
          ring
        linarith only [hval, hread, hconstant, hs, hn, hdot]
      · obtain ⟨rfl, rfl⟩ := hcorner
        have hzEq : z = ((4 - d, 3 * d + 4) : Site) := by
          have he : z = ((d + 1, d + 3) : Site) + H.off := by rw [← htxy]; abel
          rw [he, hoff]
          apply Prod.ext <;> simp [B] <;> ring
        have hchartEq : z - H.off - (1, 1) = ((d, d + 2) : Site) := by
          have hlocal : z - H.off = ((d + 1, d + 3) : Site) := htxy
          rw [hlocal]
          apply Prod.ext
          · change d + 1 - 1 = d
            omega
          · change d + 3 - 1 = d + 2
            omega
        have hx : z - C = V d 0 + B d := by
          rw [hzEq, hC]
          apply Prod.ext <;> simp [A, B, V] <;> ring
        have hp0 : (z - C) - (V d 0 + B d) ∈ (f v).tOdd.dom := by
          rw [hx, sub_self, hb.1, mem_ladderF (by omega)]
          simp
          omega
        have hzero : paperLadderValue d (0 : Site) = 0 := by
          change paperLadderValue d (0, 0) = 0
          rw [BaseTileProps.plV]
          simp [min_eq_left (by omega : (0 : ℤ) ≤ d + 1)]
          omega
        have hraw : z - C - (V d 0 + B d) = 0 := by rw [hx, sub_self]
        have hval : (f u).tEven.val (z - C) =
            paperLadderValue d (z - C - (V d 0 + B d)) +
              dotS (((1, 1 - d) : Site) + aP2 u) (z - C) +
              (cQ + (d * (d - 1) / 2 - 1) +
                (paperLadderValue d (2 - d, d + 1) - paperLadderValue d (1, 0) -
                  dotS (aP2 u) (V d 0 + B d + ((1, 0) : Site)))) :=
          (hP (z - C) hp0).2
        rw [hraw, hap, hzero, zero_add] at hval
        rw [hchartEq] at hread
        rw [ha] at ⊢
        have hn := LOppAltZeroTwoThreeValues.segment_normalization d hd
        have hk := LOppAltZeroTwoThreeValues.corner_normalization d hd
        rw [← hC] at hn
        change -1 + dotS (1, 1 - d) C +
          (paperLadderAltValue d (d - 1, d + 2) -
            paperLadderAltValue d (2 * d - 2, 1) - dotS (1, -d) z0) =
          1 - d * (d + 3) / 2 - dotS (1, -d) C at hn
        have hdot : dotS (((1, 1 - d) : Site) + (1, -d)) z -
            dotS (((1, 1 - d) : Site) + (1, -d)) (z - C) - dotS (1, -d) z =
              dotS (1, 1 - d) C - dotS (1, -d) (V d 0 + B d) := by
          rw [← hx]
          simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
          ring
        linarith only [hval, hread, hconstant, hn, hk, hdot]
  have hentries := LOppAltZeroTwoGeometry.positive_entries D f v
  intro P Q hP hQ
  rw [hentries.1, Option.some.injEq] at hP
  rw [hentries.2, Option.some.injEq] at hQ
  subst P Q
  refine ⟨c, ?_⟩
  intro z hz hqz _ _
  have h := hcomparison z hz (JointRot.mem_placed.mp hqz)
  simpa [pieceVal, stdPiece, u, v, w, C, a] using h

end FLatticePaper.Tiles.LOppAltZeroTwoThreePositive
