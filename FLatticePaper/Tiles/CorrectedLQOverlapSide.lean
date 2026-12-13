import FLatticePaper.Tiles.CorrectedLQ
import FLatticePaper.Tiles.LDisjointArith
import FLatticePaper.Tiles.LSlotShort

/-! # The even tile and its alternate translate

The alternate shift differs from the signed first even period by a signed odd second
period. The Farey determinant fixes the sign of the latter shift in the transverse
coordinate. Thus two sites in the even tile related by the alternate shift also give
the standard-translated site in the even tile. -/

namespace FLatticePaper.Tiles.CorrectedLQOverlapSide

open FLatticePaper.Farey FLatticePaper.Construction
open Standard JointFamily CorrectedLQ CorrectedCellsBands
open SiteStrings (hWordOf vWordOf)

private theorem oddSite_sub (y d : Site) (h : (d.1 + d.2) % 2 = 0) :
    oddSite (y - d) = oddSite y := by
  unfold oddSite
  rw [show ((y - d).1 + (y - d).2) % 2 = (y.1 + y.2) % 2 by
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega]

/-- A point of the even tile whose alternate translate lies in the tile has its standard translate there. -/
theorem mem_evenTile_sub_adjStd (u : Word) (plus : Bool) (y : Site) (hy : y ∈ evenTile u)
    (ha : y - adjAlt (u ++ [Digit.three]) plus ∈ evenTile u) :
    y - adjStd u plus ∈ evenTile u := by
  let p := (parentsAt u).odd
  let q := (parentsAt u).current .even
  let U := texV1Even q
  let V := texV2 q
  let B := texV2 p
  have stdShift : adjStd u plus = if plus == W1Odd u then U else -U := rfl
  have altShift : adjAlt (u ++ [Digit.three]) plus =
      (if plus == W1Odd u then U else -U) + (if plus then B else -B) := by
    have v₁ : vQ1 (u ++ [Digit.three]) = U := by
      rw [vQ1, parentsAt_append_singleton]
      rfl
    have v₂ : vP2 (u ++ [Digit.three]) = B := by
      rw [vP2, parentsAt_append_singleton]
      rfl
    have ph : W1Odd (u ++ [Digit.three]) = W1Odd u := JointRot.phase_snoc_three u
    rw [adjAlt, v₁, v₂, ph]
    cases plus <;> cases W1Odd u <;> simp [SurgicalDict.altShifts] <;> abel
  have hU : (U.1 + U.2) % 2 = 0 := by
    have hp := SiteHullEven.curE_even u
    change (q.num + q.den) % 2 = 0 at hp
    change (q.den + q.num) % 2 = 0
    omega
  have hB : (B.1 + B.2) % 2 = 0 := by
    change (p.num - p.den + (p.num + p.den)) % 2 = 0
    omega
  have stdPar : oddSite (y - adjStd u plus) = oddSite y := by
    apply oddSite_sub
    rw [stdShift]
    split_ifs
    · exact hU
    · simp only [Prod.fst_neg, Prod.snd_neg]
      omega
  have altPar : oddSite (y - adjAlt (u ++ [Digit.three]) plus) = oddSite y := by
    apply oddSite_sub
    rw [altShift]
    split_ifs <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> omega
  have hdet : cross B V = if W1Odd u then 2 else -2 := by
    have hf : cross B V = 2 * p.det (parentsAt u).even := by
      simp [B, V, q, p, cross, texV2, Fraction.det, Parents.current, Parents.combine]
      ring
    rw [hf, show p = (parentsAt u).odd from rfl, LDisjointArith.det_u]
    cases W1Odd u <;> decide
  have width : 0 ≤ cross U V := by
    obtain ⟨hq, h'q⟩ := (parentsAt_valid u).current_interior .even
    change 0 < q.num at hq
    change q.num < q.den at h'q
    simp only [U, V, texV1Even, texV2, cross]
    nlinarith only [sq_nonneg q.den, mul_nonneg hq.le (show 0 ≤ q.den - q.num by omega)]
  have yStd : cross U (y - adjStd u plus) = cross U y := by
    rw [stdShift]
    split_ifs <;> simp [cross, Prod.fst_sub, Prod.snd_sub] <;> ring
  have xStd : cross (y - adjStd u plus) V =
      cross y V - (if plus == W1Odd u then cross U V else -cross U V) := by
    rw [stdShift]
    split_ifs <;> simp [cross, Prod.fst_sub, Prod.snd_sub] <;> ring
  have xAlt : cross (y - adjAlt (u ++ [Digit.three]) plus) V =
      cross (y - adjStd u plus) V - (if plus == W1Odd u then 2 else -2) := by
    have hshift (c d : Site) :
        cross (y - (c+d)) V = cross (y-c) V - cross d V := by
      simp [cross, Prod.fst_sub, Prod.snd_sub]
      ring
    have hneg : cross (-B) V = -cross B V := by simp [cross]; ring
    rw [altShift, stdShift, hshift]
    cases plus <;> cases h : W1Odd u <;> simp [h, hdet, hneg]
  rw [even_band] at hy ha ⊢
  change Band U V 0 0 y at hy
  change Band U V 0 0 (y - adjAlt (u ++ [Digit.three]) plus) at ha
  change Band U V 0 0 (y - adjStd u plus)
  simp only [Band, Int.natCast_zero, zero_mul, add_zero] at hy ha ⊢
  rw [stdPar, yStd]
  rw [altPar, xAlt] at ha
  refine ⟨hy.1, hy.2.1, ?_, ?_⟩
  · by_cases hs : plus == W1Odd u
    · rw [if_pos hs] at ha
      linarith only [ha.2.2.1]
    · rw [xStd, if_neg hs]
      linarith only [hy.2.2.1, width]
  · by_cases hs : plus == W1Odd u
    · rw [xStd, if_pos hs]
      linarith only [hy.2.2.2, width]
    · rw [if_neg hs] at ha
      linarith only [ha.2.2.2]

/-- Inside the even tile, the standard overlap lies on the kept vertical side. -/
theorem adj_std_side_of_mem_evenTile (u : Word) (plus : Bool) (y : Site) (hy : y ∈ evenTile u)
    (hs : y - adjStd u plus ∈ evenTile u) :
    y ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 (vSide (W1Odd u) plus)) := by
  cases h : plus == W1Odd u
  · simpa [vSide, h] using LSlotShort.left_side u y hy (by simpa [adjStd, h] using hs)
  · simpa [vSide, h] using LSlotShort.right_side u y hy (by simpa [adjStd, h] using hs)

/-- Inside the even tile, the alternate overlap lies on the kept vertical side. -/
theorem adj_side_of_mem_evenTile (u : Word) (plus : Bool) (y : Site) (hy : y ∈ evenTile u)
    (ha : y - adjAlt (u ++ [Digit.three]) plus ∈ evenTile u) :
    y ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 (vSide (W1Odd u) plus)) :=
  adj_std_side_of_mem_evenTile u plus y hy (mem_evenTile_sub_adjStd u plus y hy ha)

end FLatticePaper.Tiles.CorrectedLQOverlapSide
