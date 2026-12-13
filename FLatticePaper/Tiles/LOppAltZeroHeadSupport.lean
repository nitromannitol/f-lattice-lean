import FLatticePaper.Tiles.LOppAltZeroEntryFourCharts
import FLatticePaper.Tiles.LOppAltZeroDirectDonor
import FLatticePaper.Tiles.MixedStripStrands

/-! # Alternate head support in the standard odd chart

The direct and reflected head traces are expressed in physical head-local
coordinates using the standard odd tile. -/

namespace FLatticePaper.Tiles.LOppAltZeroHeadSupport

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights TileStepAssembly LOppAltZeroHeadTrace

/-- The first odd period of the exit-one child is the first period of the
odd tile of the preceding word. -/
theorem head_first_period (v : Word) :
    texV1Odd (fracOdd v) = vP1 (v ++ [Digit.one]) := by
  apply Prod.ext <;>
    simp [fracOdd, vP1, parentsAt_append_singleton, Parents.step, Parents.current,
      Parents.combine, texV1Odd]

/-- The transverse period of the rotated even tile becomes the negative
first period of the physical odd tile. -/
theorem head_second_period_rotation (v : Word) :
    mulI (texV2 (fracEven (swapW v))) = -vP1 (v ++ [Digit.one]) := by
  have haxes := JointRot.vecs_swapW v
  have hsum : texV2 (fracEven (swapW v)) =
      (2 : ℤ) • vP2 (swapW v) + vQ2 (swapW v) := by
    apply Prod.ext <;> simp [fracEven, vP2, vQ2, Parents.current, Parents.combine,
      texV2] <;> ring
  rw [hsum, haxes.2.1, haxes.2.2.2.1]
  apply Prod.ext <;>
    simp [mulI, vP1, parentsAt_append_singleton, Parents.step, Parents.current,
      Parents.combine, texV1Odd] <;> ring

/-- The chart rotation offset in the direct head phase. -/
theorem direct_head_rotation_offset (v : Word) (hphase : W1Odd v = true) :
    (altCf v true).1 = vP1 (v ++ [Digit.one]) - vQ1 v - ((0 : ℤ), (1 : ℤ)) := by
  apply Prod.ext <;>
    simp [altCf, hphase, vP1, vQ1, parentsAt_append_singleton, Parents.step,
      Parents.current, Parents.combine, texV1Odd, texV1Even]

/-- In the direct phase both head trace memberships are exactly the
corresponding two memberships in physical odd-tile coordinates. -/
theorem direct_head_support_iff (D : JointData) (f : Word → JSlice) (v : Word)
    (hphase : W1Odd v = true) (x : Site) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let y := x + headChartOffset D f v Digit.one 1
    let z := mulI x + oppositeOrigin u
    let r := z - H.off
    (y ∈ evenTile (swapW v) ↔ r + vQ1 v ∈ oddTile v) ∧
      (y + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v) ↔
        r + vQ1 v - vP1 u ∈ oddTile v) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let y := x + headChartOffset D f v Digit.one 1
  let z := mulI x + oppositeOrigin u
  let r := z - H.off
  let t := texV2 (fracEven (swapW v))
  have hc : mulI y + (altCf v true).1 + H.off = z :=
    head_chart_site D f v Digit.one 1 x
  have hr : r = mulI y + (altCf v true).1 := by dsimp [r]; rw [← hc]; abel
  have hoff := direct_head_rotation_offset v hphase
  have ht : mulI t = -vP1 u := head_second_period_rotation v
  have hfirst : mulI y + (texV1Odd (fracOdd v) - ((0 : ℤ), (1 : ℤ))) =
      r + vQ1 v := by
    rw [head_first_period, hr, hoff]
    abel
  have hsecond : mulI (y + t) + (texV1Odd (fracOdd v) - ((0 : ℤ), (1 : ℤ))) =
      r + vQ1 v - vP1 u := by
    have hm : mulI (y + t) = mulI y + mulI t := by
      apply Prod.ext <;> simp [mulI]
      all_goals ring
    rw [hm, ht, head_first_period, hr, hoff]
    abel
  constructor
  · have h := (CorrectedCellRotation.odd v) y
    change y ∈ evenTile (swapW v) ↔
      mulI y + (texV1Odd (fracOdd v) - ((0 : ℤ), (1 : ℤ))) ∈ oddTile v at h
    rw [hfirst] at h
    exact h
  · have h := (CorrectedCellRotation.odd v) (y + t)
    change y + t ∈ evenTile (swapW v) ↔
      mulI (y + t) + (texV1Odd (fracOdd v) - ((0 : ℤ), (1 : ℤ))) ∈ oddTile v at h
    rw [hsecond] at h
    exact h


/-- The alternate half-turn centers agree under the head quarter turn. -/
theorem alternate_center_rotation (v : Word) (hphase : W1Odd v = false) :
    mulI (altD (swapW v) false) + (2 : ℤ) • (altCf v true).1 = altD v true := by
  have haxes := JointRot.vecs_swapW v
  simp only [altD, altCf, JointRot.W1Odd_swapW, hphase, beq_self_eq_true,
    Bool.false_eq_true, if_true, if_false]
  rw [haxes.1, haxes.2.1, haxes.2.2.2.1]
  apply Prod.ext <;>
    simp [mulI, vP1, vP2, vQ1, vQ2, texV1Odd, texV1Even, texV2,
      Parents.current, Parents.combine] <;> ring

/-- The physical odd standard center differs from the alternate center
by the preceding odd parent's transverse period. -/
theorem alternate_center_offset (v : Word) (hphase : W1Odd v = false) :
    altD v true = vP1 (v ++ [Digit.one]) + vP2 (v ++ [Digit.one]) +
      ((1 : ℤ), (-1 : ℤ)) + vP2 v := by
  apply Prod.ext <;>
    simp [altD, hphase, vP1, vP2, vQ1, vQ2, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2] <;> ring

/-- The odd standard tile is invariant under reflection through its
actual exit-one center. -/
theorem odd_tile_reflection_iff (v : Word) (r : Site) :
    let d := vP1 (v ++ [Digit.one]) + vP2 (v ++ [Digit.one]) + ((1 : ℤ), (-1 : ℤ))
    d - r ∈ oddTile v ↔ r ∈ oddTile v := by
  let d := vP1 (v ++ [Digit.one]) + vP2 (v ++ [Digit.one]) + ((1 : ℤ), (-1 : ℤ))
  have hperiod : texV2 (fracOdd v) = vP2 (v ++ [Digit.one]) := by
    apply Prod.ext <;>
      simp [fracOdd, vP2, parentsAt_append_singleton, Parents.step, Parents.current,
        Parents.combine, texV2]
  have ht (z : Site) (hz : z ∈ oddTile v) : d - z ∈ oddTile v := by
    have h := MarksIn.halfTurn_oddTile v z hz
    rw [MixedStripStrands.halfTurn_odd] at h
    change texV1Odd (fracOdd v) + texV2 (fracOdd v) + ((1 : ℤ), (-1 : ℤ)) - z ∈ oddTile v at h
    rwa [head_first_period, hperiod] at h
  constructor
  · intro hr
    have h := ht (d - r) hr
    have he : d - (d - r) = r := by abel
    rwa [he] at h
  · exact ht r

/-- In the reflected phase the two head trace memberships are exactly
membership of the head-local site and its first-period translate in the
physical odd tile. -/
theorem reflected_head_support_iff (D : JointData) (f : Word → JSlice) (v : Word)
    (hphase : W1Odd v = false) (x : Site) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let y := x + headChartOffset D f v Digit.one 1
    let t := altD (swapW v) false - y
    let z := mulI x + oppositeOrigin u
    let r := z - H.off
    (t ∈ evenTile (swapW v) ↔ r ∈ oddTile v) ∧
      (t + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v) ↔
        r + vP1 u ∈ oddTile v) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let y := x + headChartOffset D f v Digit.one 1
  let t := altD (swapW v) false - y
  let z := mulI x + oppositeOrigin u
  let r := z - H.off
  let d := vP1 u + vP2 u + ((1 : ℤ), (-1 : ℤ))
  let b := texV2 (fracEven (swapW v))
  have hc : mulI y + (altCf v true).1 + H.off = z :=
    head_chart_site D f v Digit.one 1 x
  have hr : r = mulI y + (altCf v true).1 := by dsimp [r]; rw [← hc]; abel
  have hoff : (altCf v true).1 = vP1 u + vP2 v - ((0 : ℤ), (1 : ℤ)) := by
    simp only [altCf, hphase, Bool.false_eq_true, if_false]
    change texV1Odd (fracOdd v) + vP2 v - ((0 : ℤ), (1 : ℤ)) = _
    rw [head_first_period]
  have hcenter := alternate_center_rotation v hphase
  rw [alternate_center_offset v hphase] at hcenter
  have hcenter' : mulI (altD (swapW v) false) + (altCf v true).1 + (altCf v true).1 =
      d + vP2 v := by simpa [d, two_smul, add_assoc] using hcenter
  have hcenter'' : mulI (altD (swapW v) false) =
      d + vP2 v - (altCf v true).1 - (altCf v true).1 := by
    rw [← hcenter']
    abel
  have hm : mulI t = mulI (altD (swapW v) false) - mulI y := by
    apply Prod.ext <;> simp [t, mulI]
    all_goals ring
  have hfirst : mulI t + (texV1Odd (fracOdd v) - ((0 : ℤ), (1 : ℤ))) = d - r := by
    rw [hm, head_first_period, hcenter'', hr, hoff]
    abel
  have hperiod : mulI b = -vP1 u := head_second_period_rotation v
  have hsecond : mulI (t + b) + (texV1Odd (fracOdd v) - ((0 : ℤ), (1 : ℤ))) =
      d - (r + vP1 u) := by
    have hadd : mulI (t + b) = mulI t + mulI b := by
      apply Prod.ext <;> simp [mulI]
      all_goals ring
    rw [hadd, hperiod, hm, head_first_period, hcenter'', hr, hoff]
    abel
  constructor
  · have h := (CorrectedCellRotation.odd v) t
    change t ∈ evenTile (swapW v) ↔
      mulI t + (texV1Odd (fracOdd v) - ((0 : ℤ), (1 : ℤ))) ∈ oddTile v at h
    rw [hfirst] at h
    exact h.trans (odd_tile_reflection_iff v r)
  · have h := (CorrectedCellRotation.odd v) (t + b)
    change t + b ∈ evenTile (swapW v) ↔
      mulI (t + b) + (texV1Odd (fracOdd v) - ((0 : ℤ), (1 : ℤ))) ∈ oddTile v at h
    rw [hsecond] at h
    exact h.trans (odd_tile_reflection_iff v (r + vP1 u))


/-- The transverse period of the exit-one child is the transverse period
of the odd tile of the preceding word. -/
theorem head_transverse_period (v : Word) :
    texV2 (fracOdd v) = vP2 (v ++ [Digit.one]) := by
  apply Prod.ext <;>
    simp [fracOdd, vP2, parentsAt_append_singleton, Parents.step, Parents.current,
      Parents.combine, texV2]

/-- The odd standard tile has positive determinant in its natural axes. -/
theorem odd_first_area_pos (v : Word) :
    0 < CorrectedCellsBands.cross (vP1 (v ++ [Digit.one])) (vP2 (v ++ [Digit.one])) := by
  have hp := SiteHullOdd.curO_pos_lt v
  change 0 < (fracOdd v).num ∧ (fracOdd v).num < (fracOdd v).den at hp
  rw [← head_first_period, ← head_transverse_period]
  have h₁ : 0 < (fracOdd v).den * ((fracOdd v).num + (fracOdd v).den) :=
    mul_pos (by omega) (by omega)
  have h₂ : 0 ≤ (fracOdd v).num * ((fracOdd v).den - (fracOdd v).num) :=
    mul_nonneg (by omega) (by omega)
  simp only [CorrectedCellsBands.cross, texV1Odd, texV2]
  nlinarith only [h₁, h₂]

/-- Membership in an odd tile and in its first-period translate is
exactly one odd-band test and one transverse inequality. -/
theorem odd_first_overlap_iff (v : Word) (r : Site) :
    let a := vP1 (v ++ [Digit.one])
    let b := vP2 (v ++ [Digit.one])
    r ∈ oddTile v ∧ r + a ∈ oddTile v ↔
      CorrectedCellsBands.Band a b 0 0 r ∧
        CorrectedCellsBands.cross r b ≤
          (CorrectedCellsBands.allowances a b (CorrectedCellsBands.oddSite r)).2.2.2 -
            CorrectedCellsBands.cross a b := by
  let u := v ++ [Digit.one]
  let a := vP1 u
  let b := vP2 u
  have he : EvenSite a := (LOppAltZeroAffine.period_vectors_even u).1
  have harea : 0 ≤ CorrectedCellsBands.cross a b := (odd_first_area_pos v).le
  have hband (z : Site) : z ∈ oddTile v ↔ CorrectedCellsBands.Band a b 0 0 z := by
    rw [CorrectedCellsBands.odd_band]
    change CorrectedCellsBands.Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 z ↔ _
    rw [head_first_period, head_transverse_period]
  constructor
  · rintro ⟨hr, hr'⟩
    have hb := (hband r).1 hr
    have hb' := (hband (r + a)).1 hr'
    exact ⟨hb, (LOppAltZeroFirstPeriodBands.band_add_first_iff a b r he harea hb).1 hb'⟩
  · rintro ⟨hb, hcross⟩
    refine ⟨(hband r).2 hb, ?_⟩
    exact (hband (r + a)).2
      ((LOppAltZeroFirstPeriodBands.band_add_first_iff a b r he harea hb).2 hcross)

/-- The reflected head trace support is exactly the odd-band test and its
first-period transverse inequality in physical coordinates. -/
theorem reflected_head_support_band_iff (D : JointData) (f : Word → JSlice) (v : Word)
    (hphase : W1Odd v = false) (x : Site) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let y := x + headChartOffset D f v Digit.one 1
    let t := altD (swapW v) false - y
    let z := mulI x + oppositeOrigin u
    let r := z - H.off
    (t ∈ evenTile (swapW v) ∧ t + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v)) ↔
      CorrectedCellsBands.Band (vP1 u) (vP2 u) 0 0 r ∧
        CorrectedCellsBands.cross r (vP2 u) ≤
          (CorrectedCellsBands.allowances (vP1 u) (vP2 u) (CorrectedCellsBands.oddSite r)).2.2.2 -
            CorrectedCellsBands.cross (vP1 u) (vP2 u) := by
  have h := reflected_head_support_iff D f v hphase x
  exact (and_congr h.1 h.2).trans (odd_first_overlap_iff v _)

/-- The direct head trace support has the same odd-band characterization,
at the shifted physical site. -/
theorem direct_head_support_band_iff (D : JointData) (f : Word → JSlice) (v : Word)
    (hphase : W1Odd v = true) (x : Site) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let y := x + headChartOffset D f v Digit.one 1
    let z := mulI x + oppositeOrigin u
    let r := z - H.off
    let s := r + vQ1 v - vP1 u
    (y ∈ evenTile (swapW v) ∧ y + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v)) ↔
      CorrectedCellsBands.Band (vP1 u) (vP2 u) 0 0 s ∧
        CorrectedCellsBands.cross s (vP2 u) ≤
          (CorrectedCellsBands.allowances (vP1 u) (vP2 u) (CorrectedCellsBands.oddSite s)).2.2.2 -
            CorrectedCellsBands.cross (vP1 u) (vP2 u) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let z := mulI x + oppositeOrigin u
  let r := z - H.off
  let s := r + vQ1 v - vP1 u
  have he : s + vP1 u = r + vQ1 v := by dsimp [s]; abel
  have h := direct_head_support_iff D f v hphase x
  have hp : (r + vQ1 v ∈ oddTile v ∧ r + vQ1 v - vP1 u ∈ oddTile v) ↔
      (s ∈ oddTile v ∧ s + vP1 u ∈ oddTile v) := by
    rw [he]
    exact and_comm
  exact (and_congr h.1 h.2).trans (hp.trans (odd_first_overlap_iff v s))


/-- The direct head support on the actual overlap is the corresponding
odd-band condition at the shifted head-local site, with both registered
entries retained. -/
theorem direct_actual_head_support_band_iff (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hphase : W1Odd v = true) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let y := x + headChartOffset D f v Digit.one 1
    let z := mulI x + oppositeOrigin u
    let r := z - H.off
    let s := r + vQ1 v - vP1 u
    (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[2]? = some P ∧
      (((z ∈ H.placed ∧ z ∈ Q.placed) ∧
        (y ∈ evenTile (swapW v) ∧ y + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v))) ↔
        ((r ∈ altOddT v ∧ r + vP2 u - vQ1 u ∈ evenTile v) ∧
          (CorrectedCellsBands.Band (vP1 u) (vP2 u) 0 0 s ∧
            CorrectedCellsBands.cross s (vP2 u) ≤
              (CorrectedCellsBands.allowances (vP1 u) (vP2 u)
                (CorrectedCellsBands.oddSite s)).2.2.2 -
                CorrectedCellsBands.cross (vP1 u) (vP2 u)))) := by
  have hu : W1Odd (v ++ [Digit.one]) = false := by
    simpa only [hphase, Bool.not_true] using ConnectedAltL.W1Odd_snoc_one v
  have he := LOppAltZeroDirectDonor.direct_donor_edge D hS hB f v hv hg hu x
  refine ⟨he.1, he.2.1, ?_⟩
  have hover := LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg
    (mulI x + oppositeOrigin (v ++ [Digit.one]))
  simp only [hu, Bool.false_eq_true, if_false] at hover
  exact and_congr hover (direct_head_support_band_iff D f v hphase x)

/-- The reflected head support on the actual overlap is the corresponding
odd-band condition at the head-local site, with both registered entries
retained. -/
theorem reflected_actual_head_support_band_iff (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hphase : W1Odd v = false) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let y := x + headChartOffset D f v Digit.one 1
    let t := altD (swapW v) false - y
    let z := mulI x + oppositeOrigin u
    let r := z - H.off
    (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[2]? = some P ∧
      (((z ∈ H.placed ∧ z ∈ Q.placed) ∧
        (t ∈ evenTile (swapW v) ∧ t + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v))) ↔
        ((r ∈ altOddT v ∧ r + vP2 u + vQ1 u ∈ evenTile v) ∧
          (CorrectedCellsBands.Band (vP1 u) (vP2 u) 0 0 r ∧
            CorrectedCellsBands.cross r (vP2 u) ≤
              (CorrectedCellsBands.allowances (vP1 u) (vP2 u)
                (CorrectedCellsBands.oddSite r)).2.2.2 -
                CorrectedCellsBands.cross (vP1 u) (vP2 u)))) := by
  have hu : W1Odd (v ++ [Digit.one]) = true := by
    simpa only [hphase, Bool.not_false] using ConnectedAltL.W1Odd_snoc_one v
  have he := LOppAltZeroShiftedDonor.reflected_donor_edge D hS hB f v hv hg hu x
  refine ⟨he.1, he.2.1, ?_⟩
  have hover := LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg
    (mulI x + oppositeOrigin (v ++ [Digit.one]))
  simp only [hu, if_true] at hover
  exact and_congr hover (reflected_head_support_band_iff D f v hphase x)


/-- Every physical head-local site is represented by a point of the
common quarter-turn chart. -/
theorem head_local_chart_surjective (D : JointData) (f : Word → JSlice) (v : Word) (r : Site) :
    ∃ x : Site, mulI x + oppositeOrigin (v ++ [Digit.one]) -
      (head D f (v ++ [Digit.one]) true true 1).off = r := by
  let h := (head D f (v ++ [Digit.one]) true true 1).off
  let o := oppositeOrigin (v ++ [Digit.one])
  refine ⟨JointRot.rotR (r + h - o), ?_⟩
  apply Prod.ext <;> simp [JointRot.rotR, mulI] <;> ring

/-- The direct-phase support of every actual intersection is equivalent
to the corresponding odd-band inclusion in head-local coordinates. -/
theorem direct_head_support_iff_local_inclusion (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hphase : W1Odd v = true) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    (∀ x : Site, let y := x + headChartOffset D f v Digit.one 1
      let z := mulI x + oppositeOrigin u
      z ∈ H.placed → z ∈ Q.placed →
        y ∈ evenTile (swapW v) ∧ y + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v)) ↔
      (∀ r ∈ altOddT v, r + vP2 u - vQ1 u ∈ evenTile v →
        let s := r + vQ1 v - vP1 u
        CorrectedCellsBands.Band (vP1 u) (vP2 u) 0 0 s ∧
          CorrectedCellsBands.cross s (vP2 u) ≤
            (CorrectedCellsBands.allowances (vP1 u) (vP2 u)
              (CorrectedCellsBands.oddSite s)).2.2.2 -
              CorrectedCellsBands.cross (vP1 u) (vP2 u)) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  have hu : W1Odd (v ++ [Digit.one]) = false := by
    simpa only [hphase, Bool.not_true] using ConnectedAltL.W1Odd_snoc_one v
  constructor
  · intro h r hr hrow
    obtain ⟨x, hx⟩ := head_local_chart_surjective D f v r
    let z := mulI x + oppositeOrigin u
    have hover := LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg z
    dsimp only at hover
    simp only [hu, Bool.false_eq_true, if_false] at hover
    rw [hx] at hover
    have hz := hover.2 ⟨hr, hrow⟩
    have hs := h x hz.1 hz.2
    have htrace := direct_head_support_band_iff D f v hphase x
    dsimp only at htrace
    rw [hx] at htrace
    exact htrace.1 hs
  · intro h x
    dsimp only
    intro hH hQ
    let z := mulI x + oppositeOrigin u
    let r := z - H.off
    have hover := (LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg z).1 ⟨hH, hQ⟩
    simp only [hu, Bool.false_eq_true, if_false] at hover
    exact (direct_head_support_band_iff D f v hphase x).2 (h r hover.1 hover.2)

/-- The reflected-phase support of every actual intersection is
exactly the odd-band inclusion at the head-local site. -/
theorem reflected_head_support_iff_local_inclusion (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hphase : W1Odd v = false) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    (∀ x : Site, let y := x + headChartOffset D f v Digit.one 1
      let t := altD (swapW v) false - y
      let z := mulI x + oppositeOrigin u
      z ∈ H.placed → z ∈ Q.placed →
        t ∈ evenTile (swapW v) ∧ t + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v)) ↔
      (∀ r ∈ altOddT v, r + vP2 u + vQ1 u ∈ evenTile v →
        CorrectedCellsBands.Band (vP1 u) (vP2 u) 0 0 r ∧
          CorrectedCellsBands.cross r (vP2 u) ≤
            (CorrectedCellsBands.allowances (vP1 u) (vP2 u)
              (CorrectedCellsBands.oddSite r)).2.2.2 -
              CorrectedCellsBands.cross (vP1 u) (vP2 u)) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  have hu : W1Odd (v ++ [Digit.one]) = true := by
    simpa only [hphase, Bool.not_false] using ConnectedAltL.W1Odd_snoc_one v
  constructor
  · intro h r hr hrow
    obtain ⟨x, hx⟩ := head_local_chart_surjective D f v r
    let z := mulI x + oppositeOrigin u
    have hover := LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg z
    dsimp only at hover
    simp only [hu, if_true] at hover
    rw [hx] at hover
    have hz := hover.2 ⟨hr, hrow⟩
    have hs := h x hz.1 hz.2
    have htrace := reflected_head_support_band_iff D f v hphase x
    dsimp only at htrace
    rw [hx] at htrace
    exact htrace.1 hs
  · intro h x
    dsimp only
    intro hH hQ
    let z := mulI x + oppositeOrigin u
    let r := z - H.off
    have hover := (LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg z).1 ⟨hH, hQ⟩
    simp only [hu, if_true] at hover
    exact (reflected_head_support_band_iff D f v hphase x).2 (h r hover.1 hover.2)

end FLatticePaper.Tiles.LOppAltZeroHeadSupport
