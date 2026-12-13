import FLatticePaper.Tiles.LOppAltZeroFirstHeadMinusEven

/-! # Odd-register projections at the first exit-one head

A Farey projection estimate bounds the horizontal determinant of the
standard odd register in the even-register frame. -/

namespace FLatticePaper.Tiles.LOppAltZeroFirstHeadOddProjection

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction SurgicalWeak SurgicalDict
open CorrectedHeadColumn CorrectedCellsBands AltParentSharedSites LOppAltZeroRowOne

/-- A unit Farey determinant and the standard odd-tile coordinate bounds
control the horizontal determinant in the even-register frame. -/
theorem odd_projection_lower (d n l k : ℤ) (hn : 1 ≤ n) (hnd : n < d)
    (hd : 2 ≤ d) (hl : d + 1 ≤ l)
    (hdet : l * n - k * d = 1 ∨ l * n - k * d = -1)
    (y : Site) (hbox : n - d ≤ y.1 ∧ y.1 ≤ 2 * d + 1)
    (hlam : -(max d (2 * n)) ≤ d * y.2 - n * y.1) :
    -2 * l ≤ CorrectedCellsBands.cross ((l, k) : Site) y := by
  have hmax : max d (2 * n) ≤ 2 * d - 2 := max_le (by omega) (by omega)
  have hlam' : -2 * d + 2 ≤ d * y.2 - n * y.1 := by omega
  have hweight := mul_le_mul_of_nonneg_left hlam' (show 0 ≤ l by omega)
  have hid : d * CorrectedCellsBands.cross ((l, k) : Site) y =
      l * (d * y.2 - n * y.1) + (l * n - k * d) * y.1 := by
    simp only [CorrectedCellsBands.cross]
    ring
  by_contra hc
  have hc' : CorrectedCellsBands.cross ((l, k) : Site) y ≤ -2 * l - 1 := by omega
  have hc'' := mul_le_mul_of_nonneg_left hc' (show 0 ≤ d by omega)
  rcases hdet with h | h <;> rw [h] at hid <;>
    nlinarith only [hweight, hid, hbox.1, hbox.2, hc'', hd, hl, hn, hnd]

/-- At an exit by one every standard odd-register site has the preceding
horizontal projection bound in the actual even-register coordinates. -/
theorem odd_register_projection_lower (v : Word) (hv : ¬ IsBase v) (y : Site)
    (hy : y ∈ oddTile v) :
    let u := v ++ [Digit.one];
    -2 * (parentsAt u).even.den ≤ CorrectedCellsBands.cross (vQ1 u) y := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hp : p = fracOdd v := (WeakStepAssembly.regsAt_parents u).1 v (by rw [hr])
  have hq : q = fracEven v := (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  have hp' : 0 < p.num ∧ p.num < p.den := by
    rw [hp]
    exact SiteHullOdd.curO_pos_lt v
  have hden := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  have hvden : 2 ≤ (parentsAt v).odd.den := hden.1
  have hd : 2 ≤ p.den := by omega
  have hlink : q.den - p.den = (parentsAt v).odd.den := by
    simp [q, p, u, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine]; ring
  have hl : p.den + 1 ≤ q.den := by omega
  have hd' := (parentsAt_valid u).unit_det
  change p.det q = 1 ∨ p.det q = -1 at hd'
  have hdet : q.den * p.num - q.num * p.den = 1 ∨ q.den * p.num - q.num * p.den = -1 := by
    dsimp [Fraction.det] at hd'
    rcases hd' with h | h
    · left; nlinarith only [h]
    · right; nlinarith only [h]
  have hmem := (SubOddCopy.mem_oddTile_iff v y).1 hy
  have hbox := AltPieces.inH_box (SiteInduction.curO v)
    (SiteHullOdd.curO_pos_lt v).1 (SiteHullOdd.curO_pos_lt v).2 y hmem
  have hmu : SiteInduction.muOf (SiteInduction.curO v) = 2 :=
    H3Data.muOf_of_odd _ (SiteHullOdd.curO_odd v)
  rw [hmu] at hbox
  have hbox' : p.num - p.den ≤ y.1 ∧ y.1 ≤ 2 * p.den + 1 := by
    rw [hp]
    exact ⟨hbox.1, hbox.2.1⟩
  have hlam : -(max p.den (2 * p.num)) ≤ p.den * y.2 - p.num * y.1 := by
    rw [hp]
    simpa [fracOdd, SiteInduction.curO] using
      H3Data.lam_bound_InH (SiteInduction.curO v) (SiteHullOdd.curO_pos_lt v).1.le y hmem
  have h := odd_projection_lower p.den p.num q.den q.num (by omega) hp'.2 hd hl hdet y hbox' hlam
  change -2 * q.den ≤ CorrectedCellsBands.cross (vQ1 u) y
  change -2 * q.den ≤ CorrectedCellsBands.cross ((q.den, q.num) : Site) y
  exact h

/-- A horizontal determinant gap separates an alternate head band from
an odd-register copy. -/
theorem odd_horizontal_band_separation (d n l k : ℤ)
    (hk : 0 < k) (hkl : k < l) (x y shift Δ : Site) (extra : Bool)
    (hx : Band (l, k) (n - d, n + d) 0 0 (x - shift))
    (hy : -2 * l ≤ CorrectedCellsBands.cross ((l, k) : Site) y)
    (hΔ : CorrectedCellsBands.cross ((l, k) : Site) ((k - l, k + l) : Site) +
        (if extra then CorrectedCellsBands.cross ((l, k) : Site) ((n - d, n + d) : Site) else 0) - 2 ≤
      CorrectedCellsBands.cross ((l, k) : Site) Δ)
    (hmargin : CorrectedCellsBands.cross ((l, k) : Site) shift + 2 * l + 2 +
        CorrectedCellsBands.cross ((l, k) : Site) ((n - d, n + d) : Site) <
      CorrectedCellsBands.cross ((l, k) : Site) ((k - l, k + l) : Site) +
        (if extra then CorrectedCellsBands.cross ((l, k) : Site) ((n - d, n + d) : Site) else 0))
    (hpos : x = y + Δ) : False := by
  let e : Site := (l, k)
  let b : Site := (n - d, n + d)
  let v : Site := (k - l, k + l)
  change Band e b 0 0 (x - shift) at hx
  have hu : CorrectedCellsBands.cross e (x - shift) ≤ CorrectedCellsBands.cross e b := by
    have h := hx.2.1
    cases ho : CorrectedCellsBands.oddSite (x - shift) <;>
      simp [allowances, probe, CorrectedCellsBands.cross, ho, e, b] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have heq : CorrectedCellsBands.cross e (x - shift) =
      CorrectedCellsBands.cross e y + CorrectedCellsBands.cross e Δ -
        CorrectedCellsBands.cross e shift := by
    rw [hpos]
    simp [CorrectedCellsBands.cross]; ring
  change -2 * l ≤ CorrectedCellsBands.cross e y at hy
  change CorrectedCellsBands.cross e v + (if extra then CorrectedCellsBands.cross e b else 0) - 2 ≤
    CorrectedCellsBands.cross e Δ at hΔ
  change CorrectedCellsBands.cross e shift + 2 * l + 2 + CorrectedCellsBands.cross e b <
    CorrectedCellsBands.cross e v + (if extra then CorrectedCellsBands.cross e b else 0) at hmargin
  linarith only [hu, hy, heq, hΔ, hmargin]

/-- The new even-register area exceeds the odd transverse area by more
than twice the even denominator and the unit-determinant allowance. -/
theorem first_odd_area_margin (d n l k : ℤ) (hn : 1 ≤ n) (hnd : n < d)
    (hd : 2 ≤ d) (hl : 3 ≤ l) (hk : 0 ≤ k) :
    2 * (2 * d + l) + 2 <
      CorrectedCellsBands.cross ((2 * d + l, 2 * n + k) : Site) ((n - d, n + d) : Site) := by
  have h₁ : 0 ≤ (2 * d + l) * (d - 2) := mul_nonneg (by omega) (by omega)
  have h₂ : 0 ≤ (n - 1) * (2 * d - n) := mul_nonneg (by omega) (by omega)
  have h₃ : 3 ≤ 2 * d - n := by omega
  have h₄ : 0 ≤ l * n := mul_nonneg (by omega) (by omega)
  have h₅ : 0 ≤ k * (d - n) := mul_nonneg hk (by omega)
  simp only [CorrectedCellsBands.cross]
  nlinarith only [h₁, h₂, h₃, h₄, h₅]

/-- The area difference at a nonbase exit by one supplies the first
alternate-band margin. -/
theorem physical_odd_area_margin (v : Word) (hv : ¬ IsBase v) :
    let u := v ++ [Digit.one]
    CorrectedCellsBands.cross (vQ1 u) (vP2 u) + 2 * (parentsAt u).even.den + 2 <
      CorrectedCellsBands.cross (vQ1 u) (vQ2 u) := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have hp := SiteScope.proper_of_not_base v hv
  change 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den at hp
  have hd := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  change 2 ≤ p.den ∧ 3 ≤ q.den ∧ _ at hd
  have h := first_odd_area_margin p.den p.num q.den q.num (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have he : vP1 v + vQ1 v = ((2 * p.den + q.den, 2 * p.num + q.num) : Site) := by
    apply Prod.ext <;> simp [p, q, vP1, vQ1, texV1Odd, texV1Even]
  have hb : vP2 v = ((p.num - p.den, p.num + p.den) : Site) := by rfl
  have hden : (parentsAt (v ++ [Digit.one])).even.den = 2 * p.den + q.den := by
    simp [p, q, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine]
  have axes := AltParentSharedSites.axes_at v true
  have hq1 : vQ1 (v ++ [Digit.one]) = vP1 v + vQ1 v := by
    simpa [CorrectedPlacementFrames.exit] using axes.2.2.1
  have hp2 : vP2 (v ++ [Digit.one]) = vP2 v + vQ2 v := by
    simpa [CorrectedPlacementFrames.exit] using axes.2.1
  have hq2 : vQ2 (v ++ [Digit.one]) = vP2 v + vP2 v + vQ2 v := by
    simpa [CorrectedPlacementFrames.exit] using axes.2.2.2
  have hcross : CorrectedCellsBands.cross (vQ1 (v ++ [Digit.one])) (vQ2 (v ++ [Digit.one])) =
      CorrectedCellsBands.cross (vQ1 (v ++ [Digit.one])) (vP2 (v ++ [Digit.one])) +
        CorrectedCellsBands.cross (vQ1 (v ++ [Digit.one])) (vP2 v) := by
    rw [hp2, hq2]
    simp [CorrectedCellsBands.cross]; ring
  have h' : 2 * (parentsAt (v ++ [Digit.one])).even.den + 2 <
      CorrectedCellsBands.cross (vQ1 (v ++ [Digit.one])) (vP2 v) := by
    simpa only [hq1, he, hb, hden] using h
  linarith only [hcross, h']

/-- The first second-odd offset relative to the actual first head. -/
theorem second_odd_head_offset (v : Word) :
    let u := v ++ [Digit.one]
    CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DMinus -
        (caseShift v + headCorner v true) =
      if W1Odd u then vQ2 u - vP1 u else vQ2 u + vQ1 u := by
  let u := v ++ [Digit.one]
  have hp := LOppAltZeroBridge.opposite_physical_offset u
  have hphase := ConnectedAltL.W1Odd_snoc_one v
  change CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DMinus -
      (caseShift v + headCorner v true) =
    if W1Odd u then vQ2 u - vP1 u else vQ2 u + vQ1 u
  rw [hp]
  cases h : W1Odd v <;> apply Prod.ext
  all_goals simp [caseShift, headCorner, headOff, q0Off, offsetQ0, hphase, h,
    u, vP1, vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step,
    Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]
  all_goals ring

/-- A first-head band avoids either second-odd copy whenever the stated
horizontal area margin holds. -/
theorem first_head_band_avoids_second_odd (v : Word) (hv : ¬ IsBase v)
    (z shift : Site) (extra : Bool)
    (hz : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (z - caseShift v - headCorner v true - shift))
    (hmargin : let u := v ++ [Digit.one]
      CorrectedCellsBands.cross (vQ1 u) shift + 2 * (parentsAt u).even.den + 2 +
          CorrectedCellsBands.cross (vQ1 u) (vP2 u) <
        CorrectedCellsBands.cross (vQ1 u) (vQ2 u) +
          (if extra then CorrectedCellsBands.cross (vQ1 u) (vP2 u) else 0)) :
    let u := v ++ [Digit.one]
    z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DMinus +
      (if extra then vP2 u else 0)) ∉ oddTile v := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let a := vP1 u
  let b := vP2 u
  let e := vQ1 u
  let t := vQ2 u
  let H := caseShift v + headCorner v true
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let x := z - H
  let y := z - (P + q0Off u .p1DMinus + (if extra then b else 0))
  let Δ := (if W1Odd u then t - a else t + e) + (if extra then b else 0)
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hq : q = fracEven v := (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  have hq' : 0 < q.num ∧ q.num < q.den := by
    rw [hq]
    exact SiteHullEven.curE_pos_lt v
  have hd := (parentsAt_valid u).unit_det
  have hdet : -1 ≤ p.den * q.num - p.num * q.den ∧ p.den * q.num - p.num * q.den ≤ 1 := by
    dsimp [Fraction.det] at hd
    rcases hd with h | h <;> constructor <;> nlinarith
  have axes := AltParentSharedSites.axes_at v true
  have hb : b = vP2 v + vQ2 v := by
    simpa [b, u, CorrectedPlacementFrames.exit] using axes.2.1
  have he : e = vP1 v + vQ1 v := by
    simpa [e, u, CorrectedPlacementFrames.exit] using axes.2.2.1
  have hx : Band e b 0 0 (x - shift) := by
    have hz' : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 (x - shift) := by
      have hcoord : z - caseShift v - headCorner v true = x := by dsimp [x, H]; abel
      rwa [← hcoord]
    simpa only [he, hb] using hz'
  have hA : a = ((2 * p.den, 2 * p.num) : Site) := by rfl
  have hB : b = ((p.num - p.den, p.num + p.den) : Site) := by rfl
  have hE : e = ((q.den, q.num) : Site) := by rfl
  have hT : t = ((q.num - q.den, q.num + q.den) : Site) := by rfl
  have hx' : Band (q.den, q.num) (p.num - p.den, p.num + p.den) 0 0 (x - shift) := by
    simpa only [hE, hB] using hx
  have hmargin' : CorrectedCellsBands.cross ((q.den, q.num) : Site) shift + 2 * q.den + 2 +
        CorrectedCellsBands.cross ((q.den, q.num) : Site) ((p.num - p.den, p.num + p.den) : Site) <
      CorrectedCellsBands.cross ((q.den, q.num) : Site) ((q.num - q.den, q.num + q.den) : Site) +
        (if extra then CorrectedCellsBands.cross ((q.den, q.num) : Site)
          ((p.num - p.den, p.num + p.den) : Site) else 0) := by
    change CorrectedCellsBands.cross e shift + 2 * q.den + 2 + CorrectedCellsBands.cross e b <
      CorrectedCellsBands.cross e t + (if extra then CorrectedCellsBands.cross e b else 0) at hmargin
    simpa only [hE, hB, hT] using hmargin
  have hΔ : CorrectedCellsBands.cross e t + (if extra then CorrectedCellsBands.cross e b else 0) - 2 ≤
      CorrectedCellsBands.cross e Δ := by
    cases hp : W1Odd u <;> cases extra <;>
      simp [Δ, hp, hA, hB, hE, hT, CorrectedCellsBands.cross] <;>
        nlinarith only [hdet.1, hdet.2]
  have hΔ' : CorrectedCellsBands.cross ((q.den, q.num) : Site)
        ((q.num - q.den, q.num + q.den) : Site) +
        (if extra then CorrectedCellsBands.cross ((q.den, q.num) : Site)
          ((p.num - p.den, p.num + p.den) : Site) else 0) - 2 ≤
      CorrectedCellsBands.cross ((q.den, q.num) : Site) Δ := by
    simpa only [hE, hB, hT] using hΔ
  have hframe : P + q0Off u .p1DMinus - H = (if W1Odd u then t - a else t + e) :=
    second_odd_head_offset v
  have hpos : x = y + Δ := by
    dsimp [x, y, Δ]
    rw [← hframe]
    abel
  change y ∉ oddTile v
  intro hy
  have hy' := odd_register_projection_lower v hv y hy
  change -2 * q.den ≤ CorrectedCellsBands.cross e y at hy'
  have hy'' : -2 * q.den ≤ CorrectedCellsBands.cross ((q.den, q.num) : Site) y := by
    simpa only [hE] using hy'
  exact odd_horizontal_band_separation p.den p.num q.den q.num hq'.1 hq'.2
    x y shift Δ extra hx' hy'' hΔ' hmargin' hpos

/-- Both second-odd copies are disjoint from the first alternate band of
the physical head. -/
theorem first_band_avoids_second_odd (v : Word) (hv : ¬ IsBase v) (z : Site)
    (hz : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (z - caseShift v - headCorner v true)) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DMinus) ∉ oddTile v ∧
      z - (P + q0Off u .p1DMinus + vP2 u) ∉ oddTile v := by
  let u := v ++ [Digit.one]
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
  have ha := physical_odd_area_margin v hv
  have hf := LOppAltZeroFirstHeadMinusEven.first_band_physical_margin v hv
  change CorrectedCellsBands.cross (vQ1 u) (vP2 u) + 2 * (parentsAt u).even.den + 2 <
    CorrectedCellsBands.cross (vQ1 u) (vQ2 u) at ha
  change CorrectedCellsBands.cross (vQ1 u) 0 + 2 * (parentsAt u).even.den + 2 <
    CorrectedCellsBands.cross (vQ1 u) (vP2 u) at hf
  have hz0 : CorrectedCellsBands.cross (vQ1 u) 0 = 0 := by simp [CorrectedCellsBands.cross]
  have hf' : 0 < CorrectedCellsBands.cross (vQ1 u) (vP2 u) := by
    rw [hz0] at hf
    have hp : 0 < (parentsAt u).even.den := (parentsAt_valid u).even_bounds.1
    omega
  have hmargin0 : CorrectedCellsBands.cross (vQ1 u) 0 + 2 * (parentsAt u).even.den + 2 +
      CorrectedCellsBands.cross (vQ1 u) (vP2 u) <
        CorrectedCellsBands.cross (vQ1 u) (vQ2 u) +
          (if false then CorrectedCellsBands.cross (vQ1 u) (vP2 u) else 0) := by
    rw [hz0]
    simp only [Bool.false_eq_true, if_false, zero_add, add_zero]
    linarith only [ha]
  have hmargin1 : CorrectedCellsBands.cross (vQ1 u) 0 + 2 * (parentsAt u).even.den + 2 +
      CorrectedCellsBands.cross (vQ1 u) (vP2 u) <
        CorrectedCellsBands.cross (vQ1 u) (vQ2 u) +
          (if true then CorrectedCellsBands.cross (vQ1 u) (vP2 u) else 0) := by
    rw [hz0]
    simp only [if_true, zero_add]
    linarith only [ha, hf']
  have hz' : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (z - caseShift v - headCorner v true - 0) := by simpa using hz
  have h₀ := first_head_band_avoids_second_odd v hv z 0 false hz' hmargin0
  have h₁ := first_head_band_avoids_second_odd v hv z 0 true hz' hmargin1
  change z - (P + q0Off u .p1DMinus + (if false then vP2 u else 0)) ∉ oddTile v at h₀
  change z - (P + q0Off u .p1DMinus + (if true then vP2 u else 0)) ∉ oddTile v at h₁
  simp only [Bool.false_eq_true, if_false, add_zero] at h₀
  simp only [if_true] at h₁
  exact ⟨h₀, h₁⟩

/-- The second odd-register copy translated by one transverse period is
disjoint from the actual first head in both exit phases. -/
theorem first_head_avoids_second_odd_translated (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed) :
    let u := v ++ [Digit.one]
    z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DMinus + vP2 u) ∉ oddTile v := by
  let u := v ++ [Digit.one]
  let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
  have h := (LOppAltZeroFirstHeadBands.first_head_band_iff D hB f v hv hg z).1 hH
  rcases h with hfirst | hsecond
  · exact (first_band_avoids_second_odd v hv z hfirst).2
  · have ha := physical_odd_area_margin v hv
    have hs := LOppAltZeroFirstHeadMinusEven.second_band_physical_margin v hv
    change CorrectedCellsBands.cross (vQ1 u) (vP2 u) + 2 * (parentsAt u).even.den + 2 <
      CorrectedCellsBands.cross (vQ1 u) (vQ2 u) at ha
    change CorrectedCellsBands.cross (vQ1 u) gap + 2 * (parentsAt u).even.den + 2 <
      CorrectedCellsBands.cross (vQ1 u) (vP2 u) at hs
    have hden : 0 ≤ (parentsAt u).even.den := (parentsAt_valid u).even_bounds.1.le
    have hmargin : CorrectedCellsBands.cross (vQ1 u) gap + 2 * (parentsAt u).even.den + 2 +
        CorrectedCellsBands.cross (vQ1 u) (vP2 u) <
          CorrectedCellsBands.cross (vQ1 u) (vQ2 u) +
            (if true then CorrectedCellsBands.cross (vQ1 u) (vP2 u) else 0) := by
      simp only [if_true]
      linarith only [ha, hs, hden]
    have hno := first_head_band_avoids_second_odd v hv z gap true hsecond hmargin
    change z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DMinus +
      (if true then vP2 u else 0)) ∉ oddTile v at hno
    simp only [if_true] at hno
    exact hno

/-- The actual first-head overlap lies in the selected even copy or in
the first copy of the second doubled odd register. -/
theorem first_head_opposite_two_copies (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed)
    (hP : let u := v ++ [Digit.one]
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DMinus) ∈ oddTile v ∨
      z - (P + q0Off u .q1Plus) ∈ evenTile v := by
  have hc := LOppAltZeroFirstHeadMinusEven.first_head_opposite_three_copies D hB f v hv hg z hH hP
  have hno := first_head_avoids_second_odd_translated D hB f v hv hg z hH
  dsimp only at hc hno ⊢
  rcases hc with h | h | h
  · exact Or.inl h
  · exact (hno h).elim
  · exact Or.inr h

/-- If the first second-odd copy meets the first head, the head site lies
in the translated alternate band. -/
theorem first_head_first_second_odd_in_shifted_band (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed)
    (hy : let u := v ++ [Digit.one]
      z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DMinus) ∈ oddTile v) :
    let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
    Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (z - caseShift v - headCorner v true - gap) := by
  have h := (LOppAltZeroFirstHeadBands.first_head_band_iff D hB f v hv hg z).1 hH
  rcases h with hfirst | hsecond
  · exact False.elim ((first_band_avoids_second_odd v hv z hfirst).1 hy)
  · exact hsecond

/-- Apart from the selected even copy, the actual first-head overlap can
only lie in the first second-odd copy and the translated head band. -/
theorem first_head_opposite_remaining_region (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed)
    (hP : let u := v ++ [Digit.one]
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
    (z - (P + q0Off u .p1DMinus) ∈ oddTile v ∧
      Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
        (z - caseShift v - headCorner v true - gap)) ∨
      z - (P + q0Off u .q1Plus) ∈ evenTile v := by
  have hc := first_head_opposite_two_copies D hB f v hv hg z hH hP
  dsimp only at hc ⊢
  rcases hc with hodd | hrow
  · exact Or.inl ⟨hodd, first_head_first_second_odd_in_shifted_band D hB f v hv hg z hH hodd⟩
  · exact Or.inr hrow

end FLatticePaper.Tiles.LOppAltZeroFirstHeadOddProjection
