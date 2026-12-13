import FLatticePaper.Tiles.LOppAltZeroFirstHeadSeparation

/-! # The minus even copy at the first exit-one head

Horizontal determinant estimates separate the physical minus even-register
copy from both bands of the first alternate head. -/

namespace FLatticePaper.Tiles.LOppAltZeroFirstHeadMinusEven

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction SurgicalWeak SurgicalDict
open CorrectedHeadColumn CorrectedCellsBands AltParentSharedSites LOppAltZeroRowOne

set_option maxHeartbeats 400000 in
/-- A horizontal margin separates an alternate band from the displaced
standard even band. -/
theorem horizontal_band_separation (d n l k : ℤ)
    (hn : 1 ≤ n) (hnd : n < d) (hk : 0 < k) (hkl : k < l)
    (x y shift Δ : Site)
    (hx : Band (l, k) (n - d, n + d) 0 0 (x - shift))
    (hy : Band (l, k) (k - l, k + l) 0 0 y)
    (hshift : CorrectedCellsBands.cross ((l, k) : Site) shift + 2 * l + 2 <
      CorrectedCellsBands.cross ((l, k) : Site) ((n - d, n + d) : Site))
    (hΔ : 2 * CorrectedCellsBands.cross ((l, k) : Site) ((n - d, n + d) : Site) - 2 ≤
      CorrectedCellsBands.cross ((l, k) : Site) Δ)
    (hpos : x = y + Δ) : False := by
  have _ := hn
  have _ := hnd
  let e : Site := (l, k)
  let b : Site := (n - d, n + d)
  let F := CorrectedCellsBands.cross e b
  change Band e b 0 0 (x - shift) at hx
  have hu : CorrectedCellsBands.cross e (x - shift) ≤ F := by
    have h := hx.2.1
    cases ho : CorrectedCellsBands.oddSite (x - shift) <;>
      simp [allowances, probe, CorrectedCellsBands.cross, ho, e, b, F] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hl : -2 * l ≤ CorrectedCellsBands.cross e y :=
    (LOppAltZeroMargin.even_band_uniform_bounds k l hk hkl y hy).1
  have heq : CorrectedCellsBands.cross e (x - shift) =
      CorrectedCellsBands.cross e y + CorrectedCellsBands.cross e Δ -
        CorrectedCellsBands.cross e shift := by
    rw [hpos]
    simp [CorrectedCellsBands.cross]; ring
  change CorrectedCellsBands.cross e shift + 2 * l + 2 < F at hshift
  change 2 * F - 2 ≤ CorrectedCellsBands.cross e Δ at hΔ
  linarith only [hu, hl, heq, hshift, hΔ, hn, hnd]

/-- The horizontal area of the odd transverse axis gives a strict margin
for the first, untranslated alternate band. -/
theorem first_band_horizontal_margin (d n l k : ℤ)
    (hn : 1 ≤ n) (hnd : n < d) (hd : 5 ≤ d) (hk : 0 ≤ k) (hl : 7 ≤ l) :
    2 * l + 2 < CorrectedCellsBands.cross ((l, k) : Site) ((n - d, n + d) : Site) := by
  have ha : 0 ≤ (d - 5) * l := mul_nonneg (by omega) (by omega)
  have hb : 0 ≤ n * l := mul_nonneg (by omega) (by omega)
  have hc : 0 ≤ k * (d - n) := mul_nonneg hk (by omega)
  simp only [CorrectedCellsBands.cross]
  nlinarith only [ha, hb, hc, hl]

/-- In either phase the second alternate-band displacement leaves the
same strict horizontal margin. -/
theorem second_band_horizontal_margin (d n l k : ℤ)
    (hn : 0 < n) (hnd : n < d) (hk : 0 < k) (hkl : k < l)
    (hd : 2 ≤ d) (hl : 3 ≤ l)
    (hdet : -1 ≤ d * k - n * l ∧ d * k - n * l ≤ 1) (odd : Bool) :
    let e : Site := (2 * d + l, 2 * n + k)
    let b : Site := (n + k - d - l, n + k + d + l)
    let q : Site := (l, k)
    let bp : Site := (n - d, n + d)
    CorrectedCellsBands.cross e (bp + (if odd then -q else q)) + 2 * (2 * d + l) + 2 <
      CorrectedCellsBands.cross e b := by
  let e : Site := (2 * d + l, 2 * n + k)
  let q : Site := (l, k)
  let bp : Site := (n - d, n + d)
  let bq : Site := (k - l, k + l)
  let b : Site := (n + k - d - l, n + k + d + l)
  have harea : l * (2 * d + l) ≤ CorrectedCellsBands.cross e bq := by
    have ha : 0 ≤ l * (2 * n + k) := mul_nonneg (by omega) (by omega)
    have hb : 0 ≤ k * (2 * d + l - 2 * n - k) := mul_nonneg (by omega) (by omega)
    simp only [e, bq, CorrectedCellsBands.cross]
    nlinarith only [ha, hb]
  have hcross : -2 ≤ CorrectedCellsBands.cross e q ∧ CorrectedCellsBands.cross e q ≤ 2 := by
    simp only [e, q, CorrectedCellsBands.cross]
    constructor <;> nlinarith only [hdet.1, hdet.2]
  have hprod : 0 ≤ (l - 3) * (2 * d + l) := mul_nonneg (by omega) (by omega)
  have hsum : 7 ≤ 2 * d + l := by omega
  change CorrectedCellsBands.cross e (bp + (if odd then -q else q)) + 2 * (2 * d + l) + 2 <
    CorrectedCellsBands.cross e b
  have hsplit : CorrectedCellsBands.cross e b =
      CorrectedCellsBands.cross e bp + CorrectedCellsBands.cross e bq := by
    simp [b, bp, bq, CorrectedCellsBands.cross]; ring
  cases odd
  · simp only [Bool.false_eq_true, if_false]
    have hgap : CorrectedCellsBands.cross e (bp + q) =
        CorrectedCellsBands.cross e bp + CorrectedCellsBands.cross e q := by
      simp [CorrectedCellsBands.cross]; ring
    nlinarith only [harea, hcross.1, hcross.2, hprod, hsum, hsplit, hgap]
  · simp only [if_true]
    have hgap : CorrectedCellsBands.cross e (bp + -q) =
        CorrectedCellsBands.cross e bp - CorrectedCellsBands.cross e q := by
      simp [CorrectedCellsBands.cross]; ring
    nlinarith only [harea, hcross.1, hcross.2, hprod, hsum, hsplit, hgap]

/-- The physical minus even-register offset relative to the first head. -/
theorem minus_even_head_offset (v : Word) :
    let u := v ++ [Digit.one]
    CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .q1Minus -
        (caseShift v + headCorner v true) =
      if W1Odd u then (2 : ℤ) • vP2 u - vP1 u - vQ1 u
      else vP1 u + (2 : ℤ) • vP2 u + vQ1 u := by
  let u := v ++ [Digit.one]
  have hp := LOppAltZeroBridge.opposite_physical_offset u
  have hphase := ConnectedAltL.W1Odd_snoc_one v
  change CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .q1Minus -
      (caseShift v + headCorner v true) =
    (if W1Odd u then (2 : ℤ) • vP2 u - vP1 u - vQ1 u
      else vP1 u + (2 : ℤ) • vP2 u + vQ1 u)
  rw [hp]
  cases h : W1Odd v <;> apply Prod.ext
  all_goals (simp [caseShift, headCorner, headOff, q0Off, offsetQ0, hphase, h,
    u, vP1, vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step,
    Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]; ring)

/-- The first or second head band avoids the minus even-register copy
whenever its horizontal displacement has the indicated margin. -/
theorem first_head_band_avoids_minus_even (v : Word) (z shift : Site)
    (hz : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (z - caseShift v - headCorner v true - shift))
    (hmargin : let u := v ++ [Digit.one]
      CorrectedCellsBands.cross (vQ1 u) shift + 2 * (parentsAt u).even.den + 2 <
        CorrectedCellsBands.cross (vQ1 u) (vP2 u)) :
    let u := v ++ [Digit.one]
    z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .q1Minus) ∉ evenTile v := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let a := vP1 u
  let b := vP2 u
  let e := vQ1 u
  let H := caseShift v + headCorner v true
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let x := z - H
  let y := z - (P + q0Off u .q1Minus)
  let Δ := if W1Odd u then (2 : ℤ) • b - a - e else a + (2 : ℤ) • b + e
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hp : p = fracOdd v := (WeakStepAssembly.regsAt_parents u).1 v (by rw [hr])
  have hq : q = fracEven v := (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  have hp' : 0 < p.num ∧ p.num < p.den := by
    rw [hp]
    exact SiteHullOdd.curO_pos_lt v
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
  have hx' : Band (q.den, q.num) (p.num - p.den, p.num + p.den) 0 0 (x - shift) := by
    simpa only [hE, hB] using hx
  have hmargin' : CorrectedCellsBands.cross ((q.den, q.num) : Site) shift + 2 * q.den + 2 <
      CorrectedCellsBands.cross ((q.den, q.num) : Site) ((p.num - p.den, p.num + p.den) : Site) := by
    change CorrectedCellsBands.cross e shift + 2 * q.den + 2 <
      CorrectedCellsBands.cross e b at hmargin
    simpa only [hE, hB] using hmargin
  have hΔ : 2 * CorrectedCellsBands.cross e b - 2 ≤ CorrectedCellsBands.cross e Δ := by
    cases h : W1Odd u <;>
      simp [Δ, h, hA, hB, hE, CorrectedCellsBands.cross] <;>
        nlinarith only [hdet.1, hdet.2]
  have hΔ' : 2 * CorrectedCellsBands.cross ((q.den, q.num) : Site)
        ((p.num - p.den, p.num + p.den) : Site) - 2 ≤
      CorrectedCellsBands.cross ((q.den, q.num) : Site) Δ := by
    simpa only [hE, hB] using hΔ
  have hframe : P + q0Off u .q1Minus - H = Δ := minus_even_head_offset v
  have hpos : x = y + Δ := by
    dsimp [x, y]
    rw [← hframe]
    abel
  change y ∉ evenTile v
  intro hy
  have hy' : Band (q.den, q.num) (q.num - q.den, q.num + q.den) 0 0 y := by
    have h := (CorrectedCellsBands.even_band v y).1 hy
    change Band (texV1Even (fracEven v)) (texV2 (fracEven v)) 0 0 y at h
    rw [← hq] at h
    exact h
  exact horizontal_band_separation p.den p.num q.den q.num (by omega) hp'.2 hq'.1 hq'.2
    x y shift Δ hx' hy' hmargin' hΔ' hpos

/-- The first head band has the required horizontal margin at a nonbase
predecessor. -/
theorem first_band_physical_margin (v : Word) (hv : ¬ IsBase v) :
    let u := v ++ [Digit.one]
    CorrectedCellsBands.cross (vQ1 u) 0 + 2 * (parentsAt u).even.den + 2 <
      CorrectedCellsBands.cross (vQ1 u) (vP2 u) := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hp : p = fracOdd v := (WeakStepAssembly.regsAt_parents u).1 v (by rw [hr])
  have hq : q = fracEven v := (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  have hp' : 0 < p.num ∧ p.num < p.den := by
    rw [hp]
    exact SiteHullOdd.curO_pos_lt v
  have hq' : 0 < q.num := by
    rw [hq]
    exact (SiteHullEven.curE_pos_lt v).1
  have hden := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  have hd : 5 ≤ p.den := hden.2.2.2.1
  have hl : 7 ≤ q.den := by rw [hq]; exact hden.2.2.2.2.1
  have h := first_band_horizontal_margin p.den p.num q.den q.num (by omega) hp'.2 hd (by omega) hl
  change CorrectedCellsBands.cross (vQ1 u) 0 + 2 * q.den + 2 <
    CorrectedCellsBands.cross (vQ1 u) (vP2 u)
  simpa [vQ1, vP2, texV1Even, texV2, p, q, CorrectedCellsBands.cross] using h

/-- The translated second head band has the required margin in both
exit phases. -/
theorem second_band_physical_margin (v : Word) (hv : ¬ IsBase v) :
    let u := v ++ [Digit.one]
    let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
    CorrectedCellsBands.cross (vQ1 u) gap + 2 * (parentsAt u).even.den + 2 <
      CorrectedCellsBands.cross (vQ1 u) (vP2 u) := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have hproper : 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den :=
    SiteScope.proper_of_not_base v hv
  have hden := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  have hd' : 2 ≤ p.den := hden.1
  have hl' : 3 ≤ q.den := hden.2.1
  have hd := (parentsAt_valid v).unit_det
  have hdet : -1 ≤ p.den * q.num - p.num * q.den ∧ p.den * q.num - p.num * q.den ≤ 1 := by
    dsimp [Fraction.det] at hd
    rcases hd with h | h <;> constructor <;> nlinarith
  have h := second_band_horizontal_margin p.den p.num q.den q.num
    hproper.1 hproper.2.1 hproper.2.2.1 hproper.2.2.2 hd' hl' hdet (W1Odd v)
  have he' : vP1 v + vQ1 v = ((2 * p.den + q.den, 2 * p.num + q.num) : Site) := by
    apply Prod.ext <;> simp [p, q, vP1, vQ1, texV1Odd, texV1Even]
  have hb' : vP2 v + vQ2 v =
      ((p.num + q.num - p.den - q.den, p.num + q.num + p.den + q.den) : Site) := by
    apply Prod.ext <;> simp [p, q, vP2, vQ2, texV2] <;> ring
  have hg' : vP2 v + (if W1Odd v then -vQ1 v else vQ1 v) =
      ((p.num - p.den, p.num + p.den) : Site) +
        (if W1Odd v then -((q.den, q.num) : Site) else ((q.den, q.num) : Site)) := by
    cases W1Odd v <;> apply Prod.ext <;>
      simp [p, q, vP2, vQ1, texV2, texV1Even]
  have h' : CorrectedCellsBands.cross (vP1 v + vQ1 v)
        (vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)) + 2 * (2 * p.den + q.den) + 2 <
      CorrectedCellsBands.cross (vP1 v + vQ1 v) (vP2 v + vQ2 v) := by
    simpa only [he', hb', hg'] using h
  have axes := AltParentSharedSites.axes_at v true
  have he : vQ1 (v ++ [Digit.one]) = vP1 v + vQ1 v := by
    simpa [CorrectedPlacementFrames.exit] using axes.2.2.1
  have hb : vP2 (v ++ [Digit.one]) = vP2 v + vQ2 v := by
    simpa [CorrectedPlacementFrames.exit] using axes.2.1
  have hl : (parentsAt (v ++ [Digit.one])).even.den = 2 * p.den + q.den := by
    simp [p, q, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine]
  simpa only [he, hb, hl] using h'

/-- The actual first head is disjoint from the minus even-register copy of
the opposite tile in both exit phases. -/
theorem first_head_avoids_minus_even (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed) :
    let u := v ++ [Digit.one]
    z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .q1Minus) ∉ evenTile v := by
  have h := (LOppAltZeroFirstHeadBands.first_head_band_iff D hB f v hv hg z).1 hH
  rcases h with hfirst | hsecond
  · apply first_head_band_avoids_minus_even v z 0
    · simpa using hfirst
    · exact first_band_physical_margin v hv
  · apply first_head_band_avoids_minus_even v z
      (vP2 v + (if W1Odd v then -vQ1 v else vQ1 v))
    · exact hsecond
    · exact second_band_physical_margin v hv

/-- The first-head overlap with the opposite even tile lies in the
second odd-register pair or the selected even-register copy. -/
theorem first_head_opposite_three_copies (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed)
    (hP : let u := v ++ [Digit.one]
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DMinus) ∈ oddTile v ∨
      z - (P + q0Off u .p1DMinus + vP2 u) ∈ oddTile v ∨
      z - (P + q0Off u .q1Plus) ∈ evenTile v := by
  have hc := LOppAltZeroFirstHeadSeparation.first_head_opposite_four_copies D hB f v hv hg z hH hP
  have hno := first_head_avoids_minus_even D hB f v hv hg z hH
  rcases hc with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact (hno h).elim

/-- The four-copy reduction, with the minus even copy removed, for the
actual placed first head and opposite entry. -/
theorem physical_first_head_opposite_three_copies (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 0
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    ∀ z ∈ H.placed, z ∈ P.placed →
      z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus) ∈ oddTile v ∨
      z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus + vP2 u) ∈ oddTile v ∨
      z - (CorrectedLQ.offQ w false + q0Off u .q1Plus) ∈ evenTile v := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  have hulen : u.length < w.length := by simp [w]
  have hu : (f u).tEven.dom = evenTile u := CorrectedLQFam.tEven_dom D hS f u (hg u hulen).1
  change ∀ z ∈ (CorrectedHeadHeights.head D f u true true 0).placed, z ∈ P.placed →
    z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus) ∈ oddTile v ∨
    z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus + vP2 u) ∈ oddTile v ∨
    z - (CorrectedLQ.offQ w false + q0Off u .q1Plus) ∈ evenTile v
  intro z hzH hzP
  have hp := JointRot.mem_placed.mp hzP
  change z - CorrectedLQ.offQ w false ∈ (f u).tEven.dom at hp
  rw [hu] at hp
  exact first_head_opposite_three_copies D hB f v hv hg z hzH hp

end FLatticePaper.Tiles.LOppAltZeroFirstHeadMinusEven
