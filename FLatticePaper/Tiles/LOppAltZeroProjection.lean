import FLatticePaper.Tiles.LOppAltZeroBridge

/-! # Transverse projections of determinant bands

The determinant bands project to explicit intervals in any transverse
direction. These bounds retain the parity-dependent allowances. -/

namespace FLatticePaper.Tiles.LOppAltZeroProjection

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction SurgicalWeak CorrectedCellsBands

/-- The determinant projection identity holds without a nondegeneracy
assumption on the two band axes. -/
theorem cross_projection (a t b z : Site) :
    CorrectedCellsBands.cross a t * CorrectedCellsBands.cross z b =
      CorrectedCellsBands.cross a b * CorrectedCellsBands.cross z t +
        CorrectedCellsBands.cross t b * CorrectedCellsBands.cross a z := by
  simp only [CorrectedCellsBands.cross]
  ring

/-- Multiplication maps an interval into the interval between its endpoint
products, for either sign of the multiplier. -/
theorem mul_interval_bounds (c x l h : ℤ) (hl : l ≤ x) (hh : x ≤ h) :
    min (c * l) (c * h) ≤ c * x ∧ c * x ≤ max (c * l) (c * h) := by
  rcases le_total 0 c with hc | hc
  · have hcl : c * l ≤ c * x := mul_le_mul_of_nonneg_left hl hc
    have hch : c * x ≤ c * h := mul_le_mul_of_nonneg_left hh hc
    exact ⟨le_trans (min_le_left _ _) hcl, le_trans hch (le_max_right _ _)⟩
  · have hch : c * h ≤ c * x := mul_le_mul_of_nonpos_left hh hc
    have hcl : c * x ≤ c * l := mul_le_mul_of_nonpos_left hl hc
    exact ⟨le_trans (min_le_right _ _) hch, le_trans hcl (le_max_left _ _)⟩

/-- The lower endpoint of the projected determinant-band box, multiplied
by the determinant of its axes. -/
def projectionLower (a t b : Site) (o : Bool) : ℤ :=
  let k := allowances a t o
  min (CorrectedCellsBands.cross a b * k.2.2.1)
      (CorrectedCellsBands.cross a b * k.2.2.2) +
    min (CorrectedCellsBands.cross t b * k.1)
      (CorrectedCellsBands.cross t b * k.2.1)

/-- The upper endpoint of the projected determinant-band box, multiplied
by the determinant of its axes. -/
def projectionUpper (a t b : Site) (o : Bool) : ℤ :=
  let k := allowances a t o
  max (CorrectedCellsBands.cross a b * k.2.2.1)
      (CorrectedCellsBands.cross a b * k.2.2.2) +
    max (CorrectedCellsBands.cross t b * k.1)
      (CorrectedCellsBands.cross t b * k.2.1)

/-- Each band site lies in the explicit transverse projection interval for
its site parity. No sign assumptions on the projection coefficients are
needed. -/
theorem band_projection_bounds (a t b z : Site) (hz : Band a t 0 0 z) :
    projectionLower a t b (CorrectedCellsBands.oddSite z) ≤
        CorrectedCellsBands.cross a t * CorrectedCellsBands.cross z b ∧
      CorrectedCellsBands.cross a t * CorrectedCellsBands.cross z b ≤
        projectionUpper a t b (CorrectedCellsBands.oddSite z) := by
  have hh : (allowances a t (CorrectedCellsBands.oddSite z)).1 ≤ CorrectedCellsBands.cross a z ∧
      CorrectedCellsBands.cross a z ≤ (allowances a t (CorrectedCellsBands.oddSite z)).2.1 ∧
      (allowances a t (CorrectedCellsBands.oddSite z)).2.2.1 ≤ CorrectedCellsBands.cross z t ∧
      CorrectedCellsBands.cross z t ≤ (allowances a t (CorrectedCellsBands.oddSite z)).2.2.2 := by
    simpa only [Band, Nat.cast_zero, zero_mul, add_zero] using hz
  obtain ⟨hlH, hhH, hlV, hhV⟩ := hh
  have hv := mul_interval_bounds (CorrectedCellsBands.cross a b) (CorrectedCellsBands.cross z t)
    (allowances a t (CorrectedCellsBands.oddSite z)).2.2.1
    (allowances a t (CorrectedCellsBands.oddSite z)).2.2.2 hlV hhV
  have hh' := mul_interval_bounds (CorrectedCellsBands.cross t b) (CorrectedCellsBands.cross a z)
    (allowances a t (CorrectedCellsBands.oddSite z)).1
    (allowances a t (CorrectedCellsBands.oddSite z)).2.1 hlH hhH
  have hid := cross_projection a t b z
  dsimp [projectionLower, projectionUpper]
  constructor <;> linarith only [hv.1, hv.2, hh'.1, hh'.2, hid]

/-- The determinant of the even tile axes is positive. -/
theorem even_axes_cross_pos (w : Word) :
    0 < CorrectedCellsBands.cross (texV1Even (fracEven w)) (texV2 (fracEven w)) := by
  have hn := SiteHullEven.curE_pos_lt w
  change 0 < (fracEven w).num ∧ (fracEven w).num < (fracEven w).den at hn
  simp only [CorrectedCellsBands.cross, texV1Even, texV2]
  have hdiff : 0 < ((fracEven w).den - (fracEven w).num) *
      ((fracEven w).den + (fracEven w).num) := by
    apply mul_pos <;> omega
  have hprod : 0 < (fracEven w).den * (fracEven w).num :=
    mul_pos (lt_trans hn.1 hn.2) hn.1
  nlinarith only [hdiff, hprod]

/-- Every standard even tile has the certified transverse projection bounds
of its determinant band. -/
theorem even_tile_projection_bounds (w : Word) (b z : Site) (hz : z ∈ evenTile w) :
    projectionLower (texV1Even (fracEven w)) (texV2 (fracEven w)) b
        (CorrectedCellsBands.oddSite z) ≤
      CorrectedCellsBands.cross (texV1Even (fracEven w)) (texV2 (fracEven w)) *
        CorrectedCellsBands.cross z b ∧
    CorrectedCellsBands.cross (texV1Even (fracEven w)) (texV2 (fracEven w)) *
        CorrectedCellsBands.cross z b ≤
      projectionUpper (texV1Even (fracEven w)) (texV2 (fracEven w)) b
        (CorrectedCellsBands.oddSite z) := by
  apply band_projection_bounds
  exact (CorrectedCellsBands.even_band w z).1 hz

/-- A strict gap between two scaled projection intervals separates the
corresponding unscaled values. -/
theorem strict_of_scaled_bounds (c₀ c₁ x y upper lower shift : ℤ)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hx : c₀ * x ≤ upper) (hy : lower ≤ c₁ * y)
    (hgap : c₁ * upper < c₀ * (c₁ * shift + lower)) :
    x < shift + y := by
  have hx' := mul_le_mul_of_nonneg_left hx hc₁.le
  have hy' := mul_le_mul_of_nonneg_left hy hc₀.le
  have hc : 0 < c₀ * c₁ := mul_pos hc₀ hc₁
  by_contra h
  have hnon : 0 ≤ x - (shift + y) := by omega
  have hprod : 0 ≤ (c₀ * c₁) * (x - (shift + y)) := mul_nonneg hc.le hnon
  nlinarith only [hx', hy', hgap, hprod]

/-- The Farey transverse coordinate identity in integer coordinates. -/
theorem farey_projection (n m k l : ℤ) (z : Site) :
    l * CorrectedCellsBands.cross z ((n - m, n + m) : Site) =
      m * CorrectedCellsBands.cross z ((k - l, k + l) : Site) +
        (l * n - k * m) * (z.1 - z.2) := by
  simp only [CorrectedCellsBands.cross]
  ring

/-- The transverse axes have determinant twice the signed Farey
neighbour difference. -/
theorem farey_transverse_cross (n m k l : ℤ) :
    CorrectedCellsBands.cross ((k - l, k + l) : Site) ((n - m, n + m) : Site) =
      -2 * (l * n - k * m) := by
  simp only [CorrectedCellsBands.cross]
  ring

/-- The positive determinant of the axes of a standard even tile. -/
def evenArea (w : Word) : ℤ :=
  CorrectedCellsBands.cross (texV1Even (fracEven w)) (texV2 (fracEven w))

/-- The lower scaled transverse projection of an even-tile band. -/
def evenLower (w : Word) (b : Site) (o : Bool) : ℤ :=
  projectionLower (texV1Even (fracEven w)) (texV2 (fracEven w)) b o

/-- The upper scaled transverse projection of an even-tile band. -/
def evenUpper (w : Word) (b : Site) (o : Bool) : ℤ :=
  projectionUpper (texV1Even (fracEven w)) (texV2 (fracEven w)) b o

/-- Positivity for the scaled interval of an even tile. -/
theorem evenArea_pos (w : Word) : 0 < evenArea w := even_axes_cross_pos w

/-- A four-parity gap between the band-box projections yields the exact
physical bridge separation. -/
theorem bridge_disjoint_of_projection_gaps (v : Word)
    (hgap : let u := v ++ [Digit.one]
      let t := vP2 u
      let f := CorrectedCellsBands.cross (vP1 u) t
      if W1Odd u then
        ∀ ob oq : Bool,
          evenArea v * evenUpper u t oq <
            evenArea u * (evenArea v * (2 * f) + evenLower v t ob)
      else
        ∀ ob oq : Bool,
          evenArea u * evenUpper v t ob <
            evenArea v * (evenArea u * f + evenLower u t oq)) :
    let u := v ++ [Digit.one]
    ∀ z : Site,
      z - (CorrectedHeadColumn.evenOff u true true + TileHalfTurnL.eBridgePos u true) ∈ evenTile v →
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u → False := by
  let u := v ++ [Digit.one]
  apply LOppAltZeroBridge.disjoint_of_transverse_inequalities v
  dsimp only at hgap ⊢
  cases hw : W1Odd (v ++ [Digit.one])
  · simp only [hw, Bool.false_eq_true, if_false] at hgap ⊢
    intro b hb q hq
    have hb' := even_tile_projection_bounds v (vP2 u) b hb
    have hq' := even_tile_projection_bounds u (vP2 u) q hq
    have hi := strict_of_scaled_bounds (evenArea v) (evenArea u)
      (CorrectedCellsBands.cross b (vP2 u)) (CorrectedCellsBands.cross q (vP2 u))
      (evenUpper v (vP2 u) (CorrectedCellsBands.oddSite b))
      (evenLower u (vP2 u) (CorrectedCellsBands.oddSite q))
      (CorrectedCellsBands.cross (vP1 u) (vP2 u))
      (evenArea_pos v) (evenArea_pos u) hb'.2 hq'.1
      (hgap (CorrectedCellsBands.oddSite b) (CorrectedCellsBands.oddSite q))
    have he : CorrectedCellsBands.cross (vP1 u + q) (vP2 u) =
        CorrectedCellsBands.cross (vP1 u) (vP2 u) + CorrectedCellsBands.cross q (vP2 u) := by
      simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
      ring
    rwa [he]
  · simp only [hw, if_true] at hgap ⊢
    intro b hb q hq
    have hb' := even_tile_projection_bounds v (vP2 u) b hb
    have hq' := even_tile_projection_bounds u (vP2 u) q hq
    have hi := strict_of_scaled_bounds (evenArea u) (evenArea v)
      (CorrectedCellsBands.cross q (vP2 u)) (CorrectedCellsBands.cross b (vP2 u))
      (evenUpper u (vP2 u) (CorrectedCellsBands.oddSite q))
      (evenLower v (vP2 u) (CorrectedCellsBands.oddSite b))
      (2 * CorrectedCellsBands.cross (vP1 u) (vP2 u))
      (evenArea_pos u) (evenArea_pos v) hq'.2 hb'.1
      (hgap (CorrectedCellsBands.oddSite b) (CorrectedCellsBands.oddSite q))
    have he : CorrectedCellsBands.cross (vP1 u + vP1 u + b) (vP2 u) =
        2 * CorrectedCellsBands.cross (vP1 u) (vP2 u) + CorrectedCellsBands.cross b (vP2 u) := by
      simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
      ring
    rwa [he]

/-- The predecessor and current even fractions are both Farey neighbours
of the odd parent, with the sign determined by the current phase. -/
theorem even_register_farey_sign (v : Word) :
    let u := v ++ [Digit.one]
    let p := (parentsAt u).odd
    let d : ℤ := if W1Odd u then 1 else -1
    (fracEven v).den * p.num - (fracEven v).num * p.den = d ∧
      (fracEven u).den * p.num - (fracEven u).num * p.den = d := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  have hreg : (regsAt u).2 = some v := by
    simpa [u] using congrArg Prod.snd (ConnectedAltL.regs_snoc_one v)
  have hq : (parentsAt u).even = fracEven v :=
    (WeakStepAssembly.regsAt_parents u).2 v hreg
  have hbase : p.num * (parentsAt u).even.den - (parentsAt u).even.num * p.den =
      if W1Odd u then 1 else -1 := by
    have hd := AltParentSharedSites.phase_at u
    cases h : W1Odd u <;> simp [h, Fraction.det] at hd ⊢ <;> linarith
  constructor
  · rw [← hq]
    nlinarith only [hbase]
  · dsimp only [fracEven, Parents.current, Parents.combine]
    nlinarith only [hbase]

end FLatticePaper.Tiles.LOppAltZeroProjection
