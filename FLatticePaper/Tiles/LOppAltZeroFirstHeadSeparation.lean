import FLatticePaper.Tiles.LOppAltZeroFirstHeadBands
import FLatticePaper.Tiles.LOppAltZeroExitOneCover

/-! # Separation at the first exit-one head

The first alternate band in the even exit phase avoids both copies of the
first doubled odd register of the opposite standard tile. -/

namespace FLatticePaper.Tiles.LOppAltZeroFirstHeadSeparation

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction SurgicalWeak SurgicalDict
open CorrectedHeadColumn CorrectedCellsBands AltParentSharedSites LOppAltZeroRowOne

set_option maxHeartbeats 400000 in
/-- Two transverse translates of an odd band lie beyond the first
alternate band when the even denominator is at least five. -/
theorem first_band_transverse_separation (d n f g : ℤ)
    (hn : 1 ≤ n) (hnd : n < d) (hf : 5 ≤ f) (hg : 0 ≤ g)
    (x y : Site) (extra : Bool)
    (hx : Band (f, g) (n - d, n + d) 0 0 x)
    (hy : Band (2 * d, 2 * n) (n - d, n + d) 0 0 y)
    (hpos : x = y + (2 : ℤ) • ((f, g) : Site) +
      (if extra then ((n - d, n + d) : Site) else 0)) : False := by
  let a : Site := (f, g)
  let b : Site := (n - d, n + d)
  let F := CorrectedCellsBands.cross a b
  change Band a b 0 0 x at hx
  have hx' : CorrectedCellsBands.cross x b ≤ F + 3 * d := by
    have h := hx.2.2.2
    cases ho : CorrectedCellsBands.oddSite x <;>
      simp [allowances, probe, CorrectedCellsBands.cross,
        mulI, ho, a, b, F] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hy' : -d ≤ CorrectedCellsBands.cross y b := by
    have h := hy.2.2.1
    cases ho : CorrectedCellsBands.oddSite y <;>
      simp [allowances, probe, CorrectedCellsBands.cross,
        mulI, ho, b] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hF : 4 * d < F := by
    have hp : 0 ≤ (f - 5) * d := mul_nonneg (by omega) (by omega)
    have hq : 0 ≤ g * (d - n) := mul_nonneg hg (by omega)
    have hr : 0 ≤ f * n := mul_nonneg (by omega) (by omega)
    dsimp [F, a, b, CorrectedCellsBands.cross]
    nlinarith only [hp, hq, hr, hn, hnd]
  have heq : CorrectedCellsBands.cross x b = CorrectedCellsBands.cross y b + 2 * F := by
    rw [hpos]
    cases extra <;>
      simp [a, b, F, CorrectedCellsBands.cross] <;> ring
  linarith only [hx', hy', hF, heq]

/-- In the even exit phase, the first alternate band of the physical
first head avoids the two copies of the first doubled odd register. -/
theorem first_band_even_phase_avoids_first_odd (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = false) (z : Site)
    (hz : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (z - caseShift v - headCorner v true)) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DPlus) ∉ oddTile v ∧
      z - (P + q0Off u .p1DPlus + vP2 u) ∉ oddTile v := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let a := vP1 u
  let b := vP2 u
  let e := vQ1 u
  let H := caseShift v + headCorner v true
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let x := z - H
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
  have hf : 5 ≤ q.den := by
    rw [hq]
    have h := hden.2.2.2.2.1
    omega
  have hvo : W1Odd v = true := by
    have h := ConnectedAltL.W1Odd_snoc_one v
    rw [hphase] at h
    cases hvp : W1Odd v with
    | false => simp only [hvp, Bool.not_false, Bool.false_eq_true] at h
    | true => rfl
  have axes := AltParentSharedSites.axes_at v true
  have ha : a = vP1 v + vQ1 v + vQ1 v := by
    simpa [a, u, CorrectedPlacementFrames.exit] using axes.1
  have hb : b = vP2 v + vQ2 v := by
    simpa [b, u, CorrectedPlacementFrames.exit] using axes.2.1
  have he : e = vP1 v + vQ1 v := by
    simpa [e, u, CorrectedPlacementFrames.exit] using axes.2.2.1
  have hH : H = a + b - e := by
    simp [H, caseShift, headCorner, headOff, hvo, ha, hb, he]
    abel
  have hu : W1Odd u = false := hphase
  have hP : P = a + b := by
    simpa [P, a, b, hu] using LOppAltZeroBridge.opposite_physical_offset u
  have hQ : q0Off u .p1DPlus = e := by
    simp [q0Off, offsetQ0, hu, e]
  have hframe0 : P + q0Off u .p1DPlus - H = e + e := by
    rw [hP, hQ, hH]
    abel
  have hframe1 : P + q0Off u .p1DPlus + b - H = e + e + b := by
    rw [hP, hQ, hH]
    abel
  have hx : Band e b 0 0 x := by
    have hz' : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 x := by
      have hcoord : z - caseShift v - headCorner v true = x := by dsimp [x, H]; abel
      rwa [← hcoord]
    simpa only [he, hb] using hz'
  have hB : b = ((p.num - p.den, p.num + p.den) : Site) := by rfl
  have hE : e = ((q.den, q.num) : Site) := by rfl
  have hx' : Band (q.den, q.num) (p.num - p.den, p.num + p.den) 0 0 x := by
    simpa only [hE, hB] using hx
  constructor
  · intro hy
    let y := z - (P + q0Off u .p1DPlus)
    have hy' : Band (2 * p.den, 2 * p.num) (p.num - p.den, p.num + p.den) 0 0 y := by
      have h := (CorrectedCellsBands.odd_band v y).1 hy
      change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 y at h
      rw [← hp] at h
      exact h
    have hpos : x = y + (2 : ℤ) • e := by
      simp only [two_smul]
      dsimp [x, y]
      rw [← hframe0]
      abel
    apply first_band_transverse_separation p.den p.num q.den q.num (by omega) hp'.2 hf
      (by omega) x y false hx' hy'
    simpa only [hE, Bool.false_eq_true, if_false, add_zero] using hpos
  · intro hy
    let y := z - (P + q0Off u .p1DPlus + b)
    have hy' : Band (2 * p.den, 2 * p.num) (p.num - p.den, p.num + p.den) 0 0 y := by
      have h := (CorrectedCellsBands.odd_band v y).1 hy
      change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 y at h
      rw [← hp] at h
      exact h
    have hpos : x = y + (2 : ℤ) • e + b := by
      have hc : x = y + (P + q0Off u .p1DPlus + b - H) := by dsimp [x, y]; abel
      rw [hframe1] at hc
      simpa only [two_smul, add_assoc] using hc
    apply first_band_transverse_separation p.den p.num q.den q.num (by omega) hp'.2 hf
      (by omega) x y true hx' hy'
    simpa only [hE, hB, if_true] using hpos

/-- An intersection of the first head with the first doubled odd
register, in the even exit phase, must lie in the second alternate band. -/
theorem first_head_first_odd_forces_second_band (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hphase : W1Odd (v ++ [Digit.one]) = false) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := vP1 v + vQ1 v
    let b := vP2 v + vQ2 v
    let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
    (z - (P + q0Off u .p1DPlus) ∈ oddTile v ∨
      z - (P + q0Off u .p1DPlus + vP2 u) ∈ oddTile v) →
    Band a b 0 0 (z - caseShift v - headCorner v true - gap) := by
  dsimp only
  intro ho
  have h := (LOppAltZeroFirstHeadBands.first_head_band_iff D hB f v hv hg z).1 hH
  rcases h with hfirst | hsecond
  · have hsep := first_band_even_phase_avoids_first_odd v hv hphase z hfirst
    rcases ho with h₀ | h₁
    · exact False.elim (hsep.1 h₀)
    · exact False.elim (hsep.2 h₁)
  · exact hsecond

/-- Translating the alternate band in a nonpositive transverse direction
preserves its separation from the two odd-register copies. -/
theorem shifted_band_transverse_separation (d n f g : ℤ)
    (hn : 1 ≤ n) (hnd : n < d) (hf : 5 ≤ f) (hg : 0 ≤ g)
    (x y shift : Site) (extra : Bool)
    (hx : Band (f, g) (n - d, n + d) 0 0 (x - shift))
    (hs : CorrectedCellsBands.cross shift ((n - d, n + d) : Site) ≤ 0)
    (hy : Band (2 * d, 2 * n) (n - d, n + d) 0 0 y)
    (hpos : x = y + (2 : ℤ) • ((f, g) : Site) +
      (if extra then ((n - d, n + d) : Site) else 0)) : False := by
  let a : Site := (f, g)
  let b : Site := (n - d, n + d)
  let F := CorrectedCellsBands.cross a b
  change Band a b 0 0 (x - shift) at hx
  have hx₀ : CorrectedCellsBands.cross (x - shift) b ≤ F + 3 * d := by
    have h := hx.2.2.2
    cases ho : CorrectedCellsBands.oddSite (x - shift) <;>
      simp [allowances, probe, CorrectedCellsBands.cross,
        mulI, ho, a, b, F] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hx' : CorrectedCellsBands.cross x b ≤ F + 3 * d := by
    have e : CorrectedCellsBands.cross (x - shift) b =
        CorrectedCellsBands.cross x b - CorrectedCellsBands.cross shift b := by
      simp [CorrectedCellsBands.cross]; ring
    change CorrectedCellsBands.cross shift b ≤ 0 at hs
    linarith
  have hy' : -d ≤ CorrectedCellsBands.cross y b := by
    have h := hy.2.2.1
    cases ho : CorrectedCellsBands.oddSite y <;>
      simp [allowances, probe, CorrectedCellsBands.cross,
        mulI, ho, b] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hF : 4 * d < F := by
    have hp : 0 ≤ (f - 5) * d := mul_nonneg (by omega) (by omega)
    have hq : 0 ≤ g * (d - n) := mul_nonneg hg (by omega)
    have hr : 0 ≤ f * n := mul_nonneg (by omega) (by omega)
    dsimp [F, a, b, CorrectedCellsBands.cross]
    nlinarith only [hp, hq, hr, hn, hnd]
  have heq : CorrectedCellsBands.cross x b = CorrectedCellsBands.cross y b + 2 * F := by
    rw [hpos]
    cases extra <;>
      simp [a, b, F, CorrectedCellsBands.cross] <;> ring
  linarith only [hx', hy', hF, heq]

/-- The second alternate band has nonpositive transverse displacement
in the even exit phase. -/
theorem second_band_even_phase_transverse (v : Word) (hv : ¬ IsBase v)
    (_hphase : W1Odd (v ++ [Digit.one]) = false) :
    CorrectedCellsBands.cross (vP2 v - vQ1 v) (vP2 (v ++ [Digit.one])) ≤ 0 := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  obtain ⟨hp₀, hp₁, hq₀, hq₁⟩ := SiteScope.proper_of_not_base v hv
  have hgap : 0 ≤ p.den + q.den - p.num - q.num := by
    dsimp only [p, q]
    omega
  have h₁ := mul_nonneg (show 0 ≤ q.den + q.num by dsimp only [q]; omega) hgap
  have h₂ := mul_nonneg (show 0 ≤ q.num by exact hq₀.le)
    (show 0 ≤ p.den + q.den by dsimp only [p, q]; omega)
  simp only [vP2, vQ1, parentsAt_append_singleton, Parents.step, Parents.current,
    Parents.combine, texV2, texV1Even, CorrectedCellsBands.cross,
    Prod.fst_sub, Prod.snd_sub, one_mul]
  change (p.num - p.den - q.den) * (p.num + q.num + (p.den + q.den)) -
    (p.num + p.den - q.num) * (p.num + q.num - (p.den + q.den)) ≤ 0
  nlinarith only [h₁, h₂]

/-- The second alternate band also avoids both copies of the first odd
register in the even exit phase. -/
theorem second_band_even_phase_avoids_first_odd (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = false) (z : Site)
    (hz : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (z - caseShift v - headCorner v true - (vP2 v - vQ1 v))) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DPlus) ∉ oddTile v ∧
      z - (P + q0Off u .p1DPlus + vP2 u) ∉ oddTile v := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let a := vP1 u
  let b := vP2 u
  let e := vQ1 u
  let H := caseShift v + headCorner v true
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let x := z - H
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
  have hf : 5 ≤ q.den := by
    rw [hq]
    have h := hden.2.2.2.2.1
    omega
  have hvo : W1Odd v = true := by
    have h := ConnectedAltL.W1Odd_snoc_one v
    rw [hphase] at h
    cases hvp : W1Odd v with
    | false => simp only [hvp, Bool.not_false, Bool.false_eq_true] at h
    | true => rfl
  have axes := AltParentSharedSites.axes_at v true
  have ha : a = vP1 v + vQ1 v + vQ1 v := by
    simpa [a, u, CorrectedPlacementFrames.exit] using axes.1
  have hb : b = vP2 v + vQ2 v := by
    simpa [b, u, CorrectedPlacementFrames.exit] using axes.2.1
  have he : e = vP1 v + vQ1 v := by
    simpa [e, u, CorrectedPlacementFrames.exit] using axes.2.2.1
  have hH : H = a + b - e := by
    simp [H, caseShift, headCorner, headOff, hvo, ha, hb, he]
    abel
  have hu : W1Odd u = false := hphase
  have hP : P = a + b := by
    simpa [P, a, b, hu] using LOppAltZeroBridge.opposite_physical_offset u
  have hQ : q0Off u .p1DPlus = e := by
    simp [q0Off, offsetQ0, hu, e]
  have hframe0 : P + q0Off u .p1DPlus - H = e + e := by
    rw [hP, hQ, hH]
    abel
  have hframe1 : P + q0Off u .p1DPlus + b - H = e + e + b := by
    rw [hP, hQ, hH]
    abel
  have hx : Band e b 0 0 (x - (vP2 v - vQ1 v)) := by
    have hz' : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
        (x - (vP2 v - vQ1 v)) := by
      have hcoord : z - caseShift v - headCorner v true = x := by dsimp [x, H]; abel
      rwa [← hcoord]
    simpa only [he, hb] using hz'
  have hB : b = ((p.num - p.den, p.num + p.den) : Site) := by rfl
  have hE : e = ((q.den, q.num) : Site) := by rfl
  have hx' : Band (q.den, q.num) (p.num - p.den, p.num + p.den) 0 0
      (x - (vP2 v - vQ1 v)) := by
    simpa only [hE, hB] using hx
  have hs : CorrectedCellsBands.cross (vP2 v - vQ1 v)
      ((p.num - p.den, p.num + p.den) : Site) ≤ 0 := by
    rw [← hB]
    exact second_band_even_phase_transverse v hv hphase
  constructor
  · intro hy
    let y := z - (P + q0Off u .p1DPlus)
    have hy' : Band (2 * p.den, 2 * p.num) (p.num - p.den, p.num + p.den) 0 0 y := by
      have h := (CorrectedCellsBands.odd_band v y).1 hy
      change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 y at h
      rw [← hp] at h
      exact h
    have hpos : x = y + (2 : ℤ) • e := by
      simp only [two_smul]
      dsimp [x, y]
      rw [← hframe0]
      abel
    apply shifted_band_transverse_separation p.den p.num q.den q.num (by omega) hp'.2 hf
      (by omega) x y (vP2 v - vQ1 v) false hx' hs hy'
    simpa only [hE, Bool.false_eq_true, if_false, add_zero] using hpos
  · intro hy
    let y := z - (P + q0Off u .p1DPlus + b)
    have hy' : Band (2 * p.den, 2 * p.num) (p.num - p.den, p.num + p.den) 0 0 y := by
      have h := (CorrectedCellsBands.odd_band v y).1 hy
      change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 y at h
      rw [← hp] at h
      exact h
    have hpos : x = y + (2 : ℤ) • e + b := by
      have hc : x = y + (P + q0Off u .p1DPlus + b - H) := by dsimp [x, y]; abel
      rw [hframe1] at hc
      simpa only [two_smul, add_assoc] using hc
    apply shifted_band_transverse_separation p.den p.num q.den q.num (by omega) hp'.2 hf
      (by omega) x y (vP2 v - vQ1 v) true hx' hs hy'
    simpa only [hE, hB, if_true] using hpos

/-- In the even exit phase the actual first head avoids both copies of
the first doubled odd register of the opposite standard tile. -/
theorem first_head_even_phase_avoids_first_odd (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hphase : W1Odd (v ++ [Digit.one]) = false) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DPlus) ∉ oddTile v ∧
      z - (P + q0Off u .p1DPlus + vP2 u) ∉ oddTile v := by
  have h := (LOppAltZeroFirstHeadBands.first_head_band_iff D hB f v hv hg z).1 hH
  rcases h with hfirst | hsecond
  · exact first_band_even_phase_avoids_first_odd v hv hphase z hfirst
  · have hvo : W1Odd v = true := by
      have hp := ConnectedAltL.W1Odd_snoc_one v
      rw [hphase] at hp
      cases hvp : W1Odd v with
      | false => simp only [hvp, Bool.not_false, Bool.false_eq_true] at hp
      | true => rfl
    have hsecond' : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
        (z - caseShift v - headCorner v true - (vP2 v - vQ1 v)) := by
      simpa [hvo, sub_eq_add_neg] using hsecond
    exact second_band_even_phase_avoids_first_odd v hv hphase z hsecond'

/-- In the opposite phase, a nonnegative transverse displacement keeps
the alternate band beyond both first odd-register copies. -/
theorem reflected_band_transverse_separation (d n f g : ℤ)
    (hn : 1 ≤ n) (hnd : n < d) (hf : 5 ≤ f) (hg : 0 ≤ g)
    (x y shift : Site) (extra : Bool)
    (hx : Band (f, g) (n - d, n + d) 0 0 (x - shift))
    (hs : 0 ≤ CorrectedCellsBands.cross shift ((n - d, n + d) : Site))
    (hy : Band (2 * d, 2 * n) (n - d, n + d) 0 0 y)
    (hpos : x = y - ((2 * d, 2 * n) : Site) - ((f, g) : Site) +
      (if extra then ((n - d, n + d) : Site) else 0)) : False := by
  let a : Site := (f, g)
  let c : Site := (2 * d, 2 * n)
  let b : Site := (n - d, n + d)
  let F := CorrectedCellsBands.cross a b
  change Band a b 0 0 (x - shift) at hx
  change Band c b 0 0 y at hy
  have hx₀ : -d ≤ CorrectedCellsBands.cross (x - shift) b := by
    have h := hx.2.2.1
    cases ho : CorrectedCellsBands.oddSite (x - shift) <;>
      simp [allowances, probe, CorrectedCellsBands.cross,
        mulI, ho, b] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hx' : -d ≤ CorrectedCellsBands.cross x b := by
    have e : CorrectedCellsBands.cross (x - shift) b =
        CorrectedCellsBands.cross x b - CorrectedCellsBands.cross shift b := by
      simp [CorrectedCellsBands.cross]; ring
    change 0 ≤ CorrectedCellsBands.cross shift b at hs
    linarith
  have hy' : CorrectedCellsBands.cross y b ≤ CorrectedCellsBands.cross c b + 3 * d := by
    have h := hy.2.2.2
    cases ho : CorrectedCellsBands.oddSite y <;>
      simp [allowances, probe, CorrectedCellsBands.cross,
        mulI, ho, c, b] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hF : 4 * d < F := by
    have hp : 0 ≤ (f - 5) * d := mul_nonneg (by omega) (by omega)
    have hq : 0 ≤ g * (d - n) := mul_nonneg hg (by omega)
    have hr : 0 ≤ f * n := mul_nonneg (by omega) (by omega)
    dsimp [F, a, b, CorrectedCellsBands.cross]
    nlinarith only [hp, hq, hr, hn, hnd]
  have heq : CorrectedCellsBands.cross x b = CorrectedCellsBands.cross y b -
      CorrectedCellsBands.cross c b - F := by
    rw [hpos]
    cases extra <;>
      simp [a, b, c, F, CorrectedCellsBands.cross] <;> ring
  linarith only [hx', hy', hF, heq]

/-- In the odd exit phase the second alternate band has nonnegative
transverse displacement. -/
theorem second_band_odd_phase_transverse (v : Word) (hv : ¬ IsBase v)
    (_hphase : W1Odd (v ++ [Digit.one]) = true) :
    0 ≤ CorrectedCellsBands.cross (vP2 v + vQ1 v) (vP2 (v ++ [Digit.one])) := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  obtain ⟨hp₀, hp₁, hq₀, hq₁⟩ := SiteScope.proper_of_not_base v hv
  have h₁ := mul_nonneg (show 0 ≤ q.den - q.num by exact sub_nonneg.mpr hq₁.le)
    (show 0 ≤ p.den + q.den + p.num + q.num by dsimp only [p, q]; omega)
  have h₂ := mul_nonneg (show 0 ≤ q.den by dsimp only [q]; omega)
    (show 0 ≤ p.num + q.num by dsimp only [p, q]; omega)
  simp only [vP2, vQ1, parentsAt_append_singleton, Parents.step, Parents.current,
    Parents.combine, texV2, texV1Even, CorrectedCellsBands.cross,
    Prod.fst_add, Prod.snd_add, one_mul]
  change 0 ≤ (p.num - p.den + q.den) * (p.num + q.num + (p.den + q.den)) -
    (p.num + p.den + q.num) * (p.num + q.num - (p.den + q.den))
  nlinarith only [h₁, h₂]

/-- In the odd exit phase any alternate band with nonnegative transverse
displacement avoids both copies of the first doubled odd register. -/
theorem odd_phase_shifted_band_avoids_first_odd (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = true) (z shift : Site)
    (hs : 0 ≤ CorrectedCellsBands.cross shift (vP2 (v ++ [Digit.one])))
    (hz : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (z - caseShift v - headCorner v true - shift)) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DPlus) ∉ oddTile v ∧
      z - (P + q0Off u .p1DPlus + vP2 u) ∉ oddTile v := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let a := vP1 u
  let b := vP2 u
  let e := vQ1 u
  let H := caseShift v + headCorner v true
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let x := z - H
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
  have hf : 5 ≤ q.den := by
    rw [hq]
    have h := hden.2.2.2.2.1
    omega
  have hvo : W1Odd v = false := by
    have h := ConnectedAltL.W1Odd_snoc_one v
    rw [hphase] at h
    cases hvp : W1Odd v with
    | false => rfl
    | true => simp only [hvp, Bool.not_true, Bool.true_eq_false] at h
  have axes := AltParentSharedSites.axes_at v true
  have hb : b = vP2 v + vQ2 v := by
    simpa [b, u, CorrectedPlacementFrames.exit] using axes.2.1
  have he : e = vP1 v + vQ1 v := by
    simpa [e, u, CorrectedPlacementFrames.exit] using axes.2.2.1
  have hH : H = a + e + b := by
    simp only [H, caseShift, headCorner, headOff, hvo, Bool.false_eq_true, if_false, if_true]
    change a + (vP1 v + vQ1 v + vP2 v + vQ2 v) = a + e + b
    rw [he, hb]
    abel
  have hu : W1Odd u = true := hphase
  have hP : P = b := by
    simpa [P, b, hu] using LOppAltZeroBridge.opposite_physical_offset u
  have hQ : q0Off u .p1DPlus = 0 := by
    simp [q0Off, offsetQ0, hu]
  have hframe0 : P + q0Off u .p1DPlus - H = -a - e := by
    rw [hP, hQ, hH]
    abel
  have hframe1 : P + q0Off u .p1DPlus + b - H = -a - e + b := by
    rw [hP, hQ, hH]
    abel
  have hx : Band e b 0 0 (x - shift) := by
    have hz' : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
        (x - shift) := by
      have hcoord : z - caseShift v - headCorner v true = x := by dsimp [x, H]; abel
      rwa [← hcoord]
    simpa only [he, hb] using hz'
  have hA : a = ((2 * p.den, 2 * p.num) : Site) := by rfl
  have hB : b = ((p.num - p.den, p.num + p.den) : Site) := by rfl
  have hE : e = ((q.den, q.num) : Site) := by rfl
  have hx' : Band (q.den, q.num) (p.num - p.den, p.num + p.den) 0 0
      (x - shift) := by
    simpa only [hE, hB] using hx
  have hs' : 0 ≤ CorrectedCellsBands.cross shift
      ((p.num - p.den, p.num + p.den) : Site) := by
    rw [← hB]
    exact hs
  constructor
  · intro hy
    let y := z - (P + q0Off u .p1DPlus)
    have hy' : Band (2 * p.den, 2 * p.num) (p.num - p.den, p.num + p.den) 0 0 y := by
      have h := (CorrectedCellsBands.odd_band v y).1 hy
      change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 y at h
      rw [← hp] at h
      exact h
    have hpos : x = y - a - e := by
      have hc : x = y + (P + q0Off u .p1DPlus - H) := by dsimp [x, y]; abel
      rw [hframe0] at hc
      calc
        x = y + (-a - e) := hc
        _ = y - a - e := by abel
    apply reflected_band_transverse_separation p.den p.num q.den q.num (by omega) hp'.2 hf
      (by omega) x y shift false hx' hs' hy'
    simpa only [hA, hE, Bool.false_eq_true, if_false, add_zero] using hpos
  · intro hy
    let y := z - (P + q0Off u .p1DPlus + b)
    have hy' : Band (2 * p.den, 2 * p.num) (p.num - p.den, p.num + p.den) 0 0 y := by
      have h := (CorrectedCellsBands.odd_band v y).1 hy
      change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 y at h
      rw [← hp] at h
      exact h
    have hpos : x = y - a - e + b := by
      have hc : x = y + (P + q0Off u .p1DPlus + b - H) := by dsimp [x, y]; abel
      rw [hframe1] at hc
      calc
        x = y + (-a - e + b) := hc
        _ = y - a - e + b := by abel
    apply reflected_band_transverse_separation p.den p.num q.den q.num (by omega) hp'.2 hf
      (by omega) x y shift true hx' hs' hy'
    simpa only [hA, hE, hB, if_true] using hpos

/-- In the odd exit phase the actual first head avoids both copies of
the first doubled odd register of the opposite standard tile. -/
theorem first_head_odd_phase_avoids_first_odd (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hphase : W1Odd (v ++ [Digit.one]) = true) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DPlus) ∉ oddTile v ∧
      z - (P + q0Off u .p1DPlus + vP2 u) ∉ oddTile v := by
  have h := (LOppAltZeroFirstHeadBands.first_head_band_iff D hB f v hv hg z).1 hH
  rcases h with hfirst | hsecond
  · apply odd_phase_shifted_band_avoids_first_odd v hv hphase z 0
    · simp [CorrectedCellsBands.cross]
    · simpa using hfirst
  · have hvo : W1Odd v = false := by
      have hp := ConnectedAltL.W1Odd_snoc_one v
      rw [hphase] at hp
      cases hvp : W1Odd v with
      | false => rfl
      | true => simp only [hvp, Bool.not_true, Bool.true_eq_false] at hp
    apply odd_phase_shifted_band_avoids_first_odd v hv hphase z (vP2 v + vQ1 v)
    · exact second_band_odd_phase_transverse v hv hphase
    · simpa [hvo] using hsecond

/-- The actual first head avoids both copies of the first doubled odd
register in either exit phase. -/
theorem first_head_avoids_first_odd (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DPlus) ∉ oddTile v ∧
      z - (P + q0Off u .p1DPlus + vP2 u) ∉ oddTile v := by
  cases hphase : W1Odd (v ++ [Digit.one])
  · exact first_head_even_phase_avoids_first_odd D hB f v hv hg hphase z hH
  · exact first_head_odd_phase_avoids_first_odd D hB f v hv hg hphase z hH

/-- The first-head overlap with the opposite even tile lies in the second
odd-register pair or one of the two even-register copies. -/
theorem first_head_opposite_four_copies (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed)
    (hP : let u := v ++ [Digit.one]
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DMinus) ∈ oddTile v ∨
      z - (P + q0Off u .p1DMinus + vP2 u) ∈ oddTile v ∨
      z - (P + q0Off u .q1Plus) ∈ evenTile v ∨
      z - (P + q0Off u .q1Minus) ∈ evenTile v := by
  let u := v ++ [Digit.one]
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
  have hno := first_head_avoids_first_odd D hB f v hv hg z hH
  have hc := LOppAltZeroExitOneCover.standard_six_cover v hv (z - P) hP
  have e₀ : z - P - q0Off u .p1DPlus = z - (P + q0Off u .p1DPlus) := by abel
  have e₁ : z - P - (q0Off u .p1DPlus + vP2 u) =
      z - (P + q0Off u .p1DPlus + vP2 u) := by abel
  have e₂ : z - P - q0Off u .p1DMinus = z - (P + q0Off u .p1DMinus) := by abel
  have e₃ : z - P - (q0Off u .p1DMinus + vP2 u) =
      z - (P + q0Off u .p1DMinus + vP2 u) := by abel
  have e₄ : z - P - q0Off u .q1Plus = z - (P + q0Off u .q1Plus) := by abel
  have e₅ : z - P - q0Off u .q1Minus = z - (P + q0Off u .q1Minus) := by abel
  dsimp only at hc hno
  rw [e₀, e₁, e₂, e₃, e₄, e₅] at hc
  rcases hc with h | h | h | h | h | h
  · exact (hno.1 h).elim
  · exact (hno.2 h).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end FLatticePaper.Tiles.LOppAltZeroFirstHeadSeparation
