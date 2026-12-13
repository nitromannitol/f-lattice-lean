import FLatticePaper.Tiles.LOppAltZeroFirstHeadOddProjection

/-! # The last first-head overlap branch

The translated alternate band is separated from the remaining odd copy by
the transverse determinant of the predecessor's even register. -/

namespace FLatticePaper.Tiles.LOppAltZeroFirstHeadLastCopy

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalDict
open CorrectedHeadColumn CorrectedCellsBands AltParentSharedSites LOppAltZeroRowOne
open LOppAltZeroStemHeadFrame

set_option maxHeartbeats 400000 in
/-- A strict transverse area difference separates the remaining odd band
from the translated alternate band in either exit phase. -/
theorem last_band_transverse_separation (d n l k : ℤ) (hn : 1 ≤ n) (hnd : n < d)
    (x y : Site) (odd : Bool)
    (hx : Band (l, k) (n - d, n + d) 0 0 x)
    (hy : Band (2 * d, 2 * n) (n - d, n + d) 0 0 y)
    (hgap : 4 * d < CorrectedCellsBands.cross
      (((2 * d, 2 * n) : Site) - (l, k)) ((n - d, n + d) : Site))
    (hpos : x = y + (if odd then ((n - d, n + d) : Site) -
      (2 : ℤ) • ((2 * d, 2 * n) : Site) + (l, k)
      else ((2 * d, 2 * n) : Site) + (n - d, n + d))) : False := by
  let a : Site := (2 * d, 2 * n)
  let e : Site := (l, k)
  let b : Site := (n - d, n + d)
  let A := CorrectedCellsBands.cross a b
  let E := CorrectedCellsBands.cross e b
  change Band e b 0 0 x at hx
  change Band a b 0 0 y at hy
  have hxlo : -d ≤ CorrectedCellsBands.cross x b := by
    have h := hx.2.2.1
    cases ho : CorrectedCellsBands.oddSite x <;>
      simp [allowances, probe, CorrectedCellsBands.cross,
        mulI, ho, b] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hxhi : CorrectedCellsBands.cross x b ≤ E + 3 * d := by
    have h := hx.2.2.2
    cases ho : CorrectedCellsBands.oddSite x <;>
      simp [allowances, probe, CorrectedCellsBands.cross,
        mulI, ho, e, b, E] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hylo : -d ≤ CorrectedCellsBands.cross y b := by
    have h := hy.2.2.1
    cases ho : CorrectedCellsBands.oddSite y <;>
      simp [allowances, probe, CorrectedCellsBands.cross,
        mulI, ho, b] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hyhi : CorrectedCellsBands.cross y b ≤ A + 3 * d := by
    have h := hy.2.2.2
    cases ho : CorrectedCellsBands.oddSite y <;>
      simp [allowances, probe, CorrectedCellsBands.cross,
        mulI, ho, a, b, A] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hAE : 4 * d < A - E := by
    change 4 * d < CorrectedCellsBands.cross (a - e) b at hgap
    have heq : CorrectedCellsBands.cross (a - e) b = A - E := by
      simp [A, E, CorrectedCellsBands.cross]; ring
    rwa [heq] at hgap
  cases ho : odd
  · have heq : CorrectedCellsBands.cross x b = CorrectedCellsBands.cross y b + A := by
      rw [hpos]
      simp [ho, a, b, A, CorrectedCellsBands.cross]; ring
    linarith only [hylo, hxhi, hAE, heq]
  · have heq : CorrectedCellsBands.cross x b = CorrectedCellsBands.cross y b - 2 * A + E := by
      rw [hpos]
      simp [ho, a, b, e, A, E, CorrectedCellsBands.cross ]; ring
    linarith only [hyhi, hxlo, hAE, heq]

/-- The predecessor even register supplies the strict transverse margin. -/
theorem last_band_physical_margin (v : Word) (hv : ¬ IsBase v) :
    let u := v ++ [Digit.one]
    4 * (parentsAt u).odd.den < CorrectedCellsBands.cross (vP1 u - vQ1 u) (vP2 u) := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  have hproper := SiteScope.proper_of_not_base v hv
  have hden := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hqReg : q = fracEven v := (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  have hqd : 3 ≤ 2 * p.den - q.den := by
    have heq : 2 * p.den - (fracEven v).den = (parentsAt v).even.den := hden.2.2.2.2.2
    rw [hqReg, heq]
    exact hden.2.1
  have hqn : 1 ≤ 2 * p.num - q.num := by
    have heq : 2 * p.num - q.num = (parentsAt v).even.num := by
      simp [p, q, u, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine]; ring
    have h := hproper.2.2.1
    omega
  have hp : 0 < p.num ∧ p.num < p.den := by
    have he : p = fracOdd v := (WeakStepAssembly.regsAt_parents u).1 v (by rw [hr])
    rw [he]
    exact SiteHullOdd.curO_pos_lt v
  have h₁ : 0 ≤ (2 * p.den - q.den - 3) * (p.num + p.den) :=
    mul_nonneg (by omega) (by omega)
  have h₂ : 0 ≤ (2 * p.num - q.num - 1) * (p.den - p.num) :=
    mul_nonneg (by omega) (by omega)
  simp only [vP1, vQ1, vP2, texV1Odd, texV1Even, texV2,
    CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub]
  change 4 * p.den < (2 * p.den - q.den) * (p.num + p.den) -
    (2 * p.num - q.num) * (p.num - p.den)
  nlinarith only [h₁, h₂, hp.1]

/-- After removing the second-band shift, the remaining odd copy is at a
phase-dependent combination of the current register axes. -/
theorem last_band_second_odd_offset (v : Word) :
    let u := v ++ [Digit.one]
    let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
    CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DMinus -
        (caseShift v + headCorner v true) - gap =
      if W1Odd u then vP2 u - (2 : ℤ) • vP1 u + vQ1 u else vP1 u + vP2 u := by
  dsimp only
  let u := v ++ [Digit.one]
  have hoff := LOppAltZeroFirstHeadOddProjection.second_odd_head_offset v
  have hphase := ConnectedAltL.W1Odd_snoc_one v
  rw [hoff]
  cases h : W1Odd v <;> apply Prod.ext
  all_goals simp [hphase, h, vP1, vP2, vQ1, vQ2, parentsAt_append_singleton,
    Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]
  all_goals ring

/-- The translated alternate band is disjoint from the first copy of the
second odd register. -/
theorem second_band_avoids_second_odd (v : Word) (hv : ¬ IsBase v) (z : Site)
    (hz : let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
      Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
        (z - caseShift v - headCorner v true - gap)) :
    let u := v ++ [Digit.one]
    z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DMinus) ∉ oddTile v := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let a := vP1 u
  let b := vP2 u
  let e := vQ1 u
  let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
  let H := caseShift v + headCorner v true
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let x := z - H - gap
  let y := z - (P + q0Off u .p1DMinus)
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hp : p = fracOdd v := (WeakStepAssembly.regsAt_parents u).1 v (by rw [hr])
  have hp' : 0 < p.num ∧ p.num < p.den := by
    rw [hp]
    exact SiteHullOdd.curO_pos_lt v
  have axes := AltParentSharedSites.axes_at v true
  have hb : b = vP2 v + vQ2 v := by
    simpa [b, u, CorrectedPlacementFrames.exit] using axes.2.1
  have he : e = vP1 v + vQ1 v := by
    simpa [e, u, CorrectedPlacementFrames.exit] using axes.2.2.1
  have hx : Band e b 0 0 x := by
    have hz' : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 x := by
      have hcoord : z - caseShift v - headCorner v true - gap = x := by dsimp [x, H]; abel
      rwa [← hcoord]
    simpa only [he, hb] using hz'
  have hA : a = ((2 * p.den, 2 * p.num) : Site) := by rfl
  have hB : b = ((p.num - p.den, p.num + p.den) : Site) := by rfl
  have hE : e = ((q.den, q.num) : Site) := by rfl
  have hx' : Band (q.den, q.num) (p.num - p.den, p.num + p.den) 0 0 x := by
    simpa only [hE, hB] using hx
  have hgap : 4 * p.den < CorrectedCellsBands.cross (a - e) b := last_band_physical_margin v hv
  have hgap' : 4 * p.den < CorrectedCellsBands.cross
      (((2 * p.den, 2 * p.num) : Site) - (q.den, q.num))
      ((p.num - p.den, p.num + p.den) : Site) := by
    simpa only [hA, hB, hE] using hgap
  have hframe : P + q0Off u .p1DMinus - H - gap =
      (if W1Odd u then b - (2 : ℤ) • a + e else a + b) := last_band_second_odd_offset v
  have hpos : x = y + (if W1Odd u then b - (2 : ℤ) • a + e else a + b) := by
    dsimp [x, y]
    rw [← hframe]
    abel
  change y ∉ oddTile v
  intro hy
  have hy' : Band (2 * p.den, 2 * p.num) (p.num - p.den, p.num + p.den) 0 0 y := by
    have h := (CorrectedCellsBands.odd_band v y).1 hy
    change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 y at h
    rw [← hp] at h
    exact h
  apply last_band_transverse_separation p.den p.num q.den q.num (by omega) hp'.2 x y (W1Odd u)
    hx' hy' hgap'
  simpa only [hA, hB, hE] using hpos

/-- The actual first head avoids the first copy of the second doubled odd
register in both exit phases. -/
theorem first_head_avoids_second_odd (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed) :
    let u := v ++ [Digit.one]
    z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DMinus) ∉ oddTile v := by
  have h := (LOppAltZeroFirstHeadBands.first_head_band_iff D hB f v hv hg z).1 hH
  rcases h with hfirst | hsecond
  · exact (LOppAltZeroFirstHeadOddProjection.first_band_avoids_second_odd v hv z hfirst).1
  · exact second_band_avoids_second_odd v hv z hsecond

/-- The actual first head meets the opposite even tile only in the
selected positive even-register copy. -/
theorem first_head_opposite_only_row (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 0).placed)
    (hP : let u := v ++ [Digit.one]
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u) :
    let u := v ++ [Digit.one]
    z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .q1Plus) ∈ evenTile v := by
  have hc := LOppAltZeroFirstHeadOddProjection.first_head_opposite_two_copies D hB f v hv hg z hH hP
  exact hc.resolve_left (first_head_avoids_second_odd D hB f v hv hg z hH)

/-- The placed first-head overlap with the opposite entry lies in the
physical selected even-register piece. -/
theorem physical_first_head_opposite_only_row (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 0
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    ∀ z ∈ H.placed, z ∈ P.placed → z ∈ (physicalRow f v).placed := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  have hvlen : v.length < w.length := by simp [u, w]
  have hulen : u.length < w.length := by simp [w]
  have he : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v (hg v hvlen).1
  have hu : (f u).tEven.dom = evenTile u := CorrectedLQFam.tEven_dom D hS f u (hg u hulen).1
  change ∀ z ∈ (CorrectedHeadHeights.head D f u true true 0).placed, z ∈ P.placed →
    z ∈ (physicalRow f v).placed
  intro z hzH hzP
  have hp := JointRot.mem_placed.mp hzP
  change z - CorrectedLQ.offQ w false ∈ (f u).tEven.dom at hp
  rw [hu] at hp
  have hrow := first_head_opposite_only_row D hB f v hv hg z hzH hp
  apply JointRot.mem_placed.mpr
  change z - (q0Off u .q1Plus + CorrectedLQ.offQ w false) ∈ (f v).tEven.dom
  rw [he]
  have hoff : z - (q0Off u .q1Plus + CorrectedLQ.offQ w false) =
      z - (CorrectedLQ.offQ w false + q0Off u .q1Plus) := by abel
  rwa [hoff]

/-- The first stem and first head have the same constant value difference
against the opposite entry on their full placed overlaps. -/
theorem physical_stem_head_opposite_value (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 0
    let L := CorrectedHeadHeights.outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    ∃ C : ℤ, ∀ z, (z ∈ (physicalStem f v).placed ∨ z ∈ H.placed) → z ∈ P.placed →
      pieceVal L z - pieceVal P z = C := by
  obtain ⟨_, _, C, hC⟩ := stem_head_row_comparison D f v hv hg
  refine ⟨C, ?_⟩
  intro z hz hp
  apply hC z
  · rcases hz with hs | hh
    · exact LOppAltZeroExitOneCover.physical_stem_opposite_only_row D hS f v hv hg z hs hp
    · exact physical_first_head_opposite_only_row D hS hB f v hv hg z hh hp
  · exact hz

end FLatticePaper.Tiles.LOppAltZeroFirstHeadLastCopy
