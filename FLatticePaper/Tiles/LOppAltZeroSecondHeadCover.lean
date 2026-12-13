import FLatticePaper.Tiles.LOppAltZeroFirstHeadLastCopy

/-! # The added head in the exit-one opposite overlap

The second physical head is a transverse translate of the first. This
translation excludes two ordinary odd-register copies from their overlap
with the opposite standard entry. -/

namespace FLatticePaper.Tiles.LOppAltZeroSecondHeadCover

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction SurgicalWeak SurgicalDict
open CorrectedHeadColumn CorrectedCellsBands AltParentSharedSites LOppAltZeroRowOne

/-- The second physical head is the first head translated by the current
odd transverse period. -/
theorem head_one_mem_iff (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site) :
    let u := v ++ [Digit.one]
    z ∈ (CorrectedHeadHeights.head D f u true true 1).placed ↔
      z - vP2 u ∈ (CorrectedHeadHeights.head D f u true true 0).placed := by
  let u := v ++ [Digit.one]
  let H := CorrectedHeadHeights.head D f u true true
  have hs := (LOppAltZeroHeadTrace.head_stride D f v Digit.one (by decide) hg).1
  have h₀ : (H 0).odo = (f v).aOdd := LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 0
  have h₁ : (H 1).odo = (f v).aOdd := LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1
  have he : z - (H 1).off = z - vP2 u - (H 0).off := by rw [hs]; abel
  change z ∈ (H 1).placed ↔ z - vP2 u ∈ (H 0).placed
  rw [JointRot.mem_placed, JointRot.mem_placed, he, h₁, h₀]

/-- The second head avoids the transverse translates of both first-head
odd-register exclusions. -/
theorem head_one_avoids_translated_odd_copies (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 1).placed) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DPlus + vP2 u) ∉ oddTile v ∧
      z - (P + q0Off u .p1DMinus + vP2 u) ∉ oddTile v := by
  let u := v ++ [Digit.one]
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let z₀ := z - vP2 u
  have h₀ : z₀ ∈ (CorrectedHeadHeights.head D f u true true 0).placed :=
    (head_one_mem_iff D f v hg z).1 hH
  have hplus := (LOppAltZeroFirstHeadSeparation.first_head_avoids_first_odd D hB f v hv hg z₀ h₀).1
  have hminus := LOppAltZeroFirstHeadLastCopy.first_head_avoids_second_odd D hB f v hv hg z₀ h₀
  have ep : z₀ - (P + q0Off u .p1DPlus) =
      z - (P + q0Off u .p1DPlus + vP2 u) := by dsimp [z₀]; abel
  have em : z₀ - (P + q0Off u .p1DMinus) =
      z - (P + q0Off u .p1DMinus + vP2 u) := by dsimp [z₀]; abel
  dsimp only at hplus hminus
  rw [ep] at hplus
  rw [em] at hminus
  exact ⟨hplus, hminus⟩

/-- The added-head overlap lies in the two unshifted odd copies or the
two even-register copies of the opposite tile. -/
theorem head_one_opposite_four_copies (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 1).placed)
    (hP : let u := v ++ [Digit.one]
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DPlus) ∈ oddTile v ∨
      z - (P + q0Off u .p1DMinus) ∈ oddTile v ∨
      z - (P + q0Off u .q1Plus) ∈ evenTile v ∨
      z - (P + q0Off u .q1Minus) ∈ evenTile v := by
  let u := v ++ [Digit.one]
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
  have hno := head_one_avoids_translated_odd_copies D hB f v hv hg z hH
  have hc := LOppAltZeroExitOneCover.standard_six_cover v hv (z - P) hP
  have e₀ : z - P - q0Off u .p1DPlus = z - (P + q0Off u .p1DPlus) := by abel
  have e₁ : z - P - (q0Off u .p1DPlus + vP2 u) =
      z - (P + q0Off u .p1DPlus + vP2 u) := by abel
  have e₂ : z - P - q0Off u .p1DMinus = z - (P + q0Off u .p1DMinus) := by abel
  have e₃ : z - P - (q0Off u .p1DMinus + vP2 u) =
      z - (P + q0Off u .p1DMinus + vP2 u) := by abel
  have e₄ : z - P - q0Off u .q1Plus = z - (P + q0Off u .q1Plus) := by abel
  have e₅ : z - P - q0Off u .q1Minus = z - (P + q0Off u .q1Minus) := by abel
  dsimp only at hc
  rw [e₀, e₁, e₂, e₃, e₄, e₅] at hc
  rcases hc with h | h | h | h | h | h
  · exact Or.inl h
  · exact (hno.1 h).elim
  · exact Or.inr (Or.inl h)
  · exact (hno.2 h).elim
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

set_option maxHeartbeats 400000 in
/-- The first doubled odd register is transversely separated from either
alternate band, uniformly under integral translations along the shared
transverse axis. -/
theorem first_odd_transverse_separation (d n l k : ℤ) (hn : 1 ≤ n) (hnd : n < d)
    (hl : 5 ≤ l) (hk : 0 ≤ k) (x y shift : Site) (odd : Bool) (j : ℤ)
    (hx : Band (l, k) (n - d, n + d) 0 0 (x - shift))
    (hy : Band (2 * d, 2 * n) (n - d, n + d) 0 0 y)
    (hs : if odd then 0 ≤ CorrectedCellsBands.cross shift ((n - d, n + d) : Site)
      else CorrectedCellsBands.cross shift ((n - d, n + d) : Site) ≤ 0)
    (hpos : x = y + (if odd then -((2 * d, 2 * n) : Site) - (l, k)
      else (2 : ℤ) • ((l, k) : Site)) + j • ((n - d, n + d) : Site)) : False := by
  let a : Site := (2 * d, 2 * n)
  let e : Site := (l, k)
  let b : Site := (n - d, n + d)
  let A := CorrectedCellsBands.cross a b
  let E := CorrectedCellsBands.cross e b
  change Band e b 0 0 (x - shift) at hx
  change Band a b 0 0 y at hy
  have hxlo : -d ≤ CorrectedCellsBands.cross (x - shift) b := by
    have h := hx.2.2.1
    cases ho : CorrectedCellsBands.oddSite (x - shift) <;>
      simp [allowances, probe, CorrectedCellsBands.cross, mulI, ho, b] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hxhi : CorrectedCellsBands.cross (x - shift) b ≤ E + 3 * d := by
    have h := hx.2.2.2
    cases ho : CorrectedCellsBands.oddSite (x - shift) <;>
      simp [allowances, probe, CorrectedCellsBands.cross, mulI, ho, e, b, E] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hylo : -d ≤ CorrectedCellsBands.cross y b := by
    have h := hy.2.2.1
    cases ho : CorrectedCellsBands.oddSite y <;>
      simp [allowances, probe, CorrectedCellsBands.cross, mulI, ho, b] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hyhi : CorrectedCellsBands.cross y b ≤ A + 3 * d := by
    have h := hy.2.2.2
    cases ho : CorrectedCellsBands.oddSite y <;>
      simp [allowances, probe, CorrectedCellsBands.cross, mulI, ho, a, b, A] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hE : 4 * d < E := by
    have h₁ : 0 ≤ (l - 5) * d := mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ k * (d - n) := mul_nonneg hk (by omega)
    have h₃ : 0 ≤ l * n := mul_nonneg (by omega) (by omega)
    dsimp [E, e, b, CorrectedCellsBands.cross]
    nlinarith only [h₁, h₂, h₃, hn, hnd]
  have hxid : CorrectedCellsBands.cross (x - shift) b =
      CorrectedCellsBands.cross x b - CorrectedCellsBands.cross shift b := by
    (simp [CorrectedCellsBands.cross]; ring)
  cases ho : odd
  · have hs' : CorrectedCellsBands.cross shift b ≤ 0 := by simpa [ho, b] using hs
    have heq : CorrectedCellsBands.cross x b = CorrectedCellsBands.cross y b + 2 * E := by
      rw [hpos]
      (simp [ho, e, b, E, CorrectedCellsBands.cross]; ring)
    linarith only [hxhi, hylo, hE, hs', hxid, heq]
  · have hs' : 0 ≤ CorrectedCellsBands.cross shift b := by simpa [ho, b] using hs
    have heq : CorrectedCellsBands.cross x b = CorrectedCellsBands.cross y b - A - E := by
      rw [hpos]
      (simp [ho, a, e, b, A, E, CorrectedCellsBands.cross]; ring)
    linarith only [hxlo, hyhi, hE, hs', hxid, heq]

/-- The first odd-register offset relative to the first head. -/
theorem first_odd_head_offset (v : Word) :
    let u := v ++ [Digit.one]
    CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DPlus -
        (caseShift v + headCorner v true) =
      if W1Odd u then -vP1 u - vQ1 u else (2 : ℤ) • vQ1 u := by
  let u := v ++ [Digit.one]
  have hp := LOppAltZeroBridge.opposite_physical_offset u
  have hphase := ConnectedAltL.W1Odd_snoc_one v
  change CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DPlus -
      (caseShift v + headCorner v true) =
    if W1Odd u then -vP1 u - vQ1 u else (2 : ℤ) • vQ1 u
  rw [hp]
  cases h : W1Odd v <;> apply Prod.ext
  all_goals simp [caseShift, headCorner, headOff, q0Off, offsetQ0, hphase, h,
    u, vP1, vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step,
    Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]
  all_goals ring

/-- Any first-head alternate band with the indicated transverse sign
avoids the first odd copy when the head is translated once. -/
theorem head_one_band_avoids_first_odd (v : Word) (hv : ¬ IsBase v) (z shift : Site)
    (hz : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (z - vP2 (v ++ [Digit.one]) - caseShift v - headCorner v true - shift))
    (hs : let u := v ++ [Digit.one]
      if W1Odd u then 0 ≤ CorrectedCellsBands.cross shift (vP2 u)
      else CorrectedCellsBands.cross shift (vP2 u) ≤ 0) :
    let u := v ++ [Digit.one]
    z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DPlus) ∉ oddTile v := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let a := vP1 u
  let b := vP2 u
  let e := vQ1 u
  let H := caseShift v + headCorner v true
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let x := z - b - H
  let y := z - (P + q0Off u .p1DPlus)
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
  have hl : 5 ≤ q.den := by
    rw [hq]
    have h := hden.2.2.2.2.1
    omega
  have axes := AltParentSharedSites.axes_at v true
  have hb : b = vP2 v + vQ2 v := by
    simpa [b, u, CorrectedPlacementFrames.exit] using axes.2.1
  have he : e = vP1 v + vQ1 v := by
    simpa [e, u, CorrectedPlacementFrames.exit] using axes.2.2.1
  have hx : Band e b 0 0 (x - shift) := by
    have hz' : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 (x - shift) := by
      have hcoord : z - vP2 u - caseShift v - headCorner v true = x := by dsimp [x, H, b]; abel
      rwa [← hcoord]
    simpa only [he, hb] using hz'
  have hA : a = ((2 * p.den, 2 * p.num) : Site) := by rfl
  have hB : b = ((p.num - p.den, p.num + p.den) : Site) := by rfl
  have hE : e = ((q.den, q.num) : Site) := by rfl
  have hx' : Band (q.den, q.num) (p.num - p.den, p.num + p.den) 0 0 (x - shift) := by
    simpa only [hE, hB] using hx
  have hs' : if W1Odd u then 0 ≤ CorrectedCellsBands.cross shift
        ((p.num - p.den, p.num + p.den) : Site)
      else CorrectedCellsBands.cross shift ((p.num - p.den, p.num + p.den) : Site) ≤ 0 := by
    change (if W1Odd u then 0 ≤ CorrectedCellsBands.cross shift b
      else CorrectedCellsBands.cross shift b ≤ 0) at hs
    simpa only [hB] using hs
  have hframe : P + q0Off u .p1DPlus - H =
      (if W1Odd u then -a - e else (2 : ℤ) • e) := first_odd_head_offset v
  have hpos : x = y + (if W1Odd u then -a - e else (2 : ℤ) • e) + (-1 : ℤ) • b := by
    have hc : x = y + (P + q0Off u .p1DPlus - H) - b := by dsimp [x, y]; abel
    rw [hframe] at hc
    simpa only [neg_one_smul, sub_eq_add_neg] using hc
  change y ∉ oddTile v
  intro hy
  have hy' : Band (2 * p.den, 2 * p.num) (p.num - p.den, p.num + p.den) 0 0 y := by
    have h := (CorrectedCellsBands.odd_band v y).1 hy
    change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 y at h
    rw [← hp] at h
    exact h
  apply first_odd_transverse_separation p.den p.num q.den q.num (by omega) hp'.2 hl
    (by omega) x y shift (W1Odd u) (-1) hx' hy' hs'
  simpa only [hA, hB, hE] using hpos

/-- The added head is disjoint from the unshifted first odd-register copy
in either exit phase. -/
theorem head_one_avoids_first_odd (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 1).placed) :
    let u := v ++ [Digit.one]
    z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DPlus) ∉ oddTile v := by
  let u := v ++ [Digit.one]
  let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
  let z₀ := z - vP2 u
  have h₀ : z₀ ∈ (CorrectedHeadHeights.head D f u true true 0).placed :=
    (head_one_mem_iff D f v hg z).1 hH
  have h := (LOppAltZeroFirstHeadBands.first_head_band_iff D hB f v hv hg z₀).1 h₀
  rcases h with hfirst | hsecond
  · apply head_one_band_avoids_first_odd v hv z 0
    · simpa [z₀] using hfirst
    · change (if W1Odd u then 0 ≤ CorrectedCellsBands.cross 0 (vP2 u)
        else CorrectedCellsBands.cross 0 (vP2 u) ≤ 0)
      simp [CorrectedCellsBands.cross]
  · apply head_one_band_avoids_first_odd v hv z gap
    · simpa [z₀, gap] using hsecond
    · change (if W1Odd u then 0 ≤ CorrectedCellsBands.cross gap (vP2 u)
        else CorrectedCellsBands.cross gap (vP2 u) ≤ 0)
      cases ho : W1Odd u
      · have hvo : W1Odd v = true := by
          have hphase : W1Odd u = !W1Odd v := ConnectedAltL.W1Odd_snoc_one v
          exact Bool.eq_true_of_not_eq_false' (hphase.symm.trans ho)
        have hgap := LOppAltZeroFirstHeadSeparation.second_band_even_phase_transverse v hv ho
        have hgap' : gap = vP2 v - vQ1 v := by
          simp only [gap, hvo, if_true, sub_eq_add_neg]
        simp only [Bool.false_eq_true, if_false]
        rw [hgap']
        exact hgap
      · have hvo : W1Odd v = false := by
          have hphase : W1Odd u = !W1Odd v := ConnectedAltL.W1Odd_snoc_one v
          exact Bool.eq_false_of_not_eq_true' (hphase.symm.trans ho)
        have hgap := LOppAltZeroFirstHeadSeparation.second_band_odd_phase_transverse v hv ho
        have hgap' : gap = vP2 v + vQ1 v := by
          simp only [gap, hvo, Bool.false_eq_true, if_false]
        simp only [if_true]
        rw [hgap']
        exact hgap

/-- The added-head overlap lies in the first second-odd copy or in one
of the two even-register copies. -/
theorem head_one_opposite_three_copies (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 1).placed)
    (hP : let u := v ++ [Digit.one]
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DMinus) ∈ oddTile v ∨
      z - (P + q0Off u .q1Plus) ∈ evenTile v ∨
      z - (P + q0Off u .q1Minus) ∈ evenTile v := by
  have hc := head_one_opposite_four_copies D hB f v hv hg z hH hP
  have hno := head_one_avoids_first_odd D hB f v hv hg z hH
  rcases hc with h | h | h | h
  · exact (hno h).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The three-copy reduction for the actual placed added head and
opposite entry. -/
theorem physical_head_one_opposite_three_copies (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    ∀ z ∈ H.placed, z ∈ P.placed →
      z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus) ∈ oddTile v ∨
      z - (CorrectedLQ.offQ w false + q0Off u .q1Plus) ∈ evenTile v ∨
      z - (CorrectedLQ.offQ w false + q0Off u .q1Minus) ∈ evenTile v := by
  dsimp only
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  have hulen : u.length < w.length := by simp [w]
  have hu : (f u).tEven.dom = evenTile u := CorrectedLQFam.tEven_dom D hS f u (hg u hulen).1
  intro z hzH hzP
  have hp := JointRot.mem_placed.mp hzP
  change z - CorrectedLQ.offQ w false ∈ (f u).tEven.dom at hp
  rw [hu] at hp
  exact head_one_opposite_three_copies D hB f v hv hg z hzH hp

end FLatticePaper.Tiles.LOppAltZeroSecondHeadCover
