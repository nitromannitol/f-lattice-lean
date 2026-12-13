import FLatticePaper.Tiles.LOppAltZeroSecondHeadCover

/-! # Even-register transverse projections for the added head

A unit Farey determinant controls the transverse projection of an even
register in the odd-register frame. -/

namespace FLatticePaper.Tiles.LOppAltZeroSecondHeadEvenProjection

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction SurgicalWeak SurgicalDict
open CorrectedHeadColumn CorrectedCellsBands AltParentSharedSites LOppAltZeroRowOne

set_option maxHeartbeats 400000 in
/-- The even determinant band obeys the common transverse bounds in the
neighbouring odd frame. -/
theorem even_band_transverse_bounds (d n l k : ℤ)
    (hn : 1 ≤ n) (hd : 5 ≤ d) (hk : 0 < k) (hkl : k < l) (hl : 7 ≤ l)
    (hdet : l * n - k * d = 1 ∨ l * n - k * d = -1) (y : Site)
    (hy : Band (l, k) (k - l, k + l) 0 0 y) :
    let e : Site := (l, k)
    let b : Site := (n - d, n + d)
    (-d) ≤ CorrectedCellsBands.cross y b ∧
      CorrectedCellsBands.cross y b ≤ CorrectedCellsBands.cross e b + 3 * d := by
  let e : Site := (l, k)
  let b : Site := (n - d, n + d)
  let t : Site := (k - l, k + l)
  let C := CorrectedCellsBands.cross e b
  let T := CorrectedCellsBands.cross e t
  let K := CorrectedCellsBands.cross y b
  let V := CorrectedCellsBands.cross y t
  let X := y.1 - y.2
  let δ := l * n - k * d
  let M := max 0 (l - 3 * k)
  let N := max (2 * k) (l - k)
  have hb := LOppAltZeroMargin.even_band_uniform_bounds k l hk hkl y hy
  change -2 * l ≤ CorrectedCellsBands.cross e y ∧ CorrectedCellsBands.cross e y ≤ T ∧
    -M ≤ V ∧ V ≤ T + N at hb
  have hx := LOppAltZeroMargin.even_band_coordinate_difference k l hk hkl y hy
  change -2 * l - 1 ≤ X ∧ X ≤ l - k + 6 at hx
  have hp : l * K = d * V + δ * X := by
    simpa [K, V, X, δ, b, t] using LOppAltZeroProjection.farey_projection n d k l y
  have ha : l * (K - C) = d * (V - T) + δ * (X - (l - k)) := by
    simp only [K, C, V, T, δ, X, e, b, t, CorrectedCellsBands.cross]
    ring
  have hdet' : δ = 1 ∨ δ = -1 := hdet
  have hdl : 0 ≤ d := by omega
  have hll : 0 ≤ l := by omega
  have hprod : 0 ≤ (d - 3) * l := mul_nonneg (by omega) (by omega)
  have hnprod : 0 ≤ (n - 1) * l := mul_nonneg (by omega) (by omega)
  have hM : d * M ≤ d * l - 3 * l + 3 := by
    by_cases hm : 0 ≤ l - 3 * k
    · have he : M = l - 3 * k := max_eq_right hm
      rw [he]
      rcases hdet' with h | h <;> dsimp [δ] at h <;>
        nlinarith only [h, hnprod]
    · have he : M = 0 := max_eq_left (by omega)
      rw [he]
      nlinarith only [hprod]
  have hcostlo : -2 * l - 1 ≤ δ * X := by
    rcases hdet' with h | h <;> rw [h] <;> nlinarith only [hx.1, hx.2, hk, hl]
  have hcosthi : δ * (X - (l - k)) ≤ 3 * l + 1 := by
    rcases hdet' with h | h <;> rw [h] <;> nlinarith only [hx.1, hx.2, hk, hl]
  have hNv : N ≤ 2 * l := max_le (by omega) (by omega)
  have hNweight := mul_le_mul_of_nonneg_left hNv hdl
  have hlowweight := mul_le_mul_of_nonneg_left hb.2.2.1 hdl
  have hhiweight := mul_le_mul_of_nonneg_left hb.2.2.2 hdl
  have hscaledlo : -d * l + l - 4 ≤ l * K := by
    nlinarith only [hp, hlowweight, hM, hcostlo]
  have hscaledhi : l * (K - C) ≤ 2 * d * l + 3 * l + 1 := by
    nlinarith only [ha, hhiweight, hNweight, hcosthi]
  change -d ≤ K ∧ K ≤ C + 3 * d
  constructor
  · by_contra h
    have h' : K ≤ -d - 1 := by omega
    have hw := mul_le_mul_of_nonneg_left h' hll
    nlinarith only [hw, hscaledlo, hl]
  · by_contra h
    have h' : C + 3 * d + 1 ≤ K := by omega
    have hw := mul_le_mul_of_nonneg_left h' hll
    have hpos : 0 ≤ (d - 4) * l := mul_nonneg (by omega) hll
    nlinarith only [hw, hscaledhi, hpos, hl]

/-- Every site of the actual even register has the common transverse
bounds in the exit-one odd frame. -/
theorem even_register_transverse_bounds (v : Word) (hv : ¬ IsBase v) (y : Site)
    (hy : y ∈ evenTile v) :
    let u := v ++ [Digit.one]
    (-(parentsAt u).odd.den) ≤ CorrectedCellsBands.cross y (vP2 u) ∧
      CorrectedCellsBands.cross y (vP2 u) ≤
        CorrectedCellsBands.cross (vQ1 u) (vP2 u) + 3 * (parentsAt u).odd.den := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hp : p = fracOdd v := (WeakStepAssembly.regsAt_parents u).1 v (by rw [hr])
  have hq : q = fracEven v := (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  have hp' : 0 < p.num ∧ p.num < p.den := by
    rw [hp]
    exact SiteHullOdd.curO_pos_lt v
  have hq' : 0 < q.num ∧ q.num < q.den := by
    rw [hq]
    exact SiteHullEven.curE_pos_lt v
  have hden := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  have hd : 5 ≤ p.den := hden.2.2.2.1
  have hl : 7 ≤ q.den := by rw [hq]; exact hden.2.2.2.2.1
  have hd' := (parentsAt_valid u).unit_det
  have hdet : q.den * p.num - q.num * p.den = 1 ∨ q.den * p.num - q.num * p.den = -1 := by
    dsimp [Fraction.det] at hd'
    rcases hd' with h | h
    · left; nlinarith only [h]
    · right; nlinarith only [h]
  have hy' : Band (q.den, q.num) (q.num - q.den, q.num + q.den) 0 0 y := by
    have h := (CorrectedCellsBands.even_band v y).1 hy
    change Band (texV1Even (fracEven v)) (texV2 (fracEven v)) 0 0 y at h
    rw [← hq] at h
    exact h
  have h := even_band_transverse_bounds p.den p.num q.den q.num (by omega) hd
    hq'.1 hq'.2 hl hdet y hy'
  change -p.den ≤ cross y (p.num - p.den, p.num + p.den) ∧
    cross y (p.num - p.den, p.num + p.den) ≤
      cross (q.den, q.num) (p.num - p.den, p.num + p.den) + 3 * p.den
  exact h

set_option maxHeartbeats 400000 in
/-- The minus even copy is separated from a head band with the appropriate
phase-dependent transverse displacement. -/
theorem minus_even_transverse_separation (d n l k : ℤ) (hn : 1 ≤ n) (hnd : n < d)
    (hd : 5 ≤ d) (x y shift : Site) (odd : Bool)
    (hx : Band (l, k) (n - d, n + d) 0 0 (x - shift))
    (hylo : -d ≤ CorrectedCellsBands.cross y ((n - d, n + d) : Site))
    (hyhi : CorrectedCellsBands.cross y ((n - d, n + d) : Site) ≤
      CorrectedCellsBands.cross ((l, k) : Site) ((n - d, n + d) : Site) + 3 * d)
    (hs : if odd then 0 ≤ CorrectedCellsBands.cross shift ((n - d, n + d) : Site)
      else CorrectedCellsBands.cross shift ((n - d, n + d) : Site) ≤ 0)
    (hpos : x = y + (if odd then ((n - d, n + d) : Site) - (2 * d, 2 * n) - (l, k)
      else ((2 * d, 2 * n) : Site) + (n - d, n + d) + (l, k))) : False := by
  let a : Site := (2 * d, 2 * n)
  let e : Site := (l, k)
  let b : Site := (n - d, n + d)
  let A := CorrectedCellsBands.cross a b
  let E := CorrectedCellsBands.cross e b
  change Band e b 0 0 (x - shift) at hx
  change -d ≤ CorrectedCellsBands.cross y b at hylo
  change CorrectedCellsBands.cross y b ≤ E + 3 * d at hyhi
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
  have hA : 4 * d < A := by
    have h₁ : 0 ≤ n * (2 * d - n) := mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ (d - 3) * (d + 1) := mul_nonneg (by omega) (by omega)
    dsimp [A, a, b, CorrectedCellsBands.cross]
    nlinarith only [h₁, h₂, hd]
  have hxid : CorrectedCellsBands.cross (x - shift) b =
      CorrectedCellsBands.cross x b - CorrectedCellsBands.cross shift b := by
    simp [CorrectedCellsBands.cross]; ring
  cases ho : odd
  · have hs' : CorrectedCellsBands.cross shift b ≤ 0 := by simpa [ho, b] using hs
    have heq : CorrectedCellsBands.cross x b = CorrectedCellsBands.cross y b + A + E := by
      rw [hpos]
      simp [ho, a, e, b, A, E, CorrectedCellsBands.cross]; ring
    linarith only [hxhi, hylo, hA, hs', hxid, heq]
  · have hs' : 0 ≤ CorrectedCellsBands.cross shift b := by simpa [ho, b] using hs
    have heq : CorrectedCellsBands.cross x b = CorrectedCellsBands.cross y b - A - E := by
      rw [hpos]
      simp [ho, a, e, b, A, E, CorrectedCellsBands.cross]; ring
    linarith only [hxlo, hyhi, hA, hs', hxid, heq]

/-- The second alternate-band shift has the transverse sign required by
the exit phase. -/
theorem second_band_transverse_sign (v : Word) (hv : ¬ IsBase v) :
    let u := v ++ [Digit.one]
    let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
    if W1Odd u then 0 ≤ CorrectedCellsBands.cross gap (vP2 u)
    else CorrectedCellsBands.cross gap (vP2 u) ≤ 0 := by
  let u := v ++ [Digit.one]
  let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
  change if W1Odd u then 0 ≤ cross gap (vP2 u) else cross gap (vP2 u) ≤ 0
  have hphase : W1Odd u = !W1Odd v := ConnectedAltL.W1Odd_snoc_one v
  cases ho : W1Odd u
  · have hvo : W1Odd v = true := Bool.eq_true_of_not_eq_false' (hphase.symm.trans ho)
    have hgap : gap = vP2 v - vQ1 v := by
      simp only [gap, hvo, if_true, sub_eq_add_neg]
    simp only [Bool.false_eq_true, if_false]
    rw [hgap]
    exact LOppAltZeroFirstHeadSeparation.second_band_even_phase_transverse v hv ho
  · have hvo : W1Odd v = false := Bool.eq_false_of_not_eq_true' (hphase.symm.trans ho)
    have hgap : gap = vP2 v + vQ1 v := by
      simp only [gap, hvo, Bool.false_eq_true, if_false]
    simp only [if_true]
    rw [hgap]
    exact LOppAltZeroFirstHeadSeparation.second_band_odd_phase_transverse v hv ho

/-- A head band of the added head avoids the minus even copy whenever its
transverse shift has the phase-dependent sign. -/
theorem head_one_band_avoids_minus_even (v : Word) (hv : ¬ IsBase v) (z shift : Site)
    (hz : Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (z - vP2 (v ++ [Digit.one]) - caseShift v - headCorner v true - shift))
    (hs : let u := v ++ [Digit.one]
      if W1Odd u then 0 ≤ CorrectedCellsBands.cross shift (vP2 u)
      else CorrectedCellsBands.cross shift (vP2 u) ≤ 0) :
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
  let x := z - b - H
  let y := z - (P + q0Off u .q1Minus)
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hp : p = fracOdd v := (WeakStepAssembly.regsAt_parents u).1 v (by rw [hr])
  have hp' : 0 < p.num ∧ p.num < p.den := by
    rw [hp]
    exact SiteHullOdd.curO_pos_lt v
  have hden := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  have hd : 5 ≤ p.den := hden.2.2.2.1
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
    change (if W1Odd u then 0 ≤ cross shift b else cross shift b ≤ 0) at hs
    simpa only [hB] using hs
  have hframe : P + q0Off u .q1Minus - H =
      (if W1Odd u then (2 : ℤ) • b - a - e else a + (2 : ℤ) • b + e) :=
    LOppAltZeroFirstHeadMinusEven.minus_even_head_offset v
  have hpos : x = y + (if W1Odd u then b - a - e else a + b + e) := by
    have hc : x = y + (P + q0Off u .q1Minus - H) - b := by dsimp [x, y]; abel
    rw [hc, hframe]
    cases W1Odd u <;> simp [two_smul] <;> abel
  change y ∉ evenTile v
  intro hy
  have hyb := even_register_transverse_bounds v hv y hy
  change -p.den ≤ cross y b ∧ cross y b ≤ cross e b + 3 * p.den at hyb
  have hy' : -p.den ≤ CorrectedCellsBands.cross y ((p.num - p.den, p.num + p.den) : Site) ∧
      CorrectedCellsBands.cross y ((p.num - p.den, p.num + p.den) : Site) ≤
        CorrectedCellsBands.cross ((q.den, q.num) : Site)
          ((p.num - p.den, p.num + p.den) : Site) + 3 * p.den := by
    simpa only [hB, hE] using hyb
  apply minus_even_transverse_separation p.den p.num q.den q.num (by omega) hp'.2 hd
    x y shift (W1Odd u) hx' hy'.1 hy'.2 hs'
  simpa only [hA, hB, hE] using hpos

/-- The actual added head is disjoint from the physical minus even copy
in both exit phases. -/
theorem head_one_avoids_minus_even (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 1).placed) :
    let u := v ++ [Digit.one]
    z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .q1Minus) ∉ evenTile v := by
  let u := v ++ [Digit.one]
  let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
  let z₀ := z - vP2 u
  have h₀ : z₀ ∈ (CorrectedHeadHeights.head D f u true true 0).placed :=
    (LOppAltZeroSecondHeadCover.head_one_mem_iff D f v hg z).1 hH
  have h := (LOppAltZeroFirstHeadBands.first_head_band_iff D hB f v hv hg z₀).1 h₀
  rcases h with hfirst | hsecond
  · apply head_one_band_avoids_minus_even v hv z 0
    · simpa [z₀] using hfirst
    · change if W1Odd u then 0 ≤ cross 0 (vP2 u) else cross 0 (vP2 u) ≤ 0
      simp [CorrectedCellsBands.cross]
  · apply head_one_band_avoids_minus_even v hv z gap
    · simpa [z₀, gap] using hsecond
    · exact second_band_transverse_sign v hv

/-- The added-head overlap with the opposite even tile is covered by the
first second-odd copy and the selected even copy. -/
theorem head_one_opposite_two_copies (D : JointData) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hH : z ∈ (CorrectedHeadHeights.head D f (v ++ [Digit.one]) true true 1).placed)
    (hP : let u := v ++ [Digit.one]
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .p1DMinus) ∈ oddTile v ∨
      z - (P + q0Off u .q1Plus) ∈ evenTile v := by
  have hc := LOppAltZeroSecondHeadCover.head_one_opposite_three_copies D hB f v hv hg z hH hP
  have hno := head_one_avoids_minus_even D hB f v hv hg z hH
  rcases hc with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (hno h).elim

/-- The actual placed added-head overlap is covered by the selected even
piece and the first copy of the second odd-register piece. -/
theorem physical_head_one_opposite_two_copies (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let R := stdPiece (f v).tOdd (CorrectedLQ.offQ w false + q0Off u .p1DMinus)
      (CorrectedLQ.affQ w false + q0Aff u .p1DMinus)
    ∀ z ∈ H.placed, z ∈ P.placed →
      z ∈ (LOppAltZeroStemHeadFrame.physicalRow f v).placed ∨ z ∈ R.placed := by
  dsimp only
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let R := stdPiece (f v).tOdd (CorrectedLQ.offQ w false + q0Off u .p1DMinus)
    (CorrectedLQ.affQ w false + q0Aff u .p1DMinus)
  have hvlen : v.length < w.length := by simp [u, w]
  have hulen : u.length < w.length := by simp [w]
  have ho : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have he : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v (hg v hvlen).1
  have hu : (f u).tEven.dom = evenTile u := CorrectedLQFam.tEven_dom D hS f u (hg u hulen).1
  intro z hzH hzP
  have hp := JointRot.mem_placed.mp hzP
  change z - CorrectedLQ.offQ w false ∈ (f u).tEven.dom at hp
  rw [hu] at hp
  have hc := head_one_opposite_two_copies D hB f v hv hg z hzH hp
  rcases hc with hodd | hrow
  · right
    apply JointRot.mem_placed.mpr
    change z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus) ∈ (f v).tOdd.dom
    rwa [ho]
  · left
    apply JointRot.mem_placed.mpr
    change z - (q0Off u .q1Plus + CorrectedLQ.offQ w false) ∈ (f v).tEven.dom
    rw [he]
    have hoff : z - (q0Off u .q1Plus + CorrectedLQ.offQ w false) =
        z - (CorrectedLQ.offQ w false + q0Off u .q1Plus) := by abel
    rwa [hoff]

end FLatticePaper.Tiles.LOppAltZeroSecondHeadEvenProjection
