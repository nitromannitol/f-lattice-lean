import FLatticePaper.Tiles.LOppAltZeroFirstPeriodBands
import FLatticePaper.Tiles.LOppAltZeroMargin

/-! # Lower transverse bounds for the reflected donor

The lower allowance of an odd site in the unshifted alternate band is
compared with that of the even register using the Farey determinant. -/

namespace FLatticePaper.Tiles.LOppAltZeroDonorBandBound

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open TileStepAssembly
open Standard StandardClause JointFamily JointInduction SurgicalWeak CorrectedCellsBands

/-- For neighboring fractions with a nonbase denominator, the two
transverse probes make the same choice at the half-slope threshold. -/
theorem farey_half_probe (n m k l : ℤ) (hn : 0 < n) (hm : 5 ≤ m)
    (hk : 0 < k) (hl : 0 < l) (hdet : l * n - k * m = 1) :
    (m ≤ 2 * n ↔ l ≤ 2 * k) := by
  constructor
  · intro hp
    by_contra hq
    have h₁ : 0 ≤ (l - 2 * k - 1) * m :=
      mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ l * (2 * n - m) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [h₁, h₂, hdet, hm]
  · intro hq
    by_contra hp
    have h₁ : 0 ≤ n * (2 * k - l) :=
      mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ k * (m - 2 * n - 1) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [h₁, h₂, hdet, hk]

/-- The odd-site transverse allowances satisfy the scaled lower bound
needed to project the unshifted alternate band to the even register. -/
theorem odd_lower_allowance_comparison (n m k l : ℤ)
    (hn : 0 < n) (hm : 5 ≤ m)
    (hk : 0 < k) (hkl : k < l) (hdet : l * n - k * m = 1) :
    let L := l ^ 2 + 2 * l * k - k ^ 2
    let C := l * (n + m) - k * (n - m)
    C * (if l ≤ 2 * k then l - k else 3 * k - l) ≤
      L * (if m ≤ 2 * n then m - n else 3 * n - m) + 2 * (C - l) := by
  let L := l ^ 2 + 2 * l * k - k ^ 2
  let C := l * (n + m) - k * (n - m)
  change C * (if l ≤ 2 * k then l - k else 3 * k - l) ≤
    L * (if m ≤ 2 * n then m - n else 3 * n - m) + 2 * (C - l)
  have hl : 0 < l := by omega
  have hL : l ^ 2 ≤ L := by
    have h := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 2 * l - k by omega)
    dsimp [L]
    nlinarith only [h]
  have hL0 : 0 ≤ L := by nlinarith only [hL, sq_nonneg l]
  have hmL : 0 ≤ (m - 5) * L := mul_nonneg (by omega) hL0
  have hprobes := farey_half_probe n m k l hn hm hk hl hdet
  by_cases hp : m ≤ 2 * n
  · have hq : l ≤ 2 * k := hprobes.mp hp
    simp only [hp, hq, if_true]
    have hid : l * (L * (m - n) + 2 * (C - l) - C * (l - k)) =
        2 * (m * L - 2 * l ^ 2 + l - k) := by
      dsimp [L, C]
      calc
        _ = 2 * (m * (l ^ 2 + 2 * l * k - k ^ 2) - 2 * l ^ 2 + l - k) -
            2 * (k + l ^ 2 - l) * (l * n - k * m - 1) := by ring
        _ = _ := by rw [hdet]; ring
    have hpos : 0 ≤ m * L - 2 * l ^ 2 + l - k := by
      nlinarith only [hmL, hL, sq_nonneg l, hkl]
    have hnprod : 0 ≤ l * (L * (m - n) + 2 * (C - l) - C * (l - k)) := by
      rw [hid]
      omega
    by_contra h
    have hneg : L * (m - n) + 2 * (C - l) - C * (l - k) < 0 :=
      sub_neg.mpr (not_le.mp h)
    have := mul_neg_of_pos_of_neg hl hneg
    omega
  · have hq : ¬ l ≤ 2 * k := fun h => hp (hprobes.mpr h)
    simp only [hp, hq, if_false]
    have hid : l * (L * (3 * n - m) + 2 * (C - l) - C * (3 * k - l)) =
        2 * (m * L + k * l - k + l ^ 2 + l) := by
      dsimp [L, C]
      calc
        _ = 2 * (m * (l ^ 2 + 2 * l * k - k ^ 2) + k * l - k + l ^ 2 + l) +
            2 * (k * l - k + 2 * l ^ 2 + l) * (l * n - k * m - 1) := by ring
        _ = _ := by rw [hdet]; ring
    have hkl' : 0 ≤ k * (l - 1) := mul_nonneg (by omega) (by omega)
    have hmL' : 0 ≤ m * L := mul_nonneg (by omega) hL0
    have hpos : 0 ≤ m * L + k * l - k + l ^ 2 + l := by
      nlinarith only [hkl', hmL', sq_nonneg l, hl]
    have hnprod : 0 ≤ l * (L * (3 * n - m) + 2 * (C - l) - C * (3 * k - l)) := by
      rw [hid]
      omega
    by_contra h
    have hneg : L * (3 * n - m) + 2 * (C - l) - C * (3 * k - l) < 0 :=
      sub_neg.mpr (not_le.mp h)
    have := mul_neg_of_pos_of_neg hl hneg
    omega


/-- At odd sites, the lower transverse bound of the unshifted alternate
band projects to the lower bound for the translated even-register site. -/
theorem odd_unshifted_lower_bound (n m k l : ℤ)
    (hn : 0 < n) (hm : 5 ≤ m) (hnm : n < m)
    (hk : 0 < k) (hkl : k < l) (hdet : l * n - k * m = 1)
    (x : Site) (ho : oddSite x = true)
    (hx : Band ((l, k) : Site) ((n - m, n + m) : Site) 0 0 x) :
    (allowances ((l, k) : Site) ((k - l, k + l) : Site) (oddSite x)).2.2.1 ≤
      CorrectedCellsBands.cross (x + ((n - m, n + m) : Site))
        ((k - l, k + l) : Site) := by
  let a : Site := (l, k)
  let b : Site := (n - m, n + m)
  let t : Site := (k - l, k + l)
  let L : ℤ := l ^ 2 + 2 * l * k - k ^ 2
  let C : ℤ := l * (n + m) - k * (n - m)
  have hl : 0 < l := by omega
  have hL : 0 ≤ L := by
    have h := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 2 * l - k by omega)
    dsimp [L]
    nlinarith only [h, sq_nonneg l]
  have hC : 0 < C := by
    have h₁ : 0 < l * (n + m) := mul_pos hl (by omega)
    have h₂ : 0 ≤ k * (m - n) := mul_nonneg (by omega) (by omega)
    dsimp [C]
    nlinarith only [h₁, h₂]
  have hha : (allowances a b (oddSite x)).1 = -l := by
    simp [a, b, allowances, probe, ho, CorrectedCellsBands.cross]
  have hba : (allowances a b (oddSite x)).2.2.1 =
      if m ≤ 2 * n then m - n else 3 * n - m := by
    change CorrectedCellsBands.cross (((1 : ℤ), (0 : ℤ)) +
      mulI (probe (transverse b) (!(oddSite x)))) b = _
    by_cases hp : m ≤ 2 * n
    · have ht : 3 * (m - n) ≤ n + m := by omega
      simp [b, ho, probe, CorrectedCellsBands.cross, mulI, hp, ht]
    · have ht : ¬ 3 * (m - n) ≤ n + m := by omega
      simp [b, ho, probe, CorrectedCellsBands.cross, mulI, hp, ht]
      all_goals omega
  have hta : (allowances a t (oddSite x)).2.2.1 =
      if l ≤ 2 * k then l - k else 3 * k - l := by
    change CorrectedCellsBands.cross (((1 : ℤ), (0 : ℤ)) +
      mulI (probe (transverse t) (!(oddSite x)))) t = _
    by_cases hp : l ≤ 2 * k
    · have ht : 3 * (l - k) ≤ k + l := by omega
      simp [t, ho, probe, CorrectedCellsBands.cross, mulI, hp, ht]
    · have ht : ¬ 3 * (l - k) ≤ k + l := by omega
      simp [t, ho, probe, CorrectedCellsBands.cross, mulI, hp, ht]
      all_goals omega
  have hh : -l ≤ CorrectedCellsBands.cross a x := by
    have h := hx.1
    change (allowances a b (oddSite x)).1 ≤ CorrectedCellsBands.cross a x at h
    rwa [hha] at h
  have hb : (if m ≤ 2 * n then m - n else 3 * n - m) ≤
      CorrectedCellsBands.cross x b := by
    have h := hx.2.2.1
    change (allowances a b (oddSite x)).2.2.1 ≤ CorrectedCellsBands.cross x b at h
    rwa [hba] at h
  have hscaled := mul_le_mul_of_nonneg_left hb hL
  have hhorizontal := mul_le_mul_of_nonneg_left hh (show (0 : ℤ) ≤ 2 by omega)
  have hscalar := odd_lower_allowance_comparison n m k l hn hm hk hkl hdet
  change C * (if l ≤ 2 * k then l - k else 3 * k - l) ≤
    L * (if m ≤ 2 * n then m - n else 3 * n - m) + 2 * (C - l) at hscalar
  have hproj := LOppAltZeroProjection.cross_projection a b t x
  have hab : CorrectedCellsBands.cross a b = C := by
    simp [a, b, C, CorrectedCellsBands.cross]
  have hat : CorrectedCellsBands.cross a t = L := by
    simp [a, t, L, CorrectedCellsBands.cross]
    all_goals ring
  have hbt : CorrectedCellsBands.cross b t = 2 := by
    simp only [b, t, CorrectedCellsBands.cross]
    nlinarith only [hdet]
  rw [hab, hat, hbt] at hproj
  have hadd : CorrectedCellsBands.cross (x + b) t =
      CorrectedCellsBands.cross x t + 2 := by
    simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, b, t] at *
    nlinarith only [hdet]
  have hscaled' : C * (if l ≤ 2 * k then l - k else 3 * k - l) ≤
      C * CorrectedCellsBands.cross (x + b) t := by
    rw [hadd]
    nlinarith only [hscaled, hhorizontal, hscalar, hproj]
  have hresult := le_of_mul_le_mul_left hscaled' hC
  change (allowances a t (oddSite x)).2.2.1 ≤ CorrectedCellsBands.cross (x + b) t
  rwa [hta]


/-- The even-site allowance in the same projection has zero lower
transverse endpoint. -/
theorem even_unshifted_lower_bound (n m k l : ℤ)
    (hn : 0 < n) (hm : 5 ≤ m) (hnm : n < m)
    (hk : 0 < k) (hkl : k < l) (hdet : l * n - k * m = 1)
    (x : Site) (ho : oddSite x = false)
    (hx : Band ((l, k) : Site) ((n - m, n + m) : Site) 0 0 x) :
    (allowances ((l, k) : Site) ((k - l, k + l) : Site) (oddSite x)).2.2.1 ≤
      CorrectedCellsBands.cross (x + ((n - m, n + m) : Site))
        ((k - l, k + l) : Site) := by
  let a : Site := (l, k)
  let b : Site := (n - m, n + m)
  let t : Site := (k - l, k + l)
  let L : ℤ := l ^ 2 + 2 * l * k - k ^ 2
  let C : ℤ := l * (n + m) - k * (n - m)
  have hl : 0 < l := by omega
  have hL : 0 ≤ L := by
    have h := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 2 * l - k by omega)
    dsimp [L]
    nlinarith only [h, sq_nonneg l]
  have hC : 2 * l ≤ C := by
    have h₁ : 0 ≤ l * (n + m - 2) := mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ k * (m - n) := mul_nonneg (by omega) (by omega)
    dsimp [C]
    nlinarith only [h₁, h₂]
  have hha : -2 * l ≤ (allowances a b (oddSite x)).1 := by
    change -2 * l ≤ -CorrectedCellsBands.cross a (probe a (oddSite x))
    by_cases hp : 3 * k ≤ l
    · simp [a, ho, probe, CorrectedCellsBands.cross, hp]; omega
    · simp [a, ho, probe, CorrectedCellsBands.cross, hp]; omega
  have hba : (allowances a b (oddSite x)).2.2.1 = 0 := by
    simp [a, b, allowances, ho, probe, CorrectedCellsBands.cross, mulI]
  have hta : (allowances a t (oddSite x)).2.2.1 = 0 := by
    simp [a, t, allowances, ho, probe, CorrectedCellsBands.cross, mulI]
  have hh : -2 * l ≤ CorrectedCellsBands.cross a x := by
    have h := hx.1
    change (allowances a b (oddSite x)).1 ≤ CorrectedCellsBands.cross a x at h
    exact le_trans hha h
  have hb : 0 ≤ CorrectedCellsBands.cross x b := by
    have h := hx.2.2.1
    change (allowances a b (oddSite x)).2.2.1 ≤ CorrectedCellsBands.cross x b at h
    rwa [hba] at h
  have hscaled := mul_nonneg hL hb
  have hhorizontal := mul_le_mul_of_nonneg_left hh (show (0 : ℤ) ≤ 2 by omega)
  have hproj := LOppAltZeroProjection.cross_projection a b t x
  have hab : CorrectedCellsBands.cross a b = C := by
    simp [a, b, C, CorrectedCellsBands.cross]
  have hat : CorrectedCellsBands.cross a t = L := by
    simp [a, t, L, CorrectedCellsBands.cross]
    all_goals ring
  have hbt : CorrectedCellsBands.cross b t = 2 := by
    simp only [b, t, CorrectedCellsBands.cross]
    nlinarith only [hdet]
  rw [hab, hat, hbt] at hproj
  have hadd : CorrectedCellsBands.cross (x + b) t =
      CorrectedCellsBands.cross x t + 2 := by
    simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add, b, t]
    nlinarith only [hdet]
  have hscaled' : 0 ≤ C * CorrectedCellsBands.cross (x + b) t := by
    rw [hadd]
    nlinarith only [hscaled, hhorizontal, hproj, hC]
  have hresult : 0 ≤ CorrectedCellsBands.cross (x + b) t := by
    by_contra h
    have hneg : CorrectedCellsBands.cross (x + b) t < 0 := by omega
    have hprod := mul_neg_of_pos_of_neg (show 0 < C by omega) hneg
    omega
  change (allowances a t (oddSite x)).2.2.1 ≤ CorrectedCellsBands.cross (x + b) t
  rwa [hta]

/-- Both parities of the unshifted alternate band give the donor's lower
transverse inequality. -/
theorem unshifted_lower_bound (n m k l : ℤ)
    (hn : 0 < n) (hm : 5 ≤ m) (hnm : n < m)
    (hk : 0 < k) (hkl : k < l) (hdet : l * n - k * m = 1)
    (x : Site) (hx : Band ((l, k) : Site) ((n - m, n + m) : Site) 0 0 x) :
    (allowances ((l, k) : Site) ((k - l, k + l) : Site) (oddSite x)).2.2.1 ≤
      CorrectedCellsBands.cross (x + ((n - m, n + m) : Site))
        ((k - l, k + l) : Site) := by
  cases ho : oddSite x
  · simpa only [ho] using even_unshifted_lower_bound n m k l hn hm hnm hk hkl hdet x ho hx
  · simpa only [ho] using odd_unshifted_lower_bound n m k l hn hm hnm hk hkl hdet x ho hx


/-- The unshifted lower bound in the actual odd-phase exit-one registers. -/
theorem exit_one_unshifted_lower_bound (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = true) (x : Site)
    (hx : Band (vQ1 (v ++ [Digit.one])) (vP2 (v ++ [Digit.one])) 0 0 x) :
    let u := v ++ [Digit.one]
    let t := texV2 (fracEven v)
    (allowances (vQ1 u) t (oddSite x)).2.2.1 ≤
      CorrectedCellsBands.cross (x + vP2 u) t := by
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
  have hd : 5 ≤ p.den := (LOppAltZeroMargin.nonbase_denominator_bounds v hv).2.2.2.1
  have hdet := (LOppAltZeroProjection.even_register_farey_sign v).1
  simp only [hphase, if_true] at hdet
  change (fracEven v).den * p.num - (fracEven v).num * p.den = 1 at hdet
  rw [← hq] at hdet
  change Band ((q.den, q.num) : Site) ((p.num - p.den, p.num + p.den) : Site) 0 0 x at hx
  have h := unshifted_lower_bound p.num p.den q.num q.den hp'.1 hd hp'.2
    hq'.1 hq'.2 hdet x hx
  change (allowances ((q.den, q.num) : Site) (texV2 (fracEven v)) (oddSite x)).2.2.1 ≤
    CorrectedCellsBands.cross (x + ((p.num - p.den, p.num + p.den) : Site))
      (texV2 (fracEven v))
  rw [← hq]
  exact h

/-- The lower bound is the only additional condition needed to subtract
the first axis from a site already in the even band. -/
theorem band_sub_first_of_lower (a b z : Site) (ha : EvenSite a)
    (harea : 0 ≤ CorrectedCellsBands.cross a b) (hz : Band a b 0 0 z)
    (hlow : (allowances a b (oddSite z)).2.2.1 ≤
      CorrectedCellsBands.cross (z - a) b) :
    Band a b 0 0 (z - a) := by
  apply (LOppAltZeroFirstPeriodBands.band_sub_first_iff a b z ha harea hz).2
  have hcross : CorrectedCellsBands.cross (z - a) b =
      CorrectedCellsBands.cross z b - CorrectedCellsBands.cross a b := by
    simp [CorrectedCellsBands.cross]; ring
  rw [hcross] at hlow
  omega


/-- In the odd exit phase, the unshifted alternate band supplies the
reflected donor-period membership on the actual row overlap. -/
theorem exit_one_unshifted_donor_period (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = true) (x : Site)
    (hx : Band (vQ1 (v ++ [Digit.one])) (vP2 (v ++ [Digit.one])) 0 0 x)
    (hy : x + vP2 (v ++ [Digit.one]) + vQ1 (v ++ [Digit.one]) ∈ evenTile v) :
    x + vP2 (v ++ [Digit.one]) ∈ evenTile v := by
  let u := v ++ [Digit.one]
  let a := vQ1 u
  let b := vP2 u
  let t := texV2 (fracEven v)
  let z := x + b + a
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hq : (parentsAt u).even = fracEven v :=
    (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  have ha : a = texV1Even (fracEven v) := by simp [a, vQ1, hq]
  have he : EvenSite a := (LOppAltZeroAffine.period_vectors_even u).2.2.1
  have hb : EvenSite b := (LOppAltZeroAffine.period_vectors_even u).2.1
  have hpar : oddSite z = oddSite x := by
    have hea := he
    have heb := hb
    unfold EvenSite at hea heb
    have hmod : (z.1 + z.2) % 2 = (x.1 + x.2) % 2 := by
      change (x.1 + b.1 + a.1 + (x.2 + b.2 + a.2)) % 2 = (x.1 + x.2) % 2
      omega
    simp only [oddSite, hmod]
  have harea : 0 ≤ CorrectedCellsBands.cross a t := by
    have h := LOppAltZeroProjection.even_axes_cross_pos v
    rw [← ha] at h
    exact h.le
  have hz : Band a t 0 0 z := by
    have h := (CorrectedCellsBands.even_band v z).1 hy
    change Band (texV1Even (fracEven v)) (texV2 (fracEven v)) 0 0 z at h
    rwa [← ha] at h
  have hlow := exit_one_unshifted_lower_bound v hv hphase x hx
  have hsub : z - a = x + b := by dsimp [z]; abel
  have hlow' : (allowances a t (oddSite z)).2.2.1 ≤
      CorrectedCellsBands.cross (z - a) t := by
    rw [hpar, hsub]
    exact hlow
  have h := band_sub_first_of_lower a t z he harea hz hlow'
  rw [hsub, ha] at h
  change Band (texV1Even (fracEven v)) (texV2 (fracEven v)) 0 0 (x + b) at h
  exact (CorrectedCellsBands.even_band v (x + b)).2 h


/-- On the unshifted band of an actual reflected overlap, entry 4 of the
inner decomposition is read on the donor's bottom edge. -/
theorem reflected_unshifted_donor_edge (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : JointFamily.PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hphase : W1Odd (v ++ [Digit.one]) = true) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let y := x + LOppAltZeroRegister.rowOneChartOffset u v
    let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
    (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[2]? = some P ∧
      (z ∈ H.placed → z ∈ Q.placed →
        Band (vQ1 u) (vP2 u) 0 0 (z - H.off) →
        y ∈ (f (swapW v)).tOdd.dom ∧
          MixedCompatEdges.edge (SiteStrings.hWordOf (swapW v) false)
            (SiteStrings.hWordOf (swapW (swapW v)) true)
            (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hPlus y) := by
  let u := v ++ [Digit.one]
  let H := CorrectedHeadHeights.head D f u true true 1
  let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
  have hedge := LOppAltZeroFirstPeriodBands.donor_edge_of_head_local_period D hS f v hv hg x
  refine ⟨hedge.1, hedge.2.1, ?_⟩
  intro hH hQ hb
  have hover := (LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg z).1 ⟨hH, hQ⟩
  have hrow : z - H.off + vP2 u + vQ1 u ∈ evenTile v := by
    simpa only [hphase, if_true] using hover.2
  have hperiod := exit_one_unshifted_donor_period v hv hphase (z - H.off) hb hrow
  have he := hedge.2.2 hQ hperiod
  simpa only [hphase, if_true] using he

end FLatticePaper.Tiles.LOppAltZeroDonorBandBound
