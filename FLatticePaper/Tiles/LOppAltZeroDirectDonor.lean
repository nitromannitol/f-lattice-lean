import FLatticePaper.Tiles.LOppAltZeroShiftedDonor

/-! # The direct donor on the alternate bands

The upper transverse allowance follows from a half-turn of the alternate
band and the Farey projection with negative determinant. -/

namespace FLatticePaper.Tiles.LOppAltZeroDirectDonor

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open TileStepAssembly
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedCellsBands

/-- The negative Farey orientation gives the same probe choice for both
transverse axes. -/
theorem negative_farey_half_probe (n m k l : ℤ)
    (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) (hl : 5 ≤ l)
    (hdet : l * n - k * m = -1) :
    (m ≤ 2 * n ↔ l ≤ 2 * k) := by
  have hd : m * k - n * l = 1 := by nlinarith only [hdet]
  exact (LOppAltZeroDonorBandBound.farey_half_probe k l n m hk hl hn hm hd).symm

/-- The parity-dependent allowances obey the scaled projection inequality
for the negative Farey orientation. -/
theorem negative_odd_allowance_comparison (n m k l : ℤ)
    (hn : 0 < n) (hm : 5 ≤ m) (hk : 0 < k) (hkl : k < l)
    (hl : 7 ≤ l) (hdet : l * n - k * m = -1) :
    let L := l ^ 2 + 2 * l * k - k ^ 2
    let C := l * (n + m) - k * (n - m)
    C * (if l ≤ 2 * k then l - k else 3 * k - l) ≤
      L * (if m ≤ 2 * n then m - n else 3 * n - m) + 2 * (C + k) := by
  let L := l ^ 2 + 2 * l * k - k ^ 2
  let C := l * (n + m) - k * (n - m)
  change C * (if l ≤ 2 * k then l - k else 3 * k - l) ≤
    L * (if m ≤ 2 * n then m - n else 3 * n - m) + 2 * (C + k)
  have hL : l ^ 2 ≤ L := by
    have h := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 2 * l - k by omega)
    dsimp [L]
    nlinarith only [h]
  have hL0 : 0 ≤ L := by nlinarith only [hL, sq_nonneg l]
  have hmL : 0 ≤ (m - 5) * L := mul_nonneg (by omega) hL0
  have hprobes := negative_farey_half_probe n m k l hn (by omega) hk (by omega) hdet
  by_cases hp : m ≤ 2 * n
  · have hq : l ≤ 2 * k := hprobes.mp hp
    simp only [hp, hq, if_true]
    have hid : l * (L * (m - n) + 2 * (C + k) - C * (l - k)) =
        2 * (m * L + k * l + k + l ^ 2 - l) := by
      dsimp [L, C]
      calc
        _ = 2 * (m * (l ^ 2 + 2 * l * k - k ^ 2) + k * l + k + l ^ 2 - l) -
            2 * (k + l ^ 2 - l) * (l * n - k * m + 1) := by ring
        _ = _ := by rw [hdet]; ring
    have hkl' : 0 ≤ k * l := mul_nonneg (by omega) (by omega)
    have hll : 0 ≤ l * (l - 1) := mul_nonneg (by omega) (by omega)
    have hmL' : 0 ≤ m * L := mul_nonneg (by omega) hL0
    have hpos : 0 ≤ m * L + k * l + k + l ^ 2 - l := by
      nlinarith only [hkl', hll, hmL', hk]
    have hprod : 0 ≤ l * (L * (m - n) + 2 * (C + k) - C * (l - k)) := by
      rw [hid]
      omega
    by_contra h
    have hneg : L * (m - n) + 2 * (C + k) - C * (l - k) < 0 :=
      sub_neg.mpr (not_le.mp h)
    have := mul_neg_of_pos_of_neg (show 0 < l by omega) hneg
    omega
  · have hq : ¬ l ≤ 2 * k := fun h => hp (hprobes.mpr h)
    simp only [hp, hq, if_false]
    have hid : l * (L * (3 * n - m) + 2 * (C + k) - C * (3 * k - l)) =
        2 * (m * L - 2 * l ^ 2 + k - l) := by
      dsimp [L, C]
      calc
        _ = 2 * (m * (l ^ 2 + 2 * l * k - k ^ 2) - 2 * l ^ 2 + k - l) +
            2 * (k * l - k + 2 * l ^ 2 + l) * (l * n - k * m + 1) := by ring
        _ = _ := by rw [hdet]; ring
    have hll : 0 ≤ l * (l - 1) := mul_nonneg (by omega) (by omega)
    have hpos : 0 ≤ m * L - 2 * l ^ 2 + k - l := by
      nlinarith only [hmL, hL, hll, sq_nonneg l, hk]
    have hprod : 0 ≤ l * (L * (3 * n - m) + 2 * (C + k) - C * (3 * k - l)) := by
      rw [hid]
      omega
    by_contra h
    have hneg : L * (3 * n - m) + 2 * (C + k) - C * (3 * k - l) < 0 :=
      sub_neg.mpr (not_le.mp h)
    have := mul_neg_of_pos_of_neg (show 0 < l by omega) hneg
    omega


/-- A determinant band is invariant under its half-turn when both axes
have even coordinate sum. -/
theorem band_half_turn (a b z : Site) (ha : EvenSite a) (hb : EvenSite b)
    (hz : Band a b 0 0 z) :
    Band a b 0 0 (a + b + ((1 : ℤ), (-1 : ℤ)) - z) := by
  let y := a + b + ((1 : ℤ), (-1 : ℤ)) - z
  have hpar : oddSite y = oddSite z := by
    unfold EvenSite at ha hb
    have hmod : (y.1 + y.2) % 2 = (z.1 + z.2) % 2 := by
      change (a.1 + b.1 + 1 - z.1 + (a.2 + b.2 - 1 - z.2)) % 2 = _
      omega
    simp only [oddSite, hmod]
  have hsumH : (allowances a b (oddSite z)).1 + (allowances a b (oddSite z)).2.1 =
      CorrectedCellsBands.cross a (b + ((1 : ℤ), (-1 : ℤ))) := by
    simp [allowances, CorrectedCellsBands.cross, mulI]
    all_goals ring
  have hsumV : (allowances a b (oddSite z)).2.2.1 + (allowances a b (oddSite z)).2.2.2 =
      CorrectedCellsBands.cross (a + ((1 : ℤ), (-1 : ℤ))) b := by
    simp [allowances, CorrectedCellsBands.cross, mulI]
    all_goals ring
  have hH : CorrectedCellsBands.cross a y =
      CorrectedCellsBands.cross a (b + ((1 : ℤ), (-1 : ℤ))) -
        CorrectedCellsBands.cross a z := by
    simp [y, CorrectedCellsBands.cross]
    all_goals ring
  have hV : CorrectedCellsBands.cross y b =
      CorrectedCellsBands.cross (a + ((1 : ℤ), (-1 : ℤ))) b -
        CorrectedCellsBands.cross z b := by
    simp [y, CorrectedCellsBands.cross]
    all_goals ring
  change Band a b 0 0 y
  simp only [Band, Nat.cast_zero, zero_mul, add_zero, hpar] at hz ⊢
  omega

/-- The lower and upper transverse allowances sum to the determinant of
the band half-turn center. -/
theorem transverse_allowance_sum (a b : Site) (o : Bool) :
    (allowances a b o).2.2.1 + (allowances a b o).2.2.2 =
      CorrectedCellsBands.cross (a + ((1 : ℤ), (-1 : ℤ))) b := by
  simp [allowances, CorrectedCellsBands.cross, mulI]
  all_goals ring


/-- For negative Farey orientation, the lower transverse projection of
an alternate band is within four of the even-register allowance. -/
theorem negative_band_projection_lower (n m k l : ℤ)
    (hn : 0 < n) (hm : 5 ≤ m) (hnm : n < m)
    (hk : 0 < k) (hkl : k < l) (hl : 7 ≤ l)
    (hdet : l * n - k * m = -1) (y : Site)
    (hy : Band ((l, k) : Site) ((n - m, n + m) : Site) 0 0 y) :
    (allowances ((l, k) : Site) ((k - l, k + l) : Site) (oddSite y)).2.2.1 - 4 ≤
      CorrectedCellsBands.cross y ((k - l, k + l) : Site) := by
  let a : Site := (l, k)
  let b : Site := (n - m, n + m)
  let t : Site := (k - l, k + l)
  let L : ℤ := l ^ 2 + 2 * l * k - k ^ 2
  let C : ℤ := l * (n + m) - k * (n - m)
  have hL : 0 ≤ L := by
    have h := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 2 * l - k by omega)
    dsimp [L]
    nlinarith only [h, sq_nonneg l]
  have hC : 0 < C := by
    have h₁ : 0 < l * (n + m) := mul_pos (by omega) (by omega)
    have h₂ : 0 ≤ k * (m - n) := mul_nonneg (by omega) (by omega)
    dsimp [C]
    nlinarith only [h₁, h₂]
  have hab : CorrectedCellsBands.cross a b = C := by
    simp [a, b, C, CorrectedCellsBands.cross]
  have hat : CorrectedCellsBands.cross a t = L := by
    simp [a, t, L, CorrectedCellsBands.cross]
    all_goals ring
  have hbt : CorrectedCellsBands.cross b t = -2 := by
    simp only [b, t, CorrectedCellsBands.cross]
    nlinarith only [hdet]
  have hproj := LOppAltZeroProjection.cross_projection a b t y
  rw [hab, hat, hbt] at hproj
  cases ho : oddSite y
  · have hha : (allowances a b (oddSite y)).2.1 ≤ C := by
      simp only [a, b, C, allowances, ho, probe, Bool.false_eq_true, if_false]
      split_ifs <;> simp [CorrectedCellsBands.cross] <;> nlinarith
    have hba : (allowances a b (oddSite y)).2.2.1 = 0 := by
      simp [a, b, allowances, ho, probe, CorrectedCellsBands.cross, mulI]
    have hta : (allowances a t (oddSite y)).2.2.1 = 0 := by
      simp [a, t, allowances, ho, probe, CorrectedCellsBands.cross, mulI]
    have hh : CorrectedCellsBands.cross a y ≤ C := by
      have h := hy.2.1
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      exact le_trans h hha
    have hb : 0 ≤ CorrectedCellsBands.cross y b := by
      have h := hy.2.2.1
      change (allowances a b (oddSite y)).2.2.1 ≤ CorrectedCellsBands.cross y b at h
      rwa [hba] at h
    have hscaled := mul_nonneg hL hb
    have hhorizontal := mul_le_mul_of_nonneg_left hh (show (0 : ℤ) ≤ 2 by omega)
    have hscaled' : C * (0 - 4) ≤ C * CorrectedCellsBands.cross y t := by
      nlinarith only [hscaled, hhorizontal, hproj, hC]
    have hresult := le_of_mul_le_mul_left hscaled' hC
    change (allowances a t false).2.2.1 - 4 ≤ CorrectedCellsBands.cross y t
    have ht₀ := hta
    rw [ho] at ht₀
    rwa [ht₀]
  · have hha : (allowances a b (oddSite y)).2.1 = C - k := by
      simp [a, b, C, allowances, probe, ho, CorrectedCellsBands.cross]
      all_goals ring
    have hba : (allowances a b (oddSite y)).2.2.1 =
        if m ≤ 2 * n then m - n else 3 * n - m := by
      by_cases hp : m ≤ 2 * n
      · have ht : 3 * (m - n) ≤ n + m := by omega
        simp [b, allowances, ho, probe, CorrectedCellsBands.cross, mulI, hp, ht]
      · have ht : ¬ 3 * (m - n) ≤ n + m := by omega
        simp [b, allowances, ho, probe, CorrectedCellsBands.cross, mulI, hp, ht]
        all_goals omega
    have hta : (allowances a t (oddSite y)).2.2.1 =
        if l ≤ 2 * k then l - k else 3 * k - l := by
      by_cases hp : l ≤ 2 * k
      · have ht : 3 * (l - k) ≤ k + l := by omega
        simp [t, allowances, ho, probe, CorrectedCellsBands.cross, mulI, hp, ht]
      · have ht : ¬ 3 * (l - k) ≤ k + l := by omega
        simp [t, allowances, ho, probe, CorrectedCellsBands.cross, mulI, hp, ht]
        all_goals omega
    have hh : CorrectedCellsBands.cross a y ≤ C - k := by
      have h := hy.2.1
      change CorrectedCellsBands.cross a y ≤
        (allowances a b (oddSite y)).2.1 + (0 : ℤ) * CorrectedCellsBands.cross a b at h
      simpa only [zero_mul, add_zero, hha] using h
    have hb : (if m ≤ 2 * n then m - n else 3 * n - m) ≤
        CorrectedCellsBands.cross y b := by
      have h := hy.2.2.1
      change (allowances a b (oddSite y)).2.2.1 ≤ CorrectedCellsBands.cross y b at h
      rwa [hba] at h
    have hscaled := mul_le_mul_of_nonneg_left hb hL
    have hhorizontal := mul_le_mul_of_nonneg_left hh (show (0 : ℤ) ≤ 2 by omega)
    have hscalar := negative_odd_allowance_comparison n m k l hn hm hk hkl hl hdet
    change C * (if l ≤ 2 * k then l - k else 3 * k - l) ≤
      L * (if m ≤ 2 * n then m - n else 3 * n - m) + 2 * (C + k) at hscalar
    have hscaled' : C * ((if l ≤ 2 * k then l - k else 3 * k - l) - 4) ≤
        C * CorrectedCellsBands.cross y t := by
      nlinarith only [hscaled, hhorizontal, hscalar, hproj]
    have hresult := le_of_mul_le_mul_left hscaled' hC
    change (allowances a t true).2.2.1 - 4 ≤ CorrectedCellsBands.cross y t
    have ht₁ := hta
    rw [ho] at ht₁
    rwa [ht₁]


/-- The negative-orientation unshifted band lies below the upper
transverse allowance after translating by its second axis. -/
theorem negative_unshifted_upper_bound (n m k l : ℤ)
    (hn : 0 < n) (hm : 5 ≤ m) (hnm : n < m)
    (hk : 0 < k) (hkl : k < l) (hl : 7 ≤ l)
    (hpar : (l + k) % 2 = 0) (hdet : l * n - k * m = -1)
    (x : Site) (hx : Band ((l, k) : Site) ((n - m, n + m) : Site) 0 0 x) :
    CorrectedCellsBands.cross (x + ((n - m, n + m) : Site)) ((k - l, k + l) : Site) ≤
      (allowances ((l, k) : Site) ((k - l, k + l) : Site) (oddSite x)).2.2.2 := by
  let a : Site := (l, k)
  let b : Site := (n - m, n + m)
  let t : Site := (k - l, k + l)
  let y := a + b + ((1 : ℤ), (-1 : ℤ)) - x
  have ha : EvenSite a := by simpa [EvenSite, a] using hpar
  have hb : EvenSite b := by
    simp [EvenSite, b]
    all_goals omega
  have hy : Band a b 0 0 y := band_half_turn a b x ha hb hx
  have hp : oddSite y = oddSite x := by
    unfold EvenSite at ha hb
    have hmod : (y.1 + y.2) % 2 = (x.1 + x.2) % 2 := by
      change (a.1 + b.1 + 1 - x.1 + (a.2 + b.2 - 1 - x.2)) % 2 = _
      omega
    simp only [oddSite, hmod]
  have hlo := negative_band_projection_lower n m k l hn hm hnm hk hkl hl hdet y hy
  change (allowances a t (oddSite y)).2.2.1 - 4 ≤ CorrectedCellsBands.cross y t at hlo
  rw [hp] at hlo
  have hsum := transverse_allowance_sum a t (oddSite x)
  have hcross : CorrectedCellsBands.cross y t + CorrectedCellsBands.cross (x + b) t =
      CorrectedCellsBands.cross (a + ((1 : ℤ), (-1 : ℤ))) t - 4 := by
    simp only [y, a, b, t, CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]
    nlinarith only [hdet]
  change CorrectedCellsBands.cross (x + b) t ≤ (allowances a t (oddSite x)).2.2.2
  linarith only [hlo, hsum, hcross]


/-- The unshifted upper bound in the actual even register of a direct
exit by one. -/
theorem exit_one_unshifted_upper_bound (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = false) (x : Site)
    (hx : Band (vQ1 (v ++ [Digit.one])) (vP2 (v ++ [Digit.one])) 0 0 x) :
    let u := v ++ [Digit.one]
    CorrectedCellsBands.cross (x + vP2 u) (vQ2 u) ≤
      (allowances (vQ1 u) (vQ2 u) (oddSite x)).2.2.2 := by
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
  have hl : 7 ≤ q.den := by
    rw [hq]
    exact (LOppAltZeroMargin.nonbase_denominator_bounds v hv).2.2.2.2.1
  have hpar : (q.den + q.num) % 2 = 0 := by
    have h := SiteHullEven.curE_even v
    change ((fracEven v).num + (fracEven v).den) % 2 = 0 at h
    rw [← hq] at h
    omega
  have hdet := (LOppAltZeroProjection.even_register_farey_sign v).1
  simp only [hphase, Bool.false_eq_true, if_false] at hdet
  change (fracEven v).den * p.num - (fracEven v).num * p.den = -1 at hdet
  rw [← hq] at hdet
  change Band ((q.den, q.num) : Site) ((p.num - p.den, p.num + p.den) : Site) 0 0 x at hx
  have h := negative_unshifted_upper_bound p.num p.den q.num q.den hp'.1 hd hp'.2
    hq'.1 hq'.2 hl hpar hdet x hx
  change CorrectedCellsBands.cross (x + ((p.num - p.den, p.num + p.den) : Site))
      ((q.num - q.den, q.num + q.den) : Site) ≤
    (allowances ((q.den, q.num) : Site) ((q.num - q.den, q.num + q.den) : Site)
      (oddSite x)).2.2.2
  exact h

/-- The upper transverse inequality turns a first-axis overlap of the
actual even register into membership at the untranslated point. -/
theorem donor_period_of_upper (v : Word) (x : Site)
    (hy : x + vP2 (v ++ [Digit.one]) - vQ1 (v ++ [Digit.one]) ∈ evenTile v)
    (hupper : let u := v ++ [Digit.one]
      CorrectedCellsBands.cross (x + vP2 u) (vQ2 u) ≤
        (allowances (vQ1 u) (vQ2 u) (oddSite x)).2.2.2) :
    x + vP2 (v ++ [Digit.one]) ∈ evenTile v := by
  let u := v ++ [Digit.one]
  let a := vQ1 u
  let b := vP2 u
  let t := vQ2 u
  let z := x + b - a
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hq : (parentsAt u).even = fracEven v :=
    (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  have ha : a = texV1Even (fracEven v) := by simp [a, vQ1, hq]
  have ht : t = texV2 (fracEven v) := by simp [t, vQ2, hq]
  have he : EvenSite a := (LOppAltZeroAffine.period_vectors_even u).2.2.1
  have hb : EvenSite b := (LOppAltZeroAffine.period_vectors_even u).2.1
  have hpar : oddSite z = oddSite x := by
    have hea := he
    have heb := hb
    unfold EvenSite at hea heb
    have hmod : (z.1 + z.2) % 2 = (x.1 + x.2) % 2 := by
      change (x.1 + b.1 - a.1 + (x.2 + b.2 - a.2)) % 2 = _
      omega
    simp only [oddSite, hmod]
  have harea : 0 ≤ CorrectedCellsBands.cross a t := by
    have h := LOppAltZeroProjection.even_axes_cross_pos v
    rw [← ha, ← ht] at h
    exact h.le
  have hz : Band a t 0 0 z := by
    have h := (CorrectedCellsBands.even_band v z).1 hy
    change Band (texV1Even (fracEven v)) (texV2 (fracEven v)) 0 0 z at h
    rwa [← ha, ← ht] at h
  have hsub : z + a = x + b := by dsimp [z]; abel
  have hcross : CorrectedCellsBands.cross (z + a) t =
      CorrectedCellsBands.cross z t + CorrectedCellsBands.cross a t := by
    simp [CorrectedCellsBands.cross]
    all_goals ring
  have hbound : CorrectedCellsBands.cross z t ≤
      (allowances a t (oddSite z)).2.2.2 - CorrectedCellsBands.cross a t := by
    change CorrectedCellsBands.cross (x + b) t ≤ (allowances a t (oddSite x)).2.2.2 at hupper
    rw [← hpar, ← hsub, hcross] at hupper
    linarith only [hupper]
  have h := (LOppAltZeroFirstPeriodBands.band_add_first_iff a t z he harea hz).2 hbound
  rw [hsub, ha, ht] at h
  exact (CorrectedCellsBands.even_band v (x + b)).2 h


/-- Both alternate bands satisfy the donor-period inclusion in the
non-reflected exit phase. -/
theorem direct_donor_period (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = false) (x : Site)
    (hx : x ∈ altOddT v)
    (hy : x + vP2 (v ++ [Digit.one]) - vQ1 (v ++ [Digit.one]) ∈ evenTile v) :
    x + vP2 (v ++ [Digit.one]) ∈ evenTile v := by
  let u := v ++ [Digit.one]
  let g := vP2 v - vQ1 v
  have hprev : W1Odd v = true := by
    have h := ConnectedAltL.W1Odd_snoc_one v
    rw [hphase] at h
    cases hp : W1Odd v <;> simp [hp] at h ⊢
  have haxes := AltParentSharedSites.axes_at v true
  have ha : vP1 v + vQ1 v = vQ1 u := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.2.1.symm
  have hb : vP2 v + vQ2 v = vP2 u := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.1.symm
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hv false
  have hpoly := mixed x
  change x ∈ altOddT v ↔
    Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 x ∨
      Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
        (x - (vP2 v + (-(parentsAt v).odd.det (parentsAt v).even) • vQ1 v)) at hpoly
  rw [AltParentSharedSites.phase_at v] at hpoly
  have hcover : Band (vQ1 u) (vP2 u) 0 0 x ∨ Band (vQ1 u) (vP2 u) 0 0 (x - g) := by
    have h := hpoly.1 hx
    simpa [hprev, ha, hb, g, sub_eq_add_neg] using h
  apply donor_period_of_upper v x hy
  rcases hcover with hunshifted | hshifted
  · exact exit_one_unshifted_upper_bound v hv hphase x hunshifted
  · apply LOppAltZeroShiftedDonor.direct_shifted_upper_transfer v hv hphase x
    exact exit_one_unshifted_upper_bound v hv hphase (x - g) hshifted

/-- Every actual added-head overlap in the direct phase is read on the
top edge of the rotated odd donor. -/
theorem direct_donor_edge (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hphase : W1Odd (v ++ [Digit.one]) = false) (x : Site) :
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
        y ∈ (f (swapW v)).tOdd.dom ∧
          MixedCompatEdges.edge (SiteStrings.hWordOf (swapW v) false)
            (SiteStrings.hWordOf (swapW (swapW v)) true)
            (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v))) .hMinus y) := by
  let u := v ++ [Digit.one]
  let H := CorrectedHeadHeights.head D f u true true 1
  let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
  have hedge := LOppAltZeroFirstPeriodBands.donor_edge_of_head_local_period D hS f v hv hg x
  refine ⟨hedge.1, hedge.2.1, ?_⟩
  intro hH hQ
  have hover := (LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg z).1 ⟨hH, hQ⟩
  have hrow : z - H.off + vP2 u - vQ1 u ∈ evenTile v := by
    simpa only [hphase, Bool.false_eq_true, if_false] using hover.2
  have hperiod := direct_donor_period v hv hphase (z - H.off) hover.1 hrow
  have he := hedge.2.2 hQ hperiod
  simpa only [hphase, Bool.false_eq_true, if_false] using he

end FLatticePaper.Tiles.LOppAltZeroDirectDonor
