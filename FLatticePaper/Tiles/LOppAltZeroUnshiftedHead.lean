import FLatticePaper.Tiles.LOppAltZeroHeadSupport

/-! # The unshifted alternate band at the head overlap

The transverse gap between the two alternate bands exceeds the allowance
width left by one first period of the even register. -/

namespace FLatticePaper.Tiles.LOppAltZeroUnshiftedHead

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedCellsBands

/-- The transverse allowance remaining after subtracting one area is at
most twice the sum of the even axis coordinates. -/
theorem even_band_period_width (k l : ℤ) (hk : 0 < k) (hkl : k < l) (o : Bool) :
    let a : Site := (l, k)
    let t : Site := (k - l, k + l)
    (allowances a t o).2.2.2 - CorrectedCellsBands.cross a t - (allowances a t o).2.2.1 ≤
      2 * (k + l) := by
  let a : Site := (l, k)
  let t : Site := (k - l, k + l)
  have hlow : -l ≤ (allowances a t o).2.2.1 := by
    cases o <;> simp [a, t, allowances, probe, CorrectedCellsBands.cross, mulI] <;>
      (try split_ifs) <;> omega
  have hsum := LOppAltZeroDirectDonor.transverse_allowance_sum a t o
  have hunit : CorrectedCellsBands.cross (a + ((1 : ℤ), (-1 : ℤ))) t =
      CorrectedCellsBands.cross a t + 2 * k := by
    simp [a, t, CorrectedCellsBands.cross]; ring
  rw [hunit] at hsum
  linarith only [hlow, hsum]

/-- In the reflected phase the shifted alternate band has a transverse
gap of at least three axis-coordinate sums minus two. -/
theorem reflected_gap_margin (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = true) :
    let u := v ++ [Digit.one]
    3 * ((vQ1 u).1 + (vQ1 u).2) - 2 ≤
      CorrectedCellsBands.cross (vP2 v + vQ1 v) (vQ2 u) := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have hp := SiteScope.proper_of_not_base v hv
  change 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den at hp
  have hden := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  have hq₃ : 3 ≤ q.den := hden.2.1
  have hvo : W1Odd v = false := by
    have h := ConnectedAltL.W1Odd_snoc_one v
    rw [hphase] at h
    cases ho : W1Odd v <;> simp [ho] at h ⊢
  have hdet : p.num * q.den - q.num * p.den = -1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hvo, Fraction.det] at h
    dsimp [p, q]
    nlinarith only [h]
  have h₁ : 0 ≤ (q.den - 3) * (2 * p.den + q.den + 2 * p.num + q.num) :=
    mul_nonneg (by omega) (by omega)
  have h₂ : 0 ≤ q.num * (2 * p.den + q.den - 2 * p.num - q.num) :=
    mul_nonneg (by omega) (by omega)
  simp only [vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step, Parents.current,
    Parents.combine, texV2, texV1Even, CorrectedCellsBands.cross,
    Prod.fst_add, Prod.snd_add, one_mul]
  dsimp [p, q] at hdet h₁ h₂
  nlinarith only [hdet, h₁, h₂]

/-- In the direct phase the same gap has the opposite sign. -/
theorem direct_gap_margin (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = false) :
    let u := v ++ [Digit.one]
    CorrectedCellsBands.cross (vP2 v - vQ1 v) (vQ2 u) ≤
      -(3 * ((vQ1 u).1 + (vQ1 u).2) - 2) := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have hp := SiteScope.proper_of_not_base v hv
  change 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den at hp
  have hden := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  have hq₃ : 3 ≤ q.den := hden.2.1
  have hvo : W1Odd v = true := by
    have h := ConnectedAltL.W1Odd_snoc_one v
    rw [hphase] at h
    cases ho : W1Odd v <;> simp [ho] at h ⊢
  have hdet : p.num * q.den - q.num * p.den = 1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hvo, Fraction.det] at h
    dsimp [p, q]
    nlinarith only [h]
  have h₁ : 0 ≤ (q.den - 3) * (2 * p.den + q.den + 2 * p.num + q.num) :=
    mul_nonneg (by omega) (by omega)
  have h₂ : 0 ≤ q.num * (2 * p.den + q.den - 2 * p.num - q.num) :=
    mul_nonneg (by omega) (by omega)
  simp only [vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step, Parents.current,
    Parents.combine, texV2, texV1Even, CorrectedCellsBands.cross,
    Prod.fst_sub, Prod.snd_sub, one_mul]
  dsimp [p, q] at hdet h₁ h₂
  nlinarith only [hdet, h₁, h₂]


/-- The upper transverse test for a first-axis translate, written at the
untranslated site. -/
theorem band_add_first_upper (a b x : Site) (ha : EvenSite a)
    (hx : Band a b 0 0 (x + a)) :
    CorrectedCellsBands.cross x b + CorrectedCellsBands.cross a b ≤
      (allowances a b (oddSite x)).2.2.2 := by
  have hpar : oddSite (x + a) = oddSite x := by
    unfold EvenSite at ha
    have hmod : ((x + a).1 + (x + a).2) % 2 = (x.1 + x.2) % 2 := by
      simp only [Prod.fst_add, Prod.snd_add]
      omega
    simp only [oddSite, hmod]
  have hcross : CorrectedCellsBands.cross (x + a) b =
      CorrectedCellsBands.cross x b + CorrectedCellsBands.cross a b := by
    simp [CorrectedCellsBands.cross]; ring
  have h := hx.2.2.2
  simpa only [Nat.cast_zero, zero_mul, add_zero, hpar, hcross] using h

/-- The lower transverse test for a negative first-axis translate, written
at the untranslated site. -/
theorem band_sub_first_lower (a b x : Site) (ha : EvenSite a)
    (hx : Band a b 0 0 (x - a)) :
    (allowances a b (oddSite x)).2.2.1 + CorrectedCellsBands.cross a b ≤
      CorrectedCellsBands.cross x b := by
  have hpar : oddSite (x - a) = oddSite x := by
    unfold EvenSite at ha
    have hmod : ((x - a).1 + (x - a).2) % 2 = (x.1 + x.2) % 2 := by
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
    simp only [oddSite, hmod]
  have hcross : CorrectedCellsBands.cross (x - a) b =
      CorrectedCellsBands.cross x b - CorrectedCellsBands.cross a b := by
    simp [CorrectedCellsBands.cross]; ring
  have h := hx.2.2.1
  simp only [hpar, hcross] at h
  omega

/-- At an exit by one, the even register axes are those of the preceding
even tile. -/
theorem exit_even_axes (v : Word) :
    let u := v ++ [Digit.one]
    vQ1 u = texV1Even (fracEven v) ∧ vQ2 u = texV2 (fracEven v) := by
  let u := v ++ [Digit.one]
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hq : (parentsAt u).even = fracEven v :=
    (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  change vQ1 u = texV1Even (fracEven v) ∧ vQ2 u = texV2 (fracEven v)
  simp only [vQ1, vQ2, hq, and_self]

/-- The exit-one even register has positive axes, and its allowance width
is controlled by the sum of the axis coordinates. -/
theorem exit_even_width (v : Word) (o : Bool) :
    let u := v ++ [Digit.one]
    let a := vQ1 u
    let t := vQ2 u
    2 < a.1 + a.2 ∧
      (allowances a t o).2.2.2 - CorrectedCellsBands.cross a t - (allowances a t o).2.2.1 ≤
        2 * (a.1 + a.2) := by
  let u := v ++ [Digit.one]
  let a := vQ1 u
  let t := vQ2 u
  have ha : a = texV1Even (fracEven v) := (exit_even_axes v).1
  have ht : t = texV2 (fracEven v) := (exit_even_axes v).2
  have hp := SiteHullEven.curE_pos_lt v
  change 0 < (fracEven v).num ∧ (fracEven v).num < (fracEven v).den at hp
  change 2 < a.1 + a.2 ∧
    (allowances a t o).2.2.2 - CorrectedCellsBands.cross a t - (allowances a t o).2.2.1 ≤
      2 * (a.1 + a.2)
  constructor
  · rw [ha]
    simp only [texV1Even]
    omega
  · have h := even_band_period_width (fracEven v).num (fracEven v).den hp.1 hp.2 o
    simpa [ha, ht, texV1Even, texV2, add_comm] using h


/-- Translating by an even site preserves the parity used by the band
allowances. -/
theorem oddSite_add_even (x a : Site) (ha : EvenSite a) : oddSite (x + a) = oddSite x := by
  have h := LOppAltZeroShiftedDonor.oddSite_sub_even (x + a) a ha
  have he : x + a - a = x := by abel
  rw [he] at h
  exact h.symm

/-- The shifted alternate band cannot meet the reflected-phase row. -/
theorem reflected_shifted_band_disjoint (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = true) (r : Site)
    (hx : Band (vQ1 (v ++ [Digit.one])) (vP2 (v ++ [Digit.one])) 0 0
      (r - (vP2 v + vQ1 v)))
    (hy : r + vP2 (v ++ [Digit.one]) + vQ1 (v ++ [Digit.one]) ∈ evenTile v) : False := by
  let u := v ++ [Digit.one]
  let a := vQ1 u
  let b := vP2 u
  let t := vQ2 u
  let g := vP2 v + vQ1 v
  have ha : a = texV1Even (fracEven v) := (exit_even_axes v).1
  have ht : t = texV2 (fracEven v) := (exit_even_axes v).2
  have hea : EvenSite a := (LOppAltZeroAffine.period_vectors_even u).2.2.1
  have heb : EvenSite b := (LOppAltZeroAffine.period_vectors_even u).2.1
  have hparg : oddSite (r - g) = oddSite r :=
    LOppAltZeroShiftedDonor.oddSite_sub_even r g (LOppAltZeroShiftedDonor.shifted_gap_even v)
  have hparb : oddSite (r + b) = oddSite r := oddSite_add_even r b heb
  have hband : Band a t 0 0 (r + b + a) := by
    have h := (CorrectedCellsBands.even_band v (r + b + a)).1 hy
    change Band (texV1Even (fracEven v)) (texV2 (fracEven v)) 0 0 (r + b + a) at h
    rwa [← ha, ← ht] at h
  have hrow := band_add_first_upper a t (r + b) hea hband
  rw [hparb] at hrow
  have hlo := LOppAltZeroDonorBandBound.exit_one_unshifted_lower_bound v hv hphase (r - g) hx
  change (allowances a (texV2 (fracEven v)) (oddSite (r - g))).2.2.1 ≤
    CorrectedCellsBands.cross (r - g + b) (texV2 (fracEven v)) at hlo
  rw [← ht, hparg] at hlo
  have hcross : CorrectedCellsBands.cross (r - g + b) t =
      CorrectedCellsBands.cross (r + b) t - CorrectedCellsBands.cross g t := by
    simp [CorrectedCellsBands.cross]; ring
  rw [hcross] at hlo
  have hwidth := exit_even_width v (oddSite r)
  have hgap := reflected_gap_margin v hv hphase
  linarith only [hrow, hlo, hwidth.1, hwidth.2, hgap]

/-- The shifted alternate band cannot meet the direct-phase row. -/
theorem direct_shifted_band_disjoint (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = false) (r : Site)
    (hx : Band (vQ1 (v ++ [Digit.one])) (vP2 (v ++ [Digit.one])) 0 0
      (r - (vP2 v - vQ1 v)))
    (hy : r + vP2 (v ++ [Digit.one]) - vQ1 (v ++ [Digit.one]) ∈ evenTile v) : False := by
  let u := v ++ [Digit.one]
  let a := vQ1 u
  let b := vP2 u
  let t := vQ2 u
  let g := vP2 v - vQ1 v
  have ha : a = texV1Even (fracEven v) := (exit_even_axes v).1
  have ht : t = texV2 (fracEven v) := (exit_even_axes v).2
  have hea : EvenSite a := (LOppAltZeroAffine.period_vectors_even u).2.2.1
  have heb : EvenSite b := (LOppAltZeroAffine.period_vectors_even u).2.1
  have hparg : oddSite (r - g) = oddSite r :=
    LOppAltZeroShiftedDonor.oddSite_sub_even r g (LOppAltZeroShiftedDonor.direct_gap_even v)
  have hparb : oddSite (r + b) = oddSite r := oddSite_add_even r b heb
  have hband : Band a t 0 0 (r + b - a) := by
    have h := (CorrectedCellsBands.even_band v (r + b - a)).1 hy
    change Band (texV1Even (fracEven v)) (texV2 (fracEven v)) 0 0 (r + b - a) at h
    rwa [← ha, ← ht] at h
  have hrow := band_sub_first_lower a t (r + b) hea hband
  rw [hparb] at hrow
  have hhi := LOppAltZeroDirectDonor.exit_one_unshifted_upper_bound v hv hphase (r - g) hx
  change CorrectedCellsBands.cross (r - g + b) t ≤
    (allowances a t (oddSite (r - g))).2.2.2 at hhi
  rw [hparg] at hhi
  have hcross : CorrectedCellsBands.cross (r - g + b) t =
      CorrectedCellsBands.cross (r + b) t - CorrectedCellsBands.cross g t := by
    simp [CorrectedCellsBands.cross]; ring
  rw [hcross] at hhi
  have hwidth := exit_even_width v (oddSite r)
  have hgap := direct_gap_margin v hv hphase
  linarith only [hrow, hhi, hwidth.1, hwidth.2, hgap]


/-- An alternate head site meeting the actual row belongs to the
unshifted alternate band in either phase. -/
theorem overlap_in_unshifted_band (v : Word) (hv : ¬ IsBase v) (r : Site)
    (hr : r ∈ altOddT v)
    (hrow : let u := v ++ [Digit.one]
      if W1Odd u then r + vP2 u + vQ1 u ∈ evenTile v
      else r + vP2 u - vQ1 u ∈ evenTile v) :
    Band (vQ1 (v ++ [Digit.one])) (vP2 (v ++ [Digit.one])) 0 0 r := by
  let u := v ++ [Digit.one]
  let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
  change (if W1Odd u then r + vP2 u + vQ1 u ∈ evenTile v
    else r + vP2 u - vQ1 u ∈ evenTile v) at hrow
  have haxes := AltParentSharedSites.axes_at v true
  have ha : vP1 v + vQ1 v = vQ1 u := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.2.1.symm
  have hb : vP2 v + vQ2 v = vP2 u := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.1.symm
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hv false
  have hpoly := mixed r
  change r ∈ altOddT v ↔
    Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 r ∨
      Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
        (r - (vP2 v + (-(parentsAt v).odd.det (parentsAt v).even) • vQ1 v)) at hpoly
  rw [AltParentSharedSites.phase_at v] at hpoly
  have hcover : Band (vQ1 u) (vP2 u) 0 0 r ∨ Band (vQ1 u) (vP2 u) 0 0 (r - gap) := by
    have h := hpoly.1 hr
    cases hp : W1Odd v <;> simpa [hp, ha, hb, gap] using h
  rcases hcover with h | h
  · exact h
  · cases hp : W1Odd v
    · have hu : W1Odd u = true := by
        simpa only [hp, Bool.not_false] using ConnectedAltL.W1Odd_snoc_one v
      simp only [hu, if_true] at hrow
      have hs : Band (vQ1 u) (vP2 u) 0 0 (r - (vP2 v + vQ1 v)) := by
        simpa [gap, hp] using h
      exact (reflected_shifted_band_disjoint v hv hu r hs hrow).elim
    · have hu : W1Odd u = false := by
        simpa only [hp, Bool.not_true] using ConnectedAltL.W1Odd_snoc_one v
      simp only [hu, Bool.false_eq_true, if_false] at hrow
      have hs : Band (vQ1 u) (vP2 u) 0 0 (r - (vP2 v - vQ1 v)) := by
        simpa [gap, hp, sub_eq_add_neg] using h
      exact (direct_shifted_band_disjoint v hv hu r hs hrow).elim

/-- The actual added-head intersection lies in the unshifted alternate
band, with the inner and outer registered entries retained. -/
theorem actual_overlap_in_unshifted_band (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
    (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[2]? = some P ∧
      (z ∈ H.placed → z ∈ Q.placed →
        Band (vQ1 u) (vP2 u) 0 0 (z - H.off)) := by
  let u := v ++ [Digit.one]
  let H := CorrectedHeadHeights.head D f u true true 1
  let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
  have he := LOppAltZeroFirstPeriodBands.donor_edge_of_head_local_period D hS f v hv hg x
  refine ⟨he.1, he.2.1, ?_⟩
  intro hH hQ
  have hover := (LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg z).1 ⟨hH, hQ⟩
  exact overlap_in_unshifted_band v hv (z - H.off) hover.1 hover.2


/-- In the reflected phase the unshifted head site also lies in the
first-period overlap of the even register after the transverse move. -/
theorem reflected_common_even_overlap (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = true) (r : Site)
    (hr : r ∈ altOddT v)
    (hrow : r + vP2 (v ++ [Digit.one]) + vQ1 (v ++ [Digit.one]) ∈ evenTile v) :
    let u := v ++ [Digit.one]
    Band (vQ1 u) (vP2 u) 0 0 r ∧
      r + vP2 u ∈ evenTile v ∧ r + vP2 u + vQ1 u ∈ evenTile v := by
  have hrow' : let u := v ++ [Digit.one]
      if W1Odd u then r + vP2 u + vQ1 u ∈ evenTile v
      else r + vP2 u - vQ1 u ∈ evenTile v := by
    simpa only [hphase, if_true] using hrow
  exact ⟨overlap_in_unshifted_band v hv r hr hrow',
    LOppAltZeroShiftedDonor.reflected_donor_period v hv hphase r hr hrow, hrow⟩

/-- The direct phase has the same even first-period overlap after moving
the head-local site back by the even first period. -/
theorem direct_common_even_overlap (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = false) (r : Site)
    (hr : r ∈ altOddT v)
    (hrow : r + vP2 (v ++ [Digit.one]) - vQ1 (v ++ [Digit.one]) ∈ evenTile v) :
    let u := v ++ [Digit.one]
    let s := r - vQ1 u
    Band (vQ1 u) (vP2 u) 0 0 (s + vQ1 u) ∧
      s + vP2 u ∈ evenTile v ∧ s + vP2 u + vQ1 u ∈ evenTile v := by
  let u := v ++ [Digit.one]
  let s := r - vQ1 u
  have hrow' : let u := v ++ [Digit.one]
      if W1Odd u then r + vP2 u + vQ1 u ∈ evenTile v
      else r + vP2 u - vQ1 u ∈ evenTile v := by
    simpa only [hphase, Bool.false_eq_true, if_false] using hrow
  have hband := overlap_in_unshifted_band v hv r hr hrow'
  have hperiod := LOppAltZeroDirectDonor.direct_donor_period v hv hphase r hr hrow
  have he₁ : s + vQ1 u = r := by dsimp [s]; abel
  have he₂ : s + vP2 u = r + vP2 u - vQ1 u := by dsimp [s]; abel
  have he₃ : s + vP2 u + vQ1 u = r + vP2 u := by dsimp [s]; abel
  change Band (vQ1 u) (vP2 u) 0 0 (s + vQ1 u) ∧
    s + vP2 u ∈ evenTile v ∧ s + vP2 u + vQ1 u ∈ evenTile v
  rw [he₃, he₁, he₂]
  exact ⟨hband, hrow, hperiod⟩


/-- In an exit by one, the odd first period is the sum of the current
and preceding even first periods. -/
theorem odd_even_first_period_relation (v : Word) :
    vP1 (v ++ [Digit.one]) = vQ1 (v ++ [Digit.one]) + vQ1 v := by
  apply Prod.ext <;>
    simp [vP1, vQ1, parentsAt_append_singleton, Parents.step, Parents.current,
      Parents.combine, texV1Odd, texV1Even] <;> ring

/-- The direct head trace is the odd first-period overlap at the site
obtained by subtracting the current even first period. -/
theorem direct_head_support_common_site (D : JointData) (f : Word → JSlice) (v : Word)
    (hphase : W1Odd v = true) (x : Site) :
    let u := v ++ [Digit.one]
    let H := CorrectedHeadHeights.head D f u true true 1
    let y := x + LOppAltZeroHeadTrace.headChartOffset D f v Digit.one 1
    let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
    let s := z - H.off - vQ1 u
    (y ∈ evenTile (swapW v) ∧ y + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v)) ↔
      (s ∈ oddTile v ∧ s + vP1 u ∈ oddTile v) := by
  let u := v ++ [Digit.one]
  let H := CorrectedHeadHeights.head D f u true true 1
  let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
  let r := z - H.off
  let s := r - vQ1 u
  have hA := odd_even_first_period_relation v
  have he₁ : r + vQ1 v - vP1 u = s := by rw [hA]; dsimp [s]; abel
  have he₂ : r + vQ1 v = s + vP1 u := by rw [hA]; dsimp [s]; abel
  have h := LOppAltZeroHeadSupport.direct_head_support_iff D f v hphase x
  let y := x + LOppAltZeroHeadTrace.headChartOffset D f v Digit.one 1
  let b := texV2 (fracEven (swapW v))
  change (y ∈ evenTile (swapW v) ↔ r + vQ1 v ∈ oddTile v) ∧
    (y + b ∈ evenTile (swapW v) ↔ r + vQ1 v - vP1 u ∈ oddTile v) at h
  have hh := and_congr h.1 h.2
  rw [he₁, he₂] at hh
  exact hh.trans and_comm

end FLatticePaper.Tiles.LOppAltZeroUnshiftedHead
