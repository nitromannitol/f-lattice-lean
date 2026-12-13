import FLatticePaper.Tiles.LOppAltZeroUnshiftedHead
import FLatticePaper.Tiles.H3Data
import FLatticePaper.Tiles.CellExtremes

/-! # Projection of the common even-register overlap

The left boundary walk bounds the common site, and the Farey determinant
projects its even and alternate band coordinates to the odd axes. -/

namespace FLatticePaper.Tiles.LOppAltZeroOddBandProjection

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open StandardBoundary CorrectedCellsBands LCorrecProps

/-- A point in the first-period overlap of an even tile lies in the exact
coordinate box of its reflected left boundary walk. -/
theorem even_first_overlap_box (v : Word) (y : Site) (hy : y ∈ evenTile v)
    (hy' : y + texV1Even (fracEven v) ∈ evenTile v) :
    let k := (fracEven v).num
    let l := (fracEven v).den
    k - l + 1 ≤ y.1 ∧ y.1 ≤ 0 ∧ -2 * l + 1 ≤ y.1 - y.2 ∧ y.1 - y.2 ≤ 0 := by
  let w := evenRight v
  let z := F2Word.sum w - y
  have hwalk : z ∈ F2Word.walk 0 w := OverlapSides.even_left_of_overlap v y hy hy'
  have hletters : ∀ a ∈ w, a = Unit4.i ∨ a = Unit4.negOne :=
    OverlapSides.letters_w2 (admissible_evenStandard v).2
  have hcnt : (F2Word.sum w).2 = cntI w :=
    sum_snd w (fun a ha => by rcases hletters a ha with h | h <;> simp [h])
  have hsum : F2Word.sum w =
      ((fracEven v).num - (fracEven v).den + 1, (fracEven v).num + (fracEven v).den) := by
    have h := H3Data.sum_evenRight_eq v
    exact h
  have hbox := CellExtremes.walk_range_i_neg w hletters (0, 0) z hwalk
  rw [← hcnt] at hbox
  dsimp [z] at hbox
  rw [hsum] at hbox
  simp only [zero_add] at hbox
  omega

/-- The first-period overlap in exit-one register coordinates has the
same left-walk box. -/
theorem exit_even_overlap_box (v : Word) (y : Site) (hy : y ∈ evenTile v)
    (hy' : y + vQ1 (v ++ [Digit.one]) ∈ evenTile v) :
    let a := vQ1 (v ++ [Digit.one])
    a.2 - a.1 + 1 ≤ y.1 ∧ y.1 ≤ 0 ∧
      -2 * a.1 + 1 ≤ y.1 - y.2 ∧ y.1 - y.2 ≤ 0 := by
  have ha := (LOppAltZeroUnshiftedHead.exit_even_axes v).1
  have hy'' : y + texV1Even (fracEven v) ∈ evenTile v := by rwa [← ha]
  have h := even_first_overlap_box v y hy hy''
  simpa [ha, texV1Even] using h

/-- The transverse determinants of consecutive Farey axes are related by
the difference of the two physical coordinates. -/
theorem transverse_projection (n m k l : ℤ) (s : Site) :
    let b : Site := (n - m, n + m)
    let t : Site := (k - l, k + l)
    let y := s + b
    l * CorrectedCellsBands.cross s b =
      m * CorrectedCellsBands.cross y t + (l * n - k * m) * (y.1 - y.2) := by
  dsimp only
  simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
  ring

/-- The doubled odd longitudinal determinant is projected from the
even first axis with its exact Farey correction. -/
theorem longitudinal_projection (n m k l : ℤ) (s : Site) :
    l * CorrectedCellsBands.cross ((2 * m, 2 * n) : Site) s =
      2 * m * CorrectedCellsBands.cross ((l, k) : Site) s - 2 * (l * n - k * m) * s.1 := by
  simp only [CorrectedCellsBands.cross]
  ring


/-- On the even first-period overlap, the transverse determinant is in
the parity-dependent left strip. -/
theorem even_first_overlap_strip (v : Word) (y : Site) (hy : y ∈ evenTile v)
    (hy' : y + texV1Even (fracEven v) ∈ evenTile v) :
    let a := texV1Even (fracEven v)
    let t := texV2 (fracEven v)
    let d := (allowances a t (oddSite y)).2.2.1
    d ≤ CorrectedCellsBands.cross y t ∧
      CorrectedCellsBands.cross y t ≤ 2 * (fracEven v).num - d := by
  let a := texV1Even (fracEven v)
  let t := texV2 (fracEven v)
  let d := (allowances a t (oddSite y)).2.2.1
  have hp := SiteHullEven.curE_even v
  change ((fracEven v).num + (fracEven v).den) % 2 = 0 at hp
  have he : EvenSite a := by
    simp only [EvenSite, a, texV1Even]
    omega
  have harea : 0 ≤ CorrectedCellsBands.cross a t :=
    (LOppAltZeroProjection.even_axes_cross_pos v).le
  have hb : Band a t 0 0 y := (CorrectedCellsBands.even_band v y).1 hy
  have hb' : Band a t 0 0 (y + a) := (CorrectedCellsBands.even_band v (y + a)).1 hy'
  have hlo : d ≤ CorrectedCellsBands.cross y t := by
    have h := hb.2.2.1
    simpa only [Nat.cast_zero, zero_mul, add_zero] using h
  have hhi := (LOppAltZeroFirstPeriodBands.band_add_first_iff a t y he harea hb).1 hb'
  have hsum := LOppAltZeroDirectDonor.transverse_allowance_sum a t (oddSite y)
  have hcenter : CorrectedCellsBands.cross (a + ((1 : ℤ), (-1 : ℤ))) t =
      CorrectedCellsBands.cross a t + 2 * (fracEven v).num := by
    (simp [a, t, texV1Even, texV2, CorrectedCellsBands.cross]; ring)
  rw [hcenter] at hsum
  exact ⟨hlo, by linarith only [hhi, hsum]⟩

/-- The probes at slope one third agree for consecutive fractions with
nonbase denominators. -/
theorem farey_third_probe (n m k l : ℤ) (hm : 5 ≤ m) (hl : 7 ≤ l)
    (hdet : l * n - k * m = 1 ∨ l * n - k * m = -1) :
    (3 * n ≤ m ↔ 3 * k ≤ l) := by
  have hd : -1 ≤ l * n - k * m ∧ l * n - k * m ≤ 1 := by
    rcases hdet with h | h <;> constructor <;> linarith
  constructor
  · intro hp
    by_contra hq
    have h₁ : 0 ≤ l * (m - 3 * n) := mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ m * (3 * k - l - 1) := mul_nonneg (by omega) (by omega)
    nlinarith only [h₁, h₂, hd.1, hm]
  · intro hq
    by_contra hp
    have h₁ : 0 ≤ l * (3 * n - m - 1) := mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ m * (l - 3 * k) := mul_nonneg (by omega) (by omega)
    nlinarith only [h₁, h₂, hd.2, hl]

/-- The probes at slope one half also agree in either Farey orientation. -/
theorem farey_half_probe_both (n m k l : ℤ) (hn : 0 < n) (hm : 5 ≤ m)
    (hk : 0 < k) (hl : 7 ≤ l)
    (hdet : l * n - k * m = 1 ∨ l * n - k * m = -1) :
    (m ≤ 2 * n ↔ l ≤ 2 * k) := by
  rcases hdet with h | h
  · exact LOppAltZeroDonorBandBound.farey_half_probe n m k l hn hm hk (by omega) h
  · exact LOppAltZeroDirectDonor.negative_farey_half_probe n m k l hn (by omega) hk (by omega) h

/-- The exit-one registers of a nonbase word satisfy the denominator,
numerator and separation bounds needed for both projections. -/
theorem exit_register_sizes (v : Word) (hv : ¬ IsBase v) :
    let u := v ++ [Digit.one]
    let p := (parentsAt u).odd
    let q := (parentsAt u).even
    0 < p.num ∧ p.num < p.den ∧ 5 ≤ p.den ∧
      3 ≤ q.num ∧ q.num < q.den ∧ 7 ≤ q.den ∧ 2 ≤ q.den - p.den := by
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
  have hn := SiteScope.proper_of_not_base v hv
  have hd := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  have hp5 : 5 ≤ p.den := hd.2.2.2.1
  have hq7 : 7 ≤ q.den := by rw [hq]; exact hd.2.2.2.2.1
  have hnum : q.num = 2 * (parentsAt v).odd.num + (parentsAt v).even.num := by
    simp [q, u, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine]
  have hdiff : q.den - p.den = (parentsAt v).odd.den := by
    (simp [q, p, u, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine]; ring)
  refine ⟨hp'.1, hp'.2, hp5, ?_, hq'.2, hq7, ?_⟩
  · rw [hnum]
    omega
  · rw [hdiff]
    exact hd.1


/-- The lower transverse allowance for axes `(l,k)` and `(n-m,n+m)`;
it depends only on the second axis and site parity. -/
def transverseCost (n m : ℤ) (odd : Bool) : ℤ :=
  if odd then (if m ≤ 2 * n then m - n else 3 * n - m) else 0

/-- The determinant-band lower transverse allowance is the explicit probe
cost. -/
theorem transverse_allowance_eq (a : Site) (n m : ℤ) (odd : Bool) :
    (allowances a ((n - m, n + m) : Site) odd).2.2.1 = transverseCost n m odd := by
  cases odd <;>
    simp only [allowances, probe, transverseCost, Bool.not_false, Bool.not_true,
      if_true, Bool.false_eq_true, if_false] <;>
    (try split_ifs) <;> simp [CorrectedCellsBands.cross, mulI] <;> omega

/-- The upper endpoint of a first-period odd overlap is the reflected
lower transverse cost. -/
theorem transverse_upper_first_cost (a : Site) (n m : ℤ) (odd : Bool) :
    (allowances a ((n - m, n + m) : Site) odd).2.2.2 -
      CorrectedCellsBands.cross a ((n - m, n + m) : Site) = 2 * n - transverseCost n m odd := by
  have h := LOppAltZeroDirectDonor.transverse_allowance_sum a ((n - m, n + m) : Site) odd
  rw [transverse_allowance_eq a n m odd] at h
  simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add] at h ⊢
  linarith only [h]

/-- In positive Farey orientation the projected upper endpoint differs
from the odd endpoint by at most one unit before division. -/
theorem positive_transverse_cost_margin (n m k l : ℤ) (o : Bool)
    (hdet : l * n - k * m = 1) (hprobe : (m ≤ 2 * n ↔ l ≤ 2 * k)) :
    -1 ≤ l * (2 * n - transverseCost n m o) - m * (2 * k - transverseCost k l o) := by
  cases o
  · simp [transverseCost]
    nlinarith only [hdet]
  · by_cases hp : m ≤ 2 * n
    · have hq : l ≤ 2 * k := hprobe.mp hp
      simp only [transverseCost, if_true, hp, hq]
      nlinarith only [hdet]
    · have hq : ¬ l ≤ 2 * k := fun h => hp (hprobe.mpr h)
      simp only [transverseCost, if_true, hp, hq, if_false]
      nlinarith only [hdet]

/-- In negative Farey orientation the projected lower endpoint differs
from the odd endpoint by at most one unit before division. -/
theorem negative_transverse_cost_margin (n m k l : ℤ) (o : Bool)
    (hdet : l * n - k * m = -1) (hprobe : (m ≤ 2 * n ↔ l ≤ 2 * k)) :
    -1 ≤ m * transverseCost k l o - l * transverseCost n m o := by
  cases o
  · simp [transverseCost]
  · by_cases hp : m ≤ 2 * n
    · have hq : l ≤ 2 * k := hprobe.mp hp
      simp only [transverseCost, if_true, hp, hq]
      nlinarith only [hdet]
    · have hq : ¬ l ≤ 2 * k := fun h => hp (hprobe.mpr h)
      simp only [transverseCost, if_true, hp, hq, if_false]
      nlinarith only [hdet]

/-- The left strip and its coordinate box give the upper odd transverse
bound in positive Farey orientation. -/
theorem positive_projected_transverse_upper (n m k l T K Q : ℤ) (o : Bool)
    (hm : 0 < m) (hl : 1 < l) (hdet : l * n - k * m = 1)
    (hprobe : (m ≤ 2 * n ↔ l ≤ 2 * k)) (hQ : Q ≤ 0)
    (hK : K ≤ 2 * k - transverseCost k l o)
    (hproj : l * T = m * K + (l * n - k * m) * Q) :
    T ≤ 2 * n - transverseCost n m o := by
  have hmarg := positive_transverse_cost_margin n m k l o hdet hprobe
  have hscaled := mul_le_mul_of_nonneg_left hK (show 0 ≤ m by omega)
  rw [hdet] at hproj
  have hbound : l * T ≤ l * (2 * n - transverseCost n m o) + 1 := by
    nlinarith only [hscaled, hQ, hproj, hmarg]
  by_contra h
  have hgap : 2 * n - transverseCost n m o + 1 ≤ T := by omega
  have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ l by omega)
  nlinarith only [hgap', hbound, hl]

/-- The left strip and its coordinate box give the lower odd transverse
bound in negative Farey orientation. -/
theorem negative_projected_transverse_lower (n m k l T K Q : ℤ) (o : Bool)
    (hm : 0 < m) (hl : 1 < l) (hdet : l * n - k * m = -1)
    (hprobe : (m ≤ 2 * n ↔ l ≤ 2 * k)) (hQ : Q ≤ 0)
    (hK : transverseCost k l o ≤ K)
    (hproj : l * T = m * K + (l * n - k * m) * Q) :
    transverseCost n m o ≤ T := by
  have hmarg := negative_transverse_cost_margin n m k l o hdet hprobe
  have hscaled := mul_le_mul_of_nonneg_left hK (show 0 ≤ m by omega)
  rw [hdet] at hproj
  have hbound : l * transverseCost n m o ≤ l * T + 1 := by
    nlinarith only [hscaled, hQ, hproj, hmarg]
  by_contra h
  have hgap : T + 1 ≤ transverseCost n m o := by omega
  have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ l by omega)
  nlinarith only [hgap', hbound, hl]


/-- The one-third probe is the same for the doubled odd axis and the
even first axis of neighboring fractions. -/
theorem longitudinal_probe_eq (n m k l : ℤ) (o : Bool)
    (hprobe : (3 * n ≤ m ↔ 3 * k ≤ l)) :
    probe ((2 * m, 2 * n) : Site) o = probe ((l, k) : Site) o := by
  cases o
  · by_cases hp : 3 * n ≤ m
    · have hq : 3 * k ≤ l := hprobe.mp hp
      have hp' : 3 * (2 * n) ≤ 2 * m := by omega
      simp [probe, hp', hq]
    · have hq : ¬ 3 * k ≤ l := fun h => hp (hprobe.mpr h)
      have hp' : ¬ 3 * (2 * n) ≤ 2 * m := by omega
      simp [probe, hp', hq]
  · simp [probe]

/-- The first coordinate of a horizontal probe is always between `-2`
and `1`. -/
theorem probe_first_bounds (a : Site) (o : Bool) :
    -2 ≤ (probe a o).1 ∧ (probe a o).1 ≤ 1 := by
  cases o <;> (simp [probe]; try split_ifs) <;> omega

/-- The left-walk box and the register size inequalities bound the two
longitudinal probe errors strictly by the even denominator. -/
theorem longitudinal_error_box (n m k l y p : ℤ)
    (hn : 0 < n) (hnm : n < m) (hk : 3 ≤ k) (_hl : 7 ≤ l) (hd : 2 ≤ l - m)
    (hylo : k - l + 1 ≤ y) (hyhi : y ≤ 0) (hplo : -2 ≤ p) (hphi : p ≤ 1) :
    -l < y + m - n + p ∧ y + m - n + p < l ∧
      -l < 1 + p - y ∧ 1 + p - y < l := by
  omega

/-- An even integer is nonnegative if its positive multiple is strictly
above the multiple of `-2`. -/
theorem even_of_scaled_lower (l t : ℤ) (hl : 0 < l) (ht : t % 2 = 0)
    (hscaled : -2 * l < l * t) : 0 ≤ t := by
  by_contra h
  have hneg : t ≤ -2 := by omega
  have hmul := mul_le_mul_of_nonneg_left hneg hl.le
  nlinarith only [hmul, hscaled]


/-- The lower longitudinal test for the doubled odd axis follows from
the alternate-band lower test and the left-walk coordinate box. -/
theorem projected_longitudinal_lower (n m k l : ℤ) (o : Bool) (s : Site)
    (hm : 5 ≤ m) (hn : 0 < n) (hnm : n < m) (hk : 3 ≤ k) (hl : 7 ≤ l) (hd : 2 ≤ l - m)
    (hdet : l * n - k * m = 1 ∨ l * n - k * m = -1)
    (hylo : k - l + 1 ≤ (s + ((n - m, n + m) : Site)).1)
    (hyhi : (s + ((n - m, n + m) : Site)).1 ≤ 0)
    (hW : (allowances ((l, k) : Site) ((n - m, n + m) : Site) o).1 ≤
      CorrectedCellsBands.cross ((l, k) : Site) s) :
    (allowances ((2 * m, 2 * n) : Site) ((n - m, n + m) : Site) o).1 ≤
      CorrectedCellsBands.cross ((2 * m, 2 * n) : Site) s := by
  let a : Site := (2 * m, 2 * n)
  let w : Site := (l, k)
  let b : Site := (n - m, n + m)
  let p := probe w o
  have hprobe : probe a o = p := longitudinal_probe_eq n m k l o
    (farey_third_probe n m k l hm hl hdet)
  have hp := probe_first_bounds w o
  have herr := longitudinal_error_box n m k l (s + b).1 p.1 hn hnm hk hl hd hylo hyhi hp.1 hp.2
  have hs : s.1 = (s + b).1 + m - n := by (simp [b]; ring)
  have hlo : -l < s.1 + p.1 := by omega
  have hhi : s.1 + p.1 < l := by omega
  have herror : -2 * l < -2 * (l * n - k * m) * (s.1 + p.1) := by
    rcases hdet with h | h <;> rw [h] <;> omega
  change -CorrectedCellsBands.cross w p ≤ CorrectedCellsBands.cross w s at hW
  have hscaled := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2 * m by omega)
  have hsproj := longitudinal_projection n m k l s
  have hpproj := longitudinal_projection n m k l p
  change l * CorrectedCellsBands.cross a s =
    2 * m * CorrectedCellsBands.cross w s - 2 * (l * n - k * m) * s.1 at hsproj
  change l * CorrectedCellsBands.cross a p =
    2 * m * CorrectedCellsBands.cross w p - 2 * (l * n - k * m) * p.1 at hpproj
  have hscale : -2 * l < l * (CorrectedCellsBands.cross a s + CorrectedCellsBands.cross a p) := by
    nlinarith only [hscaled, hsproj, hpproj, herror]
  have hpar : (CorrectedCellsBands.cross a s + CorrectedCellsBands.cross a p) % 2 = 0 := by
    have heq : CorrectedCellsBands.cross a s + CorrectedCellsBands.cross a p =
        2 * (m * (s.2 + p.2) - n * (s.1 + p.1)) := by
      (simp [a, CorrectedCellsBands.cross]; ring)
    rw [heq]
    omega
  have hresult := even_of_scaled_lower l
    (CorrectedCellsBands.cross a s + CorrectedCellsBands.cross a p) (by omega) hpar hscale
  change -CorrectedCellsBands.cross a (probe a o) ≤ CorrectedCellsBands.cross a s
  rw [hprobe]
  omega


/-- The projected upper longitudinal test follows when the exact signed
coordinate error is strictly larger than the negative denominator. -/
theorem projected_longitudinal_upper_of_error (n m k l : ℤ) (o : Bool) (s : Site)
    (hm : 5 ≤ m) (hl : 7 ≤ l)
    (hdet : l * n - k * m = 1 ∨ l * n - k * m = -1)
    (hW : CorrectedCellsBands.cross ((l, k) : Site) s ≤
      (allowances ((l, k) : Site) ((n - m, n + m) : Site) o).2.1)
    (herr : -l < (l * n - k * m) *
      (s.1 - (n - m) - (1 + (probe ((l, k) : Site) o).1))) :
    CorrectedCellsBands.cross ((2 * m, 2 * n) : Site) s ≤
      (allowances ((2 * m, 2 * n) : Site) ((n - m, n + m) : Site) o).2.1 := by
  let a : Site := (2 * m, 2 * n)
  let w : Site := (l, k)
  let b : Site := (n - m, n + m)
  let p := probe w o
  let h := b + ((1 : ℤ), (-1 : ℤ)) + p
  have hprobe : probe a o = p := longitudinal_probe_eq n m k l o
    (farey_third_probe n m k l hm hl hdet)
  change CorrectedCellsBands.cross w s ≤ CorrectedCellsBands.cross w h at hW
  have hscaled := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2 * m by omega)
  have hsproj := longitudinal_projection n m k l s
  have hhproj := longitudinal_projection n m k l h
  change l * CorrectedCellsBands.cross a s =
    2 * m * CorrectedCellsBands.cross w s - 2 * (l * n - k * m) * s.1 at hsproj
  change l * CorrectedCellsBands.cross a h =
    2 * m * CorrectedCellsBands.cross w h - 2 * (l * n - k * m) * h.1 at hhproj
  have hcoord : h.1 = n - m + 1 + p.1 := by simp [h, b]
  have herror : -2 * l < 2 * (l * n - k * m) * (s.1 - h.1) := by
    rw [hcoord]
    nlinarith only [herr]
  have hscale : -2 * l < l * (CorrectedCellsBands.cross a h - CorrectedCellsBands.cross a s) := by
    nlinarith only [hscaled, hsproj, hhproj, herror]
  have hpar : (CorrectedCellsBands.cross a h - CorrectedCellsBands.cross a s) % 2 = 0 := by
    have heq : CorrectedCellsBands.cross a h - CorrectedCellsBands.cross a s =
        2 * (m * (h.2 - s.2) - n * (h.1 - s.1)) := by
      (simp [a, CorrectedCellsBands.cross]; ring)
    rw [heq]
    omega
  have hresult := even_of_scaled_lower l
    (CorrectedCellsBands.cross a h - CorrectedCellsBands.cross a s) (by omega) hpar hscale
  change CorrectedCellsBands.cross a s ≤
    CorrectedCellsBands.cross a (b + ((1 : ℤ), (-1 : ℤ)) + probe a o)
  rw [hprobe]
  change CorrectedCellsBands.cross a s ≤ CorrectedCellsBands.cross a h
  omega

/-- In positive Farey orientation, the left-walk box bounds the exact
upper longitudinal projection error. -/
theorem positive_longitudinal_error (n m k l : ℤ) (o : Bool) (s : Site)
    (hnm : n < m) (hk : 3 ≤ k)
    (hdet : l * n - k * m = 1)
    (hylo : k - l + 1 ≤ (s + ((n - m, n + m) : Site)).1) :
    -l < (l * n - k * m) *
      (s.1 - (n - m) - (1 + (probe ((l, k) : Site) o).1)) := by
  have hp := probe_first_bounds ((l, k) : Site) o
  rw [hdet]
  simp only [one_mul]
  simp only [Prod.fst_add] at hylo
  omega


/-- In positive Farey orientation, the unshifted alternate band and the
even left strip give both odd first-period band memberships. -/
theorem positive_common_odd_bands (n m k l : ℤ) (s : Site)
    (hn : 0 < n) (hm : 5 ≤ m) (hnm : n < m) (hk : 3 ≤ k)
    (hl : 7 ≤ l) (hd : 2 ≤ l - m)
    (hdet : l * n - k * m = 1)
    (hAlt : Band ((l, k) : Site) ((n - m, n + m) : Site) 0 0 s)
    (hylo : k - l + 1 ≤ (s + ((n - m, n + m) : Site)).1)
    (hyhi : (s + ((n - m, n + m) : Site)).1 ≤ 0)
    (hQ : (s + ((n - m, n + m) : Site)).1 -
      (s + ((n - m, n + m) : Site)).2 ≤ 0)
    (hK : CorrectedCellsBands.cross (s + ((n - m, n + m) : Site))
      ((k - l, k + l) : Site) ≤ 2 * k - transverseCost k l (oddSite s)) :
    Band ((2 * m, 2 * n) : Site) ((n - m, n + m) : Site) 0 0 s ∧
      Band ((2 * m, 2 * n) : Site) ((n - m, n + m) : Site) 0 0
        (s + ((2 * m, 2 * n) : Site)) := by
  let a : Site := (2 * m, 2 * n)
  let w : Site := (l, k)
  let b : Site := (n - m, n + m)
  let t : Site := (k - l, k + l)
  let y := s + b
  let o := oddSite s
  have hWlo : (allowances w b o).1 ≤ CorrectedCellsBands.cross w s := by
    have h := hAlt.1
    simpa only [Nat.cast_zero, zero_mul, add_zero] using h
  have hWhi : CorrectedCellsBands.cross w s ≤ (allowances w b o).2.1 := by
    have h := hAlt.2.1
    simpa only [Nat.cast_zero, zero_mul, add_zero] using h
  have hlonglo := projected_longitudinal_lower n m k l o s hm hn hnm hk hl hd (Or.inl hdet) hylo hyhi hWlo
  have herr := positive_longitudinal_error n m k l o s hnm hk hdet hylo
  have hlonghi := projected_longitudinal_upper_of_error n m k l o s hm hl (Or.inl hdet) hWhi herr
  have hlow : transverseCost n m o ≤ CorrectedCellsBands.cross s b := by
    have h := hAlt.2.2.1
    simpa only [Nat.cast_zero, zero_mul, add_zero, transverse_allowance_eq] using h
  have hprobe : (m ≤ 2 * n ↔ l ≤ 2 * k) :=
    LOppAltZeroDonorBandBound.farey_half_probe n m k l hn hm (by omega) (by omega) hdet
  have hproj := transverse_projection n m k l s
  have hupper := positive_projected_transverse_upper n m k l
    (CorrectedCellsBands.cross s b) (CorrectedCellsBands.cross y t) (y.1 - y.2) o
    (by omega) (by omega) hdet hprobe hQ hK hproj
  have hcost := transverse_upper_first_cost a n m o
  have hupper' : CorrectedCellsBands.cross s b ≤
      (allowances a b o).2.2.2 - CorrectedCellsBands.cross a b := by
    rw [hcost]
    exact hupper
  have harea : 0 ≤ CorrectedCellsBands.cross a b := by
    have h₁ : 0 ≤ m * (n + m) := mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ n * (m - n) := mul_nonneg (by omega) (by omega)
    simp only [a, b, CorrectedCellsBands.cross]
    nlinarith only [h₁, h₂]
  have he : EvenSite a := by simp [EvenSite, a]
  have hband : Band a b 0 0 s := by
    simp only [Band, Nat.cast_zero, zero_mul, add_zero]
    refine ⟨hlonglo, hlonghi, ?_, ?_⟩
    · rw [transverse_allowance_eq a n m o]
      exact hlow
    · linarith only [hupper', harea]
  exact ⟨hband, (LOppAltZeroFirstPeriodBands.band_add_first_iff a b s he harea hband).2 hupper'⟩


/-- Every reflected-phase head overlap lies in both required translates
of the odd standard tile. -/
theorem reflected_odd_first_overlap (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = true) (r : Site)
    (hr : r ∈ altOddT v)
    (hrow : r + vP2 (v ++ [Digit.one]) + vQ1 (v ++ [Digit.one]) ∈ evenTile v) :
    r ∈ oddTile v ∧ r + vP1 (v ++ [Digit.one]) ∈ oddTile v := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let a := vQ1 u
  let b := vP2 u
  let y := r + b
  have hrreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hq : q = fracEven v := (WeakStepAssembly.regsAt_parents u).2 v (by rw [hrreg])
  have ha : a = texV1Even (fracEven v) := (LOppAltZeroUnshiftedHead.exit_even_axes v).1
  have hsize := exit_register_sizes v hv
  change 0 < p.num ∧ p.num < p.den ∧ 5 ≤ p.den ∧
    3 ≤ q.num ∧ q.num < q.den ∧ 7 ≤ q.den ∧ 2 ≤ q.den - p.den at hsize
  have hdet := (LOppAltZeroProjection.even_register_farey_sign v).1
  simp only [hphase, if_true] at hdet
  change (fracEven v).den * p.num - (fracEven v).num * p.den = 1 at hdet
  rw [← hq] at hdet
  obtain ⟨hband, hy, hy'⟩ := LOppAltZeroUnshiftedHead.reflected_common_even_overlap v hv hphase r hr hrow
  have hy'' : y + texV1Even (fracEven v) ∈ evenTile v := by rwa [← ha]
  have hbox := even_first_overlap_box v y hy hy''
  have hstrip := even_first_overlap_strip v y hy hy''
  dsimp only at hbox hstrip
  rw [← hq] at hbox hstrip
  change (allowances ((q.den, q.num) : Site) ((q.num - q.den, q.num + q.den) : Site)
      (oddSite y)).2.2.1 ≤
      CorrectedCellsBands.cross y ((q.num - q.den, q.num + q.den) : Site) ∧
    CorrectedCellsBands.cross y ((q.num - q.den, q.num + q.den) : Site) ≤
      2 * q.num - (allowances ((q.den, q.num) : Site)
        ((q.num - q.den, q.num + q.den) : Site) (oddSite y)).2.2.1 at hstrip
  simp only [transverse_allowance_eq] at hstrip
  have hpar : oddSite y = oddSite r :=
    LOppAltZeroUnshiftedHead.oddSite_add_even r b (LOppAltZeroAffine.period_vectors_even u).2.1
  rw [hpar] at hstrip
  change Band ((q.den, q.num) : Site) ((p.num - p.den, p.num + p.den) : Site) 0 0 r at hband
  have h := positive_common_odd_bands p.num p.den q.num q.den r
    hsize.1 hsize.2.2.1 hsize.2.1 hsize.2.2.2.1
    hsize.2.2.2.2.2.1 hsize.2.2.2.2.2.2 hdet hband hbox.1 hbox.2.1 hbox.2.2.2 hstrip.2
  have hodd (s : Site) : s ∈ oddTile v ↔ Band (vP1 u) (vP2 u) 0 0 s := by
    rw [CorrectedCellsBands.odd_band]
    change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 s ↔ _
    rw [LOppAltZeroHeadSupport.head_first_period, LOppAltZeroHeadSupport.head_transverse_period]
  exact ⟨(hodd r).2 h.1, (hodd (r + vP1 u)).2 h.2⟩

/-- The actual added-head overlap in the reflected phase satisfies both
rotated head trace memberships, with the registered entries retained. -/
theorem reflected_actual_head_support (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hphase : W1Odd v = false) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let y := x + LOppAltZeroHeadTrace.headChartOffset D f v Digit.one 1
    let t := altD (swapW v) false - y
    let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
    (TileStepAssembly.tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (TileStepAssembly.aEP D f w)[2]? = some P ∧
      (z ∈ H.placed → z ∈ Q.placed →
        t ∈ evenTile (swapW v) ∧ t + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v)) := by
  let u := v ++ [Digit.one]
  let H := CorrectedHeadHeights.head D f u true true 1
  let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
  have hu : W1Odd u = true := by
    simpa only [hphase, Bool.not_false] using ConnectedAltL.W1Odd_snoc_one v
  have he := LOppAltZeroShiftedDonor.reflected_donor_edge D hS hB f v hv hg hu x
  refine ⟨he.1, he.2.1, ?_⟩
  intro hH hQ
  have hover := (LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg z).1 ⟨hH, hQ⟩
  change z - H.off ∈ altOddT v ∧
    (if W1Odd u then z - H.off + vP2 u + vQ1 u ∈ evenTile v
      else z - H.off + vP2 u - vQ1 u ∈ evenTile v) at hover
  simp only [hu, if_true] at hover
  have hodd := reflected_odd_first_overlap v hv hu (z - H.off) hover.1 hover.2
  have htrace := LOppAltZeroHeadSupport.reflected_head_support_iff D f v hphase x
  exact ⟨htrace.1.2 hodd.1, htrace.2.2 hodd.2⟩


/-- The left-walk rectangle also bounds the second coordinate of a point
in the even first-period overlap. -/
theorem even_first_overlap_rectangle (v : Word) (y : Site) (hy : y ∈ evenTile v)
    (hy' : y + texV1Even (fracEven v) ∈ evenTile v) :
    let k := (fracEven v).num
    let l := (fracEven v).den
    k - l + 1 ≤ y.1 ∧ y.1 ≤ 0 ∧ 0 ≤ y.2 ∧ y.2 ≤ k + l := by
  let w := evenRight v
  let z := F2Word.sum w - y
  have hwalk : z ∈ F2Word.walk 0 w := OverlapSides.even_left_of_overlap v y hy hy'
  have hletters : ∀ a ∈ w, a = Unit4.i ∨ a = Unit4.negOne :=
    OverlapSides.letters_w2 (admissible_evenStandard v).2
  have hcnt : (F2Word.sum w).2 = cntI w :=
    sum_snd w (fun a ha => by rcases hletters a ha with h | h <;> simp [h])
  have hsum : F2Word.sum w =
      ((fracEven v).num - (fracEven v).den + 1, (fracEven v).num + (fracEven v).den) := by
    have h := H3Data.sum_evenRight_eq v
    exact h
  have hbox := CellExtremes.walk_range_i_neg w hletters (0, 0) z hwalk
  rw [← hcnt] at hbox
  dsimp [z] at hbox
  rw [hsum] at hbox
  simp only [zero_add] at hbox
  omega

/-- The current odd and even denominators satisfy the second gap bound
inherited from the preceding even parent. -/
theorem exit_register_double_denominator (v : Word) (hv : ¬ IsBase v) :
    let u := v ++ [Digit.one]
    3 ≤ 2 * (parentsAt u).odd.den - (parentsAt u).even.den := by
  let u := v ++ [Digit.one]
  have hd := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hq : (parentsAt u).even = fracEven v :=
    (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  change 3 ≤ 2 * (parentsAt u).odd.den - (parentsAt u).even.den
  rw [hq]
  dsimp only [u]
  omega

/-- The contribution of a horizontal probe to the transverse corner is
bounded below by twice the first-axis denominator. -/
theorem probe_corner_lower (k l : ℤ) (hk : 0 < k) (hkl : k < l) (o : Bool) :
    -2 * l ≤ CorrectedCellsBands.cross ((l, k) : Site)
      (((1 : ℤ), (-1 : ℤ)) + probe ((l, k) : Site) o) := by
  cases o <;> simp [probe, CorrectedCellsBands.cross] <;> (try split_ifs) <;> omega

/-- In negative Farey orientation, the left-walk rectangle forces the
alternate upper horizontal allowance to have positive integer slack. -/
theorem negative_alternate_upper_slack (n m k l : ℤ) (o : Bool) (s : Site)
    (hk : 3 ≤ k)
    (hkl : k < l) (hl : 7 ≤ l) (hd : 3 ≤ 2 * m - l)
    (hdet : l * n - k * m = -1)
    (hylo : k - l + 1 ≤ (s + ((n - m, n + m) : Site)).1)
    (hyhi : (s + ((n - m, n + m) : Site)).2 ≤ k + l) :
    CorrectedCellsBands.cross ((l, k) : Site) s + 1 ≤
      (allowances ((l, k) : Site) ((n - m, n + m) : Site) o).2.1 := by
  let w : Site := (l, k)
  let b : Site := (n - m, n + m)
  let y := s + b
  let L : ℤ := l ^ 2 + 2 * l * k - k ^ 2
  let C : ℤ := l * (n + m) - k * (n - m)
  have hL : l ^ 2 ≤ L := by
    have h := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 2 * l - k by omega)
    dsimp [L]
    nlinarith only [h]
  have hL0 : 0 ≤ L := by nlinarith only [hL, sq_nonneg l]
  have hp : 0 ≤ (2 * m - l - 3) * L := mul_nonneg (by omega) hL0
  have hsq : 0 ≤ l * (l - 3) := mul_nonneg (by omega) (by omega)
  have hkl' : 0 ≤ k * l := mul_nonneg (by omega) (by omega)
  have hdet' : (l - k) * (l * n - k * m) = -(l - k) := by rw [hdet]; ring
  have hid : l * C = m * L - (l - k) := by
    dsimp [C, L]
    nlinarith only [hdet']
  have hscaled : 0 ≤ l * (2 * C - L - (2 * l - k + 1)) := by
    nlinarith only [hp, hL, hsq, hkl', hid, hk]
  have hgap : 2 * l - k + 1 ≤ 2 * C - L := by
    by_contra h
    have hn' : 2 * C - L - (2 * l - k + 1) < 0 := by omega
    have hneg := mul_neg_of_pos_of_neg (show 0 < l by omega) hn'
    omega
  have hyl := mul_le_mul_of_nonneg_left hylo (show 0 ≤ k by omega)
  have hyu := mul_le_mul_of_nonneg_left hyhi (show 0 ≤ l by omega)
  have hycross : CorrectedCellsBands.cross w y ≤ L - k := by
    change k * (k - l + 1) ≤ k * y.1 at hyl
    change l * y.2 ≤ l * (k + l) at hyu
    change l * y.2 - k * y.1 ≤ l ^ 2 + 2 * l * k - k ^ 2 - k
    nlinarith only [hyl, hyu]
  have hcorner := probe_corner_lower k l (by omega) hkl o
  have hident : (allowances w b o).2.1 - CorrectedCellsBands.cross w s =
      2 * C + CorrectedCellsBands.cross w (((1 : ℤ), (-1 : ℤ)) + probe w o) -
        CorrectedCellsBands.cross w y := by
    (simp [allowances, y, w, b, C, CorrectedCellsBands.cross]; ring)
  change CorrectedCellsBands.cross w s + 1 ≤ (allowances w b o).2.1
  linarith only [hgap, hycross, hcorner, hident]


/-- In negative Farey orientation, one unit of alternate upper slack
absorbs the longitudinal projection error. -/
theorem negative_projected_longitudinal_upper (n m k l : ℤ) (o : Bool) (s : Site)
    (hn : 0 < n) (hm : 5 ≤ m)
    (hl : 7 ≤ l) (hd : 2 ≤ l - m) (hdet : l * n - k * m = -1)
    (hyhi : (s + ((n - m, n + m) : Site)).1 ≤ 0)
    (hslack : CorrectedCellsBands.cross ((l, k) : Site) s + 1 ≤
      (allowances ((l, k) : Site) ((n - m, n + m) : Site) o).2.1) :
    CorrectedCellsBands.cross ((2 * m, 2 * n) : Site) s ≤
      (allowances ((2 * m, 2 * n) : Site) ((n - m, n + m) : Site) o).2.1 := by
  let a : Site := (2 * m, 2 * n)
  let w : Site := (l, k)
  let b : Site := (n - m, n + m)
  let p := probe w o
  let h := b + ((1 : ℤ), (-1 : ℤ)) + p
  have hprobe : probe a o = p := longitudinal_probe_eq n m k l o
    (farey_third_probe n m k l hm hl (Or.inr hdet))
  have hp := probe_first_bounds w o
  have hs : s.1 = (s + b).1 + m - n := by (simp [b]; ring)
  have hcoord : h.1 = n - m + 1 + p.1 := by simp [h, b]
  change (s + b).1 ≤ 0 at hyhi
  change -2 ≤ p.1 ∧ p.1 ≤ 1 at hp
  have herror : s.1 - h.1 < m + l := by omega
  change CorrectedCellsBands.cross w s + 1 ≤ CorrectedCellsBands.cross w h at hslack
  have hscaled := mul_le_mul_of_nonneg_left hslack (show 0 ≤ 2 * m by omega)
  have hsproj := longitudinal_projection n m k l s
  have hhproj := longitudinal_projection n m k l h
  change l * CorrectedCellsBands.cross a s =
    2 * m * CorrectedCellsBands.cross w s - 2 * (l * n - k * m) * s.1 at hsproj
  change l * CorrectedCellsBands.cross a h =
    2 * m * CorrectedCellsBands.cross w h - 2 * (l * n - k * m) * h.1 at hhproj
  rw [hdet] at hsproj hhproj
  have hscale : -2 * l < l * (CorrectedCellsBands.cross a h - CorrectedCellsBands.cross a s) := by
    nlinarith only [hscaled, hsproj, hhproj, herror]
  have hpar : (CorrectedCellsBands.cross a h - CorrectedCellsBands.cross a s) % 2 = 0 := by
    have heq : CorrectedCellsBands.cross a h - CorrectedCellsBands.cross a s =
        2 * (m * (h.2 - s.2) - n * (h.1 - s.1)) := by
      (simp [a, CorrectedCellsBands.cross]; ring)
    rw [heq]
    omega
  have hresult := even_of_scaled_lower l
    (CorrectedCellsBands.cross a h - CorrectedCellsBands.cross a s) (by omega) hpar hscale
  change CorrectedCellsBands.cross a s ≤
    CorrectedCellsBands.cross a (b + ((1 : ℤ), (-1 : ℤ)) + probe a o)
  rw [hprobe]
  change CorrectedCellsBands.cross a s ≤ CorrectedCellsBands.cross a h
  omega

/-- In negative Farey orientation, the unshifted alternate band at the
first-period translate and the even left strip give both odd bands. -/
theorem negative_common_odd_bands (n m k l : ℤ) (s : Site)
    (hn : 0 < n) (hm : 5 ≤ m) (hnm : n < m) (hk : 3 ≤ k)
    (hkl : k < l) (hl : 7 ≤ l) (hd : 2 ≤ l - m) (hd' : 3 ≤ 2 * m - l)
    (hpar : (l + k) % 2 = 0) (hdet : l * n - k * m = -1)
    (hAlt : Band ((l, k) : Site) ((n - m, n + m) : Site) 0 0 (s + ((l, k) : Site)))
    (hylo : k - l + 1 ≤ (s + ((n - m, n + m) : Site)).1)
    (hyhi : (s + ((n - m, n + m) : Site)).1 ≤ 0)
    (hy2hi : (s + ((n - m, n + m) : Site)).2 ≤ k + l)
    (hQ : (s + ((n - m, n + m) : Site)).1 -
      (s + ((n - m, n + m) : Site)).2 ≤ 0)
    (hK : transverseCost k l (oddSite s) ≤
      CorrectedCellsBands.cross (s + ((n - m, n + m) : Site)) ((k - l, k + l) : Site)) :
    Band ((2 * m, 2 * n) : Site) ((n - m, n + m) : Site) 0 0 s ∧
      Band ((2 * m, 2 * n) : Site) ((n - m, n + m) : Site) 0 0
        (s + ((2 * m, 2 * n) : Site)) := by
  let a : Site := (2 * m, 2 * n)
  let w : Site := (l, k)
  let b : Site := (n - m, n + m)
  let t : Site := (k - l, k + l)
  let y := s + b
  let o := oddSite s
  have hwEven : EvenSite w := by simpa [EvenSite, w] using hpar
  have hp : oddSite (s + w) = o := LOppAltZeroUnshiftedHead.oddSite_add_even s w hwEven
  have hWcross : CorrectedCellsBands.cross w (s + w) = CorrectedCellsBands.cross w s := by
    (simp [CorrectedCellsBands.cross]; ring)
  have hWlo : (allowances w b o).1 ≤ CorrectedCellsBands.cross w s := by
    have h := hAlt.1
    change (allowances w b (oddSite (s + w))).1 ≤ CorrectedCellsBands.cross w (s + w) at h
    rwa [hp, hWcross] at h
  have hlonglo := projected_longitudinal_lower n m k l o s hm hn hnm hk hl hd
    (Or.inr hdet) hylo hyhi hWlo
  have hslack := negative_alternate_upper_slack n m k l o s hk hkl hl hd' hdet hylo hy2hi
  have hlonghi := negative_projected_longitudinal_upper n m k l o s hn hm hl hd hdet hyhi hslack
  have hprobe := LOppAltZeroDirectDonor.negative_farey_half_probe n m k l hn (by omega) (by omega) (by omega) hdet
  have hproj := transverse_projection n m k l s
  have hlow := negative_projected_transverse_lower n m k l
    (CorrectedCellsBands.cross s b) (CorrectedCellsBands.cross y t) (y.1 - y.2) o
    (by omega) (by omega) hdet hprobe hQ hK hproj
  have hAltUpper : CorrectedCellsBands.cross (s + w) b ≤ (allowances w b o).2.2.2 := by
    have h := hAlt.2.2.2
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    change CorrectedCellsBands.cross (s + w) b ≤ (allowances w b (oddSite (s + w))).2.2.2 at h
    rwa [hp] at h
  have hcross : CorrectedCellsBands.cross (s + w) b =
      CorrectedCellsBands.cross s b + CorrectedCellsBands.cross w b := by
    (simp [CorrectedCellsBands.cross]; ring)
  rw [hcross] at hAltUpper
  have hcostW := transverse_upper_first_cost w n m o
  have hcostA := transverse_upper_first_cost a n m o
  have hupper' : CorrectedCellsBands.cross s b ≤
      (allowances a b o).2.2.2 - CorrectedCellsBands.cross a b := by
    rw [hcostA]
    linarith only [hAltUpper, hcostW]
  have harea : 0 ≤ CorrectedCellsBands.cross a b := by
    have h₁ : 0 ≤ m * (n + m) := mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ n * (m - n) := mul_nonneg (by omega) (by omega)
    simp only [a, b, CorrectedCellsBands.cross]
    nlinarith only [h₁, h₂]
  have he : EvenSite a := by simp [EvenSite, a]
  have hband : Band a b 0 0 s := by
    simp only [Band, Nat.cast_zero, zero_mul, add_zero]
    refine ⟨hlonglo, hlonghi, ?_, ?_⟩
    · rw [transverse_allowance_eq a n m o]
      exact hlow
    · linarith only [hupper', harea]
  exact ⟨hband, (LOppAltZeroFirstPeriodBands.band_add_first_iff a b s he harea hband).2 hupper'⟩


/-- Every direct-phase head overlap lies in both required translates of
the odd standard tile at the common site. -/
theorem direct_odd_first_overlap (v : Word) (hv : ¬ IsBase v)
    (hphase : W1Odd (v ++ [Digit.one]) = false) (r : Site)
    (hr : r ∈ altOddT v)
    (hrow : r + vP2 (v ++ [Digit.one]) - vQ1 (v ++ [Digit.one]) ∈ evenTile v) :
    let u := v ++ [Digit.one]
    let s := r - vQ1 u
    s ∈ oddTile v ∧ s + vP1 u ∈ oddTile v := by
  let u := v ++ [Digit.one]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let a := vQ1 u
  let b := vP2 u
  let s := r - a
  let y := s + b
  have hrreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hq : q = fracEven v := (WeakStepAssembly.regsAt_parents u).2 v (by rw [hrreg])
  have ha : a = texV1Even (fracEven v) := (LOppAltZeroUnshiftedHead.exit_even_axes v).1
  have hsize := exit_register_sizes v hv
  change 0 < p.num ∧ p.num < p.den ∧ 5 ≤ p.den ∧
    3 ≤ q.num ∧ q.num < q.den ∧ 7 ≤ q.den ∧ 2 ≤ q.den - p.den at hsize
  have hd' := exit_register_double_denominator v hv
  change 3 ≤ 2 * p.den - q.den at hd'
  have hqpar : (q.den + q.num) % 2 = 0 := by
    have h := SiteHullEven.curE_even v
    change ((fracEven v).num + (fracEven v).den) % 2 = 0 at h
    rw [← hq] at h
    omega
  have hdet := (LOppAltZeroProjection.even_register_farey_sign v).1
  simp only [hphase, Bool.false_eq_true, if_false] at hdet
  change (fracEven v).den * p.num - (fracEven v).num * p.den = -1 at hdet
  rw [← hq] at hdet
  obtain ⟨hband, hy, hy'⟩ := LOppAltZeroUnshiftedHead.direct_common_even_overlap v hv hphase r hr hrow
  have hy'' : y + texV1Even (fracEven v) ∈ evenTile v := by rwa [← ha]
  have hbox := even_first_overlap_box v y hy hy''
  have hrect := even_first_overlap_rectangle v y hy hy''
  have hstrip := even_first_overlap_strip v y hy hy''
  dsimp only at hbox hrect hstrip
  rw [← hq] at hbox hrect hstrip
  change (allowances ((q.den, q.num) : Site) ((q.num - q.den, q.num + q.den) : Site)
      (oddSite y)).2.2.1 ≤
      CorrectedCellsBands.cross y ((q.num - q.den, q.num + q.den) : Site) ∧
    CorrectedCellsBands.cross y ((q.num - q.den, q.num + q.den) : Site) ≤
      2 * q.num - (allowances ((q.den, q.num) : Site)
        ((q.num - q.den, q.num + q.den) : Site) (oddSite y)).2.2.1 at hstrip
  simp only [transverse_allowance_eq] at hstrip
  have hpar : oddSite y = oddSite s :=
    LOppAltZeroUnshiftedHead.oddSite_add_even s b (LOppAltZeroAffine.period_vectors_even u).2.1
  rw [hpar] at hstrip
  change Band ((q.den, q.num) : Site) ((p.num - p.den, p.num + p.den) : Site) 0 0
    (s + ((q.den, q.num) : Site)) at hband
  have h := negative_common_odd_bands p.num p.den q.num q.den s
    hsize.1 hsize.2.2.1 hsize.2.1 hsize.2.2.2.1 hsize.2.2.2.2.1
    hsize.2.2.2.2.2.1 hsize.2.2.2.2.2.2 hd' hqpar hdet hband
    hbox.1 hbox.2.1 hrect.2.2.2 hbox.2.2.2 hstrip.1
  have hodd (z : Site) : z ∈ oddTile v ↔ Band (vP1 u) (vP2 u) 0 0 z := by
    rw [CorrectedCellsBands.odd_band]
    change Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 z ↔ _
    rw [LOppAltZeroHeadSupport.head_first_period, LOppAltZeroHeadSupport.head_transverse_period]
  exact ⟨(hodd s).2 h.1, (hodd (s + vP1 u)).2 h.2⟩

/-- The actual added-head overlap in the direct phase satisfies both
rotated head trace memberships, with the registered entries retained. -/
theorem direct_actual_head_support (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hphase : W1Odd v = true) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let y := x + LOppAltZeroHeadTrace.headChartOffset D f v Digit.one 1
    let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
    (TileStepAssembly.tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (TileStepAssembly.aEP D f w)[2]? = some P ∧
      (z ∈ H.placed → z ∈ Q.placed →
        y ∈ evenTile (swapW v) ∧ y + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v)) := by
  let u := v ++ [Digit.one]
  let H := CorrectedHeadHeights.head D f u true true 1
  let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
  have hu : W1Odd u = false := by
    simpa only [hphase, Bool.not_true] using ConnectedAltL.W1Odd_snoc_one v
  have he := LOppAltZeroDirectDonor.direct_donor_edge D hS hB f v hv hg hu x
  refine ⟨he.1, he.2.1, ?_⟩
  intro hH hQ
  have hover := (LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg z).1 ⟨hH, hQ⟩
  change z - H.off ∈ altOddT v ∧
    (if W1Odd u then z - H.off + vP2 u + vQ1 u ∈ evenTile v
      else z - H.off + vP2 u - vQ1 u ∈ evenTile v) at hover
  simp only [hu, Bool.false_eq_true, if_false] at hover
  have hodd := direct_odd_first_overlap v hv hu (z - H.off) hover.1 hover.2
  exact (LOppAltZeroUnshiftedHead.direct_head_support_common_site D f v hphase x).2 hodd


/-- The exact upper-end projection identity, including the translation
by the odd transverse axis. -/
theorem longitudinal_upper_projection_identity (n m k l : ℤ) (s p : Site) :
    let a : Site := (2 * m, 2 * n)
    let w : Site := (l, k)
    let b : Site := (n - m, n + m)
    let h := b + ((1 : ℤ), (-1 : ℤ)) + p
    l * (CorrectedCellsBands.cross a h - CorrectedCellsBands.cross a s) =
      2 * m * (CorrectedCellsBands.cross w h - CorrectedCellsBands.cross w s) +
        2 * (l * n - k * m) * (s.1 - b.1 - (1 + p.1)) := by
  dsimp only
  simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
  ring

/-- The actual added-head intersection satisfies the appropriate direct
or reflected trace support according to the phase of the preceding word. -/
theorem actual_head_support_by_phase (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let y := x + LOppAltZeroHeadTrace.headChartOffset D f v Digit.one 1
    let t := altD (swapW v) false - y
    let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
    (TileStepAssembly.tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (TileStepAssembly.aEP D f w)[2]? = some P ∧
      (z ∈ H.placed → z ∈ Q.placed →
        if W1Odd v then
          y ∈ evenTile (swapW v) ∧ y + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v)
        else
          t ∈ evenTile (swapW v) ∧ t + texV2 (fracEven (swapW v)) ∈ evenTile (swapW v)) := by
  cases hp : W1Odd v
  · have h := reflected_actual_head_support D hS hB f v hv hg hp x
    refine ⟨h.1, h.2.1, ?_⟩
    intro hH hQ
    simpa only [hp, Bool.false_eq_true, if_false] using h.2.2 hH hQ
  · have h := direct_actual_head_support D hS hB f v hv hg hp x
    refine ⟨h.1, h.2.1, ?_⟩
    intro hH hQ
    simpa only [hp, if_true] using h.2.2 hH hQ

end FLatticePaper.Tiles.LOppAltZeroOddBandProjection
