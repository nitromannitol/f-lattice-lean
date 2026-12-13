import FLatticePaper.Tiles.LOppAltZeroEntryTwoSchedule
import FLatticePaper.Tiles.LOppAltZeroEvenRegisterValues
import FLatticePaper.Tiles.VerticalRight
import FLatticePaper.Tiles.ArcOKAll

/-! # The direct entry-two contact cycle

The direct anchor, its neighboring row contact, and a second head-row
contact are expressed in the actual even-register coordinates. -/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoCycle

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadHeights SiteStrings CorrectedCellsBands
open LOppAltZeroEntryTwoContact LOppAltZeroEntryTwoDirect LOppAltZeroEntryTwoSchedule

/-- The displacement selecting the direct head-row contact. -/
def contactStep (v : Word) : Site :=
  if 2 * (parentsAt v).even.num > (parentsAt v).even.den then (1, -3) else (1, -2)

/-- An even-parity parent of determinant one cannot have denominator
twice its numerator. -/
theorem even_parent_ne_double (n d k l : ℤ) (hk : 0 < k)
    (hdet : n * l - k * d = 1) (hpar : (k + l) % 2 = 0) : l ≠ 2 * k := by
  intro heq
  subst l
  have hk2 : 2 ≤ k := by omega
  by_cases h : 0 < 2 * n - d
  · have hmul : 0 ≤ k * (2 * n - d - 1) := mul_nonneg (by omega) (by omega)
    nlinarith only [hdet, hk2, hmul]
  · have hmul : 0 ≤ k * (d - 2 * n) := mul_nonneg (by omega) (by omega)
    nlinarith only [hdet, hmul]

/-- Both shifted old-register sites have the exact transverse margins
needed for their first-period overlaps. -/
theorem shifted_transverse_margins (n d k l : ℤ)
    (hk : 0 < k) (hkl : k < l)
    (hdet : n * l - k * d = 1) (hpar : (k + l) % 2 = 0) :
    let Y : Site := (n - d, n + d)
    let V : Site := (k - l, k + l)
    let δ : Site := if 2 * k > l then (1, -3) else (1, -2)
    (if 2 * k > l then
      0 ≤ CorrectedCellsBands.cross (Y + δ) V ∧
        CorrectedCellsBands.cross (Y + δ) V ≤ 2 * k
    else 3 * k - l ≤ CorrectedCellsBands.cross (Y + δ) V ∧
        CorrectedCellsBands.cross (Y + δ) V ≤ l - k) ∧
    (if 2 * k > l then
      0 ≤ CorrectedCellsBands.cross (V + δ) V ∧
        CorrectedCellsBands.cross (V + δ) V ≤ 2 * k
    else 3 * k - l ≤ CorrectedCellsBands.cross (V + δ) V ∧
        CorrectedCellsBands.cross (V + δ) V ≤ l - k) := by
  have hne := even_parent_ne_double n d k l hk hdet hpar
  by_cases h : 2 * k > l
  · simp only [if_pos h]
    simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
    constructor <;> constructor <;> nlinarith only [hdet, hkl, h]
  · have hlt : 2 * k < l := by omega
    simp only [if_neg h]
    simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
    constructor <;> constructor <;> nlinarith only [hdet, hlt]

/-- The transverse margins apply to the actual old even-register
coordinates in every nonbase direct-phase word. -/
theorem direct_old_transverse_margins (v : Word) (hv : ¬ IsBase v)
    (hp : W1Odd v = true) :
    let Y := vP2 v
    let V := vQ2 v
    let δ := contactStep v
    let k := (parentsAt v).even.num
    let l := (parentsAt v).even.den
    (if 2 * k > l then
      0 ≤ CorrectedCellsBands.cross (Y + δ) V ∧
        CorrectedCellsBands.cross (Y + δ) V ≤ 2 * k
    else 3 * k - l ≤ CorrectedCellsBands.cross (Y + δ) V ∧
        CorrectedCellsBands.cross (Y + δ) V ≤ l - k) ∧
    (if 2 * k > l then
      0 ≤ CorrectedCellsBands.cross (V + δ) V ∧
        CorrectedCellsBands.cross (V + δ) V ≤ 2 * k
    else 3 * k - l ≤ CorrectedCellsBands.cross (V + δ) V ∧
        CorrectedCellsBands.cross (V + δ) V ≤ l - k) := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have hproper := SiteScope.proper_of_not_base v hv
  have hdet : p.num * q.den - q.num * p.den = 1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hp, Fraction.det] at h
    dsimp [p, q]
    nlinarith only [h]
  have hpar : (q.num + q.den) % 2 = 0 := (parentsAt_valid v).even_parity
  have h := shifted_transverse_margins p.num p.den q.num q.den
    hproper.2.2.1 hproper.2.2.2 hdet hpar
  simpa [p, q, vP2, vQ2, texV2, contactStep] using h

/-- The two shifted sites meet the horizontal allowances of the old
even register in both displacement cases. -/
theorem shifted_horizontal_margins (n d k l : ℤ)
    (hn : 1 ≤ n) (hnd : n < d) (hk : 1 ≤ k) (hkl : k < l)
    (hnk : n ≤ k) (hdl : d + 1 ≤ l) :
    let U : Site := (l, k)
    let Y : Site := (n - d, n + d)
    let V : Site := (k - l, k + l)
    let δ : Site := if 2 * k > l then (1, -3) else (1, -2)
    let low := if 2 * k > l then -2 * k else -l
    let high := CorrectedCellsBands.cross U V + if 2 * k > l then -l + k else -k
    low ≤ CorrectedCellsBands.cross U (Y + δ) ∧
      CorrectedCellsBands.cross U (Y + δ) ≤ high ∧
      low ≤ CorrectedCellsBands.cross U (V + δ) ∧
      CorrectedCellsBands.cross U (V + δ) ≤ high := by
  have hgap := plain_horizontal_gap n d k l (by omega) hnk hdl (by omega)
  simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub] at hgap
  have h1 : 0 ≤ (d - 2) * (l + k) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (n - 1) * (l - k) := mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (l - k - 1) * (l + k) := mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ l * (k - 1) := mul_nonneg (by omega) (by omega)
  by_cases h : 2 * k > l
  · simp only [if_pos h]
    simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith only [hgap, h1, h2, h3, h4, hn, hnd, hk, hkl, h]
  · simp only [if_neg h]
    simp only [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith only [hgap, h1, h2, h3, h4, hn, hnd, hk, hkl]

/-- The actual shifted old-register sites satisfy the corresponding
horizontal margins after a final one or three. -/
theorem direct_old_horizontal_margins (v : Word) (hv : ¬ IsBase v)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three) :
    let U := vQ1 v
    let Y := vP2 v
    let V := vQ2 v
    let δ := contactStep v
    let k := (parentsAt v).even.num
    let l := (parentsAt v).even.den
    let low := if 2 * k > l then -2 * k else -l
    let high := CorrectedCellsBands.cross U V + if 2 * k > l then -l + k else -k
    low ≤ CorrectedCellsBands.cross U (Y + δ) ∧
      CorrectedCellsBands.cross U (Y + δ) ≤ high ∧
      low ≤ CorrectedCellsBands.cross U (V + δ) ∧
      CorrectedCellsBands.cross U (V + δ) ≤ high := by
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  have hproper : 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den :=
    SiteScope.proper_of_not_base v hv
  have horder : p.num ≤ q.num ∧ p.den + 1 ≤ q.den := plain_parent_order v hlast
  have h := shifted_horizontal_margins p.num p.den q.num q.den
    (by omega) hproper.2.1 (by omega) hproper.2.2.2 horder.1 horder.2
  simpa [p, q, vQ1, vP2, vQ2, texV1Even, texV2, contactStep] using h

/-- The two shifted points and their first-period translates satisfy the
old even-register band tests. -/
theorem shifted_old_register_bands (n d k l : ℤ)
    (hn : 1 ≤ n) (hnd : n < d) (hk : 1 ≤ k) (hkl : k < l)
    (hnk : n ≤ k) (hdl : d + 1 ≤ l)
    (hdet : n * l - k * d = 1) (hpar : (k + l) % 2 = 0) :
    let U : Site := (l, k)
    let Y : Site := (n - d, n + d)
    let V : Site := (k - l, k + l)
    let δ : Site := if 2 * k > l then (1, -3) else (1, -2)
    Band U V 0 0 (Y + δ) ∧ Band U V 0 0 (U + Y + δ) ∧
      Band U V 0 0 (V + δ) ∧ Band U V 0 0 (U + V + δ) := by
  let U : Site := (l, k)
  let Y : Site := (n - d, n + d)
  let V : Site := (k - l, k + l)
  let δ : Site := if 2 * k > l then (1, -3) else (1, -2)
  change Band U V 0 0 (Y + δ) ∧ Band U V 0 0 (U + Y + δ) ∧
    Band U V 0 0 (V + δ) ∧ Band U V 0 0 (U + V + δ)
  have hU : EvenSite U := by
    unfold EvenSite
    dsimp [U]
    omega
  have harea : 0 ≤ CorrectedCellsBands.cross U V := by
    have h1 : 0 ≤ (l - k) * (l + k) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ l * k := mul_nonneg (by omega) (by omega)
    simp only [U, V, CorrectedCellsBands.cross]
    nlinarith only [h1, h2]
  have hhor := shifted_horizontal_margins n d k l hn hnd hk hkl hnk hdl
  change (if 2 * k > l then -2 * k else -l) ≤ CorrectedCellsBands.cross U (Y + δ) ∧
    CorrectedCellsBands.cross U (Y + δ) ≤ CorrectedCellsBands.cross U V + (if 2 * k > l then -l + k else -k) ∧
    (if 2 * k > l then -2 * k else -l) ≤ CorrectedCellsBands.cross U (V + δ) ∧
    CorrectedCellsBands.cross U (V + δ) ≤ CorrectedCellsBands.cross U V + (if 2 * k > l then -l + k else -k) at hhor
  have htrans := shifted_transverse_margins n d k l (by omega) hkl hdet hpar
  change (if 2 * k > l then
      0 ≤ CorrectedCellsBands.cross (Y + δ) V ∧ CorrectedCellsBands.cross (Y + δ) V ≤ 2 * k
    else 3 * k - l ≤ CorrectedCellsBands.cross (Y + δ) V ∧ CorrectedCellsBands.cross (Y + δ) V ≤ l - k) ∧
    (if 2 * k > l then
      0 ≤ CorrectedCellsBands.cross (V + δ) V ∧ CorrectedCellsBands.cross (V + δ) V ≤ 2 * k
    else 3 * k - l ≤ CorrectedCellsBands.cross (V + δ) V ∧ CorrectedCellsBands.cross (V + δ) V ≤ l - k) at htrans
  have hne := even_parent_ne_double n d k l (by omega) hdet hpar
  by_cases h : 2 * k > l
  · have hprobe : ¬ 3 * k ≤ l := by omega
    have hoY : oddSite (Y + δ) = false := by
      unfold oddSite
      simp only [decide_eq_false_iff_not, Y, δ, if_pos h, Prod.fst_add, Prod.snd_add]
      omega
    have hoV : oddSite (V + δ) = false := by
      unfold oddSite
      simp only [decide_eq_false_iff_not, V, δ, if_pos h, Prod.fst_add, Prod.snd_add]
      omega
    have hc : allowances U V false =
        (-2 * k, CorrectedCellsBands.cross U V - l + k, 0,
          CorrectedCellsBands.cross U V + 2 * k) := by
      simp [allowances, probe, U, V, CorrectedCellsBands.cross, mulI, hprobe]; ring_nf; simp
    simp only [if_pos h] at hhor htrans
    have hY : Band U V 0 0 (Y + δ) := by
      simp only [Band, hoY, hc, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨hhor.1, by linarith only [hhor.2.1], htrans.1.1, by linarith only [htrans.1.2, harea]⟩
    have hV : Band U V 0 0 (V + δ) := by
      simp only [Band, hoV, hc, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨hhor.2.2.1, by linarith only [hhor.2.2.2], htrans.2.1, by linarith only [htrans.2.2, harea]⟩
    have hYu : Band U V 0 0 (Y + δ + U) := by
      apply (LOppAltZeroFirstPeriodBands.band_add_first_iff U V (Y + δ) hU harea hY).2
      rw [hoY, hc]
      linarith only [htrans.1.2]
    have hVu : Band U V 0 0 (V + δ + U) := by
      apply (LOppAltZeroFirstPeriodBands.band_add_first_iff U V (V + δ) hU harea hV).2
      rw [hoV, hc]
      linarith only [htrans.2.2]
    refine ⟨hY, ?_, hV, ?_⟩
    · simpa [add_assoc, add_comm, add_left_comm] using hYu
    · simpa [add_assoc, add_comm, add_left_comm] using hVu
  · have hlt : 2 * k < l := by omega
    have hprobe' : ¬ 3 * (l - k) ≤ k + l := by omega
    have hoY : oddSite (Y + δ) = true := by
      unfold oddSite
      simp only [decide_eq_true_eq, Y, δ, if_neg h, Prod.fst_add, Prod.snd_add]
      omega
    have hoV : oddSite (V + δ) = true := by
      unfold oddSite
      simp only [decide_eq_true_eq, V, δ, if_neg h, Prod.fst_add, Prod.snd_add]
      omega
    have hc : allowances U V true =
        (-l, CorrectedCellsBands.cross U V - k, 3 * k - l,
          CorrectedCellsBands.cross U V + l - k) := by
      simp [allowances, probe, U, V, CorrectedCellsBands.cross, mulI, hprobe']; ring_nf; simp
    simp only [if_neg h] at hhor htrans
    have hY : Band U V 0 0 (Y + δ) := by
      simp only [Band, hoY, hc, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨hhor.1, hhor.2.1, htrans.1.1, by linarith only [htrans.1.2, harea]⟩
    have hV : Band U V 0 0 (V + δ) := by
      simp only [Band, hoV, hc, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨hhor.2.2.1, hhor.2.2.2, htrans.2.1, by linarith only [htrans.2.2, harea]⟩
    have hYu : Band U V 0 0 (Y + δ + U) := by
      apply (LOppAltZeroFirstPeriodBands.band_add_first_iff U V (Y + δ) hU harea hY).2
      rw [hoY, hc]
      linarith only [htrans.1.2]
    have hVu : Band U V 0 0 (V + δ + U) := by
      apply (LOppAltZeroFirstPeriodBands.band_add_first_iff U V (V + δ) hU harea hV).2
      rw [hoV, hc]
      linarith only [htrans.2.2]
    refine ⟨hY, ?_, hV, ?_⟩
    · simpa [add_assoc, add_comm, add_left_comm] using hYu
    · simpa [add_assoc, add_comm, add_left_comm] using hVu

/-- All four old even-register sites used for the direct trace and the
two first-period comparisons belong to the actual register tile. -/
theorem direct_old_shifted_support (v q : Word) (hv : ¬ IsBase v)
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three)
    (hq : (regsAt v).2 = some q) :
    vP2 v + contactStep v ∈ evenTile q ∧
      vQ1 v + vP2 v + contactStep v ∈ evenTile q ∧
      vQ2 v + contactStep v ∈ evenTile q ∧
      vQ1 v + vQ2 v + contactStep v ∈ evenTile q := by
  let p := (parentsAt v).odd
  let e := (parentsAt v).even
  have hproper : 0 < p.num ∧ p.num < p.den ∧ 0 < e.num ∧ e.num < e.den :=
    SiteScope.proper_of_not_base v hv
  have horder : p.num ≤ e.num ∧ p.den + 1 ≤ e.den := plain_parent_order v hlast
  have hdet : p.num * e.den - e.num * p.den = 1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hp, Fraction.det] at h
    dsimp [p, e]
    nlinarith only [h]
  have hpar : (e.num + e.den) % 2 = 0 := (parentsAt_valid v).even_parity
  have hb := shifted_old_register_bands p.num p.den e.num e.den
    (by omega) hproper.2.1 (by omega) hproper.2.2.2 horder.1 horder.2 hdet hpar
  have heq : fracEven q = e := (JointRot.parents_of_regs v).2 q hq
  have haxis : texV1Even (fracEven q) = vQ1 v := by rw [heq]; rfl
  have htrans : texV2 (fracEven q) = vQ2 v := by rw [heq]; rfl
  have heven (z : Site) : z ∈ evenTile q ↔ Band (vQ1 v) (vQ2 v) 0 0 z := by
    rw [CorrectedCellsBands.even_band]
    change Band (texV1Even (fracEven q)) (texV2 (fracEven q)) 0 0 z ↔ _
    rw [haxis, htrans]
  simp only [heven]
  simpa [p, e, vP2, vQ1, vQ2, texV1Even, texV2, contactStep] using hb

/-- The three physical points of the contact cycle have the displayed
coordinates in the head and the two even-register copies. -/
theorem direct_cycle_coordinates (D : JointData) (f : Word → JSlice) (v : Word)
    (hp : W1Odd v = true) (δ : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + CorrectedLQ.offQ w false
    let z := R.off + δ
    contact = R.off + ((1 : ℤ), (0 : ℤ)) ∧
      R.off - H.off - vP1 v = vQ1 v + vP2 v ∧
      z - H.off - vP1 v = vQ1 v + vP2 v + δ ∧
      z - Q.off = vQ2 u + δ ∧
      z - Q.off - (2 : ℤ) • vP2 v = vQ2 v + δ ∧
      contact - Q.off - (2 : ℤ) • vP2 v = vQ2 v + ((1 : ℤ), (0 : ℤ)) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let R := physicalEntryTwo f v
  let contact := localContact f v + CorrectedLQ.offQ w false
  let z := R.off + δ
  have hc := direct_contact_coordinates f v hp
  have haxes := AltParentSharedSites.axes_at v true
  have hW : vQ1 u = vP1 v + vQ1 v := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.2.1
  have hV : vQ2 u = vP2 v + vP2 v + vQ2 v := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.2.2
  have hframe := LOppAltZeroEntryTwoUnshifted.unshifted_frame v
  simp only [hp, if_true] at hframe
  have hH : R.off - H.off = vP2 v + vQ1 u :=
    (head_entry_two_offset D f v).trans hframe
  have hcontact : contact = R.off + ((1 : ℤ), (0 : ℤ)) := hc.1
  have hcorner : contact - Q.off - (2 : ℤ) • vP2 v = vQ2 v + ((1 : ℤ), (0 : ℤ)) := hc.2
  have hQ : R.off - Q.off - (2 : ℤ) • vP2 v = vQ2 v := by
    calc
      _ = (contact - Q.off - (2 : ℤ) • vP2 v) - ((1 : ℤ), (0 : ℤ)) := by
        rw [hcontact]
        abel
      _ = _ := by rw [hcorner, add_sub_cancel_right]
  have hrow : R.off - Q.off = vQ2 u := by
    calc
      _ = (R.off - Q.off - (2 : ℤ) • vP2 v) + (2 : ℤ) • vP2 v := by abel
      _ = _ := by rw [hQ, hV, two_smul]; abel
  refine ⟨hcontact, ?_, ?_, ?_, ?_, hcorner⟩
  · rw [hH, hW]
    abel
  · rw [show R.off + δ - H.off - vP1 v = (R.off - H.off - vP1 v) + δ by abel]
    rw [hH, hW]
    abel
  · calc
      z - Q.off = (R.off - Q.off) + δ := by dsimp [z]; abel
      _ = _ := by rw [hrow]
  · calc
      z - Q.off - (2 : ℤ) • vP2 v = (R.off - Q.off - (2 : ℤ) • vP2 v) + δ := by
        dsimp [z]
        abel
      _ = _ := by rw [hQ]

/-- The head, row, odd copy and old even copy carry the factors used
in the contact cycle. -/
theorem direct_cycle_affines (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    H.aff = (2 : ℤ) • aP2 u ∧ Q.aff = aP2 u ∧
      R.aff = (2 : ℤ) • aP2 u + aP2 v ∧
      q0Off v .q1Minus = (2 : ℤ) • vP2 v ∧
      q0Aff v .q1Minus = (2 : ℤ) • aP2 v := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let R := physicalEntryTwo f v
  have ht : aP2 u = aP2 v + aQ2 v :=
    LOppAltZeroContact.child_transverse_affine v Digit.one (by decide)
  have hf := LOppAltZeroSecondRowOne.second_frames D f v
  have hH : H.aff = (2 : ℤ) • aP2 u := by
    rw [hf.2.1, ht, two_smul]
  have hQ : Q.aff = aP2 u := by
    change q0Aff u .q1Plus + CorrectedLQ.affQ (u ++ [Digit.three]) false = aP2 u
    rw [hf.2.2.2, ht]
  have hr : H.aff - R.aff = -aP2 v := head_entry_two_affine D f v hg
  have hR : R.aff = (2 : ℤ) • aP2 u + aP2 v := by
    calc
      R.aff = H.aff - (H.aff - R.aff) := by abel
      _ = _ := by rw [hr, hH, sub_neg_eq_add]
  refine ⟨hH, hQ, hR, ?_, ?_⟩
  · simp [q0Off, offsetQ0, hp, two_smul]
  · apply Prod.ext <;> simp [q0Aff, hp, pairAffine, offsetA, aP2]

/-- The four harmonic corrections cancel the affine part of the direct
contact cycle, for either parity-selected displacement. -/
theorem contact_correction_scalar (n d k l : ℤ) :
    let Y : Site := (n - d, n + d)
    let V : Site := (k - l, k + l)
    let δ : Site := if 2 * k > l then (1, -3) else (1, -2)
    let P : Site := (n, -d)
    let T : Site := (n + k, -(d + l))
    (-h0 Y) + h0 (Y + δ) - h0 (V + δ) + h0 (V + ((1 : ℤ), (0 : ℤ))) +
      dotS (-T + (2 : ℤ) • P) δ + (T - P).1 = 0 := by
  let Y : Site := (n - d, n + d)
  let V : Site := (k - l, k + l)
  let δ : Site := if 2 * k > l then (1, -3) else (1, -2)
  let P : Site := (n, -d)
  let T : Site := (n + k, -(d + l))
  have hfour (x : Site) : 4 * h0 x =
      -(x.1 ^ 2 + 2 * x.1 * x.2 - x.2 ^ 2 - 2 * x.2 - (x.1 + x.2) % 2) := by
    have h := four_mul_centeredQuarterTurnCorrection x
    dsimp only [h0]
    linarith only [h]
  have hY := hfour Y
  have hYδ := hfour (Y + δ)
  have hVδ := hfour (V + δ)
  have hVe := hfour (V + ((1 : ℤ), (0 : ℤ)))
  have hparY : (Y.1 + Y.2) % 2 = 0 := by dsimp [Y]; omega
  have hparVe : ((V + ((1 : ℤ), (0 : ℤ))).1 +
      (V + ((1 : ℤ), (0 : ℤ))).2) % 2 = 1 := by dsimp [V]; omega
  by_cases hcase : 2 * k > l
  · have hparYδ : ((Y + δ).1 + (Y + δ).2) % 2 = 0 := by
      simp only [Y, δ, if_pos hcase, Prod.fst_add, Prod.snd_add]
      omega
    have hparVδ : ((V + δ).1 + (V + δ).2) % 2 = 0 := by
      simp only [V, δ, if_pos hcase, Prod.fst_add, Prod.snd_add]
      omega
    simp only [hparY, hparYδ, hparVδ, hparVe] at hY hYδ hVδ hVe
    simp only [two_smul, Y, V, δ, if_pos hcase, dotS, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.fst_neg, Prod.snd_neg] at hY hYδ hVδ hVe ⊢
    nlinarith only [hY, hYδ, hVδ, hVe]
  · have hparYδ : ((Y + δ).1 + (Y + δ).2) % 2 = 1 := by
      simp only [Y, δ, if_neg hcase, Prod.fst_add, Prod.snd_add]
      omega
    have hparVδ : ((V + δ).1 + (V + δ).2) % 2 = 1 := by
      simp only [V, δ, if_neg hcase, Prod.fst_add, Prod.snd_add]
      omega
    simp only [hparY, hparYδ, hparVδ, hparVe] at hY hYδ hVδ hVe
    simp only [two_smul, Y, V, δ, if_neg hcase, dotS, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.fst_neg, Prod.snd_neg] at hY hYδ hVδ hVe ⊢
    nlinarith only [hY, hYδ, hVδ, hVe]

/-- The harmonic correction cancellation in the actual register
coordinates of the direct contact cycle. -/
theorem contact_correction (v : Word) :
    let Y := vP2 v
    let V := vQ2 v
    let δ := contactStep v
    let P := aP2 v
    let T := aP2 (v ++ [Digit.one])
    (-h0 Y) + h0 (Y + δ) - h0 (V + δ) + h0 (V + ((1 : ℤ), (0 : ℤ))) +
      dotS (-T + (2 : ℤ) • P) δ + (T - P).1 = 0 := by
  have h := contact_correction_scalar (parentsAt v).odd.num (parentsAt v).odd.den
    (parentsAt v).even.num (parentsAt v).even.den
  simpa [contactStep, vP2, vQ2, aP2, texV2, offsetA, parentsAt_append_singleton,
    Parents.step, Parents.current, Parents.combine] using h

/-- A first-period overlap point of an even tile lies on the left edge
used by the registered boundary trace. -/
theorem even_left_edge_of_overlap (q : Word) (z : Site)
    (hz : z ∈ evenTile q) (hzU : z + texV1Even (fracEven q) ∈ evenTile q) :
    MixedCompatEdges.edge (hWordOf q true) (hWordOf (swapW q) false)
      (texV1Even (fracEven q)) (texV2 (fracEven q)) .vMinus z := by
  have hwalk := OverlapSides.even_left_of_overlap q z hz hzU
  have hrot : StandardBoundary.evenRight q =
      (gH (hWordOf (swapW q) false)).map Unit4.mulI := by
    rw [VerticalRight.evenRight_eq_gV, gV]
    exact congrArg (fun s => (gH s).map Unit4.mulI) (VerticalRight.flipW_vWordOf q true)
  rw [hrot, VerticalRight.walk_zero_map_mulI, List.mem_map] at hwalk
  obtain ⟨y, hy, hpoint⟩ := hwalk
  have hsum : F2Word.sum (StandardBoundary.evenRight q) =
      texV2 (fracEven q) + ((1 : ℤ), (0 : ℤ)) := by
    have h := H3Data.sum_evenRight_eq q
    simpa [texV2, fracEven] using h
  have hm : mulI y = texV2 (fracEven q) + ((1 : ℤ), (0 : ℤ)) - z := by
    rw [← hrot, hsum] at hpoint
    exact hpoint
  change ∃ y ∈ F2Word.walk 0 (gH (hWordOf (swapW q) false)),
    texV1Even (fracEven q) + texV2 (fracEven q) + ((1 : ℤ), (-1 : ℤ)) - z =
      mulI y + (texV1Even (fracEven q) - ((0 : ℤ), (1 : ℤ)))
  refine ⟨y, hy, ?_⟩
  have e : ((1, -1) : Site) = ((1, 0) : Site) - (0, 1) := by decide
  rw [hm, e]
  abel

/-- The unshifted odd transverse point lies on the actual left trace of
the old even register in the plain-copy case. -/
theorem plain_first_left_edge (v q : Word) (hv : ¬ IsBase v)
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three)
    (hq : (regsAt v).2 = some q) :
    MixedCompatEdges.edge (hWordOf q true) (hWordOf (swapW q) false)
      (texV1Even (fracEven q)) (texV2 (fracEven q)) .vMinus (vP2 v) := by
  have hs := plain_even_register_support v q hv hp hlast hq
  apply even_left_edge_of_overlap q (vP2 v) hs.1
  have heq : texV1Even (fracEven q) = vQ1 v := by
    have he : fracEven q = (parentsAt v).even := (JointRot.parents_of_regs v).2 q hq
    rw [he]
    rfl
  rw [heq, add_comm]
  exact hs.2

/-- Once the shifted pairs are supported, both shifted trace sites lie
on the same left edge as the unshifted site. -/
theorem shifted_left_edges (v q : Word) (hq : (regsAt v).2 = some q)
    (hY : vP2 v + contactStep v ∈ evenTile q)
    (hYU : vQ1 v + vP2 v + contactStep v ∈ evenTile q)
    (hV : vQ2 v + contactStep v ∈ evenTile q)
    (hVU : vQ1 v + vQ2 v + contactStep v ∈ evenTile q) :
    let edgeQ := MixedCompatEdges.edge (hWordOf q true) (hWordOf (swapW q) false)
      (texV1Even (fracEven q)) (texV2 (fracEven q)) .vMinus
    edgeQ (vP2 v + contactStep v) ∧ edgeQ (vQ2 v + contactStep v) := by
  have heq : texV1Even (fracEven q) = vQ1 v := by
    have he : fracEven q = (parentsAt v).even := (JointRot.parents_of_regs v).2 q hq
    rw [he]
    rfl
  constructor
  · apply even_left_edge_of_overlap q _ hY
    rw [heq]
    have h : vP2 v + contactStep v + vQ1 v = vQ1 v + vP2 v + contactStep v := by abel
    rwa [h]
  · apply even_left_edge_of_overlap q _ hV
    rw [heq]
    have h : vQ2 v + contactStep v + vQ1 v = vQ1 v + vQ2 v + contactStep v := by abel
    rwa [h]

/-- The transverse corner plus one is on the same left boundary walk. -/
theorem even_transverse_corner_left_edge (q : Word) :
    MixedCompatEdges.edge (hWordOf q true) (hWordOf (swapW q) false)
      (texV1Even (fracEven q)) (texV2 (fracEven q)) .vMinus
        (texV2 (fracEven q) + ((1 : ℤ), (0 : ℤ))) := by
  change ∃ y ∈ F2Word.walk 0 (gH (hWordOf (swapW q) false)),
    texV1Even (fracEven q) + texV2 (fracEven q) + ((1 : ℤ), (-1 : ℤ)) -
        (texV2 (fracEven q) + ((1 : ℤ), (0 : ℤ))) =
      mulI y + (texV1Even (fracEven q) - ((0 : ℤ), (1 : ℤ)))
  refine ⟨0, ?_, ?_⟩
  · cases gH (hWordOf (swapW q) false) <;> simp [F2Word.walk, List.scanl_cons]
  · have he : ((1, -1) : Site) = ((1, 0) : Site) - (0, 1) := by decide
    simp only [mulI, Prod.fst_zero, Prod.snd_zero, neg_zero, Prod.mk_zero_zero, zero_add]
    rw [he]
    abel

/-- The row contact's old-register corner lies on the actual left edge. -/
theorem plain_corner_left_edge (v q : Word) (hq : (regsAt v).2 = some q) :
    MixedCompatEdges.edge (hWordOf q true) (hWordOf (swapW q) false)
      (texV1Even (fracEven q)) (texV2 (fracEven q)) .vMinus
        (vQ2 v + ((1 : ℤ), (0 : ℤ))) := by
  have heq : texV2 (fracEven q) = vQ2 v := by
    have he : fracEven q = (parentsAt v).even := (JointRot.parents_of_regs v).2 q hq
    rw [he]
    rfl
  simpa only [heq] using even_transverse_corner_left_edge q

/-- If the four supported sites are on the actual left boundary, the
even-register trace makes the whole scalar cycle vanish. -/
theorem left_trace_cycle (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v q : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hq : q.length < (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let Y := vP2 v
    let V := vQ2 v
    let δ := contactStep v
    let P := aP2 v
    let T := aP2 (v ++ [Digit.one])
    let edgeQ := MixedCompatEdges.edge (hWordOf q true) (hWordOf (swapW q) false)
      (texV1Even (fracEven q)) (texV2 (fracEven q)) .vMinus
    Y ∈ (f q).tEven.dom → Y + δ ∈ (f q).tEven.dom →
      V + δ ∈ (f q).tEven.dom → V + ((1 : ℤ), (0 : ℤ)) ∈ (f q).tEven.dom →
      edgeQ Y → edgeQ (Y + δ) → edgeQ (V + δ) → edgeQ (V + ((1 : ℤ), (0 : ℤ))) →
      (f q).tEven.val Y - (f q).tEven.val (Y + δ) +
        (f q).tEven.val (V + δ) - (f q).tEven.val (V + ((1 : ℤ), (0 : ℤ))) +
        dotS (-T + (2 : ℤ) • P) δ + (T - P).1 = 0 := by
  dsimp only
  intro hY hYδ hVδ hVe heY heYδ heVδ heVe
  obtain ⟨K, hK⟩ := LOppAltZeroEvenRegisterValues.even_left_trace D hS hA f q _ hg hq
  have tY := hK _ hY heY
  have tYδ := hK _ hYδ heYδ
  have tVδ := hK _ hVδ heVδ
  have tVe := hK _ hVe heVe
  have hcorr := contact_correction v
  dsimp only at hcorr
  linarith only [tY, tYδ, tVδ, tVe, hcorr]

/-- The actual head-row contact reduces the same-constant comparison to
the four old even-register values, provided the displayed sites are supported. -/
theorem plain_contact_cycle (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three)
    (hq : (regsAt v).2 = some q)
    (hYδ : vP2 v + contactStep v ∈ (f q).tEven.dom)
    (hUYδ : vQ1 v + vP2 v + contactStep v ∈ (f q).tEven.dom)
    (hVδ : vQ2 v + contactStep v ∈ (f q).tEven.dom)
    (hrowδ : vQ2 (v ++ [Digit.one]) + contactStep v ∈ (f v).tEven.dom) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    let δ := contactStep v
    let z := R.off + δ
    let Y := vP2 v
    let V := vQ2 v
    let P₀ := aP2 v
    let T := aP2 u
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      z ∈ (H 1).placed ∧ z ∈ Q.placed ∧ contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      ∃ C K bQ bH : ℤ,
        K = C + (pieceVal Q contact - pieceVal R contact) + bQ - bH ∧
        (∀ x ∈ Q.placed, pieceVal P x = pieceVal Q x + bQ) ∧
        (∀ x ∈ (H 1).placed, pieceVal L x = pieceVal (H 1) x + bH) ∧
        (∀ x ∈ Q.placed,
          (x ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            x ∈ (H 0).placed ∨ x ∈ (H 1).placed) → pieceVal L x - pieceVal P x = C) ∧
        ((∀ x ∈ (H 1).placed, x ∈ R.placed → pieceVal L x - pieceVal P x = C) ↔
          (f q).tEven.val Y - (f q).tEven.val (Y + δ) +
            (f q).tEven.val (V + δ) - (f q).tEven.val (V + ((1 : ℤ), (0 : ℤ))) +
            dotS (-T + (2 : ℤ) • P₀) δ + (T - P₀).1 = 0) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true
  let L := outer f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let R := physicalEntryTwo f v
  let contact := localContact f v + P.off
  let δ := contactStep v
  let z := R.off + δ
  let Y := vP2 v
  let V := vQ2 v
  let P₀ := aP2 v
  let T := aP2 u
  let E := stdPiece (f q).tEven (vP1 v) 0
  let F := stdPiece (f q).tEven ((2 : ℤ) • Y) ((2 : ℤ) • P₀)
  have hvlen : v.length < w.length := by simp [u, w]
  have hqlt : q.length < v.length := regsAt_lt v q (Or.inr hq)
  have hbelow : below f v q = f q := JointRot.below_of_lt f v q hqlt
  have hcoords := direct_cycle_coordinates D f v hp δ
  have haff := direct_cycle_affines D f v hg hp
  have hsite : z - (H 1).off - vP1 v = vQ1 v + Y + δ := hcoords.2.2.1
  have hzero : R.off - (H 1).off - vP1 v = vQ1 v + Y := hcoords.2.1
  have hrow : z - Q.off = vQ2 u + δ := hcoords.2.2.2.1
  have hFz : z - Q.off - (2 : ℤ) • Y = V + δ := hcoords.2.2.2.2.1
  have hFc : contact - Q.off - (2 : ℤ) • Y = V + ((1 : ℤ), (0 : ℤ)) :=
    hcoords.2.2.2.2.2
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, _, _, _, _, C, K, bQ, bH, _,
    hK, hQ, hH, hC, _, hreduce⟩ :=
      direct_contact_scalar D hS hA hB hAnc hlS f v hv hg hp
  change (∀ x ∈ (H 1).placed, x ∈ R.placed → pieceVal L x - pieceVal P x = C) ↔
    pieceVal (H 1) R.off - pieceVal Q contact = C + bQ - bH - R.aff.1 at hreduce
  obtain ⟨heE, _, _, bE, hE⟩ := plain_alternate_entry D hS hA f v q hv hg hp hlast hq
  have hR : RespectsPieces (f v).aOdd (aOP D f v) :=
    ((hg v hvlen).1.2.2.1.2.1 hv).2.2.1
  have hEzero : R.off - (H 1).off ∈ E.placed := by
    rw [JointRot.mem_placed]
    change R.off - (H 1).off - vP1 v ∈ (f q).tEven.dom
    rw [hzero]
    exact (plain_even_register_values D hS hA f v q hv hg hp hlast hq).2.1
  have hEz : z - (H 1).off ∈ E.placed := by
    rw [JointRot.mem_placed]
    change z - (H 1).off - vP1 v ∈ (f q).tEven.dom
    rwa [hsite]
  have hHdom : z - (H 1).off ∈ (f v).aOdd.dom := by
    rw [hR.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨E, List.mem_of_getElem? heE, hEz⟩
  have hHodo : (H 1).odo = (f v).aOdd :=
    LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1
  have hzH : z ∈ (H 1).placed := by
    rw [JointRot.mem_placed, hHodo]
    exact hHdom
  have hzQ : z ∈ Q.placed := by
    rw [JointRot.mem_placed]
    change z - Q.off ∈ (f v).tEven.dom
    rwa [hrow]
  have hVe : V + ((1 : ℤ), (0 : ℤ)) ∈ (f q).tEven.dom := by
    have h := direct_old_even_corner D f v hv hg
    rw [hq] at h
    change V + ((1 : ℤ), (0 : ℤ)) ∈ (below f v q).tEven.dom at h
    rwa [hbelow] at h
  have heF : (tEP D f v)[5]? = some F := by
    simp [tEP, tileEvenPieces, F, Y, P₀, hq, regOdo, hbelow, haff.2.2.2.1, haff.2.2.2.2]
  have hRF : RespectsPieces (f v).tEven (tEP D f v) :=
    ((hg v hvlen).1.2.2.1.2.1 hv).2.1
  obtain ⟨bF, hF⟩ := hRF.2 F (List.mem_of_getElem? heF)
  have hFmemZ : z - Q.off ∈ F.placed := by
    rw [JointRot.mem_placed]
    change z - Q.off - (2 : ℤ) • Y ∈ (f q).tEven.dom
    rwa [hFz]
  have hFmemC : contact - Q.off ∈ F.placed := by
    rw [JointRot.mem_placed]
    change contact - Q.off - (2 : ℤ) • Y ∈ (f q).tEven.dom
    rwa [hFc]
  have hgood : GoodBelow D f (((q ++ [Digit.one]) ++ [Digit.three]).length) := by
    intro x hx
    apply hg x
    simp only [List.length_append, List.length_cons, List.length_nil] at hx ⊢
    omega
  have haxis : vQ1 (q ++ [Digit.one]) = vQ1 v := by
    rw [(LOppAltZeroUnshiftedHead.exit_even_axes q).1]
    have he : fracEven q = (parentsAt v).even := (JointRot.parents_of_regs v).2 q hq
    rw [he]
    rfl
  have hperiodSite : Y + δ + vQ1 (q ++ [Digit.one]) ∈ (f q).tEven.dom := by
    rw [haxis]
    have heq : Y + δ + vQ1 v = vQ1 v + Y + δ := by abel
    rwa [heq]
  have hperiod := LOppAltZeroRowOddContact.even_register_first_period D hS hA f q hgood
    (Y + δ) hYδ hperiodSite
  have hperiod' : (f q).tEven.val (vQ1 v + Y + δ) = (f q).tEven.val (Y + δ) := by
    rw [haxis] at hperiod
    have heq : Y + δ + vQ1 v = vQ1 v + Y + δ := by abel
    rwa [heq] at hperiod
  have hperiod0 : (f q).tEven.val (vQ1 v + Y) = (f q).tEven.val Y :=
    (plain_even_register_values D hS hA f v q hv hg hp hlast hq).2.2
  have hE0 := hE (R.off - (H 1).off) hEzero
  have hEzval := hE (z - (H 1).off) hEz
  change (f v).aOdd.val (R.off - (H 1).off) =
    (f q).tEven.val (R.off - (H 1).off - vP1 v) +
      dotS 0 (R.off - (H 1).off) + bE at hE0
  change (f v).aOdd.val (z - (H 1).off) =
    (f q).tEven.val (z - (H 1).off - vP1 v) + dotS 0 (z - (H 1).off) + bE at hEzval
  have hFzval := hF (z - Q.off) hFmemZ (by simp [F, stdPiece])
  have hFcval := hF (contact - Q.off) hFmemC (by simp [F, stdPiece])
  simp only [dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at hE0 hEzval
  rw [hzero, hperiod0] at hE0
  rw [hsite, hperiod'] at hEzval
  change (f v).tEven.val (z - Q.off) =
    (f q).tEven.val (z - Q.off - (2 : ℤ) • Y) +
      dotS ((2 : ℤ) • P₀) (z - Q.off) + bF at hFzval
  change (f v).tEven.val (contact - Q.off) =
    (f q).tEven.val (contact - Q.off - (2 : ℤ) • Y) +
      dotS ((2 : ℤ) • P₀) (contact - Q.off) + bF at hFcval
  rw [hFz] at hFzval
  rw [hFc] at hFcval
  have hH0 : pieceVal (H 1) R.off = (f q).tEven.val Y + bE + dotS (H 1).aff R.off := by
    change (H 1).odo.val (R.off - (H 1).off) + dotS (H 1).aff R.off = _
    rw [hHodo]
    linarith only [hE0]
  have hHz : pieceVal (H 1) z = (f q).tEven.val (Y + δ) + bE + dotS (H 1).aff z := by
    change (H 1).odo.val (z - (H 1).off) + dotS (H 1).aff z = _
    rw [hHodo]
    linarith only [hEzval]
  have hQz : pieceVal Q z = (f q).tEven.val (V + δ) + dotS ((2 : ℤ) • P₀) (z - Q.off) +
      bF + dotS Q.aff z := by
    change (f v).tEven.val (z - Q.off) + dotS Q.aff z = _
    linarith only [hFzval]
  have hQc : pieceVal Q contact = (f q).tEven.val (V + ((1 : ℤ), (0 : ℤ))) +
      dotS ((2 : ℤ) • P₀) (contact - Q.off) + bF + dotS Q.aff contact := by
    change (f v).tEven.val (contact - Q.off) + dotS Q.aff contact = _
    linarith only [hFcval]
  have hHaff : (H 1).aff = (2 : ℤ) • T := haff.1
  have hQaff : Q.aff = T := haff.2.1
  have hRaff : R.aff = (2 : ℤ) • T + P₀ := haff.2.2.1
  have hcontact : contact = R.off + ((1 : ℤ), (0 : ℤ)) := hcoords.1
  have hcycle : pieceVal (H 1) R.off - pieceVal (H 1) z - pieceVal Q contact + pieceVal Q z + R.aff.1 =
      (f q).tEven.val Y - (f q).tEven.val (Y + δ) +
        (f q).tEven.val (V + δ) - (f q).tEven.val (V + ((1 : ℤ), (0 : ℤ))) +
        dotS (-T + (2 : ℤ) • P₀) δ + (T - P₀).1 := by
    rw [hH0, hHz, hQc, hQz, hHaff, hQaff, hRaff, hcontact]
    dsimp only [z]
    simp only [two_smul, dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_neg, Prod.snd_neg]
    ring
  have hrowC := hC z hzQ (Or.inr (Or.inr hzH))
  have hLz := hH z hzH
  have hPz := hQ z hzQ
  change pieceVal L z - pieceVal P z = C at hrowC
  change pieceVal L z = pieceVal (H 1) z + bH at hLz
  change pieceVal P z = pieceVal Q z + bQ at hPz
  refine ⟨he2, he4, heL, heP, hzH, hzQ, hcR, hcQ, C, K, bQ, bH, hK, hQ, hH, hC, ?_⟩
  constructor
  · intro hall
    have h := hreduce.1 hall
    change (f q).tEven.val Y - (f q).tEven.val (Y + δ) +
      (f q).tEven.val (V + δ) - (f q).tEven.val (V + ((1 : ℤ), (0 : ℤ))) +
      dotS (-T + (2 : ℤ) • P₀) δ + (T - P₀).1 = 0
    linarith only [h, hrowC, hLz, hPz, hcycle]
  · intro h
    change (f q).tEven.val Y - (f q).tEven.val (Y + δ) +
      (f q).tEven.val (V + δ) - (f q).tEven.val (V + ((1 : ℤ), (0 : ℤ))) +
      dotS (-T + (2 : ℤ) • P₀) δ + (T - P₀).1 = 0 at h
    apply hreduce.2
    linarith only [h, hrowC, hLz, hPz, hcycle]

/-- The supported left-edge cycle gives the direct comparison with the
same row constant and the actual scheduled entries. -/
theorem plain_cycle_of_left_edges (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three)
    (hq : (regsAt v).2 = some q)
    (hYδ : vP2 v + contactStep v ∈ (f q).tEven.dom)
    (hUYδ : vQ1 v + vP2 v + contactStep v ∈ (f q).tEven.dom)
    (hVδ : vQ2 v + contactStep v ∈ (f q).tEven.dom)
    (hrowδ : vQ2 (v ++ [Digit.one]) + contactStep v ∈ (f v).tEven.dom)
    (heY : MixedCompatEdges.edge (hWordOf q true) (hWordOf (swapW q) false)
      (texV1Even (fracEven q)) (texV2 (fracEven q)) .vMinus (vP2 v))
    (heYδ : MixedCompatEdges.edge (hWordOf q true) (hWordOf (swapW q) false)
      (texV1Even (fracEven q)) (texV2 (fracEven q)) .vMinus (vP2 v + contactStep v))
    (heVδ : MixedCompatEdges.edge (hWordOf q true) (hWordOf (swapW q) false)
      (texV1Even (fracEven q)) (texV2 (fracEven q)) .vMinus (vQ2 v + contactStep v))
    (heVe : MixedCompatEdges.edge (hWordOf q true) (hWordOf (swapW q) false)
      (texV1Even (fracEven q)) (texV2 (fracEven q)) .vMinus (vQ2 v + ((1 : ℤ), (0 : ℤ)))) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    let z := R.off + contactStep v
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      z ∈ (H 1).placed ∧ z ∈ Q.placed ∧ contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      ∃ C K bQ bH : ℤ,
        K = C + (pieceVal Q contact - pieceVal R contact) + bQ - bH ∧
        (∀ x ∈ Q.placed, pieceVal P x = pieceVal Q x + bQ) ∧
        (∀ x ∈ (H 1).placed, pieceVal L x = pieceVal (H 1) x + bH) ∧
        (∀ x ∈ Q.placed,
          (x ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            x ∈ (H 0).placed ∨ x ∈ (H 1).placed) → pieceVal L x - pieceVal P x = C) ∧
        ∀ x ∈ (H 1).placed, x ∈ R.placed → pieceVal L x - pieceVal P x = C := by
  have hqlt : q.length < v.length := regsAt_lt v q (Or.inr hq)
  have hqlen : q.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hY := (plain_even_register_values D hS hA f v q hv hg hp hlast hq).1
  have hVe : vQ2 v + ((1 : ℤ), (0 : ℤ)) ∈ (f q).tEven.dom := by
    have h := direct_old_even_corner D f v hv hg
    rw [hq] at h
    change vQ2 v + ((1 : ℤ), (0 : ℤ)) ∈ (below f v q).tEven.dom at h
    rwa [JointRot.below_of_lt f v q hqlt] at h
  have hzero := left_trace_cycle D hS hA f v q hg hqlen hY hYδ hVδ hVe
    heY heYδ heVδ heVe
  obtain ⟨he2, he4, heL, heP, hzH, hzQ, hcR, hcQ, C, K, bQ, bH,
    hK, hQ, hH, hC, hiff⟩ :=
      plain_contact_cycle D hS hA hB hAnc hlS f v q hv hg hp hlast hq hYδ hUYδ hVδ hrowδ
  exact ⟨he2, he4, heL, heP, hzH, hzQ, hcR, hcQ,
    C, K, bQ, bH, hK, hQ, hH, hC, hiff.2 hzero⟩

/-- The plain-copy comparison follows from the five displayed first-period
support memberships, with the same constant on the row and entry two. -/
theorem plain_cycle_of_supported_overlaps (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three)
    (hq : (regsAt v).2 = some q)
    (hYδ : vP2 v + contactStep v ∈ (f q).tEven.dom)
    (hUYδ : vQ1 v + vP2 v + contactStep v ∈ (f q).tEven.dom)
    (hVδ : vQ2 v + contactStep v ∈ (f q).tEven.dom)
    (hUVδ : vQ1 v + vQ2 v + contactStep v ∈ (f q).tEven.dom)
    (hrowδ : vQ2 (v ++ [Digit.one]) + contactStep v ∈ (f v).tEven.dom) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ,
        (∀ x ∈ Q.placed,
          (x ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            x ∈ (H 0).placed ∨ x ∈ (H 1).placed) → pieceVal L x - pieceVal P x = C) ∧
        ∀ x ∈ (H 1).placed, x ∈ R.placed → pieceVal L x - pieceVal P x = C := by
  have hqlt : q.length < v.length := regsAt_lt v q (Or.inr hq)
  have hqlen : q.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hdom : (f q).tEven.dom = evenTile q := CorrectedLQFam.tEven_dom D hS f q (hg q hqlen).1
  have hY : vP2 v + contactStep v ∈ evenTile q := by rwa [← hdom]
  have hYU : vQ1 v + vP2 v + contactStep v ∈ evenTile q := by rwa [← hdom]
  have hV : vQ2 v + contactStep v ∈ evenTile q := by rwa [← hdom]
  have hVU : vQ1 v + vQ2 v + contactStep v ∈ evenTile q := by rwa [← hdom]
  have he := shifted_left_edges v q hq hY hYU hV hVU
  obtain ⟨he2, he4, heL, heP, _, _, _, _, C, _, _, _, _, _, _, hC, hAll⟩ :=
    plain_cycle_of_left_edges D hS hA hB hAnc hlS f v q hv hg hp hlast hq
      hYδ hUYδ hVδ hrowδ (plain_first_left_edge v q hv hp hlast hq)
      he.1 he.2 (plain_corner_left_edge v q hq)
  exact ⟨he2, he4, heL, heP, C, hC, hAll⟩

/-- The shifted row site belongs to the actual even tile because it is
in its scheduled old even-register entry. -/
theorem direct_shifted_row_support (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three)
    (hq : (regsAt v).2 = some q) :
    vQ2 (v ++ [Digit.one]) + contactStep v ∈ (f v).tEven.dom := by
  let Y := vP2 v
  let V := vQ2 v
  let δ := contactStep v
  let F := stdPiece (f q).tEven ((2 : ℤ) • Y) ((2 : ℤ) • aP2 v)
  have hvlen : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  have hqlt : q.length < v.length := regsAt_lt v q (Or.inr hq)
  have hqlen : q.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hb : below f v q = f q := JointRot.below_of_lt f v q hqlt
  have hdom : (f q).tEven.dom = evenTile q := CorrectedLQFam.tEven_dom D hS f q (hg q hqlen).1
  have hVδ : V + δ ∈ (f q).tEven.dom := by
    rw [hdom]
    exact (direct_old_shifted_support v q hv hp hlast hq).2.2.1
  have haff := direct_cycle_affines D f v hg hp
  have heF : (tEP D f v)[5]? = some F := by
    simp [tEP, tileEvenPieces, F, Y, hq, regOdo, hb, haff.2.2.2.1, haff.2.2.2.2]
  have hR : RespectsPieces (f v).tEven (tEP D f v) :=
    ((hg v hvlen).1.2.2.1.2.1 hv).2.1
  have haxes := AltParentSharedSites.axes_at v true
  have hV : vQ2 (v ++ [Digit.one]) = Y + Y + V := by
    simpa [Y, V, CorrectedPlacementFrames.exit] using haxes.2.2.2
  rw [hR.1]
  apply JointGlue.mem_pieceUnion.mpr
  refine ⟨F, List.mem_of_getElem? heF, ?_⟩
  rw [JointRot.mem_placed]
  change vQ2 (v ++ [Digit.one]) + δ - (2 : ℤ) • Y ∈ (f q).tEven.dom
  have heq : vQ2 (v ++ [Digit.one]) + δ - (2 : ℤ) • Y = V + δ := by
    rw [hV, two_smul]
    abel
  rwa [heq]

/-- In the direct phase, final one or three gives the entry-two and row
comparisons with the same constant on the actual placed pieces. -/
theorem plain_direct_comparison (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true)
    (hlast : v.getLast? = some Digit.one ∨ v.getLast? = some Digit.three) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ,
        (∀ x ∈ Q.placed,
          (x ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            x ∈ (H 0).placed ∨ x ∈ (H 1).placed) → pieceVal L x - pieceVal P x = C) ∧
        ∀ x ∈ (H 1).placed, x ∈ R.placed → pieceVal L x - pieceVal P x = C := by
  obtain ⟨_, ⟨q, hq⟩⟩ := JointRot.regs_some v hv
  have hqlt : q.length < v.length := regsAt_lt v q (Or.inr hq)
  have hqlen : q.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hdom : (f q).tEven.dom = evenTile q := CorrectedLQFam.tEven_dom D hS f q (hg q hqlen).1
  have hs := direct_old_shifted_support v q hv hp hlast hq
  have hY : vP2 v + contactStep v ∈ (f q).tEven.dom := by rw [hdom]; exact hs.1
  have hUY : vQ1 v + vP2 v + contactStep v ∈ (f q).tEven.dom := by rw [hdom]; exact hs.2.1
  have hV : vQ2 v + contactStep v ∈ (f q).tEven.dom := by rw [hdom]; exact hs.2.2.1
  have hUV : vQ1 v + vQ2 v + contactStep v ∈ (f q).tEven.dom := by rw [hdom]; exact hs.2.2.2
  exact plain_cycle_of_supported_overlaps D hS hA hB hAnc hlS f v q hv hg hp hlast hq
    hY hUY hV hUV (direct_shifted_row_support D hS f v q hv hg hp hlast hq)

end FLatticePaper.Tiles.LOppAltZeroEntryTwoCycle
