import FLatticePaper.Tiles.LOppAltZeroRowOddContact
import FLatticePaper.Tiles.LOppAltZeroTwoPeriodDifference
import FLatticePaper.Tiles.VerticalH2
import FLatticePaper.Tiles.TileHalfTurnInput

/-! # Left-string comparison at an exit by one

The ordinary and alternate odd registers have matching transverse-period
data and a common left-string normalization at an actual row overlap. -/

namespace FLatticePaper.Tiles.LOppAltZeroLeftAnchor

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps SiteStrings CorrectedHeadHeights StandardBoundary
open LOppAltZeroHeadTrace LOppAltZeroStemHeadFrame LOppAltZeroRowOddContact

/-- The supplied transverse-period comparison applies unchanged to the
odd register at an exit by one. -/
theorem exit_one_period_difference (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (Kalt Kstd : ℤ)
    (halt : ∀ x ∈ (f v).aOdd.dom, x + vP2 (v ++ [Digit.one]) ∈ (f v).aOdd.dom →
      (f v).aOdd.val (x + vP2 (v ++ [Digit.one])) - (f v).aOdd.val x -
        dotS (aP2 (v ++ [Digit.one])) x = Kalt)
    (hstd : ∀ x ∈ (f v).tOdd.dom, x + vP2 (v ++ [Digit.one]) ∈ (f v).tOdd.dom →
      (f v).tOdd.val (x + vP2 (v ++ [Digit.one])) - (f v).tOdd.val x -
        dotS (aP2 (v ++ [Digit.one])) x = Kstd) :
    Kalt - Kstd = if W1Odd v then
      dotS (aP2 (v ++ [Digit.one])) (vQ1 (v ++ [Digit.two])) else 0 := by
  have hper := exit_transverse_periods v
  have ha := halt
  have hs := hstd
  rw [hper.1, hper.2] at ha hs
  have hvlen : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  have h := LOppAltZeroTwoPeriodDifference.period_difference D hS hA hB hAnc hlS f v hv
    _ hg hvlen Kalt Kstd ha hs
  simpa only [← hper.2] using h

/-- The left endpoint of an odd first-period overlap belongs to the
reversed vertical string of the ordinary odd tile. -/
theorem actual_left_string (v : Word) (s : Site)
    (hs : s ∈ oddTile v) (hsA : s + vP1 (v ++ [Digit.one]) ∈ oddTile v) :
    s ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) := by
  let A := texV1Odd (fracOdd v)
  have hsA' : s + A ∈ oddTile v := by
    simpa only [A, LOppAltZeroHeadSupport.head_first_period] using hsA
  have hw := OverlapSides.odd_left_of_overlap v s hs hsA'
  have hm : s ∈ (F2Word.walk 0 (oddRight v)).map
      (fun y => F2Word.sum (oddRight v) - y) := by
    refine List.mem_map.mpr ⟨F2Word.sum (oddRight v) - s, hw, ?_⟩
    abel
  have hc := VerticalH2.S4_odd_all v s hm
  have hp : s + A ∈ placedSites (vRevStringAt (vWordOf v false).reverse A) :=
    (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers _ _).2 hc
  have hstr := vRevStringAt_add (vWordOf v false).reverse 0 A
  simp only [zero_add] at hstr
  rw [hstr, AltItem3.mem_placedSites_map] at hp
  simpa only [add_sub_cancel_right] using hp

/-- The ordinary odd register has zero first-period increment on the two
actual endpoints. -/
theorem odd_first_period_value (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (s : Site) (hs : s ∈ (f v).tOdd.dom)
    (hsA : s + vP1 (v ++ [Digit.one]) ∈ (f v).tOdd.dom) :
    (f v).tOdd.val (s + vP1 (v ++ [Digit.one])) = (f v).tOdd.val s := by
  have hv : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  have sl := JointRot.family_slopes D f v.length
    (fun l hl => (hg l (lt_of_le_of_lt hl hv)).1)
    (JointRot.baseSlopes_paper D hS hA) v le_rfl
  obtain ⟨β₀, hzero⟩ := sl.1
  obtain ⟨α, β, hnormal, hperiod, -⟩ := (hg v hv).2.2.1.1
  obtain ⟨hα, -⟩ := WeakStepAssembly.normal_unique (f v).tOdd α 0 β β₀ hnormal hzero
  rw [hα] at hperiod
  have hA' := LOppAltZeroHeadSupport.head_first_period v
  have hsA' : s + texV1Odd (fracOdd v) ∈ (f v).tOdd.dom := by rwa [hA']
  have hp := hperiod s hs hsA'
  change normed (f v).tOdd 0 β (s + texV1Odd (fracOdd v)) = normed (f v).tOdd 0 β s at hp
  simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at hp
  rw [← hA']
  linarith only [hp]

/-- In the direct phase, the alternate half-turn sends the head-local
site to the standard reflected endpoint translated by the left-string
offset. -/
theorem direct_reflected_site (v : Word) (hp : W1Odd v = true) (s : Site) :
    let u := v ++ [Digit.one]
    altD v true - (s + vQ1 u) =
      (vP2 u + ((1 : ℤ), (-1 : ℤ)) - s) + altOffsetS v := by
  have hp' : (phase v == 1) = true := hp
  apply Prod.ext <;>
    simp [altD, altOffsetS, hp, hp', vP1, vP2, vQ1, vQ2,
      parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
      texV1Odd, texV1Even, texV2] <;> ring

/-- The alternate half-turn factor is the sum of the preceding and
exit-one odd transverse affine factors. -/
theorem alternate_factor_sum (v : Word) :
    altE v = aP2 v + aP2 (v ++ [Digit.one]) := by
  rw [LOppAltZeroContact.child_transverse_affine v Digit.one (by decide)]
  apply Prod.ext <;> simp [altE] <;> ring

/-- The first odd and alternate odd odometers have zero-slope half-turn
formulas with the exit-one standard center and factor. -/
theorem exit_one_raw_half_turns (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    TileHalfTurnStd.RawHT (f v).tOdd (vP1 u + vP2 u + ((1 : ℤ), (-1 : ℤ))) (aP2 u) ∧
      TileHalfTurnStd.RawHT (f v).aOdd (altD v true) (altE v) := by
  let u := v ++ [Digit.one]
  have hv : v.length < (u ++ [Digit.three]).length := by simp [u]
  have hr : (regsAt u).1 = some v := ConnectedAltL.regs_pre_fst v Digit.one (by decide)
  have hp := (JointRot.parents_of_regs u).1 v hr
  have h := TileHalfTurnInput.raw_below D hS hA f _ hg v hv
  have hstd := h.1
  change TileHalfTurnStd.RawHT (f v).tOdd
    (texV1Odd (fracOdd v) + texV2 (fracOdd v) + ((1 : ℤ), (-1 : ℤ)))
    (offsetA (fracOdd v).num (fracOdd v).den true) at hstd
  rw [LOppAltZeroHeadSupport.head_first_period,
    LOppAltZeroHeadSupport.head_transverse_period] at hstd
  have ha : aP2 u = offsetA (fracOdd v).num (fracOdd v).den true := by
    simp only [aP2, fracOdd, ← hp]
  rw [← ha] at hstd
  exact ⟨hstd, h.2.2.1⟩

/-- One left-string reading constant gives the raw alternate-to-standard
odd-register difference on every actual added-head row overlap. -/
theorem actual_raw_phase_comparison (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let A := vP1 u
    let B := vP2 u
    let W := vQ1 u
    let e : Site := (1, -1)
    let P := aP2 v
    let T := aP2 u
    let F := altE v
    ∃ d : ℤ,
      (∀ y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
        y + altOffsetS v ∈ (f v).aOdd.dom ∧ y ∈ (f v).tOdd.dom ∧
        (f v).aOdd.val (y + altOffsetS v) = (f v).tOdd.val y +
          (if W1Odd v then dotS P y else 0) + d) ∧
      (∀ x : Site, let z := mulI x + oppositeOrigin u
        let s := commonSite D f v x
        let r := z - H.off
        z ∈ H.placed → z ∈ Q.placed →
          (W1Odd v = false → (f v).aOdd.val r - (f v).tOdd.val s = d) ∧
          (W1Odd v = true →
            2 * ((f v).aOdd.val r - (f v).tOdd.val s - d) =
              2 * dotS P (B + e) + dotS T (A + B + e) -
                dotS F (altD v true) + 2 * dotS F W)) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let A := vP1 u
  let B := vP2 u
  let W := vQ1 u
  let e : Site := (1, -1)
  let P := aP2 v
  let T := aP2 u
  let F := altE v
  have hvlen : v.length < (u ++ [Digit.three]).length := by simp [u]
  obtain ⟨d, hd⟩ := AltStdLeft.alt_std_left D hS hA hB hAnc hlS f _ hg v hvlen hv
  have hodd : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have halt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := (hg v hvlen).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hturn := exit_one_raw_half_turns D hS hA f v hg
  refine ⟨d, hd, ?_⟩
  dsimp only
  intro x hH hQ
  let z := mulI x + oppositeOrigin u
  let s := commonSite D f v x
  let r := z - H.off
  change (W1Odd v = false → (f v).aOdd.val r - (f v).tOdd.val s = d) ∧
    (W1Odd v = true →
      2 * ((f v).aOdd.val r - (f v).tOdd.val s - d) =
        2 * dotS P (B + e) + dotS T (A + B + e) -
          dotS F (altD v true) + 2 * dotS F W)
  have hs := (actual_common_support D hS hB f v hv hg x).2.2 hH hQ
  have hsdom : s ∈ (f v).tOdd.dom := by rw [hodd]; exact hs.1
  have hsAdom : s + A ∈ (f v).tOdd.dom := by rw [hodd]; exact hs.2.1
  have hperiod := odd_first_period_value D hS hA f v hg s hsdom hsAdom
  have hover := (LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg z).1 ⟨hH, hQ⟩
  have hrdom : r ∈ (f v).aOdd.dom := by rw [halt]; exact hover.1
  constructor
  · intro hp
    have hr : r = s := by simp [s, r, commonSite, hp, z, H, u]
    have hsleft := actual_left_string v s hs.1 hs.2.1
    have hval := (hd s hsleft).2.2
    have hp' : (phase v == 1) = false := hp
    have hshift : altOffsetS v = 0 := by simp [altOffsetS, hp']
    simp only [hp, Bool.false_eq_true, if_false, hshift, add_zero] at hval
    rw [hr]
    linarith only [hval]
  · intro hp
    have hr : r = s + W := by
      simp only [s, commonSite, hp, if_true]
      dsimp [r, z, H, W, u]
      abel
    let j := B + e - s
    have hstd₀ := hturn.1 s hsdom
    have hstd₁ := hturn.1 (s + A) hsAdom
    have ej : A + B + e - (s + A) = j := by dsimp [j]; abel
    have ejA : A + B + e - s = j + A := by dsimp [j]; abel
    rw [ej] at hstd₁
    rw [ejA] at hstd₀
    have hj : j ∈ oddTile v := by rw [← hodd]; exact hstd₁.1
    have hjA : j + A ∈ oddTile v := by rw [← hodd]; exact hstd₀.1
    have hjleft := actual_left_string v j hj hjA
    have hval := (hd j hjleft).2.2
    simp only [hp, if_true] at hval
    have hturnAlt := hturn.2 r hrdom
    have hcoord : altD v true - r = j + altOffsetS v := by
      rw [hr]
      exact direct_reflected_site v hp s
    rw [hcoord] at hturnAlt
    change _ ∧ 2 * ((f v).aOdd.val (j + altOffsetS v) - (f v).aOdd.val r) =
      dotS F (altD v true) - 2 * dotS F r at hturnAlt
    change _ ∧ 2 * ((f v).tOdd.val j - (f v).tOdd.val (s + A)) =
      dotS T (A + B + e) - 2 * dotS T (s + A) at hstd₁
    change (f v).aOdd.val (j + altOffsetS v) =
      (f v).tOdd.val j + dotS P j + d at hval
    change (f v).tOdd.val (s + A) = (f v).tOdd.val s at hperiod
    have horth : dotS T A = 0 := by
      simp [T, A, aP2, vP1, offsetA, texV1Odd, dotS]
      ring
    have hfactor : F = P + T := alternate_factor_sum v
    rw [hr, hfactor] at hturnAlt ⊢
    simp only [dotS, Prod.fst_add, Prod.snd_add
       ] at hstd₁ hturnAlt hval horth ⊢
    dsimp [j, e] at hstd₁ hturnAlt hval ⊢
    nlinarith only [hstd₁.2, hturnAlt.2, hval, hperiod, horth]

/-- The original row point, the row-to-odd contact and the odd contact
coordinate in the common first-period chart. -/
theorem contact_coordinates (D : JointData) (f : Word → JSlice) (v : Word) (x : Site) :
    let u := v ++ [Digit.one]
    let Q := physicalRow f v
    let z := mulI x + oppositeOrigin u
    let s := commonSite D f v x
    let q := if W1Odd v then s + vQ1 u else s + vP1 u
    z - Q.off = (if W1Odd v then s + vP2 u else s + vP2 u + vQ1 u) ∧
      q + vP2 u - (LOppAltZeroRegister.rowOne f u v).off =
        (if W1Odd v then s + vP2 u + vQ1 u else s + vP2 u) ∧
      q + vP2 u - (secondOdd f v).off =
        (if W1Odd v then s else s + vP1 u) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let z := mulI x + oppositeOrigin u
  let s := commonSite D f v x
  let q := if W1Odd v then s + vQ1 u else s + vP1 u
  have hoff := LOppAltZeroFirstPeriodBands.row_one_head_one_offset D f v
  change Q.off - H.off = (if W1Odd u then -vQ1 u - vP2 u else vQ1 u - vP2 u) at hoff
  change z - Q.off = (if W1Odd v then s + vP2 u else s + vP2 u + vQ1 u) ∧
    q + vP2 u - q0Off u .q1Plus = (if W1Odd v then s + vP2 u + vQ1 u else s + vP2 u) ∧
    q + vP2 u - (q0Off u .p1DPlus + vP2 u) = (if W1Odd v then s else s + vP1 u)
  cases hp : W1Odd v
  · have hu : W1Odd u = true := by
      simpa only [hp, Bool.not_false] using ConnectedAltL.W1Odd_snoc_one v
    have hs : s = z - H.off := by simp [s, commonSite, hp, z, H, u]
    simp only [hu, if_true] at hoff
    simp only [Bool.false_eq_true, if_false]
    refine ⟨?_, ?_, ?_⟩
    · have hQ : Q.off = H.off - vQ1 u - vP2 u := by
        calc
          Q.off = H.off + (Q.off - H.off) := by abel
          _ = _ := by rw [hoff]; abel
      rw [hQ, hs]
      abel
    · simp only [q, hp, Bool.false_eq_true, if_false, q0Off, offsetQ0, hu, if_true]
      abel
    · simp only [q, hp, Bool.false_eq_true, if_false, q0Off, offsetQ0, hu, if_true]
      abel
  · have hu : W1Odd u = false := by
      simpa only [hp, Bool.not_true] using ConnectedAltL.W1Odd_snoc_one v
    have hs : s = z - H.off - vQ1 u := by simp [s, commonSite, hp, z, H, u]
    simp only [hu, Bool.false_eq_true, if_false] at hoff
    simp only [if_true]
    refine ⟨?_, ?_, ?_⟩
    · have hQ : Q.off = H.off + vQ1 u - vP2 u := by
        calc
          Q.off = H.off + (Q.off - H.off) := by abel
          _ = _ := by rw [hoff]; abel
      rw [hQ, hs]
      abel
    · simp only [q, hp, if_true, q0Off, offsetQ0, hu, Bool.false_eq_true, if_false]
      abel
    · simp only [q, hp, if_true, q0Off, offsetQ0, hu, Bool.false_eq_true, if_false]
      abel

/-- The actual row-to-odd contact converts the placed head/row difference
to the raw odd-register difference, with the same two child readings. -/
theorem actual_contact_value_formula (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (cP cQ : ℤ)
    (hP : ∀ y ∈ (secondOdd f v).placed,
      (f (v ++ [Digit.one])).tEven.val y = pieceVal (secondOdd f v) y + cP)
    (hQ : ∀ y ∈ (LOppAltZeroRegister.rowOne f (v ++ [Digit.one]) v).placed,
      (f (v ++ [Digit.one])).tEven.val y =
        pieceVal (LOppAltZeroRegister.rowOne f (v ++ [Digit.one]) v) y + cQ) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let R := LOppAltZeroRegister.rowOne f u v
    let O := secondOdd f v
    ∀ x : Site, let z := mulI x + oppositeOrigin u
        let s := commonSite D f v x
        let r := z - H.off
        let q := if W1Odd v then s + vQ1 u else s + vP1 u
        z ∈ H.placed → z ∈ Q.placed →
          pieceVal H z - pieceVal Q z =
            (f v).aOdd.val r - (f v).tOdd.val s +
              dotS H.aff z - dotS Q.aff z - dotS O.aff (q + vP2 u) +
              dotS R.aff (q + vP2 u) - cP + cQ := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let R := LOppAltZeroRegister.rowOne f u v
  let O := secondOdd f v
  obtain ⟨_, _, _, _, _, _, _, hcontact⟩ :=
    actual_transverse_contact_readings D hS hB f v hv hg
  dsimp only
  intro x hH hQ'
  let z := mulI x + oppositeOrigin u
  let s := commonSite D f v x
  let r := z - H.off
  let q := if W1Odd v then s + vQ1 u else s + vP1 u
  have hcoord := contact_coordinates D f v x
  change z - Q.off = (if W1Odd v then s + vP2 u else s + vP2 u + vQ1 u) ∧
    q + vP2 u - R.off = (if W1Odd v then s + vP2 u + vQ1 u else s + vP2 u) ∧
    q + vP2 u - O.off = (if W1Odd v then s else s + vP1 u) at hcoord
  have heven := actual_even_endpoint_values D hS hA hB f v hv hg x hH hQ'
  have hsameEven : (f v).tEven.val (z - Q.off) =
      (f v).tEven.val (q + vP2 u - R.off) := by
    rw [hcoord.1, hcoord.2.1]
    cases hp : W1Odd v
    · simpa only [hp, Bool.false_eq_true, if_false] using heven
    · simpa only [hp, if_true] using heven.symm
  have hs := (actual_common_support D hS hB f v hv hg x).2.2 hH hQ'
  have hvlen : v.length < (u ++ [Digit.three]).length := by simp [u]
  have hodd : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have hsdom : s ∈ (f v).tOdd.dom := by rw [hodd]; exact hs.1
  have hsAdom : s + vP1 u ∈ (f v).tOdd.dom := by rw [hodd]; exact hs.2.1
  have hoddperiod := odd_first_period_value D hS hA f v hg s hsdom hsAdom
  have hsameOdd : (f v).tOdd.val (q + vP2 u - O.off) = (f v).tOdd.val s := by
    rw [hcoord.2.2]
    cases hp : W1Odd v
    · simpa only [hp, Bool.false_eq_true, if_false] using hoddperiod
    · simp only [if_true]
  have hsite := hcontact x hH hQ'
  have hreadP := hP (q + vP2 u) hsite.1
  have hreadQ := hQ (q + vP2 u) hsite.2.1
  have hc := hreadP.symm.trans hreadQ
  change (f v).tOdd.val (q + vP2 u - O.off) + dotS O.aff (q + vP2 u) + cP =
    (f v).tEven.val (q + vP2 u - R.off) + dotS R.aff (q + vP2 u) + cQ at hc
  have hHval : pieceVal H z = (f v).aOdd.val r + dotS H.aff z := by
    have ho : H.odo = (f v).aOdd := head_odo D f v Digit.one (by decide) 1
    simp only [pieceVal, ho, r]
  have hQval : pieceVal Q z = (f v).tEven.val (z - Q.off) + dotS Q.aff z := rfl
  rw [hsameOdd] at hc
  change pieceVal H z - pieceVal Q z = (f v).aOdd.val r - (f v).tOdd.val s +
    dotS H.aff z - dotS Q.aff z - dotS O.aff (q + vP2 u) +
      dotS R.aff (q + vP2 u) - cP + cQ
  rw [hHval, hQval, hsameEven]
  linarith only [hc]

/-- The affine factors of the translated odd entry and the even row differ
by the exit-one odd transverse factor. -/
theorem child_contact_affine (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    (secondOdd f v).aff - (LOppAltZeroRegister.rowOne f u v).aff = aP2 u := by
  let u := v ++ [Digit.one]
  cases hp : W1Odd u <;> apply Prod.ext
  all_goals simp [secondOdd, LOppAltZeroRegister.rowOne, stdPiece, q0Aff, pairAffine,
    aP2, offsetA ]

/-- The affine part of the two placed readings is independent of the
overlap site. -/
theorem contact_affine_constant (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let O := secondOdd f v
    let R := LOppAltZeroRegister.rowOne f u v
    let z := mulI x + oppositeOrigin u
    let s := commonSite D f v x
    let q := if W1Odd v then s + vQ1 u else s + vP1 u
    dotS H.aff z - dotS Q.aff z - dotS O.aff (q + vP2 u) +
        dotS R.aff (q + vP2 u) =
      dotS (aP2 u) (H.off - vP2 u - (if W1Odd v then 0 else vP1 u)) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let O := secondOdd f v
  let R := LOppAltZeroRegister.rowOne f u v
  let z := mulI x + oppositeOrigin u
  let s := commonSite D f v x
  let q := if W1Odd v then s + vQ1 u else s + vP1 u
  have hhead : H.aff - Q.aff = aP2 u :=
    LOppAltZeroActualPhaseTrace.head_row_affine_difference D f v hg
  have hchild : O.aff - R.aff = aP2 u := child_contact_affine f v
  have hsite : z - (q + vP2 u) =
      H.off - vP2 u - (if W1Odd v then 0 else vP1 u) := by
    cases hp : W1Odd v
    · have hs : s = z - H.off := by simp [s, commonSite, hp, z, H, u]
      simp only [hp, Bool.false_eq_true, if_false, q]
      rw [hs]
      abel
    · have hs : s = z - H.off - vQ1 u := by simp [s, commonSite, hp, z, H, u]
      simp only [hp, if_true, q, sub_zero]
      rw [hs]
      abel
  have hdot : dotS H.aff z - dotS Q.aff z - dotS O.aff (q + vP2 u) +
      dotS R.aff (q + vP2 u) =
      dotS (H.aff - Q.aff) z - dotS (O.aff - R.aff) (q + vP2 u) := by
    simp only [dotS, Prod.fst_sub, Prod.snd_sub]
    ring
  change dotS H.aff z - dotS Q.aff z - dotS O.aff (q + vP2 u) +
    dotS R.aff (q + vP2 u) = _
  rw [hdot, hhead, hchild]
  have hsub : dotS (aP2 u) z - dotS (aP2 u) (q + vP2 u) =
      dotS (aP2 u) (z - (q + vP2 u)) := by
    simp only [dotS, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hsub, hsite]

/-- The row-to-odd contact reduces the placed value difference to the raw
odd-register difference and one site-independent affine correction. -/
theorem actual_contact_calibration (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (cP cQ : ℤ)
    (hP : ∀ y ∈ (secondOdd f v).placed,
      (f (v ++ [Digit.one])).tEven.val y = pieceVal (secondOdd f v) y + cP)
    (hQ : ∀ y ∈ (LOppAltZeroRegister.rowOne f (v ++ [Digit.one]) v).placed,
      (f (v ++ [Digit.one])).tEven.val y =
        pieceVal (LOppAltZeroRegister.rowOne f (v ++ [Digit.one]) v) y + cQ) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    ∀ x : Site, let z := mulI x + oppositeOrigin u
      let s := commonSite D f v x
      let r := z - H.off
      z ∈ H.placed → z ∈ Q.placed →
        pieceVal H z - pieceVal Q z =
          (f v).aOdd.val r - (f v).tOdd.val s +
            dotS (aP2 u) (H.off - vP2 u - (if W1Odd v then 0 else vP1 u)) - cP + cQ := by
  dsimp only
  intro x hH hQ'
  have hf := actual_contact_value_formula D hS hA hB f v hv hg cP cQ hP hQ x hH hQ'
  have ha := contact_affine_constant D f v hg x
  linarith only [hf, ha]

/-- The actual row contact, the two normalized phase anchors, the two odd
period constants and the left-string reading share one choice of the
original head contact and comparison constant. -/
theorem normalized_left_contact_reduction (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := physicalRow f v
    let e : Site := (1, -1)
    (tEP D f u)[1]? = some (secondOdd f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ contact : Site, ∃ C K CD CR cP cQ Kalt Kstd d : ℤ,
        contact ∈ (H 0).placed ∧ contact ∈ (H 1).placed ∧
        pieceVal (H 0) contact - pieceVal (H 1) contact =
          Kalt - dotS (aP2 u) (H 1).off ∧
        Kalt - Kstd = (if W1Odd v then
          dotS (aP2 u) (vQ1 (v ++ [Digit.two])) else 0) ∧
        (∀ z ∈ Q.placed, (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed) →
          pieceVal L z - pieceVal P z = C) ∧
        (∀ z ∈ (H 0).placed, z ∈ Q.placed →
          pieceVal (H 0) z - pieceVal Q z -
            (pieceVal (H 0) contact - pieceVal (H 1) contact) = K) ∧
        (∀ x : Site, W1Odd v = true →
          let z := mulI x + oppositeOrigin u
          z ∈ (H 1).placed → z ∈ Q.placed →
            (pieceVal (H 1) z - pieceVal Q z = K ↔
              LOppAltZeroActualPhaseTrace.directHeight D f v 0 + CD = C)) ∧
        (∀ x : Site, W1Odd v = false →
          let z := mulI x + oppositeOrigin u
          z ∈ (H 1).placed → z ∈ Q.placed →
            (pieceVal (H 1) z - pieceVal Q z = K ↔
              LOppAltZeroActualPhaseTrace.reflectedHeight D f v 0 + 2 * CR = 2 * C)) ∧
        (∀ y ∈ (secondOdd f v).placed,
          (f u).tEven.val y = pieceVal (secondOdd f v) y + cP) ∧
        (∀ y ∈ (LOppAltZeroRegister.rowOne f u v).placed,
          (f u).tEven.val y = pieceVal (LOppAltZeroRegister.rowOne f u v) y + cQ) ∧
        (∀ y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
          y + altOffsetS v ∈ (f v).aOdd.dom ∧ y ∈ (f v).tOdd.dom ∧
          (f v).aOdd.val (y + altOffsetS v) = (f v).tOdd.val y +
            (if W1Odd v then dotS (aP2 v) y else 0) + d) ∧
        (∀ x : Site, let z := mulI x + oppositeOrigin u
          let s := commonSite D f v x
          let r := z - (H 1).off
          let q := if W1Odd v then s + vQ1 u else s + vP1 u
          z ∈ (H 1).placed → z ∈ Q.placed →
            q + vP2 u ∈ (secondOdd f v).placed ∧
            q + vP2 u ∈ (LOppAltZeroRegister.rowOne f u v).placed ∧
            pieceVal (secondOdd f v) (q + vP2 u) + cP =
              pieceVal (LOppAltZeroRegister.rowOne f u v) (q + vP2 u) + cQ ∧
            (W1Odd v = false → (f v).aOdd.val r - (f v).tOdd.val s = d) ∧
            (W1Odd v = true →
              2 * ((f v).aOdd.val r - (f v).tOdd.val s - d) =
                2 * dotS (aP2 v) (vP2 u + e) +
                  dotS (aP2 u) (vP1 u + vP2 u + e) -
                  dotS (altE v) (altD v true) + 2 * dotS (altE v) (vQ1 u)) ∧
            pieceVal (H 1) z - pieceVal Q z =
              (f v).aOdd.val r - (f v).tOdd.val s +
                dotS (H 1).aff z - dotS Q.aff z -
                dotS (secondOdd f v).aff (q + vP2 u) +
                dotS (LOppAltZeroRegister.rowOne f u v).aff (q + vP2 u) - cP + cQ ∧
            (W1Odd v = false → pieceVal (H 1) z - pieceVal Q z =
              d + dotS (aP2 u) ((H 1).off - vP2 u - vP1 u) - cP + cQ) ∧
            (W1Odd v = true → 2 * (pieceVal (H 1) z - pieceVal Q z) =
              2 * d + 2 * dotS (aP2 v) (vP2 u + e) +
                dotS (aP2 u) (vP1 u + vP2 u + e) -
                dotS (altE v) (altD v true) + 2 * dotS (altE v) (vQ1 u) +
                2 * (dotS (aP2 u) ((H 1).off - vP2 u) - cP + cQ)) ∧
            (W1Odd v = false → (pieceVal (H 1) z - pieceVal Q z = K ↔
              d + dotS (aP2 u) ((H 1).off - vP2 u - vP1 u) - cP + cQ = K)) ∧
            (W1Odd v = true → (pieceVal (H 1) z - pieceVal Q z = K ↔
              2 * d + 2 * dotS (aP2 v) (vP2 u + e) +
                dotS (aP2 u) (vP1 u + vP2 u + e) -
                dotS (altE v) (altD v true) + 2 * dotS (altE v) (vQ1 u) +
                2 * (dotS (aP2 u) ((H 1).off - vP2 u) - cP + cQ) = 2 * K))) := by
  obtain ⟨he1, he4, heL, heP, contact, C, K, CD, CR, cP, cQ, Kalt, Kstd,
    hc₀, hc₁, halt, hstd, hhead, hfirst, hanchor, hD, hR, hP, hQ, hcontact⟩ :=
      normalized_contact_reduction D hS hA hB hAnc f v hv hg
  have hp := exit_one_period_difference D hS hA hB hAnc hlS f v hv hg Kalt Kstd halt hstd
  obtain ⟨d, hleft, hraw⟩ := actual_raw_phase_comparison D hS hA hB hAnc hlS f v hv hg
  refine ⟨he1, he4, heL, heP, contact, C, K, CD, CR, cP, cQ, Kalt, Kstd, d,
    hc₀, hc₁, hhead, hp, hfirst, hanchor, hD, hR, hP, hQ, hleft, ?_⟩
  dsimp only
  intro x hH hQ'
  have hc := hcontact x hH hQ'
  have hr := hraw x hH hQ'
  have hf := actual_contact_value_formula D hS hA hB f v hv hg cP cQ hP hQ x hH hQ'
  have ha := actual_contact_calibration D hS hA hB f v hv hg cP cQ hP hQ x hH hQ'
  refine ⟨hc.1, hc.2.1, hc.2.2, hr.1, hr.2, hf, ?_, ?_, ?_, ?_⟩
  · intro hp
    have hraw' := hr.1 hp
    simp only [hp, Bool.false_eq_true, if_false] at ha
    linarith only [ha, hraw']
  · intro hp
    have hraw' := hr.2 hp
    simp only [hp, if_true, sub_zero] at ha
    linarith only [ha, hraw']
  · intro hp
    have hraw' := hr.1 hp
    simp only [hp, Bool.false_eq_true, if_false] at ha
    constructor <;> intro h <;> linarith only [ha, hraw', h]
  · intro hp
    have hraw' := hr.2 hp
    simp only [hp, if_true, sub_zero] at ha
    constructor <;> intro h <;> linarith only [ha, hraw', h]

end FLatticePaper.Tiles.LOppAltZeroLeftAnchor
