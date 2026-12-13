import FLatticePaper.Tiles.LOppAltZeroLeftAnchor

/-! # A uniform first-head anchor at an exit by one

The first two ordinary odd entries and the first alternate head are read
using the same odd-register periods. -/

namespace FLatticePaper.Tiles.LOppAltZeroUniformAnchor

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps SiteStrings CorrectedHeadHeights CorrectedCellsBands
open LOppAltZeroHeadTrace LOppAltZeroStemHeadFrame LOppAltZeroRegister LOppAltZeroRowOddContact
open LOppAltZeroLeftAnchor

/-- The first and second ordinary odd entries have constants whose
difference is the standard transverse-period constant at their contact. -/
theorem first_second_odd_reading_difference (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (p₁ Kstd : ℤ)
    (hsecond : ∀ y ∈ (secondOdd f v).placed,
      (f (v ++ [Digit.one])).tEven.val y = pieceVal (secondOdd f v) y + p₁)
    (hstd : ∀ y ∈ (f v).tOdd.dom, y + vP2 (v ++ [Digit.one]) ∈ (f v).tOdd.dom →
      (f v).tOdd.val (y + vP2 (v ++ [Digit.one])) - (f v).tOdd.val y -
        dotS (aP2 (v ++ [Digit.one])) y = Kstd)
    (hleft : ∀ y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
      y + altOffsetS v ∈ (f v).aOdd.dom ∧ y ∈ (f v).tOdd.dom) :
    let u := v ++ [Digit.one]
    ∃ p₀ : ℤ,
      (∀ y ∈ (firstOdd f v).placed, (f u).tEven.val y = pieceVal (firstOdd f v) y + p₀) ∧
      p₁ - p₀ = Kstd - dotS (aP2 u) ((firstOdd f v).off + vP2 u) := by
  let u := v ++ [Digit.one]
  let P := firstOdd f v
  let P' := secondOdd f v
  let t : Site := (1, 0)
  let z := P'.off + t
  have hB := (exit_transverse_periods v).1
  have hleft₀ : t ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) := by
    simpa only [t, sideString] using (ConnectedAltL.odd_side_corners v).2.2.2.1
  have hleftB : t + vP2 u ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) := by
    have h := (ConnectedAltL.odd_side_corners v).2.2.2.2.1
    rw [← hB] at h
    simpa only [t, sideString, add_comm] using h
  have ht : t ∈ (f v).tOdd.dom := (hleft t hleft₀).2
  have htB : t + vP2 u ∈ (f v).tOdd.dom := (hleft _ hleftB).2
  have hstride : P'.off = P.off + vP2 u := rfl
  have haff : P'.aff = P.aff + aP2 u := rfl
  have hz₀ : z ∈ P.placed := by
    apply JointRot.mem_placed.mpr
    change z - P.off ∈ (f v).tOdd.dom
    have he : z - P.off = t + vP2 u := by dsimp [z]; rw [hstride]; abel
    rwa [he]
  have hz₁ : z ∈ P'.placed := by
    apply JointRot.mem_placed.mpr
    change z - P'.off ∈ (f v).tOdd.dom
    have he : z - P'.off = t := by dsimp [z]; abel
    rwa [he]
  obtain ⟨p₀, _, hfirst, _⟩ := first_odd_and_row_readings D f v hv hg
  have h₀ := hfirst z hz₀
  have h₁ := hsecond z hz₁
  have hdiff := AlternatePeriodComparison.placed_difference hstd P P' rfl rfl hstride haff z hz₀ hz₁
  refine ⟨p₀, hfirst, ?_⟩
  rw [hstride] at hdiff
  linarith only [h₀, h₁, hdiff]

/-- The left-string raw comparison applies at any supported odd first-period
pair and the corresponding phase-dependent alternate site. -/
theorem raw_phase_at (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (d : ℤ)
    (hleft : ∀ y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
      y + altOffsetS v ∈ (f v).aOdd.dom ∧ y ∈ (f v).tOdd.dom ∧
      (f v).aOdd.val (y + altOffsetS v) = (f v).tOdd.val y +
        (if W1Odd v then dotS (aP2 v) y else 0) + d)
    (s : Site) (hs : s ∈ oddTile v) (hsA : s + vP1 (v ++ [Digit.one]) ∈ oddTile v)
    (hr : (if W1Odd v then s + vQ1 (v ++ [Digit.one]) else s) ∈ (f v).aOdd.dom) :
    let u := v ++ [Digit.one]
    let r := if W1Odd v then s + vQ1 u else s
    let e : Site := (1, -1)
    (W1Odd v = false → (f v).aOdd.val r - (f v).tOdd.val s = d) ∧
      (W1Odd v = true →
        2 * ((f v).aOdd.val r - (f v).tOdd.val s - d) =
          2 * dotS (aP2 v) (vP2 u + e) +
            dotS (aP2 u) (vP1 u + vP2 u + e) -
            dotS (altE v) (altD v true) + 2 * dotS (altE v) (vQ1 u)) := by
  let u := v ++ [Digit.one]
  let A := vP1 u
  let B := vP2 u
  let W := vQ1 u
  let e : Site := (1, -1)
  let P := aP2 v
  let T := aP2 u
  let F := altE v
  have hvlen : v.length < (u ++ [Digit.three]).length := by simp [u]
  have hodd : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have hsdom : s ∈ (f v).tOdd.dom := by rw [hodd]; exact hs
  have hsAdom : s + A ∈ (f v).tOdd.dom := by rw [hodd]; exact hsA
  have hperiod := odd_first_period_value D hS hA f v hg s hsdom hsAdom
  have hturn := exit_one_raw_half_turns D hS hA f v hg
  constructor
  · intro hp
    have hval := (hleft s (actual_left_string v s hs hsA)).2.2
    have hp' : (phase v == 1) = false := hp
    have hshift : altOffsetS v = 0 := by simp [altOffsetS, hp']
    simp only [hp, Bool.false_eq_true, if_false, hshift, add_zero] at hval ⊢
    linarith only [hval]
  · intro hp
    let j := B + e - s
    have hstd₀ := hturn.1 s hsdom
    have hstd₁ := hturn.1 (s + A) hsAdom
    have ej : A + B + e - (s + A) = j := by dsimp [j]; abel
    have ejA : A + B + e - s = j + A := by dsimp [j]; abel
    rw [ej] at hstd₁
    rw [ejA] at hstd₀
    have hj : j ∈ oddTile v := by rw [← hodd]; exact hstd₁.1
    have hjA : j + A ∈ oddTile v := by rw [← hodd]; exact hstd₀.1
    have hval := (hleft j (actual_left_string v j hj hjA)).2.2
    simp only [hp, if_true] at hval hr ⊢
    have hturnAlt := hturn.2 (s + W) hr
    have hcoord : altD v true - (s + W) = j + altOffsetS v :=
      direct_reflected_site v hp s
    rw [hcoord] at hturnAlt
    change _ ∧ 2 * ((f v).aOdd.val (j + altOffsetS v) - (f v).aOdd.val (s + W)) =
      dotS F (altD v true) - 2 * dotS F (s + W) at hturnAlt
    change _ ∧ 2 * ((f v).tOdd.val j - (f v).tOdd.val (s + A)) =
      dotS T (A + B + e) - 2 * dotS T (s + A) at hstd₁
    change (f v).aOdd.val (j + altOffsetS v) =
      (f v).tOdd.val j + dotS P j + d at hval
    change (f v).tOdd.val (s + A) = (f v).tOdd.val s at hperiod
    change 2 * ((f v).aOdd.val (s + W) - (f v).tOdd.val s - d) =
      2 * dotS P (B + e) + dotS T (A + B + e) - dotS F (altD v true) + 2 * dotS F W
    have horth : dotS T A = 0 := by
      simp [T, A, aP2, vP1, offsetA, texV1Odd, dotS]
      ring
    have hfactor : F = P + T := alternate_factor_sum v
    rw [hfactor] at hturnAlt ⊢
    simp only [dotS, Prod.fst_add, Prod.snd_add
       ] at hstd₁ hturnAlt hval horth ⊢
    dsimp [j, e] at hstd₁ hturnAlt hval ⊢
    nlinarith only [hstd₁.2, hturnAlt.2, hval, hperiod, horth]

/-- The unit vertical site and its first-axis translate satisfy the four
band tests for positive axes of even parity. -/
theorem unit_first_period_band (l k n d : ℤ)
    (hk : 0 < k) (hkl : k < l) (hn : 0 < n) (hnd : n < d)
    (hpar : (l + k) % 2 = 0) :
    Band (l, k) (n - d, n + d) 0 0 ((0 : ℤ), (1 : ℤ)) ∧
      Band (l, k) (n - d, n + d) 0 0 (((0 : ℤ), (1 : ℤ)) + (l, k)) := by
  have hOdd : oddSite (((0 : ℤ), (1 : ℤ)) + (l, k)) = true := by
    simp only [oddSite, decide_eq_true_eq, Prod.fst_add, Prod.snd_add]
    omega
  have hprod₁ : 0 ≤ l * (n + d - 2) := mul_nonneg (by omega) (by omega)
  have hprod₂ : 0 ≤ k * (d - n) := mul_nonneg (by omega) (by omega)
  have harea : 0 ≤ l * (n + d) - k * (n - d) := by
    nlinarith only [hprod₁, hprod₂, hk, hkl]
  have hsOdd : oddSite ((0 : ℤ), (1 : ℤ)) = true := by decide
  by_cases hprobe : 3 * (d - n) ≤ n + d
  all_goals constructor <;>
    simp only [Band, hsOdd, hOdd, allowances, probe, if_true, Bool.not_true,
      Bool.false_eq_true, if_false, neg_sub, hprobe, mulI, CorrectedCellsBands.cross,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Nat.cast_zero, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith only [hk, hkl, hn, hnd, hprobe, hprod₁, hprod₂, harea]

/-- Both standard register first-period pairs contain the unit vertical
site at an exit by one. -/
theorem unit_standard_support (v : Word) :
    let u := v ++ [Digit.one]
    let s : Site := (0, 1)
    s ∈ oddTile v ∧ s + vP1 u ∈ oddTile v ∧
      s ∈ evenTile v ∧ s + vQ1 u ∈ evenTile v := by
  let u := v ++ [Digit.one]
  let s : Site := (0, 1)
  have ho := SiteHullOdd.curO_pos_lt v
  have he := SiteHullEven.curE_pos_lt v
  change 0 < (fracOdd v).num ∧ (fracOdd v).num < (fracOdd v).den at ho
  change 0 < (fracEven v).num ∧ (fracEven v).num < (fracEven v).den at he
  have hpar : ((fracEven v).den + (fracEven v).num) % 2 = 0 := by
    have h := SiteHullEven.curE_even v
    change ((fracEven v).num + (fracEven v).den) % 2 = 0 at h
    omega
  have hoBand := unit_first_period_band (2 * (fracOdd v).den) (2 * (fracOdd v).num)
    (fracOdd v).num (fracOdd v).den (by omega) (by omega) ho.1 ho.2 (by omega)
  have heBand := unit_first_period_band (fracEven v).den (fracEven v).num
    (fracEven v).num (fracEven v).den he.1 he.2 he.1 he.2 hpar
  have hA := LOppAltZeroHeadSupport.head_first_period v
  have hW := (LOppAltZeroUnshiftedHead.exit_even_axes v).1
  constructor
  · rw [CorrectedCellsBands.odd_band]
    exact hoBand.1
  constructor
  · rw [CorrectedCellsBands.odd_band, ← hA]
    exact hoBand.2
  constructor
  · rw [CorrectedCellsBands.even_band]
    exact heBand.1
  · rw [CorrectedCellsBands.even_band, hW]
    exact heBand.2

/-- In each phase the first-head anchor belongs to the unshifted band of
the actual alternate odd tile. -/
theorem unit_alternate_support (v : Word) (hv : ¬ IsBase v) :
    let u := v ++ [Digit.one]
    let s : Site := (0, 1)
    (if W1Odd v then s + vQ1 u else s) ∈ altOddT v := by
  let u := v ++ [Digit.one]
  let s : Site := (0, 1)
  have ho := SiteHullOdd.curO_pos_lt v
  have he := SiteHullEven.curE_pos_lt v
  change 0 < (fracOdd v).num ∧ (fracOdd v).num < (fracOdd v).den at ho
  change 0 < (fracEven v).num ∧ (fracEven v).num < (fracEven v).den at he
  have hpar : ((fracEven v).den + (fracEven v).num) % 2 = 0 := by
    have h := SiteHullEven.curE_even v
    change ((fracEven v).num + (fracEven v).den) % 2 = 0 at h
    omega
  have hb := unit_first_period_band (fracEven v).den (fracEven v).num
    (fracOdd v).num (fracOdd v).den he.1 he.2 ho.1 ho.2 hpar
  have hW : vQ1 u = texV1Even (fracEven v) :=
    (LOppAltZeroUnshiftedHead.exit_even_axes v).1
  have hB : vP2 u = texV2 (fracOdd v) :=
    (LOppAltZeroHeadSupport.head_transverse_period v).symm
  have hband : Band (vQ1 u) (vP2 u) 0 0
      (if W1Odd v then s + vQ1 u else s) := by
    cases hp : W1Odd v
    · simpa [hp, hW, hB, texV1Even, texV2, s] using hb.1
    · simpa [hp, hW, hB, texV1Even, texV2, s] using hb.2
  have haxes := AltParentSharedSites.axes_at v true
  have ha : vP1 v + vQ1 v = vQ1 u := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.2.1.symm
  have hb' : vP2 v + vQ2 v = vP2 u := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.1.symm
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hv false
  have hpoly := mixed (if W1Odd v then s + vQ1 u else s)
  change (if W1Odd v then s + vQ1 u else s) ∈ altOddT v ↔
    Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 _ ∨
      Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
        (_ - (vP2 v + (-(parentsAt v).odd.det (parentsAt v).even) • vQ1 v)) at hpoly
  apply hpoly.2
  left
  rwa [ha, hb']

/-- The unit first-head point and the first odd/row contact have the
phase-dependent local coordinates of the same two first-period pairs. -/
theorem unit_contact_coordinates (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let H := head D f u true true
    let Q := physicalRow f v
    let s : Site := (0, 1)
    let r := if W1Odd v then s + vQ1 u else s
    let z := (H 0).off + r
    let q := if W1Odd v then s + vQ1 u else s + vP1 u
    z - Q.off = (if W1Odd v then s else s + vQ1 u) ∧
      q - (firstOdd f v).off = (if W1Odd v then s else s + vP1 u) ∧
      q - (LOppAltZeroRegister.rowOne f u v).off =
        (if W1Odd v then s + vQ1 u else s) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true
  let Q := physicalRow f v
  let s : Site := (0, 1)
  let r := if W1Odd v then s + vQ1 u else s
  let z := (H 0).off + r
  let q := if W1Odd v then s + vQ1 u else s + vP1 u
  have hstride : (H 1).off = (H 0).off + vP2 u := (head_stride D f v Digit.one (by decide) hg).1
  have hoff := LOppAltZeroFirstPeriodBands.row_one_head_one_offset D f v
  change Q.off - (H 1).off =
    (if W1Odd u then -vQ1 u - vP2 u else vQ1 u - vP2 u) at hoff
  rw [hstride] at hoff
  change z - Q.off = (if W1Odd v then s else s + vQ1 u) ∧
    q - q0Off u .p1DPlus = (if W1Odd v then s else s + vP1 u) ∧
    q - q0Off u .q1Plus = (if W1Odd v then s + vQ1 u else s)
  cases hp : W1Odd v
  · have hu : W1Odd u = true := by
      simpa only [hp, Bool.not_false] using ConnectedAltL.W1Odd_snoc_one v
    simp only [hu, if_true] at hoff
    have hQ : Q.off = (H 0).off - vQ1 u := by
      calc
        Q.off = ((H 0).off + vP2 u) + (Q.off - ((H 0).off + vP2 u)) := by abel
        _ = _ := by rw [hoff]; abel
    simp only [Bool.false_eq_true, if_false]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [z, r]
      rw [hQ]
      simp only [hp, Bool.false_eq_true, if_false]
      abel
    · simp only [q, hp, Bool.false_eq_true, if_false, q0Off, offsetQ0, hu, if_true]
      abel
    · simp only [q, hp, Bool.false_eq_true, if_false, q0Off, offsetQ0, hu, if_true]
      abel
  · have hu : W1Odd u = false := by
      simpa only [hp, Bool.not_true] using ConnectedAltL.W1Odd_snoc_one v
    simp only [hu, Bool.false_eq_true, if_false] at hoff
    have hQ : Q.off = (H 0).off + vQ1 u := by
      calc
        Q.off = ((H 0).off + vP2 u) + (Q.off - ((H 0).off + vP2 u)) := by abel
        _ = _ := by rw [hoff]; abel
    simp only [if_true]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [z, r]
      rw [hQ]
      simp only [hp, if_true]
      abel
    · simp only [q, hp, if_true, q0Off, offsetQ0, hu, Bool.false_eq_true, if_false]
      abel
    · simp only [q, hp, if_true, q0Off, offsetQ0, hu, Bool.false_eq_true, if_false]
      abel

/-- The first head meets the actual row at the uniform unit site; the
other even endpoint meets the actual first odd entry in the child. -/
theorem unit_first_head_and_child_contact (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let H := head D f u true true
    let Q := physicalRow f v
    let s : Site := (0, 1)
    let r := if W1Odd v then s + vQ1 u else s
    let z := (H 0).off + r
    let q := if W1Odd v then s + vQ1 u else s + vP1 u
    z ∈ (H 0).placed ∧ z ∈ Q.placed ∧
      q ∈ (firstOdd f v).placed ∧ q ∈ (LOppAltZeroRegister.rowOne f u v).placed := by
  let u := v ++ [Digit.one]
  let H := head D f u true true
  let Q := physicalRow f v
  let s : Site := (0, 1)
  let r := if W1Odd v then s + vQ1 u else s
  let z := (H 0).off + r
  let q := if W1Odd v then s + vQ1 u else s + vP1 u
  have hvlen : v.length < (u ++ [Digit.three]).length := by simp [u]
  have hodd : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have heven : (f v).tEven.dom = evenTile v :=
    CorrectedLQFam.tEven_dom D hS f v (hg v hvlen).1
  have halt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := (hg v hvlen).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hs := unit_standard_support v
  have hr := unit_alternate_support v hv
  have hc := unit_contact_coordinates D f v hg
  constructor
  · rw [JointRot.mem_placed, head_odo D f v Digit.one (by decide) 0, halt]
    have hz : z - (H 0).off = r := by dsimp [z]; abel
    rwa [hz]
  constructor
  · rw [JointRot.mem_placed]
    change z - Q.off ∈ (f v).tEven.dom
    rw [heven, hc.1]
    cases hp : W1Odd v
    · simpa only [hp, Bool.false_eq_true, if_false] using hs.2.2.2
    · simpa only [hp, if_true] using hs.2.2.1
  constructor
  · rw [JointRot.mem_placed]
    change q - (firstOdd f v).off ∈ (f v).tOdd.dom
    rw [hodd, hc.2.1]
    cases hp : W1Odd v
    · simpa only [hp, Bool.false_eq_true, if_false] using hs.2.1
    · simpa only [hp, if_true] using hs.1
  · rw [JointRot.mem_placed]
    change q - (LOppAltZeroRegister.rowOne f u v).off ∈ (f v).tEven.dom
    rw [heven, hc.2.2]
    cases hp : W1Odd v
    · simpa only [hp, Bool.false_eq_true, if_false] using hs.2.2.1
    · simpa only [hp, if_true] using hs.2.2.2

/-- The first odd entry and row have zero affine factor, while the
physical first head and row have the same affine factor. -/
theorem first_head_contact_affines (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    (firstOdd f v).aff = 0 ∧
      (LOppAltZeroRegister.rowOne f u v).aff = 0 ∧
      (head D f u true true 0).aff = (physicalRow f v).aff := by
  let u := v ++ [Digit.one]
  have ha := LOppAltZeroRowOneValues.case_affines D f v
  refine ⟨?_, ?_, ?_⟩
  · cases hp : W1Odd u <;>
      simp [firstOdd, stdPiece, q0Aff, pairAffine, offsetA ]
  · cases hp : W1Odd u <;>
      simp [LOppAltZeroRegister.rowOne, stdPiece, q0Aff, pairAffine, offsetA ]
  · change (head D f u true true 0).aff =
      q0Aff u .q1Plus + CorrectedLQ.affQ (u ++ [Digit.three]) false
    exact ha.1.trans ha.2.symm

/-- The uniform first-head contact reads the same raw left-string scalar
and the same first-odd and even-row constants in both phases. -/
theorem unit_first_head_value (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (d p₀ cQ : ℤ)
    (hleft : ∀ y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
      y + altOffsetS v ∈ (f v).aOdd.dom ∧ y ∈ (f v).tOdd.dom ∧
      (f v).aOdd.val (y + altOffsetS v) = (f v).tOdd.val y +
        (if W1Odd v then dotS (aP2 v) y else 0) + d)
    (hfirst : ∀ y ∈ (firstOdd f v).placed,
      (f (v ++ [Digit.one])).tEven.val y = pieceVal (firstOdd f v) y + p₀)
    (hrow : ∀ y ∈ (LOppAltZeroRegister.rowOne f (v ++ [Digit.one]) v).placed,
      (f (v ++ [Digit.one])).tEven.val y =
        pieceVal (LOppAltZeroRegister.rowOne f (v ++ [Digit.one]) v) y + cQ) :
    let u := v ++ [Digit.one]
    let H := head D f u true true
    let Q := physicalRow f v
    let s : Site := (0, 1)
    let r := if W1Odd v then s + vQ1 u else s
    let z := (H 0).off + r
    let e : Site := (1, -1)
    z ∈ (H 0).placed ∧ z ∈ Q.placed ∧
      (W1Odd v = false → pieceVal (H 0) z - pieceVal Q z = d - p₀ + cQ) ∧
      (W1Odd v = true → 2 * (pieceVal (H 0) z - pieceVal Q z) =
        2 * (d - p₀ + cQ) + 2 * dotS (aP2 v) (vP2 u + e) +
          dotS (aP2 u) (vP1 u + vP2 u + e) -
          dotS (altE v) (altD v true) + 2 * dotS (altE v) (vQ1 u)) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true
  let Q := physicalRow f v
  let R := LOppAltZeroRegister.rowOne f u v
  let P := firstOdd f v
  let s : Site := (0, 1)
  let r := if W1Odd v then s + vQ1 u else s
  let z := (H 0).off + r
  let q := if W1Odd v then s + vQ1 u else s + vP1 u
  have hvlen : v.length < (u ++ [Digit.three]).length := by simp [u]
  have hodd : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have heven : (f v).tEven.dom = evenTile v :=
    CorrectedLQFam.tEven_dom D hS f v (hg v hvlen).1
  have halt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := (hg v hvlen).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hs := unit_standard_support v
  have hr : r ∈ (f v).aOdd.dom := by rw [halt]; exact unit_alternate_support v hv
  have hsdom : s ∈ (f v).tOdd.dom := by rw [hodd]; exact hs.1
  have hsAdom : s + vP1 u ∈ (f v).tOdd.dom := by rw [hodd]; exact hs.2.1
  have hedom : s ∈ (f v).tEven.dom := by rw [heven]; exact hs.2.2.1
  have heWdom : s + vQ1 u ∈ (f v).tEven.dom := by rw [heven]; exact hs.2.2.2
  have hO := odd_first_period_value D hS hA f v hg s hsdom hsAdom
  have hE := even_register_first_period D hS hA f v hg s hedom heWdom
  have hgeom := unit_first_head_and_child_contact D hS hB f v hv hg
  have hcoords := unit_contact_coordinates D f v hg
  have haff := first_head_contact_affines D f v
  have hraw := raw_phase_at D hS hA f v hg d hleft s hs.1 hs.2.1 hr
  have hfirst' := hfirst q hgeom.2.2.1
  have hrow' := hrow q hgeom.2.2.2
  have hread := hfirst'.symm.trans hrow'
  change (f v).tOdd.val (q - P.off) + dotS P.aff q + p₀ =
    (f v).tEven.val (q - R.off) + dotS R.aff q + cQ at hread
  rw [haff.1, haff.2.1] at hread
  simp only [dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at hread
  have hsameOdd : (f v).tOdd.val (q - P.off) = (f v).tOdd.val s := by
    rw [hcoords.2.1]
    cases hp : W1Odd v
    · simpa only [hp, Bool.false_eq_true, if_false] using hO
    · simp only [if_true, s]
  have hsameEven : (f v).tEven.val (z - Q.off) = (f v).tEven.val (q - R.off) := by
    rw [hcoords.1, hcoords.2.2]
    cases hp : W1Odd v
    · simpa only [hp, Bool.false_eq_true, if_false] using hE
    · simpa only [hp, if_true] using hE.symm
  have hHval : pieceVal (H 0) z = (f v).aOdd.val r + dotS (H 0).aff z := by
    have hz : z - (H 0).off = r := by dsimp [z]; abel
    have ho : (H 0).odo = (f v).aOdd := head_odo D f v Digit.one (by decide) 0
    simp only [pieceVal, ho, hz]
  have hQval : pieceVal Q z = (f v).tEven.val (z - Q.off) + dotS Q.aff z := rfl
  rw [hsameOdd] at hread
  refine ⟨hgeom.1, hgeom.2.1, ?_, ?_⟩
  · intro hp
    have h := hraw.1 hp
    simp only [hp, Bool.false_eq_true, if_false] at h
    simp only [r, hp, Bool.false_eq_true, if_false] at hHval
    rw [hHval, hQval, haff.2.2, hsameEven]
    linarith only [hread, h]
  · intro hp
    have h := hraw.2 hp
    simp only [hp, if_true] at h
    simp only [r, hp, if_true] at hHval
    rw [hHval, hQval, haff.2.2, hsameEven]
    linarith only [hread, h]

/-- The standard period, the two odd-entry readings and the alternate
period give exactly the affine correction between the two heads. -/
theorem period_reading_calibration (D : JointData) (f : Word → JSlice) (v : Word)
    (p₀ p₁ Kalt Kstd : ℤ)
    (hperiod : Kalt - Kstd = (if W1Odd v then
      dotS (aP2 (v ++ [Digit.one])) (vQ1 (v ++ [Digit.two])) else 0))
    (hread : p₁ - p₀ = Kstd - dotS (aP2 (v ++ [Digit.one]))
      ((firstOdd f v).off + vP2 (v ++ [Digit.one]))) :
    let u := v ++ [Digit.one]
    let H := head D f u true true
    dotS (aP2 u) ((H 1).off - vP2 u - (if W1Odd v then 0 else vP1 u)) - p₁ + p₀ =
      -Kalt + dotS (aP2 u) (H 1).off := by
  let u := v ++ [Digit.one]
  let T := aP2 u
  let A := vP1 u
  let W := vQ1 u
  have hq : vQ1 (v ++ [Digit.two]) = vQ1 v := by
    simp [vQ1, parentsAt_append_singleton, Parents.step]
  have horth : dotS T A = 0 := by
    simp [T, A, aP2, vP1, offsetA, texV1Odd, dotS]
    ring
  have haxes : A = W + vQ1 v := LOppAltZeroUnshiftedHead.odd_even_first_period_relation v
  cases hp : W1Odd v
  · have hu : W1Odd u = true := by
      simpa only [hp, Bool.not_false] using ConnectedAltL.W1Odd_snoc_one v
    have hoff : (firstOdd f v).off = 0 := by
      change q0Off u .p1DPlus = 0
      simp [q0Off, offsetQ0, hu]
    simp only [hp, Bool.false_eq_true, if_false] at hperiod ⊢
    rw [hoff] at hread
    simp only [zero_add, dotS, Prod.fst_sub, Prod.snd_sub] at hread horth ⊢
    linarith only [hread, hperiod, horth]
  · have hu : W1Odd u = false := by
      simpa only [hp, Bool.not_true] using ConnectedAltL.W1Odd_snoc_one v
    have hoff : (firstOdd f v).off = W := by
      change q0Off u .p1DPlus = W
      simp [q0Off, offsetQ0, hu, W]
    simp only [hp, if_true, sub_zero] at hperiod ⊢
    rw [hoff] at hread
    rw [hq] at hperiod
    rw [haxes] at horth
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hread hperiod horth ⊢
    linarith only [hread, hperiod, horth]

/-- The added head has the same value difference against the actual
opposite entry as the first stem and first head on the selected row. -/
theorem added_head_row_comparison (D : JointData)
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
    (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ, ∀ z ∈ Q.placed,
        (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed ∨ z ∈ (H 1).placed) →
          pieceVal L z - pieceVal P z = C := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true
  let Q := physicalRow f v
  let s₀ : Site := (0, 1)
  let r₀ := if W1Odd v then s₀ + vQ1 u else s₀
  let z₀ := (H 0).off + r₀
  obtain ⟨_, he4, heL, heP, contact, C, K, _, _, p₁, cQ, Kalt, Kstd,
    hc₀, hc₁, halt, hstd, hhead, hfirst, hanchor, _, _, hsecond, hrow, _⟩ :=
      normalized_contact_reduction D hS hA hB hAnc f v hv hg
  obtain ⟨d, hleft, hraw⟩ := actual_raw_phase_comparison D hS hA hB hAnc hlS f v hv hg
  have hperiod := exit_one_period_difference D hS hA hB hAnc hlS f v hv hg Kalt Kstd halt hstd
  have hleftdom : ∀ y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
      y + altOffsetS v ∈ (f v).aOdd.dom ∧ y ∈ (f v).tOdd.dom := by
    intro y hy
    exact ⟨(hleft y hy).1, (hleft y hy).2.1⟩
  obtain ⟨p₀, hp₀, hpDiff⟩ :=
    first_second_odd_reading_difference D f v hv hg p₁ Kstd hsecond hstd hleftdom
  have hunit := unit_first_head_value D hS hA hB f v hv hg d p₀ cQ hleft hp₀ hrow
  have hcal := period_reading_calibration D f v p₀ p₁ Kalt Kstd hperiod hpDiff
  have hanchor₀ : pieceVal (H 0) z₀ - pieceVal Q z₀ -
      (pieceVal (H 0) contact - pieceVal (H 1) contact) = K :=
    hanchor z₀ hunit.1 hunit.2.1
  have hu : u.length < w.length := by simp [w]
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hpre : ¬ IsBase (stripTrailing Digit.three u) := by
    rw [hstrip]
    exact CorrectedLDisjoint.not_base_snoc v Digit.one hv
  obtain ⟨b₀, hb₀⟩ := CorrectedBaseHeads.on_head D f u true true 0 hdef hpre (hg u hu).1 (by
    simp [u, JointRot.trailingCount_snoc])
  have hi : 1 < 2 * (trailingCount Digit.three u + 1) - (if true then 0 else 1) := by
    simp [u, JointRot.trailingCount_snoc]
  obtain ⟨b₁, hb₁⟩ := CorrectedBaseHeads.on_head D f u true true 1 hdef hpre (hg u hu).1 hi
  have hreg : (regsAt u).2 = some v := (even_register_exits v).1
  obtain ⟨_, bQ, hbQ⟩ := row_one_placed D f v Digit.one (by decide) hv v hreg hg
  have hLcontact₀ := hb₀ contact hc₀
  have hLcontact₁ := hb₁ contact hc₁
  have hLunit := hb₀ z₀ hunit.1
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  have hPunit : pieceVal P z₀ = pieceVal Q z₀ + bQ := hbQ z₀ hunit.2.1
  have hCunit : pieceVal (outer f u true true) z₀ - pieceVal P z₀ = C :=
    hfirst z₀ hunit.2.1 (Or.inr hunit.1)
  refine ⟨he4, heL, heP, C, ?_⟩
  intro z hzQ hz
  rcases hz with hzS | hzH₀ | hzH₁
  · exact hfirst z hzQ (Or.inl hzS)
  · exact hfirst z hzQ (Or.inr hzH₀)
  · let x := JointRot.rotR (z - oppositeOrigin u)
    have hx : mulI x + oppositeOrigin u = z := by
      apply Prod.ext <;> simp [x, JointRot.rotR, mulI]
    have hxH : mulI x + oppositeOrigin u ∈ (H 1).placed := by rwa [hx]
    have hxQ : mulI x + oppositeOrigin u ∈ Q.placed := by rwa [hx]
    have hrawx := hraw x hxH hxQ
    have hplaced := actual_contact_calibration D hS hA hB f v hv hg p₁ cQ hsecond hrow x hxH hxQ
    rw [hx] at hrawx hplaced
    have hdiff : pieceVal (H 1) z - pieceVal Q z = K := by
      cases hp : W1Odd v
      · have hraw' := hrawx.1 hp
        have hunit' := hunit.2.2.1 hp
        simp only [hp, Bool.false_eq_true, if_false] at hplaced hcal
        linarith only [hplaced, hraw', hunit', hanchor₀, hhead, hcal]
      · have hraw' := hrawx.2 hp
        have hunit' := hunit.2.2.2 hp
        simp only [hp, if_true, sub_zero] at hplaced hcal
        linarith only [hplaced, hraw', hunit', hanchor₀, hhead, hcal]
    have hLz := hb₁ z hzH₁
    have hPz : pieceVal P z = pieceVal Q z + bQ := hbQ z hzQ
    change pieceVal (outer f u true true) z - pieceVal P z = C
    linarith only [hLcontact₀, hLcontact₁, hLunit, hPunit, hCunit, hLz, hPz, hdiff, hanchor₀]

end FLatticePaper.Tiles.LOppAltZeroUniformAnchor
