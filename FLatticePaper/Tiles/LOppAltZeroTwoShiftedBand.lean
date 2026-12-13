import FLatticePaper.Tiles.LOppAltZeroTwoAdjacentPlain

/-! # The shifted band of the added odd head

The overlap with the corrected odd donor is contained in the shifted
alternate band. The exclusion uses the transverse area between the two
horizontal axes.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoShiftedBand

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedCellsBands CorrectedHeadHeights SiteStrings
open LOppAltZeroTwoSecondSupport LOppAltZeroTwoHeadSeparation LOppAltZeroTwoAdjacentPlain

set_option maxHeartbeats 400000 in
/-- The unshifted alternate band is separated from the ordinary odd band
at the actual donor displacement in either phase. -/
theorem unshifted_band_disjoint (m n f g : ℤ) (hn : 1 ≤ n) (hnm : n < m)
    (hf : 3 ≤ f) (hg : 0 ≤ g) (odd : Bool) (x : Site) :
    let A : Site := (2 * m, 2 * n)
    let B : Site := (n - m, n + m)
    let U : Site := (f, g)
    Band (A - U) B 0 0 x →
      ¬ Band A B 0 0 (x + (if odd then A + U else -A)) := by
  dsimp only
  let A : Site := (2 * m, 2 * n)
  let B : Site := (n - m, n + m)
  let U : Site := (f, g)
  change Band (A - U) B 0 0 x →
    ¬ Band A B 0 0 (x + (if odd then A + U else -A))
  have hC : 3 * (m + n) ≤ f * (m + n) + g * (m - n) := by
    have h₁ := mul_nonneg (show 0 ≤ f - 3 by omega) (show 0 ≤ m + n by omega)
    have h₂ := mul_nonneg hg (show 0 ≤ m - n by omega)
    nlinarith
  intro hx ht
  have hx' := transverse_bounds (A - U) x m n (by omega) (by omega) hx
  have ht' := transverse_bounds A (x + (if odd then A + U else -A)) m n
    (by omega) (by omega) ht
  cases ho : odd <;>
    simp only [A, U, ho, Bool.false_eq_true, if_false, if_true, cross,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_neg, Prod.snd_neg] at hx' ht'
  all_goals nlinarith [hC]

set_option maxHeartbeats 400000 in
/-- At an ordinary odd donor point the alternate head lies in its shifted
band. The displacement is expressed in the two actual parent periods. -/
theorem shifted_band_of_overlap (v : Word) (hv : ¬ IsBase v) (x : Site)
    (hx : x ∈ altOddT v) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let B := vP2 u
    let U := vQ1 v
    let Y := vP2 v
    x + (if W1Odd v then A + U else -A) ∈ oddTile v →
      Band (A - U) B 0 0 (x - (Y + if W1Odd v then -U else U)) := by
  dsimp only
  let u := v ++ [Digit.two]
  let A := vP1 u
  let B := vP2 u
  let U := vQ1 v
  let Y := vP2 v
  let m := ((parentsAt v).current .odd).den
  let n := ((parentsAt v).current .odd).num
  let f := (parentsAt v).even.den
  let g := (parentsAt v).even.num
  intro ht
  have hpar := (parentsAt_valid v).current_interior .odd
  change 0 < n ∧ n < m at hpar
  have hproper := SiteScope.proper_of_not_base v hv
  have heven := (parentsAt_valid v).even_parity
  change (g + f) % 2 = 0 at heven
  have hgpos : 0 < g := hproper.2.2.1
  have hgf : g < f := hproper.2.2.2
  have hf : 3 ≤ f := by omega
  have hA : A = (2 * m, 2 * n) := by
    ext <;> simp [A, u, m, n, vP1, parentsAt_append_singleton, Parents.step, texV1Odd]
  have hB : B = (n - m, n + m) := by
    ext <;> simp [B, u, m, n, vP2, parentsAt_append_singleton, Parents.step, texV2]
  have hU : U = (f, g) := by
    ext <;> simp [U, f, g, vQ1, texV1Even]
  have haxis : vP1 v + vQ1 v = A - U := by
    ext <;> simp [A, U, u, vP1, vQ1, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even] <;> ring
  have hvertical : vP2 v + vQ2 v = B := by
    ext <;> simp [B, u, vP2, vQ2, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV2] <;> ring
  have hpoly := (CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hv false x).mp hx
  change Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 x ∨
    Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (x - (vP2 v + (-(parentsAt v).odd.det (parentsAt v).even) • vQ1 v)) at hpoly
  rw [haxis, hvertical, AltParentSharedSites.phase_at] at hpoly
  have hpoly' : Band (A - U) B 0 0 x ∨
      Band (A - U) B 0 0 (x - (Y + if W1Odd v then -U else U)) := by
    cases ho : W1Odd v <;> simpa [ho, U, Y] using hpoly
  have ht' : Band A B 0 0 (x + (if W1Odd v then A + U else -A)) := by
    have h := (odd_band v (x + (if W1Odd v then A + U else -A))).1 ht
    simpa [A, B, u, vP1, vP2, SiteInduction.curO,
      parentsAt_append_singleton, Parents.step, texV1Odd, texV2] using h
  rcases hpoly' with hh | hh
  · have hbad := unshifted_band_disjoint m n f g (by omega) hpar.2 hf (by omega)
      (W1Odd v) x
    apply False.elim
    apply hbad
    · simpa only [hA, hB, hU] using hh
    · simpa only [hA, hB, hU] using ht'
  · exact hh

set_option maxHeartbeats 400000 in
/-- The shifted-band coordinate gives the two adjacent even-register
coordinates in opposite orders in the two phases. -/
theorem shifted_donor_coordinates (v : Word) (x : Site) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let U := vQ1 v
    let Y := vP2 v
    let x₀ := x - (Y + if W1Odd v then -U else U)
    let s := if W1Odd v then x₀ else x₀ - (A - U)
    let t := x + (if W1Odd v then A + U else -A)
    let r := signedPoint v t - plainOffset v
    r = (if W1Odd v then s else s + U) ∧
      (if W1Odd v then r + U else r - U) = (if W1Odd v then s + U else s) ∧
      (if W1Odd v then t - A else t + A) =
        (if W1Odd v then s + Y else s + Y + A) ∧
      t = (if W1Odd v then s + Y + A else s + Y) := by
  dsimp only
  cases ho : W1Odd v <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Prod.ext
  all_goals simp [signedPoint, plainOffset, p0Off, offsetP0, ho, vP1, vP2, vQ1,
    parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
    texV1Odd, texV1Even, texV2]
  all_goals ring

/-- The two shifted-band donor points supply the exact coordinates required
by the plain entry and its translated fourth-entry neighbor. -/
theorem shifted_donor_memberships (f : Word → JSlice) (v q : Word) (x : Site) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let U := vQ1 v
    let Y := vP2 v
    let x₀ := x - (Y + if W1Odd v then -U else U)
    let s := if W1Odd v then x₀ else x₀ - (A - U)
    let t := x + (if W1Odd v then A + U else -A)
    let r := signedPoint v t - plainOffset v
    s ∈ (f q).tEven.dom → s + U ∈ (f q).tEven.dom →
      r ∈ (f q).tEven.dom ∧
      (if W1Odd v then r + U else r - U) ∈ (f q).tEven.dom := by
  dsimp only
  intro hs hsU
  have hc := shifted_donor_coordinates v x
  rw [hc.2.1, hc.1]
  cases ho : W1Odd v
  · simpa [ho] using And.intro hsU hs
  · simpa [ho] using And.intro hs hsU

/-- In shifted coordinates both first-period points lie in the ordinary
odd tile, and the added head lies in the shifted alternate band. -/
theorem shifted_period_support (v : Word) (hv : ¬ IsBase v) (x : Site)
    (hx : x ∈ altOddT v) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let B := vP2 u
    let U := vQ1 v
    let Y := vP2 v
    let x₀ := x - (Y + if W1Odd v then -U else U)
    let s := if W1Odd v then x₀ else x₀ - (A - U)
    x + (if W1Odd v then A + U else -A) ∈ oddTile v →
      Band (A - U) B 0 0 x₀ ∧ s + Y ∈ oddTile v ∧ s + Y + A ∈ oddTile v := by
  dsimp only
  let u := v ++ [Digit.two]
  let A := vP1 u
  let U := vQ1 v
  let Y := vP2 v
  let x₀ := x - (Y + if W1Odd v then -U else U)
  let s := if W1Odd v then x₀ else x₀ - (A - U)
  let t := x + (if W1Odd v then A + U else -A)
  intro ht
  change t ∈ oddTile v at ht
  have hb := shifted_band_of_overlap v hv x hx ht
  have hp := added_head_period_overlap v hv x hx
  have hU : vQ1 u = U := by
    simp [u, U, vQ1, parentsAt_append_singleton, Parents.step]
  have ht' : x + (if W1Odd v then A + vQ1 u else -A) ∈ oddTile v := by
    simpa [t, hU] using ht
  have hp' : (if W1Odd v then t - A else t + A) ∈ oddTile v := by
    have h := hp ht'
    change (if W1Odd v then
      (x + (if W1Odd v then A + vQ1 u else -A)) - A else
      (x + (if W1Odd v then A + vQ1 u else -A)) + A) ∈ oddTile v at h
    rw [hU] at h
    exact h
  have hc := shifted_donor_coordinates v x
  have hc' : (if W1Odd v then t - A else t + A) =
      (if W1Odd v then s + Y else s + Y + A) ∧
    t = (if W1Odd v then s + Y + A else s + Y) := hc.2.2
  obtain ⟨he₁, he₂⟩ := hc'
  rw [he₁] at hp'
  rw [he₂] at ht
  change Band (A - U) (vP2 u) 0 0 x₀ ∧ s + Y ∈ oddTile v ∧ s + Y + A ∈ oddTile v
  cases ho : W1Odd v
  · simp only [ho, Bool.false_eq_true, if_false] at hp' ht
    exact ⟨hb, ht, hp'⟩
  · simp only [ho, if_true] at hp' ht
    exact ⟨hb, hp', ht⟩

/-- Points of an odd tile separated by its first period lie on its left
and right vertical boundary strings, respectively. -/
theorem period_boundary_support (v : Word) (y : Site) (hy : y ∈ oddTile v)
    (hyA : y + texV1Odd (StandardClause.fracOdd v) ∈ oddTile v) :
    y ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 .vMinus) ∧
      y + texV1Odd (StandardClause.fracOdd v) ∈
        placedSites (sideString (hWordOf v false) (vWordOf v false) 0 .vPlus) := by
  have right (z : Site) (hz : z ∈ oddTile v)
      (hz' : z - texV1Odd (StandardClause.fracOdd v) ∈ oddTile v) :
      z ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 .vPlus) :=
    (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers _ _).mpr
      (VerticalCover.S3_odd v z (OverlapSides.odd_right_of_overlap v z hz hz'))
  let c := SiteStrings.halfTurnCentre (oddTile v)
  have hc : c - y ∈ oddTile v := MarksIn.halfTurn_oddTile v y hy
  have hc' : c - y - texV1Odd (StandardClause.fracOdd v) ∈ oddTile v := by
    have h := MarksIn.halfTurn_oddTile v _ hyA
    convert h using 1
    simp only [SiteStrings.halfTurn, c]
    ext <;> simp <;> ring
  have hleft := (ReflectedCoverConverse.vFwd_halfTurn_odd v (c - y)).mp (right (c - y) hc hc')
  refine ⟨?_, right _ hyA ?_⟩
  · have hy' : y ∈ placedSites (vRevStringAt (vWordOf v false).reverse (0, 0)) := by
      simpa only [c, sub_sub_cancel] using hleft
    simpa only [sideString, show (0 : Site) = ((0 : ℤ), (0 : ℤ)) from rfl] using hy'
  · simpa only [add_sub_cancel_right] using hy

/-- The shifted-band coordinates occupy the two boundary strings of the
ordinary odd tile. -/
theorem shifted_boundary_support (v : Word) (hv : ¬ IsBase v) (x : Site)
    (hx : x ∈ altOddT v) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let U := vQ1 v
    let Y := vP2 v
    let x₀ := x - (Y + if W1Odd v then -U else U)
    let s := if W1Odd v then x₀ else x₀ - (A - U)
    x + (if W1Odd v then A + U else -A) ∈ oddTile v →
      s + Y ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 .vMinus) ∧
      s + Y + A ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 .vPlus) := by
  dsimp only
  intro ht
  have hs := shifted_period_support v hv x hx ht
  have h := period_boundary_support v _ hs.2.1 (by
    rw [(ConnectedAltL.fracOdd_snoc_two v).1]
    exact hs.2.2)
  simpa only [(ConnectedAltL.fracOdd_snoc_two v).1] using h

/-- The actual added-head/second-entry overlap lies in the shifted band. -/
theorem second_entry_shifted_band (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
    ∀ z ∈ H.placed, z - C ∈ P₂.placed →
      Band (vP1 u - vQ1 v) (vP2 u) 0 0
        ((z - H.off) - (vP2 v + if W1Odd v then -vQ1 v else vQ1 v)) := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let H := head D f u true true 1
  have hvl : v.length < n := lt_trans (by simp) hlen
  obtain ⟨_, _, tile, _⟩ := (hg v hvl).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, halt, _⟩ := tile
  have halt' : (f v).aOdd.dom = altOddT v := halt.trans (hB v).1
  have hodo : H.odo = (f v).aOdd := by
    change (head D f u false true 0).odo = (f v).aOdd
    exact CorrectedLQOppTwo.head_odo D f v true
  have hoff := second_entry_offset D f v
  change H.off - (C + q0Off u .p1DMinus) =
    (if W1Odd v then vP1 u + vQ1 u else -vP1 u) at hoff
  have hU : vQ1 u = vQ1 v := by
    simp [u, vQ1, parentsAt_append_singleton, Parents.step]
  intro z hz hp
  have hx : z - H.off ∈ altOddT v := by
    have h := JointRot.mem_placed.mp hz
    rwa [hodo, halt'] at h
  have ht := (second_entry_retained_support D hS hB f v hv n hg hlen z hz hp).1
  have he : z - (C + q0Off u .p1DMinus) =
      (z - H.off) + (if W1Odd v then vP1 u + vQ1 v else -vP1 u) := by
    rw [← hU, ← hoff]
    abel
  apply shifted_band_of_overlap v hv (z - H.off) hx
  rw [← he]
  exact ht

end FLatticePaper.Tiles.LOppAltZeroTwoShiftedBand
