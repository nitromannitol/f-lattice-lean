import FLatticePaper.Tiles.LOppAltZeroTwoEvenSeparation

/-! # Separation from the first even-register copy

Coordinate bounds for both alternate-head bands separate the added head
from the positive-offset even-register copy.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoFirstEven

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedCellsBands CorrectedHeadHeights LOppAltZeroTwoHeadSeparation

set_option maxHeartbeats 400000 in
/-- A band with a rising horizontal side and a northwest transverse side
lies to the left of the side's endpoint and above the horizontal axis. -/
theorem band_coordinate_bounds (a b c d : ℤ) (hb : 0 < b) (hab : b < a)
    (hc : 0 < c) (hcd : c < d) (x : Site)
    (hx : Band (a, b) (-c, d) 0 0 x) : x.1 ≤ a ∧ 0 ≤ x.2 := by
  have hbounds : -a - b < cross (a, b) x ∧ -c < cross x (-c, d) ∧
      cross x (-c, d) < cross (a, b) (-c, d) + d := by
    obtain ⟨hlo, _, hlow, hhi⟩ := hx
    cases hp : oddSite x <;>
      simp [allowances, probe, cross, mulI, hp] at hlo hlow hhi ⊢
    all_goals try (split_ifs at hlo hlow hhi)
    all_goals exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hQ, hL, hU⟩ := hbounds
  simp only [cross  ] at hQ hL hU
  constructor
  · by_contra hx'
    have hx1 : a + 1 ≤ x.1 := by omega
    by_cases hy : x.2 ≤ b - 1
    · have h₁ := mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ b - 1 - x.2 by omega)
      have h₂ := mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ x.1 - a - 1 by omega)
      nlinarith
    · have hy' : b ≤ x.2 := by omega
      have h₁ := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ x.1 - a - 1 by omega)
      have h₂ := mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ x.2 - b by omega)
      nlinarith
  · by_contra hy'
    have hy : x.2 ≤ -1 := by omega
    by_cases hx : x.1 ≤ 0
    · have h₁ := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ -x.1 by omega)
      have h₂ := mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ -1 - x.2 by omega)
      nlinarith
    · have hx' : 1 ≤ x.1 := by omega
      have h₁ := mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ -1 - x.2 by omega)
      have h₂ := mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ x.1 - 1 by omega)
      nlinarith

set_option maxHeartbeats 400000 in
/-- The two alternate-head bands avoid the first even copy's coordinate box. -/
theorem first_even_box_disjoint (m n f g : ℤ) (hn : 1 ≤ n) (hnm : n < m)
    (hg : 1 ≤ g) (hgf : g < f) (hgn : g + 1 ≤ n)
    (hgap : n - g < m - f) (odd : Bool) (x : Site) :
    let A : Site := (2 * m, 2 * n)
    let B : Site := (n - m, n + m)
    let U : Site := (f, g)
    let V : Site := (g - f, g + f)
    let W := A - U
    let gap := B - V + (if odd then -U else U)
    let off := if odd then (2 : ℤ) • U + V else V - A
    (Band W B 0 0 x ∨ Band W B 0 0 (x - gap)) →
      ¬ (g - f ≤ (x + off).1 ∧ (x + off).2 ≤ 2 * g + f) := by
  dsimp only
  let A : Site := (2 * m, 2 * n)
  let B : Site := (n - m, n + m)
  let U : Site := (f, g)
  let V : Site := (g - f, g + f)
  let W := A - U
  let gap := B - V + (if odd then -U else U)
  let off := if odd then (2 : ℤ) • U + V else V - A
  change (Band W B 0 0 x ∨ Band W B 0 0 (x - gap)) →
    ¬ (g - f ≤ (x + off).1 ∧ (x + off).2 ≤ 2 * g + f)
  have hb : 0 < 2 * n - g := by omega
  have hab : 2 * n - g < 2 * m - f := by omega
  have hc : 0 < m - n := by omega
  have hcd : m - n < n + m := by omega
  intro hh hz
  rcases hh with hh | hh
  · have hband : Band (2 * m - f, 2 * n - g) (-(m - n), n + m) 0 0 x := by
      simpa [A, B, U, W] using hh
    have hcoord := band_coordinate_bounds _ _ _ _ hb hab hc hcd x hband
    cases ho : odd <;>
      simp only [off, A, U, V, ho, Bool.false_eq_true, if_false, if_true,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, two_smul] at hz
    all_goals omega
  · have hband : Band (2 * m - f, 2 * n - g) (-(m - n), n + m) 0 0 (x - gap) := by
      simpa [A, B, U, W] using hh
    have hcoord := band_coordinate_bounds _ _ _ _ hb hab hc hcd (x - gap) hband
    cases ho : odd <;>
      simp only [gap, off, A, B, U, V, ho, Bool.false_eq_true, if_false, if_true,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
        Prod.snd_neg, two_smul] at hz hcoord
    all_goals omega

/-- The added head avoids the first even-register copy after a two. -/
theorem added_head_avoids_first_even (v q : Word) (hv : ¬ IsBase v)
    (hq : (regsAt v).2 = some q) (z : Site) :
    let u := v ++ [Digit.two]
    let H := ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - H ∈ altOddT v → z - (C + q0Off u .q1Plus) ∉ evenTile q := by
  dsimp only
  let u := v ++ [Digit.two]
  let H := ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let A := vP1 u
  let B := vP2 u
  let U := vQ1 u
  let V := vQ2 u
  let m := ((parentsAt v).current .odd).den
  let n := ((parentsAt v).current .odd).num
  let f := (parentsAt v).even.den
  let g := (parentsAt v).even.num
  let x := z - H
  change x ∈ altOddT v → z - (C + q0Off u .q1Plus) ∉ evenTile q
  intro hx hz
  have hpar := (parentsAt_valid v).current_interior .odd
  change 0 < n ∧ n < m at hpar
  have hproper := SiteScope.proper_of_not_base v hv
  have hgpos : 0 < g := hproper.2.2.1
  have hgf : g < f := hproper.2.2.2
  have hgn : g + 1 ≤ n := by
    dsimp [n, g, Parents.current, Parents.combine]
    omega
  have hgap : n - g < m - f := by
    dsimp [m, n, f, g, Parents.current, Parents.combine]
    omega
  have hA : A = (2 * m, 2 * n) := by
    ext <;> simp [A, u, m, n, vP1, parentsAt_append_singleton, Parents.step, texV1Odd]
  have hB : B = (n - m, n + m) := by
    ext <;> simp [B, u, m, n, vP2, parentsAt_append_singleton, Parents.step, texV2]
  have hU : U = (f, g) := by
    ext <;> simp [U, u, f, g, vQ1, parentsAt_append_singleton, Parents.step, texV1Even]
  have hV : V = (g - f, g + f) := by
    ext <;> simp [V, u, f, g, vQ2, parentsAt_append_singleton, Parents.step, texV2]
  have haxis : vP1 v + vQ1 v = A - U := by
    ext <;> simp [A, U, u, vP1, vQ1, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even] <;> ring
  have hvertical : vP2 v + vQ2 v = B := by
    ext <;> simp [B, u, vP2, vQ2, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV2] <;> ring
  have hq1 : vQ1 v = U := by simp [U, u, vQ1, parentsAt_append_singleton, Parents.step]
  have hy : vP2 v = B - V := by
    rw [← hvertical]
    simp [V, u, vQ2, parentsAt_append_singleton, Parents.step]
  have hpoly := (CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hv false x).mp hx
  change Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 x ∨
    Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (x - (vP2 v + (-(parentsAt v).odd.det (parentsAt v).even) • vQ1 v)) at hpoly
  rw [haxis, hvertical, AltParentSharedSites.phase_at, hq1, hy] at hpoly
  have hpoly' : Band (A - U) B 0 0 x ∨
      Band (A - U) B 0 0 (x - (B - V + if W1Odd v then -U else U)) := by
    cases ho : W1Odd v <;> simpa [ho] using hpoly
  have hoff := (added_head_even_offsets v).1
  change H - (C + q0Off u .q1Plus) =
    (if W1Odd v then (2 : ℤ) • U + V else V - A) at hoff
  have he : z - (C + q0Off u .q1Plus) =
      x + (if W1Odd v then (2 : ℤ) • U + V else V - A) := by
    rw [← hoff]
    dsimp [x]
    abel
  have hfrac : SiteInduction.curE q = (parentsAt v).even := by
    exact ((WeakStepAssembly.regsAt_parents v).2 q hq).symm
  have hmu : SiteInduction.muOf (SiteInduction.curE q) = 1 :=
    H3Data.muOf_of_even _ (SiteHullEven.curE_even q)
  have hbox := AltPieces.inH_box _ (SiteHullEven.curE_pos_lt q).1
    (SiteHullEven.curE_pos_lt q).2 _ ((SubEvenCopy.mem_evenTile_iff q _).1 hz)
  rw [hmu, hfrac] at hbox
  have hbox' : g - f ≤ (z - (C + q0Off u .q1Plus)).1 ∧
      (z - (C + q0Off u .q1Plus)).2 ≤ 2 * g + f := by
    exact ⟨hbox.1, by simpa only [one_mul, two_mul] using hbox.2.2.2.1⟩
  apply first_even_box_disjoint m n f g (by omega) hpar.2 (by omega)
    hgf hgn hgap (W1Odd v) x
  · simpa only [hA, hB, hU, hV] using hpoly'
  · rw [he] at hbox'
    simpa only [hA, hB, hU, hV] using hbox'

/-- Entry four is the first ordinary even-register copy after a two. -/
theorem first_even_entry (D : JointData) (f : Word → JSlice) (v q : Word)
    (hq : (regsAt v).2 = some q) :
    let u := v ++ [Digit.two]
    (TileStepAssembly.tEP D f u)[4]? =
      some (stdPiece (f q).tEven (q0Off u .q1Plus) (q0Aff u .q1Plus)) := by
  dsimp only
  have hqu : (regsAt (v ++ [Digit.two])).2 = some q := by
    rw [WeakStepPaper.regsAt_snoc]
    simpa [regStep] using hq
  have hql : q.length < (v ++ [Digit.two]).length :=
    lt_trans (JointInduction.regsAt_lt v q (Or.inr hq)) (by simp)
  have hb : below f (v ++ [Digit.two]) q = f q := JointRot.below_of_lt f _ _ hql
  simp [TileStepAssembly.tEP, tileEvenPieces, hqu, regOdo, hb]

/-- The physical added head avoids entry four of the opposite standard
even child. -/
theorem physical_added_head_avoids_first_even (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hq : (regsAt v).2 = some q) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P := stdPiece (f q).tEven (C + q0Off u .q1Plus)
      (CorrectedLQ.affQ (u ++ [Digit.three]) false + q0Aff u .q1Plus)
    (TileStepAssembly.tEP D f u)[4]? =
      some (stdPiece (f q).tEven (q0Off u .q1Plus) (q0Aff u .q1Plus)) ∧
    ∀ z ∈ H.placed, z ∉ P.placed := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let H := head D f u true true 1
  let P := stdPiece (f q).tEven (C + q0Off u .q1Plus)
    (CorrectedLQ.affQ (u ++ [Digit.three]) false + q0Aff u .q1Plus)
  refine ⟨first_even_entry D f v q hq, ?_⟩
  have hvl : v.length < n := lt_trans (by simp) hlen
  have hql : q.length < n := lt_trans (JointInduction.regsAt_lt v q (Or.inr hq)) hvl
  have hdom : (f q).tEven.dom = evenTile q := by
    rw [(WeakStepAssembly.slice_domains D f q (hg q hql).1).2, hS]
    rfl
  obtain ⟨_, _, tile, _⟩ := (hg v hvl).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, halt, _⟩ := tile
  have halt' : (f v).aOdd.dom = altOddT v := halt.trans (hB v).1
  have hodo : H.odo = (f v).aOdd := by
    change (head D f u false true 0).odo = (f v).aOdd
    exact CorrectedLQOppTwo.head_odo D f v true
  have hoff : H.off = ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true := by
    rfl
  intro z hz hp
  have hh : z - (ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true) ∈
      altOddT v := by
    have h := JointRot.mem_placed.mp hz
    rwa [hodo, hoff, halt'] at h
  have he : z - (C + q0Off u .q1Plus) ∈ evenTile q := by
    have h := (LTransport.mem_placed_std _ _ _ _).1 hp
    change z - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom at h
    rwa [hdom] at h
  exact added_head_avoids_first_even v q hv hq z hh he

end FLatticePaper.Tiles.LOppAltZeroTwoFirstEven
