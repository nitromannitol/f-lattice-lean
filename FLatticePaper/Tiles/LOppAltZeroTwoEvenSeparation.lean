import FLatticePaper.Tiles.LOppAltZeroTwoHeadSeparation
import FLatticePaper.Tiles.AltPieces

/-! # Separation from the second even-register copy

Transverse bounds separate the added alternate head from the negative-offset
even-register copy in both phases.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoEvenSeparation

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedCellsBands CorrectedHeadHeights LOppAltZeroTwoHeadSeparation

set_option maxHeartbeats 400000 in
/-- The two alternate-head bands avoid the box of the second even copy. -/
theorem second_even_box_disjoint (m n f g : ℤ) (hn : 1 ≤ n) (hnm : n < m)
    (hf : 3 ≤ f) (hg : 1 ≤ g) (hfm : f + 2 ≤ m) (hgn : g + 1 ≤ n)
    (odd : Bool) (hdet : f * n - g * m = if odd then 1 else -1) (x : Site) :
    let A : Site := (2 * m, 2 * n)
    let B : Site := (n - m, n + m)
    let U : Site := (f, g)
    let V : Site := (g - f, g + f)
    let W := A - U
    let gap := B - V + (if odd then -U else U)
    let off := if odd then A - (2 : ℤ) • B + (2 : ℤ) • U + V
      else V - (2 : ℤ) • A - (2 : ℤ) • B
    (Band W B 0 0 x ∨ Band W B 0 0 (x - gap)) →
      ¬ (g - f ≤ (x + off).1 ∧ (x + off).1 ≤ f + 1 ∧
        -1 ≤ (x + off).2 ∧ (x + off).2 ≤ 2 * g + f) := by
  have _ := hdet
  dsimp only
  let A : Site := (2 * m, 2 * n)
  let B : Site := (n - m, n + m)
  let U : Site := (f, g)
  let V : Site := (g - f, g + f)
  let W := A - U
  let gap := B - V + (if odd then -U else U)
  let off := if odd then A - (2 : ℤ) • B + (2 : ℤ) • U + V
    else V - (2 : ℤ) • A - (2 : ℤ) • B
  change (Band W B 0 0 x ∨ Band W B 0 0 (x - gap)) →
    ¬ (g - f ≤ (x + off).1 ∧ (x + off).1 ≤ f + 1 ∧
      -1 ≤ (x + off).2 ∧ (x + off).2 ≤ 2 * g + f)
  have hC : 3 * (m + n) ≤ f * (m + n) + g * (m - n) := by
    have h₁ := mul_nonneg (show 0 ≤ f - 3 by omega) (show 0 ≤ m + n by omega)
    have h₂ := mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ m - n by omega)
    nlinarith
  have hK : f * (m + n) + g * (m - n) ≤ m * m + 2 * m * n - n * n - 3 * m - n := by
    have h₁ := mul_nonneg (show 0 ≤ m - 2 - f by omega) (show 0 ≤ m + n by omega)
    have h₂ := mul_nonneg (show 0 ≤ n - 1 - g by omega) (show 0 ≤ m - n by omega)
    nlinarith
  have heven : 2 * m - 2 * (m * m + 2 * m * n - n * n) <
      (g - f) * (m + n) - (m - n) := by
    have h₁ := mul_nonneg (show 0 ≤ m - 3 - (f - g) by omega)
      (show 0 ≤ m + n by omega)
    have h₂ := mul_nonneg (show 0 ≤ m - n by omega) (show 0 ≤ m + n by omega)
    have h₃ := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ m - n by omega)
    nlinarith
  have hodd : (f + 1) * (m + n) + (2 * g + f) * (m - n) <
      2 * (m * m + 2 * m * n - n * n) +
        (f * (m + n) + g * (m - n)) - m := by
    have h₁ := mul_nonneg (show 0 ≤ f by omega) (show 0 ≤ n by omega)
    have h₂ := mul_nonneg (show 0 ≤ m - n by omega) (show 0 ≤ m + n by omega)
    have h₃ := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ m - n by omega)
    nlinarith [hK]
  intro hh hb
  have hlo : (g - f) * (m + n) - (m - n) ≤ cross (x + off) B := by
    have h₁ := mul_le_mul_of_nonneg_right hb.1 (show 0 ≤ m + n by omega)
    have h₂ := mul_le_mul_of_nonneg_right hb.2.2.1 (show 0 ≤ m - n by omega)
    simp only [B, cross  ]
    nlinarith
  have hhi : cross (x + off) B ≤ (f + 1) * (m + n) + (2 * g + f) * (m - n) := by
    have h₁ := mul_le_mul_of_nonneg_right hb.2.1 (show 0 ≤ m + n by omega)
    have h₂ := mul_le_mul_of_nonneg_right hb.2.2.2 (show 0 ≤ m - n by omega)
    simp only [B, cross  ]
    nlinarith
  rcases hh with hh | hh
  · obtain ⟨hhlo, hhhi⟩ := transverse_bounds W x m n (by omega) (by omega) hh
    cases ho : odd <;> simp [ho] at hdet
    all_goals simp only [A, B, U, V, W, off, ho, Bool.false_eq_true, if_false, if_true,
      cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, two_smul] at hhlo hhhi hlo hhi
    all_goals nlinarith [hC, heven, hodd]
  · obtain ⟨hhlo, hhhi⟩ := transverse_bounds W (x - gap) m n (by omega) (by omega) hh
    cases ho : odd <;> simp [ho] at hdet
    all_goals simp only [A, B, U, V, W, gap, off, ho, Bool.false_eq_true, if_false, if_true,
      cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
      Prod.snd_neg, two_smul] at hhlo hhhi hlo hhi
    all_goals nlinarith [hC, heven, hodd]

/-- The added head avoids the second even-register copy after a two. -/
theorem added_head_avoids_second_even (v q : Word) (hv : ¬ IsBase v)
    (hq : (regsAt v).2 = some q) (z : Site) :
    let u := v ++ [Digit.two]
    let H := ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - H ∈ altOddT v → z - (C + q0Off u .q1Minus) ∉ evenTile q := by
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
  change x ∈ altOddT v → z - (C + q0Off u .q1Minus) ∉ evenTile q
  intro hx hz
  have hpar := (parentsAt_valid v).current_interior .odd
  change 0 < n ∧ n < m at hpar
  have hproper := SiteScope.proper_of_not_base v hv
  have hgpos : 0 < g := hproper.2.2.1
  have hgf : g < f := hproper.2.2.2
  have heven := (parentsAt_valid v).even_parity
  change (g + f) % 2 = 0 at heven
  have hf : 3 ≤ f := by omega
  have hfm : f + 2 ≤ m := by
    dsimp [m, f, Parents.current, Parents.combine]
    omega
  have hgn : g + 1 ≤ n := by
    dsimp [n, g, Parents.current, Parents.combine]
    omega
  have hsign := AltParentSharedSites.phase_at v
  have hdet : f * n - g * m = if W1Odd v then 1 else -1 := by
    dsimp [f, g, n, m, Parents.current, Parents.combine, Fraction.det] at hsign ⊢
    cases ho : W1Odd v <;> simp [ho] at hsign ⊢ <;> nlinarith [hsign]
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
  have hoff := (added_head_even_offsets v).2
  change H - (C + q0Off u .q1Minus) =
    (if W1Odd v then A - (2 : ℤ) • B + (2 : ℤ) • U + V
      else V - (2 : ℤ) • A - (2 : ℤ) • B) at hoff
  have he : z - (C + q0Off u .q1Minus) =
      x + (if W1Odd v then A - (2 : ℤ) • B + (2 : ℤ) • U + V
        else V - (2 : ℤ) • A - (2 : ℤ) • B) := by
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
  have hbox' : g - f ≤ (z - (C + q0Off u .q1Minus)).1 ∧
      (z - (C + q0Off u .q1Minus)).1 ≤ f + 1 ∧
      -1 ≤ (z - (C + q0Off u .q1Minus)).2 ∧
      (z - (C + q0Off u .q1Minus)).2 ≤ 2 * g + f := by
    exact ⟨hbox.1, by simpa only [one_mul] using hbox.2.1, hbox.2.2.1,
      by simpa only [one_mul, two_mul] using hbox.2.2.2.1⟩
  apply second_even_box_disjoint m n f g (by omega) hpar.2 hf (by omega)
    hfm hgn (W1Odd v) hdet x
  · simpa only [hA, hB, hU, hV] using hpoly'
  · rw [he] at hbox'
    simpa only [hA, hB, hU, hV] using hbox'

/-- Entry five is the second ordinary even-register copy after a two. -/
theorem second_even_entry (D : JointData) (f : Word → JSlice) (v q : Word)
    (hq : (regsAt v).2 = some q) :
    let u := v ++ [Digit.two]
    (TileStepAssembly.tEP D f u)[5]? =
      some (stdPiece (f q).tEven (q0Off u .q1Minus) (q0Aff u .q1Minus)) := by
  dsimp only
  have hqu : (regsAt (v ++ [Digit.two])).2 = some q := by
    rw [WeakStepPaper.regsAt_snoc]
    simpa [regStep] using hq
  have hql : q.length < (v ++ [Digit.two]).length :=
    lt_trans (JointInduction.regsAt_lt v q (Or.inr hq)) (by simp)
  have hb : below f (v ++ [Digit.two]) q = f q := JointRot.below_of_lt f _ _ hql
  simp [TileStepAssembly.tEP, tileEvenPieces, hqu, regOdo, hb]

/-- The physical added head avoids entry five of the opposite standard
even child. -/
theorem physical_added_head_avoids_second_even (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hq : (regsAt v).2 = some q) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P := stdPiece (f q).tEven (C + q0Off u .q1Minus)
      (CorrectedLQ.affQ (u ++ [Digit.three]) false + q0Aff u .q1Minus)
    (TileStepAssembly.tEP D f u)[5]? =
      some (stdPiece (f q).tEven (q0Off u .q1Minus) (q0Aff u .q1Minus)) ∧
    ∀ z ∈ H.placed, z ∉ P.placed := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let H := head D f u true true 1
  let P := stdPiece (f q).tEven (C + q0Off u .q1Minus)
    (CorrectedLQ.affQ (u ++ [Digit.three]) false + q0Aff u .q1Minus)
  refine ⟨second_even_entry D f v q hq, ?_⟩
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
  have he : z - (C + q0Off u .q1Minus) ∈ evenTile q := by
    have h := (LTransport.mem_placed_std _ _ _ _).1 hp
    change z - (C + q0Off u .q1Minus) ∈ (f q).tEven.dom at h
    rwa [hdom] at h
  exact added_head_avoids_second_even v q hv hq z hh he

end FLatticePaper.Tiles.LOppAltZeroTwoEvenSeparation
