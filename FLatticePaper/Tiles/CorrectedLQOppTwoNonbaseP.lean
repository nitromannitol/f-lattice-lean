import FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseHead
import FLatticePaper.Tiles.VerticalCover
import FLatticePaper.Tiles.OverlapSides

/-! # The retained side of the opposite odd subcopy

The two head polygons force a horizontal-period overlap of the standard odd
subcopy.  Such an overlap lies on the vertical side retained by the positive
short correction.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseP

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue SurgicalWeak SiteStrings CorrectedCellsBands TileStepAssembly

private theorem oddSite_add_even (x y : Site) (hy : (y.1 + y.2) % 2 = 0) :
    oddSite (x + y) = oddSite x := by
  simp only [oddSite, Prod.fst_add, Prod.snd_add]
  have h : (x.1 + y.1 + (x.2 + y.2)) % 2 = (x.1 + x.2) % 2 := by omega
  exact congrArg (fun r : ℤ => decide (r = 1)) h

private theorem oddSite_sub_even (x y : Site) (hy : (y.1 + y.2) % 2 = 0) :
    oddSite (x - y) = oddSite x := by
  simp only [oddSite, Prod.fst_sub, Prod.snd_sub]
  have h : (x.1 - y.1 + (x.2 - y.2)) % 2 = (x.1 + x.2) % 2 := by omega
  exact congrArg (fun r : ℤ => decide (r = 1)) h

/-- The even-first determinant reduction, before substituting the periods of
the two registers. -/
theorem even_period_overlap (A B U Y t : Site)
    (hAB : 0 ≤ cross A B) (hU : 0 ≤ cross U B) (hY : cross Y B = -2)
    (hp : oddSite (t + A) = oddSite t)
    (h1 : oddSite (t + A + B) = oddSite t)
    (h2 : oddSite (t + A + B - (Y + U)) = oddSite t)
    (ht : Band A B 0 0 t)
    (hh : Band (A - U) B 0 0 (t + A + B) ∨
      Band (A - U) B 0 0 (t + A + B - (Y + U))) :
    Band A B 0 0 (t + A) := by
  simp only [Band, Nat.cast_zero, zero_mul, add_zero, hp, h1, h2] at ht hh ⊢
  rcases ht with ⟨ht₁, ht₂, ht₃, ht₄⟩
  rcases hh with hh | hh
  all_goals rcases hh with ⟨_, _, hh₃, hh₄⟩
  all_goals simp only [allowances, transverse, cross, mulI, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] at *
  all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The odd-first determinant reduction, before substituting the periods of
the two registers. -/
theorem odd_period_overlap (A B U Y t : Site)
    (hAB : 0 ≤ cross A B) (hU : 0 ≤ cross U B) (hY : cross Y B = 2)
    (hp : oddSite (t - A) = oddSite t)
    (h1 : oddSite (t - A - U + B) = oddSite t)
    (h2 : oddSite (t - A - U + B - (Y - U)) = oddSite t)
    (ht : Band A B 0 0 t)
    (hh : Band (A - U) B 0 0 (t - A - U + B) ∨
      Band (A - U) B 0 0 (t - A - U + B - (Y - U))) :
    Band A B 0 0 (t - A) := by
  simp only [Band, Nat.cast_zero, zero_mul, add_zero, hp, h1, h2] at ht hh ⊢
  rcases ht with ⟨ht₁, ht₂, ht₃, ht₄⟩
  rcases hh with hh | hh
  all_goals rcases hh with ⟨_, _, hh₃, hh₄⟩
  all_goals simp only [allowances, transverse, cross, mulI, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] at *
  all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Every point of the first alternate head in the opposite odd subcopy
also lies in the appropriate horizontal-period translate of that subcopy. -/
theorem head_period_overlap (v : Word) (hv : ¬ IsBase v) (x : Site)
    (hx : x ∈ LCorrecProps.altOddT v) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let B := vP2 u
    let U := vQ1 u
    let t := x + (if W1Odd v then A + U - B else -A - B)
    t ∈ oddTile v →
      (if W1Odd v then t - A else t + A) ∈ oddTile v := by
  dsimp only
  let u := v ++ [Digit.two]
  let A := vP1 u
  let B := vP2 u
  let U := vQ1 u
  let Y := vP2 v
  let t := x + (if W1Odd v then A + U - B else -A - B)
  change t ∈ oddTile v → (if W1Odd v then t - A else t + A) ∈ oddTile v
  intro ht
  have hA : A = texV1Odd (SiteInduction.curO v) := by
    ext <;> simp [A, u, vP1, SiteInduction.curO, parentsAt_append_singleton,
      Parents.step, texV1Odd]
  have hB : B = texV2 (SiteInduction.curO v) := by
    ext <;> simp [B, u, vP2, SiteInduction.curO, parentsAt_append_singleton,
      Parents.step, texV2]
  have hAB : 0 ≤ cross A B := by
    let p := (parentsAt v).current .odd
    have hp := (parentsAt_valid v).current_interior .odd
    change 0 < p.num ∧ p.num < p.den at hp
    rw [hA, hB]
    change 0 ≤ 2 * p.den * (p.num + p.den) - 2 * p.num * (p.num - p.den)
    have h₁ := mul_nonneg (show 0 ≤ 2 * p.den by omega) (show 0 ≤ p.num + p.den by omega)
    have h₂ := mul_nonneg (show 0 ≤ 2 * p.num by omega) (show 0 ≤ p.den - p.num by omega)
    linarith
  have haxis : vP1 v + vQ1 v = A - U := by
    ext <;> simp [A, U, u, vP1, vQ1, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even] <;> ring
  have hvertical : vP2 v + vQ2 v = B := by
    ext <;> simp [B, u, vP2, vQ2, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV2] <;> ring
  have eA : (A.1 + A.2) % 2 = 0 := by simp [A, vP1, texV1Odd]
  have eB : (B.1 + B.2) % 2 = 0 := by
    simp only [B, vP2, texV2]
    omega
  have eY : (Y.1 + Y.2) % 2 = 0 := by
    simp only [Y, vP2, texV2]
    omega
  have eU : (U.1 + U.2) % 2 = 0 := by
    have h := (parentsAt_valid v).even_parity
    dsimp [Fraction.Even] at h
    simp only [U, u, vQ1, parentsAt_append_singleton, Parents.step, texV1Even]
    omega
  have hU : 0 ≤ cross U B := by
    have hp := (parentsAt_valid v).current_interior .odd
    have hq := (parentsAt_valid v).even_bounds
    dsimp [Fraction.Interior, Fraction.InUnitInterval] at hp hq
    have h₁ := mul_nonneg (show 0 ≤ (parentsAt v).even.den - (parentsAt v).even.num by omega)
      (show 0 ≤ ((parentsAt v).current .odd).num by omega)
    have h₂ := mul_nonneg (show 0 ≤ (parentsAt v).even.den + (parentsAt v).even.num by omega)
      (show 0 ≤ ((parentsAt v).current .odd).den by omega)
    simp only [U, B, u, vQ1, vP2, parentsAt_append_singleton, Parents.step,
      cross, texV1Even, texV2]
    nlinarith
  have hcross : cross Y B = 2 * (parentsAt v).odd.det (parentsAt v).even := by
    simp [Y, B, u, vP2, parentsAt_append_singleton, Parents.step,
      Parents.current, Parents.combine, texV2, cross, Fraction.det]
    ring
  have hh := (CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hv false x).mp hx
  change Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 x ∨
    Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (x - (Y + (-(parentsAt v).odd.det (parentsAt v).even) • vQ1 v)) at hh
  rw [haxis, hvertical, AltParentSharedSites.phase_at v] at hh
  have hUv : vQ1 v = U := by simp [U, u, vQ1, parentsAt_append_singleton, Parents.step]
  rw [hUv] at hh
  have htb : Band A B 0 0 t := by
    rw [hA, hB]
    exact (odd_band v t).mp ht
  cases ho : W1Odd v
  · have hdet : cross Y B = -2 := by
      have h := AltParentSharedSites.phase_at v
      simp [ho] at h
      rw [hcross]
      omega
    have hpos : x = t + A + B := by
      simp only [t, ho, Bool.false_eq_true, if_false]
      abel
    have hpar1 : oddSite (t + A + B) = oddSite t :=
      (oddSite_add_even (t + A) B eB).trans (oddSite_add_even t A eA)
    have hpar2 : oddSite (t + A + B - (Y + U)) = oddSite t :=
      (oddSite_sub_even _ _ (by simp only [Prod.fst_add, Prod.snd_add]; omega)).trans hpar1
    have hh' : Band (A - U) B 0 0 (t + A + B) ∨
        Band (A - U) B 0 0 (t + A + B - (Y + U)) := by
      simpa [ho, hpos] using hh
    have h := even_period_overlap A B U Y t hAB hU hdet (oddSite_add_even t A eA) hpar1 hpar2 htb hh'
    simp only [Bool.false_eq_true, if_false]
    apply (odd_band v _).mpr
    simpa [hA, hB] using h
  · have hdet : cross Y B = 2 := by
      have h := AltParentSharedSites.phase_at v
      simp [ho] at h
      rw [hcross]
      omega
    have hpos : x = t - A - U + B := by
      simp only [t, ho, if_true]
      abel
    have hpar1 : oddSite (t - A - U + B) = oddSite t :=
      (oddSite_add_even (t - A - U) B eB).trans
        ((oddSite_sub_even (t - A) U eU).trans (oddSite_sub_even t A eA))
    have hpar2 : oddSite (t - A - U + B - (Y - U)) = oddSite t :=
      (oddSite_sub_even _ _ (by simp only [Prod.fst_sub, Prod.snd_sub]; omega)).trans hpar1
    have hh' : Band (A - U) B 0 0 (t - A - U + B) ∨
        Band (A - U) B 0 0 (t - A - U + B - (Y - U)) := by
      simpa [ho, hpos, sub_eq_add_neg] using hh
    have h := odd_period_overlap A B U Y t hAB hU hdet (oddSite_sub_even t A eA) hpar1 hpar2 htb hh'
    simp only [if_true]
    apply (odd_band v _).mpr
    simpa [hA, hB] using h

/-- A point in the odd tile and its horizontal-period translate belongs to
the vertical string retained by the positive short correction. -/
theorem retained_of_period_overlap (v : Word) (t : Site)
    (ht : t ∈ oddTile v)
    (hs : (if W1Odd v then t - texV1Odd (StandardClause.fracOdd v)
      else t + texV1Odd (StandardClause.fracOdd v)) ∈ oddTile v) :
    t ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0
      (if W1Odd v then Side.vPlus else Side.vMinus)) := by
  have right (z : Site) (hz : z ∈ oddTile v)
      (hz' : z - texV1Odd (StandardClause.fracOdd v) ∈ oddTile v) :
      z ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 .vPlus) :=
    (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers _ _).mpr
      (VerticalCover.S3_odd v z (OverlapSides.odd_right_of_overlap v z hz hz'))
  cases hp : W1Odd v
  · let c := SiteStrings.halfTurnCentre (oddTile v)
    have hplus : t + texV1Odd (StandardClause.fracOdd v) ∈ oddTile v := by simpa [hp] using hs
    have hx : c - t ∈ oddTile v := MarksIn.halfTurn_oddTile v t ht
    have hx' : c - t - texV1Odd (StandardClause.fracOdd v) ∈ oddTile v := by
      have h := MarksIn.halfTurn_oddTile v _ hplus
      convert h using 1
      simp only [SiteStrings.halfTurn, c]
      ext <;> simp <;> ring
    have h := (ReflectedCoverConverse.vFwd_halfTurn_odd v (c - t)).mp (right (c - t) hx hx')
    have ht' : t ∈ placedSites (vRevStringAt (vWordOf v false).reverse (0, 0)) := by
      simpa only [c, sub_sub_cancel] using h
    simpa only [hp, Bool.false_eq_true, if_false, sideString,
      show (0 : Site) = ((0 : ℤ), (0 : ℤ)) from rfl] using ht'
  · have hminus : t - texV1Odd (StandardClause.fracOdd v) ∈ oddTile v := by simpa [hp] using hs
    simpa only [hp, if_true] using right t ht hminus

/-- On the retained period overlap the actual corrected odd odometer has a
single normalization relative to the standard odd tile, and the same side
has a common point with the selected even register. -/
theorem corrected_period_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let a : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
    let z := CorrectedLQOppStd2.pSubOff u true + a
    ∃ q : Word, ∃ c : ℤ,
      (regsAt u).2 = some q ∧
      z - q0Off u (CorrectedLQOpp.oppSub true) ∈ (f q).tEven.dom ∧
      a ∈ ((f v).lOdd true false).dom ∧ a ∈ (f v).tOdd.dom ∧
      ((f v).lOdd true false).val a = (f v).tOdd.val a + c ∧
      ∀ x ∈ oddTile v,
        (if W1Odd v then x - texV1Odd (StandardClause.fracOdd v)
          else x + texV1Odd (StandardClause.fracOdd v)) ∈ oddTile v →
        x ∈ ((f v).lOdd true false).dom ∧ x ∈ (f v).tOdd.dom ∧
        ((f v).lOdd true false).val x = (f v).tOdd.val x + c := by
  dsimp only
  obtain ⟨q, c, hq, ha, hc, hqz, _⟩ :=
    CorrectedLQOppTwoNonbase.positive_kept_contact D hS hlS f v hv n hg hlen
  obtain ⟨haL, haT, haV⟩ := hc _ ha
  refine ⟨q, c, hq, hqz, haL, haT, haV, ?_⟩
  intro x hx hx'
  exact hc x (retained_of_period_overlap v x hx hx')

/-- The P coordinate of a head overlap lies on the side retained by the
actual positive corrected odd piece. -/
theorem head_kept_side (v : Word) (hv : ¬ IsBase v) (x : Site)
    (hx : x ∈ LCorrecProps.altOddT v) :
    let u := v ++ [Digit.two]
    let t := x + (if W1Odd v then vP1 u + vQ1 u - vP2 u else -vP1 u - vP2 u)
    t ∈ oddTile v → t ∈ placedSites
      (sideString (hWordOf v false) (vWordOf v false) 0
        (if W1Odd v then Side.vPlus else Side.vMinus)) := by
  dsimp only
  intro ht
  apply retained_of_period_overlap v _ ht
  have h := head_period_overlap v hv x hx ht
  simpa [vP1, StandardClause.fracOdd, parentsAt_append_singleton, Parents.step] using h

/-- The corrected P reading on every first-head overlap, with its
normalization fixed on the same retained side as the Q/P contact. -/
theorem corrected_head_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let a : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
    let z := CorrectedLQOppStd2.pSubOff u true + a
    ∃ q : Word, ∃ c : ℤ,
      (regsAt u).2 = some q ∧
      z - q0Off u (CorrectedLQOpp.oppSub true) ∈ (f q).tEven.dom ∧
      a ∈ ((f v).lOdd true false).dom ∧ a ∈ (f v).tOdd.dom ∧
      ((f v).lOdd true false).val a = (f v).tOdd.val a + c ∧
      ∀ x ∈ LCorrecProps.altOddT v,
        let t := x + (if W1Odd v then vP1 u + vQ1 u - vP2 u else -vP1 u - vP2 u)
        t ∈ oddTile v →
        t ∈ ((f v).lOdd true false).dom ∧ t ∈ (f v).tOdd.dom ∧
        ((f v).lOdd true false).val t = (f v).tOdd.val t + c := by
  dsimp only
  obtain ⟨q, c, hq, hz, haL, haT, haV, hc⟩ :=
    corrected_period_values D hS hlS f v hv n hg hlen
  refine ⟨q, c, hq, hz, haL, haT, haV, ?_⟩
  intro x hx ht
  have hp := head_period_overlap v hv x hx ht
  apply hc _ ht
  simpa [vP1, StandardClause.fracOdd, parentsAt_append_singleton, Parents.step] using hp

/-- The two actual child readings have constants tied at their retained-side
contact. The P reading uses the corrected odd odometer. -/
theorem selected_child_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let side := if W1Odd v then Side.vPlus else Side.vMinus
    let a : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
    let po := CorrectedLQOppStd2.pSubOff u true
    let pa := CorrectedLQOppStd2.pSubAff u true
    let qo := q0Off u .q1Plus
    let qa := q0Aff u .q1Plus
    let z := po + a
    ∃ q : Word, ∃ cP cQ : ℤ,
      (regsAt u).2 = some q ∧
      (∀ x ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side),
        (f u).tEven.val (po + x) = (f v).tOdd.val x + dotS pa (po + x) + cP) ∧
      (∀ y ∈ (f q).tEven.dom,
        (f u).tEven.val (qo + y) = (f q).tEven.val y + dotS qa (qo + y) + cQ) ∧
      (f q).tEven.val (z - qo) + dotS qa z + cQ =
        (f v).tOdd.val a + dotS pa z + cP := by
  dsimp only
  let u := v ++ [Digit.two]
  let side := if W1Odd v then Side.vPlus else Side.vMinus
  let a : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
  let po := CorrectedLQOppStd2.pSubOff u true
  let pa := CorrectedLQOppStd2.pSubAff u true
  let qo := q0Off u .q1Plus
  let qa := q0Aff u .q1Plus
  let z := po + a
  let P := stdPiece ((f v).lOdd true false) po pa
  obtain ⟨q, cL, hq, ha, hcL, hzQ, _⟩ :=
    CorrectedLQOppTwoNonbase.positive_kept_contact D hS hlS f v hv n hg hlen
  let Q := stdPiece (f q).tEven qo qa
  have hu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hR := (((hg u hlen).1.2.2.1.2.1 hu).2.1 : RespectsPieces (f u).tEven (tEP D f u))
  have heP := (CorrectedLQOppTwoNonbase.corrected_entries D f v).1
  change (tEP D f u)[2]? = some P at heP
  have hp : P ∈ tEP D f u := List.mem_of_getElem? heP
  have hvlen : v.length < u.length := by simp [u]
  have hqv : (regsAt v).2 = some q := by
    have h := hq
    simp [WeakStepPaper.regsAt_snoc, regStep] at h
    exact h
  have hql : q.length < u.length :=
    lt_trans (JointInduction.regsAt_lt v q (Or.inr hqv)) hvlen
  have hb := JointRot.below_of_lt f u q hql
  have heQ : (tEP D f u)[4]? = some Q := by
    change (regsAt u).2 = some q at hq
    simp [Q, qo, qa, tEP, tileEvenPieces, hq, regOdo, hb]
  have hQ : Q ∈ tEP D f u := List.mem_of_getElem? heQ
  obtain ⟨cP, hcP⟩ := hR.2 P hp
  obtain ⟨cQ, hcQ⟩ := hR.2 Q hQ
  have pval : ∀ x ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side),
      (f u).tEven.val (po + x) = (f v).tOdd.val x + dotS pa (po + x) + (cL + cP) := by
    intro x hx
    obtain ⟨hxL, _, hxV⟩ := hcL x hx
    have hm : po + x ∈ P.placed := by
      apply (LTransport.mem_placed_std _ _ _ _).2
      simpa [P] using hxL
    have h := hcP (po + x) hm (by simp [P, stdPiece])
    change (f u).tEven.val (po + x) =
      ((f v).lOdd true false).val (po + x - po) + dotS pa (po + x) + cP at h
    have he : po + x - po = x := by abel
    rw [he, hxV] at h
    linarith
  have qval : ∀ y ∈ (f q).tEven.dom,
      (f u).tEven.val (qo + y) = (f q).tEven.val y + dotS qa (qo + y) + cQ := by
    intro y hy
    have hm : qo + y ∈ Q.placed := by
      apply (LTransport.mem_placed_std _ _ _ _).2
      simpa [Q] using hy
    have h := hcQ (qo + y) hm (by simp [Q, stdPiece])
    change (f u).tEven.val (qo + y) =
      (f q).tEven.val (qo + y - qo) + dotS qa (qo + y) + cQ at h
    have he : qo + y - qo = y := by abel
    rwa [he] at h
  refine ⟨q, cL + cP, cQ, hq, pval, qval, ?_⟩
  have hpz := pval a ha
  have hqz := qval (z - qo) (by simpa [z, po, qo, CorrectedLQOpp.oppSub] using hzQ)
  have he : qo + (z - qo) = z := by abel
  rw [he] at hqz
  change (f u).tEven.val z = _ at hpz
  linarith

end FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseP
