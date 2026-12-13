import FLatticePaper.Tiles.LOppAltZeroTwoScalar
import FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseStemTraces

/-! # The two top-boundary contact points

The retained corner and the plain even-register corner determine the two
points whose odd-tile top trace ties the remaining comparison constants.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoTopContact

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights SiteStrings
open LOppAltZeroTwoScalar LOppAltZeroTwoAdjacentPlain LOppAltZeroTwoHorizontal
open LOppAltZeroTwoSecondSupport

/-- The retained corner of the positive short odd correction. -/
def retainedCorner (v : Word) : Site :=
  if W1Odd v then vP1 (v ++ [Digit.two]) - (0, 1) else (1, 0)

/-- The coordinate of that contact in the selected even register. -/
def evenCorner (v : Word) : Site :=
  q0Off (v ++ [Digit.two]) .p1DMinus + retainedCorner v -
    q0Off (v ++ [Digit.two]) .q1Plus

/-- The same even-register corner in the plain negative odd-child copy. -/
def plainCorner (v : Word) : Site := plainOffset v + evenCorner v

set_option maxHeartbeats 400000 in
/-- The two odd-child coordinates and the plain-copy corner in both phases. -/
theorem plain_corner_frame (v : Word) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let B := vP2 u
    let U := vQ1 v
    plainCorner v =
      if W1Odd v then B + U - ((0, 1) : Site) else B + A - U + ((1, 0) : Site) := by
  dsimp only
  have hp : W1Odd (v ++ [Digit.two]) = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  cases ho : W1Odd v <;> apply Prod.ext
  all_goals simp [plainCorner, evenCorner, retainedCorner, plainOffset, q0Off, p0Off,
    offsetQ0, offsetP0, hp, ho, vP1, vP2, vQ1, vQ2, parentsAt_append_singleton,
    Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]
  all_goals ring

set_option maxHeartbeats 400000 in
/-- The even-parent affine factor separates the two top contact coordinates
by the same increment in both phases. -/
theorem plain_corner_affine (v : Word) :
    dotS (aQ2 v) (plainCorner v - retainedCorner v - vP2 (v ++ [Digit.two])) = 2 := by
  have hf := plain_corner_frame v
  have hdet := AltParentSharedSites.phase_at v
  cases ho : W1Odd v <;> simp [ho] at hf hdet
  all_goals rw [hf]
  all_goals simp [retainedCorner, ho, dotS, aQ2, vP1, vP2, vQ1, offsetA,
    texV1Odd, texV1Even, texV2, Fraction.det, parentsAt_append_singleton,
    Parents.step, Parents.current, Parents.combine] at hdet ⊢
  all_goals nlinarith [hdet]

/-- Reflection of the two top contact points through the odd-tile centre. -/
theorem top_contact_reflections (v : Word) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let B := vP2 u
    let U := vQ1 v
    let D := A + B + ((1, -1) : Site)
    D - plainCorner v =
        (if W1Odd v then A - U + ((1, 0) : Site) else U - ((0, 1) : Site)) ∧
      D - (retainedCorner v + B) =
        (if W1Odd v then ((1, 0) : Site) else A - ((0, 1) : Site)) := by
  dsimp only
  have hf := plain_corner_frame v
  cases ho : W1Odd v <;> simp only [ho, Bool.false_eq_true, if_false, if_true] at hf ⊢
  all_goals rw [hf]
  all_goals constructor <;> apply Prod.ext <;> simp [retainedCorner, ho] <;> ring

/-- A walk whose first letter is `1` contains its first horizontal step. -/
theorem first_step_in_walk (w : F2Word) (hw : w.head? = some Unit4.one) :
    ((1, 0) : Site) ∈ F2Word.walk 0 w := by
  cases w with
  | nil => simp at hw
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hw
    subst x
    rw [WalkDecomp.walk_cons]
    apply List.mem_cons_of_mem
    simpa [Unit4.vec] using CellExtremes.mem_walk_start (0 + Unit4.one.vec) xs

/-- Every point of the second walk segment occurs after translating by the
sum of the first segment. -/
theorem walk_append_segment (w v : F2Word) (x : Site) (hx : x ∈ F2Word.walk 0 v) :
    F2Word.sum w + x ∈ F2Word.walk 0 (w ++ v) := by
  apply CellExtremes.mem_walk_append_right
  rw [WalkDecomp.walk_translate]
  apply List.mem_map.mpr
  exact ⟨x, hx, by simp⟩

set_option maxHeartbeats 400000 in
/-- The reflections of both contact points lie on the odd child's bottom
walk, using the actual odd and even register words. -/
theorem reflected_contacts_on_bottom (v p q : Word) (hv : ¬ IsBase v)
    (hreg : regsAt v = (some p, some q)) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let B := vP2 u
    let D := A + B + ((1, -1) : Site)
    D - plainCorner v ∈ F2Word.walk 0 (StandardBoundary.oddBottom v) ∧
      D - (retainedCorner v + B) ∈ F2Word.walk 0 (StandardBoundary.oddBottom v) := by
  dsimp only
  let u := v ++ [Digit.two]
  let A := vP1 u
  let B := vP2 u
  let U := vQ1 v
  let D := A + B + ((1, -1) : Site)
  let w := StandardBoundary.oddBottom p
  let e := StandardBoundary.evenBottom q
  have hT : allTwos v = false := by
    cases h : allTwos v with
    | false => rfl
    | true => exact absurd (Or.inr (Or.inr ((allTwos_iff v).1 h))) hv
  have hH : allThrees v = false := by
    cases h : allThrees v with
    | false => rfl
    | true => exact absurd (Or.inr (Or.inl ((allThrees_iff v).1 h).2)) hv
  have hrec := RegisterTiles.oddBottom_rec v hT hH
  rw [GlueWords.srcOf_of_regsAt v p q hreg] at hrec
  change StandardBoundary.oddBottom v =
    (if v.count Digit.one % 2 = 1 then w ++ [Unit4.i] ++ e ++ [Unit4.i] ++ e
      else e ++ [Unit4.i] ++ e ++ [Unit4.i] ++ w) at hrec
  have hp : (regsAt v).1 = some p := by rw [hreg]
  have hq : (regsAt v).2 = some q := by rw [hreg]
  have hparentP := (JointRot.parents_of_regs v).1 p hp
  have hparentQ := (JointRot.parents_of_regs v).2 q hq
  have hsumP : F2Word.sum w = vP1 v - ((0, 1) : Site) := by
    have h := H3Data.sum_oddBottom_eq p
    change F2Word.sum w = (2 * ((parentsAt p).current .odd).den,
      2 * ((parentsAt p).current .odd).num - 1) at h
    rw [hparentP] at h
    simpa [vP1, texV1Odd] using h
  have hsumQ : F2Word.sum e = U - ((0, 1) : Site) := by
    have h := H3Data.sum_evenBottom_eq q
    change F2Word.sum e = (((parentsAt q).current .even).den,
      ((parentsAt q).current .even).num - 1) at h
    rw [hparentQ] at h
    simpa [U, vQ1, texV1Even] using h
  have hA : A = vP1 v + U + U := by
    ext <;> simp [A, u, U, vP1, vQ1, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even] <;> ring
  have hefirst : ((1, 0) : Site) ∈ F2Word.walk 0 e :=
    first_step_in_walk e (StandardBoundary.admissible_evenStandard q).1.2.1
  have hfirst : ((1, 0) : Site) ∈ F2Word.walk 0 (StandardBoundary.oddBottom v) :=
    first_step_in_walk _ (StandardBoundary.admissible_oddStandard v).1.2.1
  have hlast : A - ((0, 1) : Site) ∈ F2Word.walk 0 (StandardBoundary.oddBottom v) := by
    have h := CellExtremes.mem_walk_last (0 : Site) (StandardBoundary.oddBottom v)
    have hsum := H3Data.sum_oddBottom_eq v
    change F2Word.sum (StandardBoundary.oddBottom v) =
      (2 * ((parentsAt v).current .odd).den, 2 * ((parentsAt v).current .odd).num - 1) at hsum
    simpa [hsum, A, u, vP1, parentsAt_append_singleton, Parents.step, texV1Odd] using h
  have href := top_contact_reflections v
  change D - plainCorner v =
      (if W1Odd v then A - U + ((1, 0) : Site) else U - ((0, 1) : Site)) ∧
    D - (retainedCorner v + B) =
      (if W1Odd v then ((1, 0) : Site) else A - ((0, 1) : Site)) at href
  rw [href.1, href.2]
  cases ho : W1Odd v
  · have hcount : v.count Digit.one % 2 ≠ 1 := by simpa [W1Odd, phase] using ho
    have hw : StandardBoundary.oddBottom v = e ++ ([Unit4.i] ++ e ++ [Unit4.i] ++ w) := by
      simpa [hcount, List.append_assoc] using hrec
    have hfirstBlock : U - ((0, 1) : Site) ∈ F2Word.walk 0 (StandardBoundary.oddBottom v) := by
      rw [hw, ← hsumQ]
      apply CellExtremes.mem_walk_append_left
      simpa using CellExtremes.mem_walk_last (0 : Site) e
    simpa [ho] using And.intro hfirstBlock hlast
  · have hcount : v.count Digit.one % 2 = 1 := by simpa [W1Odd, phase] using ho
    have hw : StandardBoundary.oddBottom v = (w ++ [Unit4.i] ++ e ++ [Unit4.i]) ++ e := by
      simpa [hcount, List.append_assoc] using hrec
    let pref := w ++ [Unit4.i] ++ e ++ [Unit4.i]
    have hsum : F2Word.sum pref = A - U := by
      simp only [pref, F2Word_sum_append, F2Word_sum_i, hsumP, hsumQ]
      rw [hA]
      abel
    have hlastBlock := walk_append_segment pref e ((1, 0) : Site) hefirst
    rw [hsum, ← hw] at hlastBlock
    simpa [ho] using And.intro hlastBlock hfirst

/-- The odd-child affine factor is the sum of its two parent factors, and
the first head has the even-parent factor. -/
theorem contact_affines (D : JointData) (f : Word → JSlice) (v : Word) :
    aP2 (v ++ [Digit.two]) = aP2 v + aQ2 v ∧
      (head D f (v ++ [Digit.two]) true true 0).aff = aQ2 v := by
  have h := LOppAltZeroTwoPeriodIdentity.affine_frame D f v
  have hq : aQ2 (v ++ [Digit.two]) = aQ2 v := by
    ext <;> simp [aQ2, parentsAt_append_singleton, Parents.step]
  constructor
  · apply Prod.ext
    all_goals simp [aP2, aQ2, offsetA, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine] <;> ring
  · exact h.1.trans hq

set_option maxHeartbeats 400000 in
/-- The retained-side correction and the plain odd-child reading use
constants that also hold at their actual common even-register corner. -/
theorem contact_readings (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v q : Word)
    (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    let side := if W1Odd v then Side.vPlus else Side.vMinus
    ∃ c k : ℤ,
      (∀ x ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side),
        x ∈ ((f v).lOdd true false).dom ∧ x ∈ (f v).tOdd.dom ∧
          ((f v).lOdd true false).val x = (f v).tOdd.val x + c) ∧
      (∀ t, signedPoint v t - plainOffset v ∈ (f q).tEven.dom →
        (f v).tOdd.val (signedPoint v t) =
          (f q).tEven.val (signedPoint v t - plainOffset v) +
            dotS (aP2 v) (signedPoint v t) + k) ∧
      retainedCorner v ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) ∧
      evenCorner v ∈ (f q).tEven.dom ∧ plainCorner v ∈ (f v).tOdd.dom ∧
      (f v).tOdd.val (plainCorner v) =
        (f q).tEven.val (evenCorner v) + dotS (aP2 v) (plainCorner v) + k := by
  dsimp only
  let u := v ++ [Digit.two]
  let side := if W1Odd v then Side.vPlus else Side.vMinus
  have hlen : u.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp [u]
  have hvlen : v.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp
  obtain ⟨q', c, hq', hside, hc, hcorner, _⟩ :=
    CorrectedLQOppTwoNonbase.positive_kept_contact D hS hlS f v hv _ hg hlen
  have hqu : (regsAt u).2 = some q := by
    simpa [u, WeakStepPaper.regsAt_snoc, regStep] using hq
  have heq : q' = q := Option.some.inj (hq'.symm.trans hqu)
  subst q'
  have hr : evenCorner v ∈ (f q).tEven.dom := by
    simpa [u, evenCorner, retainedCorner, CorrectedLQOppStd2.pSubOff,
      CorrectedLQOpp.oppSub] using hcorner
  have hs : retainedCorner v ∈
      placedSites (sideString (hWordOf v false) (vWordOf v false) 0 side) := by
    simpa [u, side, retainedCorner] using hside
  let E := stdPiece (f q).tEven (plainOffset v) (aP2 v)
  have hR := (((hg v hvlen).1.2.2.1.2.1 hv).1 :
    RespectsPieces (f v).tOdd (TileStepAssembly.tOP D f v))
  have hE : E ∈ TileStepAssembly.tOP D f v :=
    List.mem_of_getElem? (plain_entry D f v q hq)
  have hz : plainCorner v ∈ E.placed := by
    apply JointRot.mem_placed.mpr
    change plainCorner v - plainOffset v ∈ (f q).tEven.dom
    have he : plainCorner v - plainOffset v = evenCorner v := by
      simp only [plainCorner]
      abel
    rwa [he]
  have htq : plainCorner v ∈ (f v).tOdd.dom := by
    rw [hR.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨E, hE, hz⟩
  obtain ⟨k, hk⟩ := plain_entry_reading D f v q hv hq hg
  let t := if W1Odd v then plainCorner v + vP1 u else plainCorner v - vP1 u
  have he : signedPoint v t = plainCorner v := by
    cases ho : W1Odd v <;> simp [t, signedPoint, u, ho]
  have hp : signedPoint v t - plainOffset v ∈ (f q).tEven.dom := by
    rw [he]
    have h : plainCorner v - plainOffset v = evenCorner v := by
      simp only [plainCorner]
      abel
    rwa [h]
  have hvq := hk t hp
  rw [he] at hvq
  have hcoord : plainCorner v - plainOffset v = evenCorner v := by
    simp only [plainCorner]
    abel
  rw [hcoord] at hvq
  exact ⟨c, k, hc, hk, hs, hr, htq, hvq⟩

set_option maxHeartbeats 400000 in
/-- The actual second and fourth entry readings at their retained-side
corner tie their constants to the plain odd-child corner value. -/
theorem corner_normalization (f : Word → JSlice) (v q : Word)
    (k₂ k₄ c k : ℤ)
    (hk₂ : let u := v ++ [Digit.two]
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
      let po := q0Off u .p1DMinus
      let pa := q0Aff u .p1DMinus
      ∀ z, z - C ∈ (stdPiece ((f v).lOdd true false) po pa).placed →
        (f u).tEven.val (z - C) + dotS a z =
          ((f v).lOdd true false).val (z - (C + po)) + dotS (a + pa) z + k₂)
    (hk₄ : let u := v ++ [Digit.two]
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
      let qo := q0Off u .q1Plus
      let qa := q0Aff u .q1Plus
      ∀ z, z - C ∈ (stdPiece (f q).tEven qo qa).placed →
        (f u).tEven.val (z - C) + dotS a z =
          (f q).tEven.val (z - (C + qo)) + dotS (a + qa) z + k₄)
    (ht : retainedCorner v ∈ ((f v).lOdd true false).dom)
    (hc : ((f v).lOdd true false).val (retainedCorner v) =
      (f v).tOdd.val (retainedCorner v) + c)
    (hr : evenCorner v ∈ (f q).tEven.dom)
    (hq : (f v).tOdd.val (plainCorner v) =
      (f q).tEven.val (evenCorner v) + dotS (aP2 v) (plainCorner v) + k) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let po := q0Off u .p1DMinus
    let z₀ := C + po + retainedCorner v
    k + c + k₂ - k₄ = (f v).tOdd.val (plainCorner v) -
      (f v).tOdd.val (retainedCorner v) - dotS (aP2 v) (plainCorner v) - dotS (aQ2 v) z₀ := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let po := q0Off u .p1DMinus
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let pa := q0Aff u .p1DMinus
  let qo := q0Off u .q1Plus
  let qa := q0Aff u .q1Plus
  let z₀ := C + po + retainedCorner v
  have heP : z₀ - (C + po) = retainedCorner v := by dsimp [z₀]; abel
  have heQ : z₀ - (C + qo) = evenCorner v := by
    dsimp [z₀, evenCorner]
    abel
  have hp : z₀ - C ∈ (stdPiece ((f v).lOdd true false) po pa).placed := by
    apply JointRot.mem_placed.mpr
    change z₀ - C - po ∈ ((f v).lOdd true false).dom
    have he : z₀ - C - po = retainedCorner v := by dsimp [z₀]; abel
    rwa [he]
  have hq' : z₀ - C ∈ (stdPiece (f q).tEven qo qa).placed := by
    apply JointRot.mem_placed.mpr
    change z₀ - C - qo ∈ (f q).tEven.dom
    have he : z₀ - C - qo = evenCorner v := by dsimp [z₀, evenCorner]; abel
    rwa [he]
  have h₂ := hk₂ z₀ hp
  have h₄ := hk₄ z₀ hq'
  change (f u).tEven.val (z₀ - C) + dotS a z₀ =
    ((f v).lOdd true false).val (z₀ - (C + po)) + dotS (a + pa) z₀ + k₂ at h₂
  change (f u).tEven.val (z₀ - C) + dotS a z₀ =
    (f q).tEven.val (z₀ - (C + qo)) + dotS (a + qa) z₀ + k₄ at h₄
  rw [heP] at h₂
  rw [heQ] at h₄
  have hpa : pa = aQ2 v := by
    have h := (entry_affine_factors v).1
    have he : aQ2 u = aQ2 v := by simp [u, aQ2, parentsAt_append_singleton, Parents.step]
    exact h.trans he
  have hqa : qa = 0 := (entry_affine_factors v).2
  rw [hpa] at h₂
  rw [hqa, add_zero] at h₄
  have hdot : dotS (a + aQ2 v) z₀ = dotS a z₀ + dotS (aQ2 v) z₀ := by
    simp only [dotS, Prod.fst_add, Prod.snd_add]
    ring
  rw [hdot] at h₂
  change k + c + k₂ - k₄ = (f v).tOdd.val (plainCorner v) -
    (f v).tOdd.val (retainedCorner v) - dotS (aP2 v) (plainCorner v) - dotS (aQ2 v) z₀
  linarith only [h₂, h₄, hc, hq]

set_option maxHeartbeats 400000 in
/-- The retained-side and plain-entry constants from the corner readings
also give the corrected donor value on every added-head overlap. -/
theorem overlap_value_of_contact_readings (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) (c k : ℤ)
    (hc : ∀ x ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0
        (if W1Odd v then Side.vPlus else Side.vMinus)),
      x ∈ ((f v).lOdd true false).dom ∧ x ∈ (f v).tOdd.dom ∧
        ((f v).lOdd true false).val x = (f v).tOdd.val x + c)
    (hk : ∀ t, signedPoint v t - plainOffset v ∈ (f q).tEven.dom →
      (f v).tOdd.val (signedPoint v t) =
        (f q).tEven.val (signedPoint v t - plainOffset v) +
          dotS (aP2 v) (signedPoint v t) + k) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
    ∀ z ∈ H.placed, z - C ∈ P₂.placed →
      let t := z - (C + q0Off u .p1DMinus)
      let r := signedPoint v t - plainOffset v
      ((f v).lOdd true false).val t =
        (f q).tEven.val r + dotS (aP2 v) (signedPoint v t) + k + c := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  have hlen : u.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp [u]
  have hvlen : v.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp
  have hdom : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  intro z hz hp
  let t := z - (C + q0Off u .p1DMinus)
  have hs := second_entry_retained_support D hS hB f v hv _ hg hlen z hz hp
  have ht : t ∈ (f v).tOdd.dom := by rw [hdom]; exact hs.1
  have ht' : signedPoint v t ∈ (f v).tOdd.dom := by
    rw [hdom]
    simpa only [signedPoint, (ConnectedAltL.fracOdd_snoc_two v).1] using hs.2.1
  have hr := (second_entry_plain_support D hS hB f v q hv hq _ hg hlen z hz hp).1
  have hperiod := signed_odd_value D hS hA f v hg t ht ht'
  have hread := hk t hr
  have hcorrected := (hc t hs.2.2).2.2
  rw [← hperiod, hread] at hcorrected
  exact hcorrected

set_option maxHeartbeats 400000 in
/-- The two top-contact values differ by the standard odd tile's
transverse increment and its affine correction. -/
theorem top_contact_value_difference (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice)
    (v q : Word) (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length)
    (ht : retainedCorner v ∈ (f v).tOdd.dom)
    (htB : retainedCorner v + vP2 (v ++ [Digit.two]) ∈ (f v).tOdd.dom)
    (htq : plainCorner v ∈ (f v).tOdd.dom) :
    ∃ K : ℤ,
      (∀ x ∈ (f v).tOdd.dom, x + vP2 (v ++ [Digit.two]) ∈ (f v).tOdd.dom →
        (f v).tOdd.val (x + vP2 (v ++ [Digit.two])) - (f v).tOdd.val x -
          dotS (aP2 (v ++ [Digit.two])) x = K) ∧
      (f v).tOdd.val (plainCorner v) - (f v).tOdd.val (retainedCorner v) =
        K + dotS (aP2 (v ++ [Digit.two])) (plainCorner v - vP2 (v ++ [Digit.two])) := by
  let u := v ++ [Digit.two]
  let A := vP1 u
  let B := vP2 u
  let P := (parentsAt v).current .odd
  let X := texV1Odd P
  let Y := texV2 P
  have hvlen : v.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp
  have hql : q.length < ((v ++ [Digit.two]) ++ [Digit.three]).length :=
    lt_trans (JointInduction.regsAt_lt v q (Or.inr hq)) hvlen
  obtain ⟨p, q', hreg⟩ := WeakStepAssembly.regsAt_nonbase v hv
  have hq' : (regsAt v).2 = some q' := by rw [hreg]
  have heq : q' = q := Option.some.inj (hq'.symm.trans hq)
  subst q'
  have hwalk := reflected_contacts_on_bottom v p q hv hreg
  have hX : X = A := by
    ext <;> simp [X, P, A, u, vP1, parentsAt_append_singleton, Parents.step, texV1Odd]
  have hY : Y = B := by
    ext <;> simp [Y, P, B, u, vP2, parentsAt_append_singleton, Parents.step, texV2]
  have he : StandardBoundary.oddBottom v = gH (hWordOf v false) := RegisterLink.oddBottom_eq_gH v
  have htop₁ : MixedCompatEdges.edge (hWordOf v false) (hWordOf (swapW v) true)
      X Y .hMinus (plainCorner v) := by
    change X + Y + ((1, -1) : Site) - plainCorner v ∈ F2Word.walk 0 (gH (hWordOf v false))
    rw [← he, hX, hY]
    exact hwalk.1
  have htop₂ : MixedCompatEdges.edge (hWordOf v false) (hWordOf (swapW v) true)
      X Y .hMinus (retainedCorner v + B) := by
    change X + Y + ((1, -1) : Site) - (retainedCorner v + B) ∈
      F2Word.walk 0 (gH (hWordOf v false))
    rw [← he, hX, hY]
    exact hwalk.2
  obtain ⟨ctop, _, htop, _⟩ :=
    CorrectedLQOppTwoNonbaseStemTraces.standard_traces D hS hA f v q _ hg hvlen hql
  obtain ⟨K, hK⟩ := LOppAltZeroTwoThirdContacts.standard_register_period D f v hg
  have h₁ := htop (plainCorner v) htq htop₁
  have h₂ := htop (retainedCorner v + B) htB htop₂
  have h₃ := hK (retainedCorner v) ht htB
  refine ⟨K, hK, ?_⟩
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    mul_add, mul_sub] at h₁ h₂ h₃ ⊢
  linarith [h₁, h₂, h₃]

set_option maxHeartbeats 400000 in
/-- The first two actual positive head placements have a common point. -/
theorem first_heads_contact (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    ∃ z, z ∈ (head D f (v ++ [Digit.two]) true true 0).placed ∧
      z ∈ (head D f (v ++ [Digit.two]) true true 1).placed := by
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true true
  let P := LOppAltZeroContact.localHead D f u
  obtain ⟨z, _, _, _, _, _, _, hz₀, _, hz₁, _, _, _, _, _, _, _, _⟩ :=
    LOppAltZeroContact.first_heads_contact D f v Digit.two (by decide) hv hg
  have hplace (i : ℕ) (hz : z ∈ (P i).placed) :
      z + O ∈ (head D f u true true i).placed := by
    have hlocal := JointRot.mem_placed.mp hz
    apply JointRot.mem_placed.mpr
    change z + O - ((P i).off + O) ∈ (P i).odo.dom
    rwa [show z + O - ((P i).off + O) = z - (P i).off by abel]
  exact ⟨z + O, hplace 0 hz₀, hplace 1 hz₁⟩


set_option maxHeartbeats 400000 in
/-- The two actual head-reading constants have the standard odd tile's
transverse increment, with their physical offset. -/
theorem head_constants_from_standard_period (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length)
    (b₀ b₁ K : ℤ)
    (hb₀ : ∀ z ∈ (head D f (v ++ [Digit.two]) true true 0).placed,
      pieceVal (outer f (v ++ [Digit.two]) true true) z =
        pieceVal (head D f (v ++ [Digit.two]) true true 0) z + b₀)
    (hb₁ : ∀ z ∈ (head D f (v ++ [Digit.two]) true true 1).placed,
      pieceVal (outer f (v ++ [Digit.two]) true true) z =
        pieceVal (head D f (v ++ [Digit.two]) true true 1) z + b₁)
    (hK : ∀ x ∈ (f v).tOdd.dom, x + vP2 (v ++ [Digit.two]) ∈ (f v).tOdd.dom →
      (f v).tOdd.val (x + vP2 (v ++ [Digit.two])) - (f v).tOdd.val x -
        dotS (aP2 (v ++ [Digit.two])) x = K) :
    b₁ - b₀ = K - dotS (aP2 (v ++ [Digit.two]))
      (CorrectedLQ.offQ ((v ++ [Digit.two]) ++ [Digit.three]) false +
        q0Off (v ++ [Digit.two]) .p1DMinus) := by
  let u := v ++ [Digit.two]
  let B := vP2 u
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let po := q0Off u .p1DMinus
  let pa := q0Aff u .p1DMinus
  let H₀ := head D f u true true 0
  let H₁ := head D f u true true 1
  obtain ⟨Kalt, halt, hhead⟩ :=
    LOppAltZeroTwoThirdContacts.head_increment D f v hg b₀ b₁ hb₀ hb₁
      (first_heads_contact D f v hv hg)
  have hvlen : v.length < (u ++ [Digit.three]).length := by simp [u]
  have hperiod := LOppAltZeroTwoPeriodDifference.period_difference D hS hA hB hAnc hlS f v hv
    _ hg hvlen Kalt K halt hK
  change Kalt - K = (if W1Odd v then dotS (aP2 u) (vQ1 u) else 0) at hperiod
  have hgeom := LOppAltZeroTwoPeriodIdentity.geometric_residual D f v
  change dotS (H₀.aff - (a + pa)) B + dotS (aP2 u) (C + po - H₀.off) =
    (if W1Odd v then -dotS (aP2 u) (vQ1 u) else 0) at hgeom
  have hres : dotS (H₀.aff - (a + pa)) B + Kalt - K +
      dotS (aP2 u) (C + po - H₀.off) = 0 := by
    cases hp : W1Odd v <;> simp only [hp, Bool.false_eq_true, if_false, if_true] at hgeom hperiod
    all_goals linarith only [hgeom, hperiod]
  have hstride := LOppAltZeroTwoThirdTransport.first_heads_stride D f v
  have hoff : H₁.off = H₀.off + B := hstride.2.1
  have hframe := LOppAltZeroTwoPeriodIdentity.affine_frame D f v
  change H₀.aff = aQ2 u ∧ a + pa = aP2 u + aQ2 u at hframe
  have hdiff : H₀.aff - (a + pa) = -aP2 u := by rw [hframe.1, hframe.2]; abel
  rw [hdiff] at hres
  rw [hoff] at hhead
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_neg, Prod.snd_neg, mul_add, mul_sub, neg_mul] at hres hhead ⊢
  linarith [hres, hhead]

/-- The two top-trace and two contact equations imply the scalar needed
for the second-entry comparison. -/
theorem scalar_of_top_contact (P Q T H B C po t tq : Site)
    (b₀ b₁ k₂ k₄ c k K Oq Ot : ℤ)
    (hT : T = P + Q) (hH : H = Q)
    (hhead : b₁ - b₀ = K - dotS T (C + po))
    (hcontact : k + c + k₂ - k₄ = Oq - Ot - dotS P tq - dotS Q (C + po + t))
    (htrace : Oq - Ot = K + dotS T (tq - B))
    (hcorner : dotS Q (tq - t - B) = 2) :
    k + c + k₂ - k₄ =
      dotS H B + b₁ - b₀ + 2 + dotS P (C + po) - dotS T B := by
  subst T
  subst H
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    mul_add, mul_sub, add_mul ] at hhead hcontact htrace hcorner ⊢
  linarith

set_option maxHeartbeats 400000 in
/-- The added head and the actual corrected second entry have the short
comparison constant on the entire remaining overlap. -/
theorem remaining_entry_two_matches_short (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length)
    (cShort : ℤ)
    (hshort : let u := v ++ [Digit.two]
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
      ∀ z ∈ (head D f u true true 0).placed, z - C ∈ (f u).tEven.dom →
        pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) = cShort) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    ∀ z ∈ LOppAltZeroTwoSecondEntryValues.remainingEntryTwo D f v,
      pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) = cShort := by
  dsimp only
  let u := v ++ [Digit.two]
  let B := vP2 u
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let H₀ := head D f u true true 0
  let po := q0Off u .p1DMinus
  let qo := q0Off u .q1Plus
  let t₀ := retainedCorner v
  let tq := plainCorner v
  have hlen : u.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp [u]
  obtain ⟨b₀, b₁, k₂, k₄, hb₀, hb₁, hk₂, hk₄, hinc⟩ :=
    LOppAltZeroTwoSecondEntryValues.remaining_comparison_iff_increment D f v q hv hq hg cShort hshort
  obtain ⟨c, k, hc, hk, htSide, hr₀, htq, hqval⟩ :=
    contact_readings D hS hlS f v q hv hq hg
  have hcorners := LOppAltZeroTwoMatchedContact.retained_corners v
  have htBSide : t₀ + B ∈ placedSites
      (sideString (hWordOf v false) (vWordOf v false) 0
        (if W1Odd v then Side.vPlus else Side.vMinus)) := by
    simpa [t₀, B, u, retainedCorner] using hcorners.2
  obtain ⟨htL, ht, htval⟩ := hc t₀ htSide
  have htB := (hc (t₀ + B) htBSide).2.1
  obtain ⟨K, hK, htrace⟩ :=
    top_contact_value_difference D hS hA f v q hv hq hg ht htB htq
  have hhead := head_constants_from_standard_period D hS hA hB hAnc hlS f v hv hg
    b₀ b₁ K hb₀ hb₁ hK
  have hcontact := corner_normalization f v q k₂ k₄ c k hk₂ hk₄ htL htval hr₀ hqval
  have hframe := contact_affines D f v
  have hscalar := scalar_of_top_contact (aP2 v) (aQ2 v) (aP2 u) H₀.aff B C po t₀ tq
    b₀ b₁ k₂ k₄ c k K ((f v).tOdd.val tq) ((f v).tOdd.val t₀)
    hframe.1 hframe.2 hhead hcontact htrace (plain_corner_affine v)
  have hread := overlap_value_of_contact_readings D hS hA hB f v q hv hq hg c k hc hk
  intro z hz
  let t := z - (C + po)
  let r := signedPoint v t - plainOffset v
  have hs := second_entry_plain_support D hS hB f v q hv hq _ hg hlen z hz.1 hz.2.1
  have hq₄ := (translated_fourth_iff f v q z).2 hs.2
  have hcomp := hinc z hz hq₄
  have he : (z - B) - (C + qo) =
      (if W1Odd v then r + vQ1 v else r - vQ1 v) := translated_coordinate v C z
  have hqval' : (f q).tEven.val ((z - B) - (C + qo)) = (f q).tEven.val r := by
    rw [he]
    exact signed_even_value D hS hA f v q hq hg r hs.1 hs.2
  rw [hqval'] at hcomp
  have hraw := (scalar_normal_form D f v b₀ b₁ k₂ k₄ c k).mpr hscalar
  have hstep := (increment_iff_scalar v C a H₀.aff z ((f q).tEven.val r)
    (((f v).lOdd true false).val t) b₀ b₁ k₂ k₄ c k (hread z hz.1 hz.2.1)).mpr hraw
  exact hcomp.mpr hstep

end FLatticePaper.Tiles.LOppAltZeroTwoTopContact
