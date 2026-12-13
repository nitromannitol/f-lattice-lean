import FLatticePaper.Tiles.LOppAltZeroTwoMatchedTransport
import FLatticePaper.Tiles.LOppAltZeroTwoPeriodDifference
import FLatticePaper.Tiles.LOppAltZeroContact
import FLatticePaper.Tiles.LOppAltZeroShortComparison

/-! # The transverse-period residual after a two

The exact head and donor frames reduce the residual to one scalar product
in each phase. The shared side readings supply the matching period difference.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoPeriodIdentity

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights SiteStrings
open LOppAltZeroTwoThirdEntry LOppAltZeroTwoThirdTransport

set_option maxHeartbeats 400000 in
/-- The first head and the second odd donor have these affine factors. -/
theorem affine_frame (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    let H₀ := head D f u true true 0
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    H₀.aff = aQ2 u ∧
      a + q0Aff u .p1DMinus = aP2 u + aQ2 u := by
  dsimp only
  let u := v ++ [Digit.two]
  have hpre : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hlast : u.getLast? = some Digit.two := by simp [u]
  have hp : W1Odd u = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  have hp3 : W1Odd (u ++ [Digit.three]) = W1Odd v := by
    rw [ConnectedAltL.W1Odd_snoc_three, hp]
  have hw : u ++ [Digit.three] = v ++ [Digit.two, Digit.three] := by simp [u]
  have hpFlat : W1Odd (v ++ [Digit.two, Digit.three]) = W1Odd v := hw ▸ hp3
  have hm : parentsAt (v ++ [Digit.two, Digit.three]) =
      ((parentsAt v).step Digit.two).step Digit.three := by
    rw [← hw, parentsAt_append_singleton]
    simp [u, parentsAt_append_singleton]
  cases ho : W1Odd v <;> constructor <;> apply Prod.ext
  all_goals simp [CorrectedHeadHeights.head, JointRot.eHead, JointRot.eK,
    stdPiece, hpre, hcount, hlast, hp, hpFlat, hm, ho, evenKCoeff, evenLInitAff,
    CorrectedHeadHeights.outerAff, CorrectedLQ.affQ, q0Aff,
    altAff, altQ0Coeff, coeffAffine, pairAffine, offsetA, aP2, aQ2,
    u, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine]

/-- The first head's offset relative to the corrected odd donor. -/
theorem first_head_donor_offset (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    let H₀ := head D f u true true 0
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    C + q0Off u .p1DMinus - H₀.off =
      if W1Odd v then -vP1 u - vQ1 u + vP2 u else vP1 u + vP2 u := by
  dsimp only
  let u := v ++ [Digit.two]
  let H₀ := head D f u true true 0
  let H₁ := head D f u true true 1
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  have hs := first_heads_stride D f v
  have hstride : H₁.off = H₀.off + vP2 u := hs.2.1
  have ho := third_entry_offset v
  change H₁.off - (C + (q0Off u .p1DMinus + vP2 u)) =
    (if W1Odd v then vP1 u + vQ1 u - vP2 u else -vP1 u - vP2 u) at ho
  rw [hstride] at ho
  have he : H₀.off - (C + q0Off u .p1DMinus) =
      (if W1Odd v then vP1 u + vQ1 u - vP2 u else -vP1 u - vP2 u) := by
    calc
      H₀.off - (C + q0Off u .p1DMinus) =
          (H₀.off + vP2 u) - (C + (q0Off u .p1DMinus + vP2 u)) := by abel
      _ = _ := ho
  change C + q0Off u .p1DMinus - H₀.off = _
  rw [show C + q0Off u .p1DMinus - H₀.off = -(H₀.off - (C + q0Off u .p1DMinus)) by abel, he]
  cases W1Odd v <;> simp <;> abel

/-- The affine part of the period residual in each phase. -/
theorem geometric_residual (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    let H₀ := head D f u true true 0
    let B := vP2 u
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a₂ := CorrectedLQ.affQ (u ++ [Digit.three]) false + q0Aff u .p1DMinus
    dotS (H₀.aff - a₂) B + dotS (aP2 u) (C + q0Off u .p1DMinus - H₀.off) =
      if W1Odd v then -dotS (aP2 u) (vQ1 u) else 0 := by
  dsimp only
  let u := v ++ [Digit.two]
  let H₀ := head D f u true true 0
  let B := vP2 u
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a₂ := CorrectedLQ.affQ (u ++ [Digit.three]) false + q0Aff u .p1DMinus
  change dotS (H₀.aff - a₂) B + dotS (aP2 u) (C + q0Off u .p1DMinus - H₀.off) =
    (if W1Odd v then -dotS (aP2 u) (vQ1 u) else 0)
  have ha := affine_frame D f v
  change H₀.aff = aQ2 u ∧
    a₂ = aP2 u + aQ2 u at ha
  have ho := first_head_donor_offset D f v
  change C + q0Off u .p1DMinus - H₀.off =
    (if W1Odd v then -vP1 u - vQ1 u + B else vP1 u + B) at ho
  have horth : dotS (aP2 u) (vP1 u) = 0 := by
    simp [dotS, aP2, vP1, texV1Odd, offsetA]
    ring
  rw [ha.1, ha.2, ho]
  cases W1Odd v <;> simp only [Bool.false_eq_true, if_false, if_true]
  all_goals simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_neg, Prod.snd_neg] at horth ⊢
  all_goals nlinarith [horth]

set_option maxHeartbeats 400000 in
/-- The entry-three overlap and the short part use one physical difference. -/
theorem entry_three_matches_short (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D) (hAnc : PaperAltAnc D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    let u := v ++ [Digit.two]
    let w := u ++ [Digit.three]
    let C := CorrectedLQ.offQ w false
    let a := CorrectedLQ.affQ w false
    let L := outer f u true true
    let Q := stdPiece (f u).tEven C a
    let H₁ := head D f u true true 1
    let P₃ := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u) (q0Aff u .p1DMinus + aP2 u)
    ∃ c : ℤ,
      (∀ z, z - L.off ∈ ((f u).lEven true false).dom → z ∈ Q.placed →
        pieceVal L z - pieceVal Q z = c) ∧
      ∀ z ∈ H₁.placed, z - C ∈ P₃.placed → pieceVal L z - pieceVal Q z = c := by
  let u := v ++ [Digit.two]
  let w := u ++ [Digit.three]
  let C := CorrectedLQ.offQ w false
  let a := CorrectedLQ.affQ w false
  let L := outer f u true true
  let Q := stdPiece (f u).tEven C a
  let H₀ := head D f u true true 0
  let H₁ := head D f u true true 1
  let O := CorrectedHeadColumn.evenOff u true true
  let B := vP2 u
  let po := q0Off u .p1DMinus
  let a₂ := a + q0Aff u .p1DMinus
  obtain ⟨c, hc⟩ := LOppAltZeroShortComparison.exit_two D hS hA hB hlS f v hv hg
  have hfirst (z : Site) (hz : z ∈ H₀.placed) (hq : z - C ∈ (f u).tEven.dom) :
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c := by
    have hs := LOppAltZeroTwoThirdShort.first_head_in_short D f v hg z hz
    have hq' : z ∈ Q.placed := JointRot.mem_placed.mpr hq
    exact hc z hs hq'
  obtain ⟨z, _, _, _, _, _, _, hz₀, _, hz₁, _, _, _, _, _, _, _, _⟩ :=
    LOppAltZeroContact.first_heads_contact D f v Digit.two (by decide) hv hg
  let P := LOppAltZeroContact.localHead D f u
  have hplace (i : ℕ) (hz : z ∈ (P i).placed) : z + O ∈ (head D f u true true i).placed := by
    have hlocal := JointRot.mem_placed.mp hz
    apply JointRot.mem_placed.mpr
    change z + O - ((P i).off + O) ∈ (P i).odo.dom
    rwa [show z + O - ((P i).off + O) = z - (P i).off by abel]
  have hcontact : ∃ z, z ∈ H₀.placed ∧ z ∈ H₁.placed := ⟨z + O, hplace 0 hz₀, hplace 1 hz₁⟩
  obtain ⟨_, Kalt, Kstd, _, _, _, _, _, _, halt, hstd, _, hcmp⟩ :=
    LOppAltZeroTwoMatchedTransport.matched_transport D hS hB hlS f v hv hg c hfirst hcontact
  have hvlen : v.length < w.length := by simp [w, u]
  have hperiod := LOppAltZeroTwoPeriodDifference.period_difference D hS hA hB hAnc hlS f v hv
    w.length hg hvlen Kalt Kstd halt hstd
  change Kalt - Kstd = (if W1Odd v then dotS (aP2 u) (vQ1 u) else 0) at hperiod
  have hgeom := geometric_residual D f v
  change dotS (H₀.aff - a₂) B + dotS (aP2 u) (C + po - H₀.off) =
    (if W1Odd v then -dotS (aP2 u) (vQ1 u) else 0) at hgeom
  have hzero : dotS (H₀.aff - a₂) B + Kalt - Kstd + dotS (aP2 u) (C + po - H₀.off) = 0 := by
    cases hp : W1Odd v <;> simp only [hp, Bool.false_eq_true, if_false, if_true] at hgeom hperiod
    all_goals linarith only [hgeom, hperiod]
  refine ⟨c, hc, ?_⟩
  intro x hx hp
  have he := hcmp x hx hp
  change pieceVal L x - pieceVal Q x =
    c + (dotS (H₀.aff - a₂) B + Kalt - Kstd + dotS (aP2 u) (C + po - H₀.off)) at he
  rwa [hzero, add_zero] at he

end FLatticePaper.Tiles.LOppAltZeroTwoPeriodIdentity
