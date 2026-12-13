import FLatticePaper.Tiles.LOppAltZeroTwoHeadCover
import FLatticePaper.Tiles.CorrectedBaseHeads

/-! # The added head on the third odd copy

The plain odd donor at entry three meets the added head on the retained
vertical side of the donor. Its reading has the full translated affine factor.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoThirdEntry

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights SiteStrings
open LOppAltZeroTwoHeadSeparation

set_option maxHeartbeats 400000 in
/-- The plain odd donor's coordinate relative to the added head is the
same coordinate used for the retained side of the short head. -/
theorem third_entry_offset (v : Word) :
    let u := v ++ [Digit.two]
    let H := ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    H - (C + (q0Off u .p1DMinus + vP2 u)) =
      if W1Odd v then vP1 u + vQ1 u - vP2 u else -vP1 u - vP2 u := by
  dsimp only
  let u := v ++ [Digit.two]
  let H := ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let A := vP1 u
  let B := vP2 u
  let U := vQ1 u
  let V := vQ2 u
  have hp : W1Odd u = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  have hoff := added_head_first_odd_offset v
  change H - (C + q0Off u .p1DPlus) =
    (if W1Odd v then A + (2 : ℤ) • U + V else V - A - U) at hoff
  have hq : q0Off u .p1DPlus - (q0Off u .p1DMinus + B) =
      (if W1Odd v then -U - V - B else U - V - B) := by
    cases ho : W1Odd v <;> simp [q0Off, offsetQ0, hp, ho, U, V, B] <;> abel
  change H - (C + (q0Off u .p1DMinus + B)) =
    (if W1Odd v then A + U - B else -A - B)
  calc
    H - (C + (q0Off u .p1DMinus + B)) =
        (H - (C + q0Off u .p1DPlus)) +
          (q0Off u .p1DPlus - (q0Off u .p1DMinus + B)) := by abel
    _ = (if W1Odd v then A + U - B else -A - B) := by
      rw [hoff, hq]
      cases W1Odd v <;> simp [two_smul] <;> abel

/-- Entry three is the uncorrected second copy of the negative odd piece. -/
theorem third_entry (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    (TileStepAssembly.tEP D f u)[3]? = some (stdPiece (f v).tOdd
      (q0Off u .p1DMinus + vP2 u) (q0Aff u .p1DMinus + aP2 u)) := by
  dsimp only
  have hr : (regsAt (v ++ [Digit.two])).1 = some v := by
    rw [WeakStepPaper.regsAt_snoc]
    rfl
  have hb : below f (v ++ [Digit.two]) v = f v := JointRot.below_of_lt f _ _ (by simp)
  simp [TileStepAssembly.tEP, tileEvenPieces, hr, regOdo, hb]

/-- The actual overlap with entry three lies on the retained vertical side
of its plain odd donor, and on the adjacent horizontal-period overlap. -/
theorem third_entry_retained_side (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
      (q0Aff u .p1DMinus + aP2 u)
    ∀ z ∈ H.placed, z - C ∈ P.placed →
      let t := z - (C + (q0Off u .p1DMinus + vP2 u))
      t ∈ oddTile v ∧
      t ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0
        (if W1Odd v then Side.vPlus else Side.vMinus)) ∧
      (if W1Odd v then t - texV1Odd (StandardClause.fracOdd v)
        else t + texV1Odd (StandardClause.fracOdd v)) ∈ oddTile v := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let H := head D f u true true 1
  let P := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
    (q0Aff u .p1DMinus + aP2 u)
  let Hpos := ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true
  change ∀ z ∈ H.placed, z - C ∈ P.placed → _
  have hvl : v.length < n := lt_trans (by simp) hlen
  have hdom : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvl).1).1, hS]
    rfl
  obtain ⟨_, _, tile, _⟩ := (hg v hvl).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, halt, _⟩ := tile
  have halt' : (f v).aOdd.dom = altOddT v := halt.trans (hB v).1
  have hodo : H.odo = (f v).aOdd := by
    change (head D f u false true 0).odo = (f v).aOdd
    exact CorrectedLQOppTwo.head_odo D f v true
  have hoff : H.off = Hpos := by rfl
  have hframe := third_entry_offset v
  change Hpos - (C + (q0Off u .p1DMinus + vP2 u)) =
    (if W1Odd v then vP1 u + vQ1 u - vP2 u else -vP1 u - vP2 u) at hframe
  intro z hz hp
  have hx : z - Hpos ∈ altOddT v := by
    have h := JointRot.mem_placed.mp hz
    rwa [hodo, hoff, halt'] at h
  have ht : z - (C + (q0Off u .p1DMinus + vP2 u)) ∈ oddTile v := by
    have h := (LTransport.mem_placed_std _ _ _ _).1 hp
    have he : z - (C + (q0Off u .p1DMinus + vP2 u)) =
        z - C - (q0Off u .p1DMinus + vP2 u) := by abel
    rw [he, ← hdom]
    exact h
  have he : z - (C + (q0Off u .p1DMinus + vP2 u)) =
      (z - Hpos) + (if W1Odd v then vP1 u + vQ1 u - vP2 u else -vP1 u - vP2 u) := by
    rw [← hframe]
    abel
  have ht' : (z - Hpos) +
      (if W1Odd v then vP1 u + vQ1 u - vP2 u else -vP1 u - vP2 u) ∈ oddTile v := by
    rw [← he]
    exact ht
  have hs := CorrectedLQOppTwoNonbaseP.head_kept_side v hv (z - Hpos) hx ht'
  have hperiod := CorrectedLQOppTwoNonbaseP.head_period_overlap v hv (z - Hpos) hx ht'
  refine ⟨ht, ?_, ?_⟩
  · rw [he]
    exact hs
  · rw [he]
    have hA : vP1 u = texV1Odd (StandardClause.fracOdd v) := by
      simp [u, vP1, StandardClause.fracOdd, parentsAt_append_singleton, Parents.step]
    simpa only [← hA] using hperiod

/-- On the third-entry overlap the positive short correction and the plain
odd donor differ by one constant, with the actual donor coordinate. -/
theorem third_entry_corrected_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
      (q0Aff u .p1DMinus + aP2 u)
    ∃ c : ℤ, ∀ z ∈ H.placed, z - C ∈ P.placed →
      let t := z - (C + (q0Off u .p1DMinus + vP2 u))
      t ∈ ((f v).lOdd true false).dom ∧ t ∈ (f v).tOdd.dom ∧
      ((f v).lOdd true false).val t = (f v).tOdd.val t + c := by
  dsimp only
  obtain ⟨_, c, _, _, _, _, _, hc⟩ :=
    CorrectedLQOppTwoNonbaseP.corrected_period_values D hS hlS f v hv n hg hlen
  refine ⟨c, ?_⟩
  intro z hz hp
  have hs := third_entry_retained_side D hS hB f v hv n hg hlen z hz hp
  exact hc _ hs.1 hs.2.2

set_option maxHeartbeats 400000 in
/-- The opposite even child reads the plain third entry with its translated
offset and full affine factor, up to one constant. -/
theorem third_entry_reading (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    let po := q0Off u .p1DMinus + vP2 u
    let pa := q0Aff u .p1DMinus + aP2 u
    let P := stdPiece (f v).tOdd po pa
    ∃ c : ℤ, ∀ z, z - C ∈ P.placed →
      (f u).tEven.val (z - C) + dotS a z =
        (f v).tOdd.val (z - (C + po)) + dotS (a + pa) z + c := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let po := q0Off u .p1DMinus + vP2 u
  let pa := q0Aff u .p1DMinus + aP2 u
  let P := stdPiece (f v).tOdd po pa
  have hnu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hR := (((hg u hlen).1.2.2.1.2.1 hnu).2.1 :
    RespectsPieces (f u).tEven (TileStepAssembly.tEP D f u))
  have hp : P ∈ TileStepAssembly.tEP D f u := List.mem_of_getElem? (third_entry D f v)
  obtain ⟨c, hc⟩ := hR.2 P hp
  refine ⟨c - dotS pa C, ?_⟩
  intro z hz
  have h := hc (z - C) hz (by simp [P, stdPiece])
  change (f u).tEven.val (z - C) =
    (f v).tOdd.val (z - C - po) + dotS pa (z - C) + c at h
  change (f u).tEven.val (z - C) + dotS a z =
    (f v).tOdd.val (z - (C + po)) + dotS (a + pa) z + (c - dotS pa C)
  rw [show z - (C + po) = z - C - po by abel]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, mul_sub, add_mul] at h ⊢
  linarith

/-- The elongated correction has one reading on the actual added head. -/
theorem added_head_reading (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    ∃ c : ℤ, ∀ z ∈ (head D f u true true 1).placed,
      pieceVal (outer f u true true) z = pieceVal (head D f u true true 1) z + c := by
  dsimp only
  let u := v ++ [Digit.two]
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  have hpre : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hnb : ¬ IsBase (stripTrailing Digit.three u) := by
    rw [hpre]
    exact CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hi : 1 < 2 * (trailingCount Digit.three u + 1) - if true then 0 else 1 := by
    simp [u, JointRot.trailingCount_snoc]
  exact CorrectedBaseHeads.on_head D f u true true 1 hdef hnb (hg u hlen).1 hi

end FLatticePaper.Tiles.LOppAltZeroTwoThirdEntry
