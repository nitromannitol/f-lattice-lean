import FLatticePaper.Tiles.LOppAltZeroRowOneValues
import FLatticePaper.Tiles.CorrectedBaseHeads

/-! # The first stem and head in the shared alternate child

At an exit by one the stem, selected standard even copy, and first head
are entries of one alternate even decomposition. -/

namespace FLatticePaper.Tiles.LOppAltZeroStemHeadFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadColumn CorrectedHeadHeights

/-- The first stem in the local frame of the alternate child. -/
def localStem (f : Word → JSlice) (v : Word) : Piece :=
  let u := v ++ [Digit.one]
  stdPiece (f v).tOdd (CorrectedLQOppStd0.startU u true) (CorrectedLQOppStd0.startAffU u true)

/-- The selected even register in the same alternate child. -/
def localRow (f : Word → JSlice) (v : Word) : Piece :=
  let u := v ++ [Digit.one]
  stdPiece (f v).tEven (CorrectedLQ.offQ u false) (CorrectedLQ.affQ u false)

/-- The first head in the same alternate child. -/
def localFirstHead (f : Word → JSlice) (v : Word) : Piece :=
  let u := v ++ [Digit.one]
  stdPiece (f v).aOdd (altOff u (CorrectedLQOppStd0.parC (W1Odd u)))
    (altAff u (CorrectedLQOppStd0.parC (W1Odd u)))

/-- The three local pieces are entries `4`, `2`, and `6` of the same
alternate even decomposition. -/
theorem local_entries (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    (aEP D f u)[4]? = some (localStem f v) ∧
      (aEP D f u)[2]? = some (localRow f v) ∧
      (aEP D f u)[6]? = some (localFirstHead f v) := by
  let u := v ++ [Digit.one]
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hl : v.length < u.length := by simp [u]
  have hlast : u.getLast? = some Digit.one := by simp [u]
  have h := CorrectedLQOppStd0.aEP_one D f u v v hr hl hl hlast true
  exact ⟨h.2.2.1, h.2.1, h.2.2.2⟩

set_option maxHeartbeats 400000 in
/-- The first stem and first head share a site. The site is a standard
corner and belongs to the even-register alternate subpiece. -/
theorem local_stem_head_contact (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.one]).length < n) :
    ∃ z : Site, z ∈ (localStem f v).placed ∧ z ∈ (localFirstHead f v).placed := by
  let u := v ++ [Digit.one]
  let X : Site := if W1Odd v then vP2 u + (1, 0) else vP1 u + vP2 u + (0, -1)
  let Y : Site := if W1Odd v then (1, 0) else vQ1 v + (0, -1)
  let z := CorrectedLQOppStd0.startU u true + X
  have hvl : v.length < n := lt_trans (by simp) hlen
  have hprev : ∀ w : Word, w.length < v.length → IsJointSlice D f w := by
    intro w hw
    exact (hg w (lt_trans hw hvl)).1
  have hGrand := (JointRot.stdCorners_reg D f v hv hprev).2
  have hr : (regsAt u).1 = some v := by
    rw [show u = v ++ [Digit.one] from rfl, WeakStepPaper.regsAt_snoc]
    rfl
  have hb : below f u v = f v := below_of_lt f u v (by simp [u])
  have hStd := ConnectedAltL.stdCorners_fst' D f (below f u) u v hr hb (hg v hvl).1
  rw [hr] at hStd
  change StdCorners (below f u v).tOdd (vP1 u) (vP2 u) at hStd
  rw [hb] at hStd
  have hx : X ∈ (f v).tOdd.dom := by
    cases ho : W1Odd v
    · simpa [X, ho] using hStd.cD1
    · simpa [X, ho] using hStd.cY1
  have hy : Y ∈ (regOdo D.S (fun w => (below f v w).tOdd) (fun w => (below f v w).tEven)
      (regsAt v).2 false).dom := by
    cases ho : W1Odd v
    · have he : vQ1 v + ((0 : ℤ), (-1 : ℤ)) = vQ1 v - ((0 : ℤ), (1 : ℤ)) := by abel
      simpa [Y, ho, he] using hGrand.cXi
    · simpa [Y, ho] using hGrand.c1
  have hphase : W1Odd u = !W1Odd v := ConnectedAltL.W1Odd_snoc_one v
  have hAlt := (ConnectedL.altO_sub D f v hv (hg v hvl).1).2.2.1 Y hy
  have hcoord : z - altOff u (CorrectedLQOppStd0.parC (W1Odd u)) =
      altOff v (altP0Coeff (W1Odd v) .q1Plus) + Y := by
    cases ho : W1Odd v <;> apply Prod.ext
    all_goals simp [z, X, Y, CorrectedLQOppStd0.startU, CorrectedLQOppStd0.parC,
      altOff, altQ0Coeff, altP0Coeff, coeffOff, hphase, ho, u,
      vP1, vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step,
      Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]
    all_goals ring
  refine ⟨z, ?_, ?_⟩
  · apply JointRot.mem_placed.mpr
    change z - CorrectedLQOppStd0.startU u true ∈ (f v).tOdd.dom
    have he : z - CorrectedLQOppStd0.startU u true = X := by dsimp [z]; abel
    rwa [he]
  · apply JointRot.mem_placed.mpr
    change z - altOff u (CorrectedLQOppStd0.parC (W1Odd u)) ∈ (f v).aOdd.dom
    rw [hcoord]
    exact hAlt

/-- The three entries are read with fixed additive constants by the same
alternate even odometer. -/
theorem local_readings (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.one]).length < n) :
    let u := v ++ [Digit.one]
    ∃ cS cQ cH : ℤ,
      (∀ z ∈ (localStem f v).placed, (f u).aEven.val z = pieceVal (localStem f v) z + cS) ∧
      (∀ z ∈ (localRow f v).placed, (f u).aEven.val z = pieceVal (localRow f v) z + cQ) ∧
      (∀ z ∈ (localFirstHead f v).placed, (f u).aEven.val z = pieceVal (localFirstHead f v) z + cH) := by
  let u := v ++ [Digit.one]
  have hn : ¬ IsBase u := CorrectedLDisjoint.not_base_snoc v Digit.one hv
  have hR : RespectsPieces (f u).aEven (aEP D f u) :=
    ((hg u hlen).1.2.2.1.2.1 hn).2.2.2
  have entries := local_entries D f v
  obtain ⟨cS, hS⟩ := hR.2 (localStem f v) (List.mem_of_getElem? entries.1)
  obtain ⟨cQ, hQ⟩ := hR.2 (localRow f v) (List.mem_of_getElem? entries.2.1)
  obtain ⟨cH, hH⟩ := hR.2 (localFirstHead f v) (List.mem_of_getElem? entries.2.2)
  refine ⟨cS, cQ, cH, ?_, ?_, ?_⟩
  · intro z hz
    exact hS z hz (by simp [localStem, stdPiece])
  · intro z hz
    exact hQ z hz (by simp [localRow, stdPiece])
  · intro z hz
    exact hH z hz (by simp [localFirstHead, stdPiece])

/-- The local entry offsets and affine factors in the two phases. -/
theorem local_dictionary (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    (localStem f v).off = (if W1Odd u then 0 else vQ1 u) ∧
      (localStem f v).aff = 0 ∧
      (localRow f v).off = (if W1Odd u then vP2 u else vP1 u + vP2 u) ∧
      (localRow f v).aff = aP2 u ∧
      (localFirstHead f v).off = (if W1Odd u then vQ1 u + vP2 u else vP1 u + vP2 u - vQ1 u) ∧
      (localFirstHead f v).aff = aP2 u := by
  cases h : W1Odd (v ++ [Digit.one]) <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Prod.ext
  all_goals simp [localStem, localRow, localFirstHead, stdPiece, CorrectedLQOppStd0.startU,
    CorrectedLQOppStd0.startAffU, CorrectedLQOppStd0.parC, CorrectedLQ.offQ,
    CorrectedLQ.affQ, altOff, altAff, altQ0Coeff, coeffOff, coeffAffine,
    aP2, offsetA, h, vP1, vP2, vQ1, vQ2, texV1Odd, texV1Even, texV2] <;> ring

/-- The enclosing positive elongated L frame has zero affine factor. -/
theorem outer_dictionary (u : Word) :
    evenOff u true true = (if W1Odd u then vP1 u else 0) ∧ outerAff u true true = 0 := by
  have hw : W1Odd (u ++ [Digit.three]) = W1Odd u := ConnectedAltL.W1Odd_snoc_three u
  cases h : W1Odd u <;> constructor <;> apply Prod.ext
  all_goals simp [evenOff, outerAff, altOff, altAff, altQ0Coeff, coeffOff, coeffAffine,
    h, hw, vP1, vP2, vQ1, vQ2, parentsAt_append_singleton,
    Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]

/-- The stem moved to the physical frame of the enclosing child. -/
def physicalStem (f : Word → JSlice) (v : Word) : Piece :=
  let u := v ++ [Digit.one]
  let S := localStem f v
  stdPiece S.odo (S.off + evenOff u true true) S.aff

/-- The selected standard even copy in the physical opposite entry. -/
def physicalRow (f : Word → JSlice) (v : Word) : Piece :=
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
    (q0Aff u .q1Plus + CorrectedLQ.affQ w false)

/-- The physical row and first head are translates of the corresponding
local alternate-child entries by the same outer offset. -/
theorem physical_frame (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    let O := evenOff u true true
    physicalRow f v = stdPiece (localRow f v).odo ((localRow f v).off + O) (localRow f v).aff ∧
      head D f u true true 0 =
        stdPiece (localFirstHead f v).odo ((localFirstHead f v).off + O) (localFirstHead f v).aff := by
  let u := v ++ [Digit.one]
  let O := evenOff u true true
  have hparents : parentsAt u = (parentsAt v).step Digit.one := by
    simp [u, parentsAt_append_singleton]
  have hphase3 : W1Odd (u ++ [Digit.three]) = W1Odd u := ConnectedAltL.W1Odd_snoc_three u
  have hd := local_dictionary f v
  have ho := outer_dictionary u
  have ha := LOppAltZeroContact.child_transverse_affine v Digit.one (by decide)
  have rowoff : q0Off u .q1Plus + CorrectedLQ.offQ (u ++ [Digit.three]) false =
      (localRow f v).off + O := by
    dsimp only [O]
    rw [hd.2.2.1, ho.1]
    cases h : W1Odd u <;> apply Prod.ext
    all_goals simp [q0Off, offsetQ0, CorrectedLQ.offQ, altOff, coeffOff,
      altQ0Coeff, hphase3, h, hparents, vP1, vP2, vQ1, vQ2,
      parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
      texV1Odd, texV1Even, texV2] <;> ring
  have rowaff : q0Aff u .q1Plus + CorrectedLQ.affQ (u ++ [Digit.three]) false =
      (localRow f v).aff := by
    rw [hd.2.2.2.1, (LOppAltZeroRowOneValues.case_affines D f v).2]
    exact ha.symm
  have headoff : (head D f u true true 0).off = (localFirstHead f v).off + O := by
    dsimp only [O]
    rw [(LOppAltZeroRowOne.case_offsets D f v).1, hd.2.2.2.2.1, ho.1]
    cases h : W1Odd v <;> apply Prod.ext
    all_goals simp [LOppAltZeroRowOne.caseShift, AltParentSharedSites.headCorner,
      AltParentSharedSites.headOff, ConnectedAltL.W1Odd_snoc_one, h, u, vP1, vP2, vQ1, vQ2,
      parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
      texV1Odd, texV1Even, texV2]
    all_goals ring
  have headaff : (head D f u true true 0).aff = (localFirstHead f v).aff := by
    rw [hd.2.2.2.2.2, (LOppAltZeroRowOneValues.case_affines D f v).1]
    exact ha.symm
  have hodo : (head D f u true true 0).odo = (f v).aOdd :=
    LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 0
  constructor
  · change stdPiece (f v).tEven
        (q0Off u .q1Plus + CorrectedLQ.offQ (u ++ [Digit.three]) false)
        (q0Aff u .q1Plus + CorrectedLQ.affQ (u ++ [Digit.three]) false) =
      stdPiece (f v).tEven ((localRow f v).off + O) (localRow f v).aff
    rw [rowoff, rowaff]
  · change stdPiece (head D f u true true 0).odo (head D f u true true 0).off
      (head D f u true true 0).aff = _
    rw [hodo, headoff, headaff]
    rfl

/-- Translating a placed piece translates each of its sites. -/
theorem mem_translated_piece (p : Piece) (o z : Site) (hz : z ∈ p.placed) :
    z + o ∈ (stdPiece p.odo (p.off + o) p.aff).placed := by
  have h := JointRot.mem_placed.mp hz
  apply JointRot.mem_placed.mpr
  change z + o - (p.off + o) ∈ p.odo.dom
  have he : z + o - (p.off + o) = z - p.off := by abel
  rwa [he]

/-- The phase-dependent corner gives a contact of the actual placed stem
and first head. -/
theorem physical_stem_head_contact (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.one]).length < n) :
    ∃ z : Site, z ∈ (physicalStem f v).placed ∧
      z ∈ (head D f (v ++ [Digit.one]) true true 0).placed := by
  let u := v ++ [Digit.one]
  let O := evenOff u true true
  obtain ⟨z, hzS, hzH⟩ := local_stem_head_contact D f v hv n hg hlen
  refine ⟨z + O, ?_, ?_⟩
  · exact mem_translated_piece (localStem f v) O z hzS
  · rw [(physical_frame D f v).2]
    exact mem_translated_piece (localFirstHead f v) O z hzH

/-- A value reading on a local piece transports to the translated piece
with one adjusted constant. -/
theorem translated_reading (o : PartialOdometer) (p : Piece) (t : Site) (c : ℤ)
    (h : ∀ z ∈ p.placed, o.val z = pieceVal p z + c) :
    ∃ C : ℤ, ∀ z ∈ (stdPiece p.odo (p.off + t) p.aff).placed,
      o.val (z - t) = pieceVal (stdPiece p.odo (p.off + t) p.aff) z + C := by
  refine ⟨c - dotS p.aff t, ?_⟩
  intro z hz
  have hl : z - t ∈ p.placed := by
    have hm := JointRot.mem_placed.mp hz
    apply JointRot.mem_placed.mpr
    have he : z - t - p.off = z - (p.off + t) := by abel
    rw [he]
    exact hm
  have hv := h (z - t) hl
  change o.val (z - t) = p.odo.val (z - t - p.off) + dotS p.aff (z - t) + c at hv
  change o.val (z - t) = p.odo.val (z - (p.off + t)) + dotS p.aff z + (c - dotS p.aff t)
  have he : z - t - p.off = z - (p.off + t) := by abel
  rw [he] at hv
  simp only [dotS, Prod.fst_sub, Prod.snd_sub, mul_sub] at hv ⊢
  linarith only [hv]

/-- The actual stem, selected row and first head have one alternate-child
reading each, in the same physical frame. -/
theorem physical_readings (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.one]).length < n) :
    let u := v ++ [Digit.one]
    let O := evenOff u true true
    ∃ cS cQ cH : ℤ,
      (∀ z ∈ (physicalStem f v).placed, (f u).aEven.val (z - O) = pieceVal (physicalStem f v) z + cS) ∧
      (∀ z ∈ (physicalRow f v).placed, (f u).aEven.val (z - O) = pieceVal (physicalRow f v) z + cQ) ∧
      (∀ z ∈ (head D f u true true 0).placed,
        (f u).aEven.val (z - O) = pieceVal (head D f u true true 0) z + cH) := by
  let u := v ++ [Digit.one]
  let O := evenOff u true true
  obtain ⟨s, q, h, hs, hq, hh⟩ := local_readings D f v hv n hg hlen
  obtain ⟨cS, hS⟩ := translated_reading (f u).aEven (localStem f v) O s hs
  obtain ⟨cQ, hQ⟩ := translated_reading (f u).aEven (localRow f v) O q hq
  obtain ⟨cH, hH⟩ := translated_reading (f u).aEven (localFirstHead f v) O h hh
  refine ⟨cS, cQ, cH, hS, ?_, ?_⟩
  · rw [(physical_frame D f v).1]
    exact hQ
  · rw [(physical_frame D f v).2]
    exact hH

/-- The first local stem is entry four of the shared alternate-child
frame. -/
theorem local_correction_stem (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    JointRot.eStem D.S (fun w => (below f u w).tOdd) (fun w => (below f u w).tEven) u true 0 =
      localStem f v := by
  let u := v ++ [Digit.one]
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hr : (regsAt u).1 = some v := ConnectedAltL.regs_pre_fst v Digit.one (by decide)
  have hb : below f u v = f v := below_of_lt f u v (by simp [u])
  change JointRot.eStem D.S (fun w => (below f u w).tOdd)
    (fun w => (below f u w).tEven) u true 0 = localStem f v
  unfold JointRot.eStem
  rw [hstrip, hr]
  have hodo : regOdo D.S (fun w => (below f u w).tOdd)
      (fun w => (below f u w).tEven) (some v) true = (f v).tOdd := by
    simp [regOdo, hb]
  rw [hodo]
  change stdPiece (f v).tOdd _ _ =
    stdPiece (f v).tOdd (CorrectedLQOppStd0.startU u true) (CorrectedLQOppStd0.startAffU u true)
  cases h : W1Odd u <;>
    simp [CorrectedLQOppStd0.startU, CorrectedLQOppStd0.startAffU, evenLInitOff, evenLInitAff,
      q0Off, q0Aff, offsetQ0, altOff, altAff, altQ0Coeff, coeffOff, coeffAffine,
      pairAffine, offsetA, h, show ((0, 0) : Site) = 0 from rfl]

/-- The actual elongated L entry reads its first stem with one constant. -/
theorem physical_stem_reading (D : JointData) (f : Word → JSlice) (v : Word)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.one]).length < n) :
    let u := v ++ [Digit.one]
    ∃ c : ℤ, ∀ z ∈ (physicalStem f v).placed,
      pieceVal (outer f u true true) z = pieceVal (physicalStem f v) z + c := by
  let u := v ++ [Digit.one]
  let O := evenOff u true true
  let ps := evenLPieces D.S (fun w => (below f u w).tOdd) (fun w => (below f u w).tEven)
    (fun w => (below f u w).aOdd) (fun w => (below f u w).aEven) u true true
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hR : RespectsPieces ((f u).lEven true true) ps := ((hg u hlen).1.2.2.2.2 true true hdef).1
  have hp : localStem f v ∈ ps := by
    dsimp only [ps]
    rw [JointRot.evenLPieces_split]
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), local_correction_stem D f v⟩
  obtain ⟨c, hc⟩ := hR.2 (localStem f v) hp
  have hlocal : ∀ z ∈ (localStem f v).placed,
      ((f u).lEven true true).val z = pieceVal (localStem f v) z + c := by
    intro z hz
    exact hc z hz (by simp [localStem, stdPiece])
  obtain ⟨C, hC⟩ := translated_reading ((f u).lEven true true) (localStem f v) O c hlocal
  refine ⟨C, fun z hz => ?_⟩
  have hv := hC z hz
  have ha := (outer_dictionary u).2
  change ((f u).lEven true true).val (z - O) + dotS (outerAff u true true) z =
    pieceVal (physicalStem f v) z + C
  rw [ha]
  have hz0 : dotS 0 z = 0 := by simp [dotS]
  rw [hz0, add_zero]
  exact hv

/-- On the selected row-one copy, the actual stem and first head have one
shared value difference against the opposite standard entry. -/
theorem stem_head_row_comparison (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 0
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ, ∀ z ∈ (physicalRow f v).placed,
        (z ∈ (physicalStem f v).placed ∨ z ∈ H.placed) → pieceVal L z - pieceVal P z = C := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 0
  let L := outer f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  have hu : u.length < w.length := by simp [u, w]
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hpre : ¬ IsBase (stripTrailing Digit.three u) := by
    rw [hstrip]
    exact CorrectedLDisjoint.not_base_snoc v Digit.one hv
  have hnu : ¬ IsBase u := CorrectedLDisjoint.not_base_snoc v Digit.one hv
  have hnw : ¬ IsBase w := CorrectedLDisjoint.not_base_snoc u Digit.three hnu
  have hr2 : (regsAt w).2 = some u := ConnectedAltL.regs_snoc_three u
  obtain ⟨⟨v₁, hr1⟩, -⟩ := JointRot.regs_some w hnw
  have hregs : regsAt w = (some v₁, some u) := Prod.ext hr1 hr2
  have hl₁ : v₁.length < w.length := regsAt_lt w v₁ (Or.inl hr1)
  have heL : (aEP D f w)[0]? = some L := by
    have h := (CorrectedLQ.aEP_entries D f u v₁ hregs hl₁ true).1
    simpa [L, outer, evenOff, outerAff, CorrectedLQ.offL, CorrectedLQ.affL, w] using h
  have hr : (regsAt u).2 = some v := (LOppAltZeroRegister.even_register_exits v).1
  obtain ⟨he, bQ, hQ⟩ := LOppAltZeroRegister.row_one_placed D f v Digit.one (by decide) hv v hr hg
  obtain ⟨cS, cQ, cH, hS, hRow, hH⟩ := physical_readings D f v hv w.length hg hu
  obtain ⟨bS, hStem⟩ := physical_stem_reading D f v w.length hg hu
  obtain ⟨bH, hHead⟩ := CorrectedBaseHeads.on_head D f u true true 0 hdef hpre (hg u hu).1 (by
    simp [u, JointRot.trailingCount_snoc])
  obtain ⟨z₀, hzS, hzH⟩ := physical_stem_head_contact D f v hv w.length hg hu
  have tS := hS z₀ hzS
  have tH := hH z₀ hzH
  have tLS := hStem z₀ hzS
  have tLH := hHead z₀ hzH
  have htie : bS - cS = bH - cH := by linarith only [tS, tH, tLS, tLH]
  refine ⟨heL, he, bS - cS + cQ - bQ, ?_⟩
  intro z hzQ hz
  have hRowz := hRow z hzQ
  have hPz := hQ z hzQ
  change pieceVal P z = pieceVal (physicalRow f v) z + bQ at hPz
  rcases hz with hzS | hzH
  · have hSz := hS z hzS
    have hLz := hStem z hzS
    linarith only [hRowz, hPz, hSz, hLz]
  · have hHz := hH z hzH
    have hLz := hHead z hzH
    linarith only [hRowz, hPz, hHz, hLz, htie]

end FLatticePaper.Tiles.LOppAltZeroStemHeadFrame
