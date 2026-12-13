import FLatticePaper.Tiles.LOppAltZeroEntryTwoIncrement
import FLatticePaper.Tiles.LPiecesGeneric

/-! # Supported rotated traces for the reflected entry-two overlap

The two alternate-odd points rotate into the actual alternate-even
decomposition. Each reading retains its own scheduled piece and constant.
-/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedTrace

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadHeights SiteStrings
open LOppAltZeroEntryTwoContact LOppAltZeroEntryTwoUnshifted

/-- Rotating the old odd transverse period gives the old even first axis. -/
theorem rotated_old_period (v : Word) :
    rotR (vP2 v) = vQ1 (swapW v) := by
  rw [(JointRot.vecs_swapW v).2.2.1]
  apply Prod.ext <;> simp [rotR, vP2, texV2, add_comm]

set_option maxHeartbeats 400000 in
/-- The actual register contact has the reflected odd and even local
coordinates, and belongs to both physical copies. -/
theorem reflected_contact_coordinates (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = false) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    contact - R.off = vP1 u - ((0 : ℤ), (1 : ℤ)) ∧
      contact - Q.off = vQ1 u + vQ2 u - ((0 : ℤ), (1 : ℤ)) ∧
      contact ∈ R.placed ∧ contact ∈ Q.placed := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let R := physicalEntryTwo f v
  let contact := localContact f v + P.off
  have hu : W1Odd u = true := by
    simpa only [hp, Bool.not_false] using ConnectedAltL.W1Odd_snoc_one v
  have hc := standard_entry_contact D f v hg
  change _ ∧ localContact f v - (LOppAltZeroRegister.rowOne f u v).off =
    (if W1Odd u then vQ1 u + vQ2 u - ((0 : ℤ), (1 : ℤ)) else vQ2 u + (1, 0)) ∧ _ at hc
  have heR : contact - R.off = localContact f v - (localEntryTwo f v).off := by
    change localContact f v + CorrectedLQ.offQ w false -
      (CorrectedLQ.offQ w false + q0Off u .p1DMinus) = localContact f v - q0Off u .p1DMinus
    abel
  have heQ : contact - Q.off = localContact f v - (LOppAltZeroRegister.rowOne f u v).off := by
    change localContact f v + CorrectedLQ.offQ w false -
      (q0Off u .q1Plus + CorrectedLQ.offQ w false) = localContact f v - q0Off u .q1Plus
    abel
  refine ⟨?_, ?_, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
  · rw [heR, hc.1]
    change (if W1Odd u then vP1 u - ((0 : ℤ), (1 : ℤ)) else (1, 0)) =
      vP1 u - ((0 : ℤ), (1 : ℤ))
    exact if_pos hu
  · rw [heQ, hc.2.1]
    exact if_pos hu

set_option maxHeartbeats 400000 in
/-- The first and fourth rotated pieces retain the scheduled correction
when the swapped word ends in three. -/
theorem rotated_scheduled_entries (D : JointData) (f : Word → JSlice) (v : Word) :
    let r := swapW v
    let E := regOdo D.S (fun y => (below f r y).tOdd) (fun y => (below f r y).tEven)
      (regsAt r).2 false
    let cp := altQ0Coeff (W1Odd r) .dsQ1Plus
    let cm := altQ0Coeff (W1Odd r) .dsQ1Minus
    let sh := (altShifts (W1Odd r) (vP2 r) (vQ1 r)).2
    (aEP D f r)[0]? = some (stdPiece
      (if decide (r.getLast? = some Digit.three) then (below f r r.dropLast).lEven true true else E)
      (altOff r cp) (altAff r cp)) ∧
    (aEP D f r)[3]? = some (stdPiece
      (if decide (r.getLast? = some Digit.three) then (below f r r.dropLast).lEven false true else E)
      (altOff r cm + sh) (altAff r cm + aP2 r)) := by
  simp [aEP, tileAltEvenPieces]

set_option maxHeartbeats 400000 in
/-- The swapped alternate-even schedule has six pieces after a final two
in the original word, and seven after a final three. -/
theorem rotated_schedule_lengths (D : JointData) (f : Word → JSlice) (v : Word) :
    (v.getLast? = some Digit.two → (aEP D f (swapW v)).length = 6) ∧
      (v.getLast? = some Digit.three → (aEP D f (swapW v)).length = 7) := by
  constructor
  · intro hl
    have hs : (swapW v).getLast? = some Digit.three := by
      rw [JointRot.getLast_swapW, hl]
      rfl
    cases hp : W1Odd (swapW v) <;>
      simp [aEP, tileAltEvenPieces, altTypeOf, altP1Coeff, hs, hp]
  · intro hl
    have hs : (swapW v).getLast? = some Digit.two := by
      rw [JointRot.getLast_swapW, hl]
      rfl
    cases hp : W1Odd (swapW v) <;>
      simp [aEP, tileAltEvenPieces, altTypeOf, altP1Coeff, hs, hp]

set_option maxHeartbeats 400000 in
/-- On one actual scheduled piece, the alternate-even value difference is
the piece-value difference, with no independent reading constants. -/
theorem same_scheduled_piece_increment (D : JointData) (f : Word → JSlice)
    (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (i : ℕ) (p : Piece) (hi : (aEP D f (swapW v))[i]? = some p)
    (x y : Site) (hx : x ∈ p.placed) (hy : y ∈ p.placed) :
    (f (swapW v)).aEven.val y - (f (swapW v)).aEven.val x =
      pieceVal p y - pieceVal p x := by
  let r := swapW v
  have hrlen : r.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by
    simp [r, JointRot.length_swapW]
  have hR : RespectsPieces (f r).aEven (aEP D f r) :=
    ((hg r hrlen).1.2.2.1.2.1 (Standard.nonbase_swap hv)).2.2.2
  have hm : p ∈ aEP D f r := List.mem_of_getElem? hi
  obtain ⟨b, hb⟩ := hR.2 p hm
  have hexc : p.exc = ∅ := LPiecesGeneric.tileAltEven_exc D.S
    (fun z => (below f r z).tOdd) (fun z => (below f r z).tEven)
    (fun z => (below f r z).aOdd) (fun z => (below f r z).aEven)
    (fun z => (below f r z).lEven) r p hm
  have h1 := hb x hx (by rw [hexc]; simp)
  have h2 := hb y hy (by rw [hexc]; simp)
  simp only [pieceVal] at h1 h2 ⊢
  linarith only [h1, h2]

set_option maxHeartbeats 400000 in
/-- Each index of the actual rotated schedule has one reading constant,
uniformly for all sites in that piece. -/
theorem rotated_schedule_normalizations (D : JointData) (f : Word → JSlice)
    (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    ∃ b : ℕ → ℤ, ∀ i p, (aEP D f (swapW v))[i]? = some p →
      ∀ x ∈ p.placed, (f (swapW v)).aEven.val x = pieceVal p x + b i := by
  classical
  let r := swapW v
  have hrlen : r.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by
    simp [r, JointRot.length_swapW]
  have hR : RespectsPieces (f r).aEven (aEP D f r) :=
    ((hg r hrlen).1.2.2.1.2.1 (Standard.nonbase_swap hv)).2.2.2
  have hex : ∀ i : ℕ, ∃ b : ℤ, ∀ p, (aEP D f r)[i]? = some p →
      ∀ x ∈ p.placed, (f r).aEven.val x = pieceVal p x + b := by
    intro i
    cases hi : (aEP D f r)[i]? with
    | none =>
      refine ⟨0, ?_⟩
      intro p hp
      cases hp
    | some p =>
      have hm : p ∈ aEP D f r := List.mem_of_getElem? hi
      obtain ⟨b, hb⟩ := hR.2 p hm
      have hexc : p.exc = ∅ := LPiecesGeneric.tileAltEven_exc D.S
        (fun z => (below f r z).tOdd) (fun z => (below f r z).tEven)
        (fun z => (below f r z).aOdd) (fun z => (below f r z).aEven)
        (fun z => (below f r z).lEven) r p hm
      refine ⟨b, ?_⟩
      intro q hq x hx
      have heq := Option.some.inj hq
      subst q
      have h := hb x hx (by rw [hexc]; simp)
      simpa only [pieceVal] using h
  choose b hb using hex
  exact ⟨b, hb⟩

set_option maxHeartbeats 400000 in
/-- Two supported odd-alternate points separated by the old transverse
period have actual scheduled rotated readings, with their own constants. -/
theorem rotated_pair_readings (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (x : Site) (hx : x ∈ (f v).aOdd.dom) (hxY : x + vP2 v ∈ (f v).aOdd.dom) :
    let r := swapW v
    let cf := (altCf v true).1
    let gamma := (altCf v true).2
    let x0 := rotR (x - cf)
    let x1 := x0 + vQ1 r
    ∃ (i0 i1 : ℕ) (p0 p1 : Piece) (b0 b1 : ℤ),
      (aEP D f r)[i0]? = some p0 ∧ (aEP D f r)[i1]? = some p1 ∧
      x0 ∈ p0.placed ∧ x1 ∈ p1.placed ∧
      (∀ y ∈ p0.placed, (f r).aEven.val y = pieceVal p0 y + b0) ∧
      (∀ y ∈ p1.placed, (f r).aEven.val y = pieceVal p1 y + b1) ∧
      (f v).aOdd.val (x + vP2 v) - (f v).aOdd.val x =
        pieceVal p1 x1 + b1 - pieceVal p0 x0 - b0 +
          h0 x1 - h0 x0 - dotS gamma x1 + dotS gamma x0 := by
  let w := (v ++ [Digit.one]) ++ [Digit.three]
  let r := swapW v
  let cf := (altCf v true).1
  let gamma := (altCf v true).2
  let x0 := rotR (x - cf)
  let x1 := x0 + vQ1 r
  have hvlen : v.length < w.length := by simp [w]
  have hrlen : r.length < w.length := by simpa [r, JointRot.length_swapW] using hvlen
  have hb : ¬ IsBase r := Standard.nonbase_swap hv
  have hback0 : mulI x0 + cf = x := by
    apply Prod.ext <;> simp [x0, rotR, mulI]
  have hbackY : mulI (vQ1 r) = vP2 v := by
    rw [← rotated_old_period v]
    apply Prod.ext <;> simp [mulI, rotR]
  have hback1 : mulI x1 + cf = x + vP2 v := by
    have he : mulI x1 = mulI x0 + mulI (vQ1 r) := by
      apply Prod.ext <;> simp [x1, mulI, add_comm]
    rw [he, hbackY]
    rw [← hback0]
    abel
  have hdomO : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := (hg v hvlen).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hdo, _⟩ := tile
    exact hdo.trans (hB v).1
  have hdomE : (f r).aEven.dom = altEvenT r := by
    obtain ⟨_, _, tile, _⟩ := (hg r hrlen).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hde⟩ := tile
    exact hde.trans (hB r).2
  have hx0 : x0 ∈ (f r).aEven.dom := by
    rw [hdomE]
    apply ((CorrectedCellRotation.alt_odd v) x0).2
    rw [hback0, ← hdomO]
    exact hx
  have hx1 : x1 ∈ (f r).aEven.dom := by
    rw [hdomE]
    apply ((CorrectedCellRotation.alt_odd v) x1).2
    rw [hback1, ← hdomO]
    exact hxY
  have hR : RespectsPieces (f r).aEven (aEP D f r) :=
    ((hg r hrlen).1.2.2.1.2.1 hb).2.2.2
  have hu0 : x0 ∈ pieceUnion (aEP D f r) := by rw [← hR.1]; exact hx0
  have hu1 : x1 ∈ pieceUnion (aEP D f r) := by rw [← hR.1]; exact hx1
  obtain ⟨p0, hp0, hxp0⟩ := JointGlue.mem_pieceUnion.mp hu0
  obtain ⟨p1, hp1, hxp1⟩ := JointGlue.mem_pieceUnion.mp hu1
  obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.mp hp0
  obtain ⟨i1, hi1⟩ := List.mem_iff_getElem?.mp hp1
  obtain ⟨b0, hb0⟩ := hR.2 p0 hp0
  obtain ⟨b1, hb1⟩ := hR.2 p1 hp1
  have hexc0 : p0.exc = ∅ := LPiecesGeneric.tileAltEven_exc D.S
    (fun y => (below f r y).tOdd) (fun y => (below f r y).tEven)
    (fun y => (below f r y).aOdd) (fun y => (below f r y).aEven)
    (fun y => (below f r y).lEven) r p0 hp0
  have hexc1 : p1.exc = ∅ := LPiecesGeneric.tileAltEven_exc D.S
    (fun y => (below f r y).tOdd) (fun y => (below f r y).tEven)
    (fun y => (below f r y).aOdd) (fun y => (below f r y).aEven)
    (fun y => (below f r y).lEven) r p1 hp1
  have hread0 : ∀ y ∈ p0.placed, (f r).aEven.val y = pieceVal p0 y + b0 := by
    intro y hy
    have h := hb0 y hy (by rw [hexc0]; simp)
    simpa only [pieceVal] using h
  have hread1 : ∀ y ∈ p1.placed, (f r).aEven.val y = pieceVal p1 y + b1 := by
    intro y hy
    have h := hb1 y hy (by rw [hexc1]; simp)
    simpa only [pieceVal] using h
  have sl (k : Word) (hk : k.length < w.length) :=
    JointRot.family_slopes D f k.length (fun l hl => (hg l (lt_of_le_of_lt hl hk)).1)
      (JointRot.baseSlopes_paper D hS hA) k le_rfl
  have hrot := JointRot.rawRot_of_altRotation_slopes (f v).aOdd (f r).aEven
    cf gamma (hg v hvlen).2.2.2.1.2.2.1 (sl v hvlen).2.2.1 (sl r hrlen).2.2.2
  obtain ⟨c, hc⟩ := hrot
  have h0 := (hc x0 hx0).2
  have h1 := (hc x1 hx1).2
  rw [hback0] at h0
  rw [hback1] at h1
  refine ⟨i0, i1, p0, p1, b0, b1, hi0, hi1, hxp0, hxp1, hread0, hread1, ?_⟩
  linarith only [h0, h1, hread0 x0 hxp0, hread1 x1 hxp1]

set_option maxHeartbeats 400000 in
/-- In the reflected phase, every overlap has a supported reversed-string
trace and two actual rotated scheduled readings for its remaining scalar. -/
theorem normalized_reflected_scheduled_scalar (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = false) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      ∃ C K bQ bH d : ℤ,
        K = C + (pieceVal Q contact - pieceVal R contact) + bQ - bH ∧
        (∀ z ∈ Q.placed, pieceVal P z = pieceVal Q z + bQ) ∧
        (∀ z ∈ (H 1).placed, pieceVal L z = pieceVal (H 1) z + bH) ∧
        (∀ z ∈ Q.placed,
          (z ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            z ∈ (H 0).placed ∨ z ∈ (H 1).placed) → pieceVal L z - pieceVal P z = C) ∧
        (∀ y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
          y + altOffsetS v ∈ (f v).aOdd.dom ∧ y ∈ (f v).tOdd.dom ∧
          (f v).aOdd.val (y + altOffsetS v) = (f v).tOdd.val y +
            (if W1Odd v then dotS (aP2 v) y else 0) + d) ∧
        ∃ bRot : ℕ → ℤ,
        (∀ i p, (aEP D f (swapW v))[i]? = some p →
          ∀ x ∈ p.placed, (f (swapW v)).aEven.val x = pieceVal p x + bRot i) ∧
        (∀ z ∈ (H 1).placed, z ∈ R.placed →
          let s := z - R.off - vP1 u
          let r := swapW v
          let x0 := rotR (s - (altCf v true).1)
          let x1 := x0 + vQ1 r
          s ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0) ∧
            s ∈ (f v).aOdd.dom ∧ s + vP2 v ∈ (f v).aOdd.dom ∧
            ∃ (i0 i1 : ℕ) (p0 p1 : Piece),
              (aEP D f r)[i0]? = some p0 ∧ (aEP D f r)[i1]? = some p1 ∧
              x0 ∈ p0.placed ∧ x1 ∈ p1.placed ∧
              (pieceVal L z - pieceVal P z = C ↔
                pieceVal p1 x1 + bRot i1 - pieceVal p0 x0 - bRot i0 + h0 x1 - h0 x0 -
                  dotS (altCf v true).2 x1 + dotS (altCf v true).2 x0 -
                    dotS (aP2 v) z = K - d)) := by
  let u := v ++ [Digit.one]
  let R := physicalEntryTwo f v
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, d,
    hK, hQ, hH, hC, hleft, hscalar⟩ :=
      normalized_left_string_scalar D hS hA hB hAnc hlS f v hv hg
  obtain ⟨bRot, hRot⟩ := rotated_schedule_normalizations D f v hv hg
  refine ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, d,
    hK, hQ, hH, hC, hleft, bRot, hRot, ?_⟩
  intro z hzH hzR
  let s := z - R.off - vP1 u
  have hp' : (phase v == 1) = false := hp
  have hshift : altOffsetS v = 0 := by simp [altOffsetS, hp']
  have h := hscalar z hzH hzR
  simp only [hp, Bool.false_eq_true, if_false, hshift, add_zero] at h
  obtain ⟨i0, i1, p0, p1, b0, b1, hi0, hi1, hm0, hm1, hr0, hr1, hdiff⟩ :=
    rotated_pair_readings D hS hA hB f v hv hg s h.2.1 h.2.2.1
  have hb0 : b0 = bRot i0 := by
    linarith [hr0 _ hm0, hRot i0 p0 hi0 _ hm0]
  have hb1 : b1 = bRot i1 := by
    linarith [hr1 _ hm1, hRot i1 p1 hi1 _ hm1]
  refine ⟨h.1, h.2.1, h.2.2.1, i0, i1, p0, p1, hi0, hi1, hm0, hm1, ?_⟩
  rw [← hb0, ← hb1]
  rw [← hdiff]
  exact h.2.2.2

end FLatticePaper.Tiles.LOppAltZeroEntryTwoReflectedTrace
