import FLatticePaper.Tiles.LOppAltZeroOneEmptyReadings

/-! # The positive opposite pair after the empty base and one

The short and added-head overlaps have the same physical reading constant
at their two register-copy contacts.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneEmptyPositive

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly TileCompatInputs LCorrecProps CorrectedHeadColumn CorrectedHeadHeights

set_option maxHeartbeats 400000 in
/-- The positive elongated correction and opposite tile have one value
difference on their entire overlap. -/
theorem positive_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ([Digit.one, Digit.three] : Word).length) :
    let u : Word := [Digit.one]
    let w := u ++ [Digit.three]
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    ∃ c : ℤ, ∀ z ∈ L.placed, z ∈ P.placed → pieceVal L z - pieceVal P z = c := by
  let v : Word := []
  let u : Word := [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
  have hu : u.length < w.length := by simp [u, w]
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u, v]⟩
  have hstrip : stripTrailing Digit.three u = u := by decide
  have hcount : trailingCount Digit.three u = 0 := by decide
  have hnb : ¬ IsBase u := by
    rintro (h | h | h)
    · simp [u] at h
    · have he := h Digit.one (by simp [u]); cases he
    · have he := h Digit.one (by simp [u]); cases he
  have hpre : ¬ IsBase (stripTrailing Digit.three u) := by rwa [hstrip]
  have hi : 1 < 2 * (trailingCount Digit.three u + 1) - if true then 0 else 1 := by simp [hcount]
  obtain ⟨b, hb⟩ := CorrectedBaseHeads.on_head D f u true true 1 hdef hpre (hg u hu).1 hi
  obtain ⟨c, hc⟩ := LOppAltZeroOneEmptyRow.selected_even_comparison D hS hA hB f hg
  obtain ⟨kQ, hQ⟩ := LOppAltZeroOneEmptyContact.row_copy_reading D f hg
  obtain ⟨kR, hR⟩ := LOppAltZeroOneEmptyContact.odd_copy_reading D f hg
  obtain ⟨_, hh, hqh, hph, hqq, hrq, _⟩ :=
    LOppAltZeroOneEmptyContact.calibration_placements D hS hB f hg
  have hvals := LOppAltZeroOneEmptyReadings.contact_differences D hS hA hB f hg
  have hshort := hc (5, 9) hqh hph (Or.inr (Or.inr hh))
  have hhead := hb (5, 9) hh
  have hQh := (hQ (5, 9) hqh).2
  have hQq := (hQ (2, 8) hqq).2
  have hRq := (hR (2, 8) hrq).2
  change pieceVal H (5, 9) - pieceVal Q (5, 9) = -8 ∧
    pieceVal Q (2, 8) - pieceVal R (2, 8) = 17 ∧
    pieceVal H (4, 12) - pieceVal R (4, 12) = 9 at hvals
  change pieceVal (outer f u true true) (5, 9) - pieceVal P (5, 9) = c at hshort
  change pieceVal (outer f u true true) (5, 9) = pieceVal H (5, 9) + b at hhead
  change pieceVal P (5, 9) = pieceVal Q (5, 9) + kQ at hQh
  change pieceVal P (2, 8) = pieceVal Q (2, 8) + kQ at hQq
  change pieceVal P (2, 8) = pieceVal R (2, 8) + kR at hRq
  have htie : c = 9 + b - kR := by
    linarith only [hshort, hhead, hQh, hQq, hRq, hvals.1, hvals.2.1]
  refine ⟨c, ?_⟩
  intro z hzL hzP
  rcases LOppAltZeroOneEmptyCover.actual_overlap_cover D hS hB f hg z hzL hzP with
    ⟨hzQ, hzShort⟩ | ⟨hzR, hzH⟩
  · exact hc z hzQ hzP hzShort
  · have hz := LOppAltZeroOneEmptyRow.added_odd_contact D hS hB f hg z hzH hzR
    subst z
    have hL := hb (4, 12) hzH
    have hP := (hR (4, 12) hzR).2
    change pieceVal (outer f u true true) (4, 12) = pieceVal H (4, 12) + b at hL
    change pieceVal P (4, 12) = pieceVal R (4, 12) + kR at hP
    change pieceVal (outer f u true true) (4, 12) - pieceVal P (4, 12) = c
    linarith only [hL, hP, hvals.2.2, htie]

set_option maxHeartbeats 400000 in
/-- The positive alternate opposite pair after the empty base and one. -/
theorem positive_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ([Digit.one, Digit.three] : Word).length) :
    PairCompat (aEP D f [Digit.one, Digit.three]) 0 2 := by
  have hentries := LOppAltZeroOneEmptyFrame.positive_entries D f 0
  change (aEP D f [Digit.one, Digit.three])[0]? = some (outer f [Digit.one] true true) ∧
    (aEP D f [Digit.one, Digit.three])[2]? =
      some (stdPiece (f [Digit.one]).tEven (CorrectedLQ.offQ [Digit.one, Digit.three] false)
        (CorrectedLQ.affQ [Digit.one, Digit.three] false)) at hentries
  obtain ⟨c, hc⟩ := positive_comparison D hS hA hB f hg
  intro P Q hP hQ
  rw [hentries.1, Option.some.injEq] at hP
  rw [hentries.2, Option.some.injEq] at hQ
  subst P Q
  refine ⟨c, ?_⟩
  intro z hzL hzP _ _
  exact hc z hzL hzP

end FLatticePaper.Tiles.LOppAltZeroOneEmptyPositive
