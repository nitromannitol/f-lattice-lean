import FLatticePaper.Tiles.LOppAltZeroOneEmptyContact
import FLatticePaper.Tiles.CorrectedBaseHeads
import FLatticePaper.Tiles.SwapBaseTiles

/-! # The contact readings after the empty base

The added head and the two selected standard copies read the empty-base
odometers with their physical offsets and affine factors.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneEmptyReadings

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadColumn CorrectedHeadHeights

set_option maxHeartbeats 400000 in
/-- The three selected pieces read the empty-base values in physical
coordinates. -/
theorem actual_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice)
    (hg : GoodBelow D f ([Digit.one, Digit.three] : Word).length) :
    let u : Word := [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f []).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    let R := stdPiece (f []).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
    (∀ z ∈ H.placed, pieceVal H z = paperNearStairAltValue 3 (z - (5, 9) + (0, 1)) + dotS (2, -4) z) ∧
      (∀ z ∈ Q.placed, pieceVal Q z = paperStairValue 3 (z - (3, 5)) + dotS (1, -2) z) ∧
      (∀ z ∈ R.placed, pieceVal R z = paperNearStairValue 3 (z - (0, 8) + (0, 1)) + dotS (2, -5) z) := by
  let v : Word := []
  let u : Word := [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
  have hv : v.length < w.length := by simp [v, u, w]
  have hb : IsBase v := Or.inl rfl
  have hPB := SwapBaseTiles.base_tiles_paper D hS f w.length hg v hv hb
  have hAB : PaperAltBaseCond v (f v).aOdd (f v).aEven :=
    ConnectedL.base_alt_cond D hA f v (hg v hv).1 hb
  have hstd := hPB.1 rfl
  have halt := hAB.1 rfl
  have hf := LOppAltZeroOneEmptyFrame.positions D f 0
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    H.off = ((5, 9) : Site) ∧ _ ∧ P.off + q0Off u .q1Plus = ((3, 5) : Site) ∧
    P.off + q0Off u .p1DMinus = ((0, 8) : Site) at hf
  obtain ⟨hphase, _, _, _, _, _, _, _, _, hHoff, _, hQoff, hRoff⟩ := hf
  change W1Odd u = true at hphase
  have hQoff' : Q.off = ((3, 5) : Site) := by
    change q0Off u .q1Plus + P.off = _
    rw [add_comm, hQoff]
  have hRoff' : R.off = ((0, 8) : Site) := by
    change q0Off u .p1DMinus + P.off = _
    rw [add_comm, hRoff]
  have haff := LOppAltZeroOneEmptyFrame.odd_overlap_affines D f 0
  change H.aff = ((2, -4) : Site) ∧ R.aff = ((2, -5) : Site) at haff
  have hphaseW : W1Odd w = true := by
    simpa only [w, ConnectedAltL.W1Odd_snoc_three] using hphase
  have hpw : (parentsAt w).odd = ⟨1, 2⟩ := by
    change (parentsAt ([Digit.one, Digit.three] : Word)).odd = ⟨1, 2⟩
    decide
  have hqaff : q0Aff u .q1Plus = 0 := by
    simp [q0Aff, hphase, pairAffine, offsetA]
  have hpaff : CorrectedLQ.affQ w false =
      (((parentsAt w).odd.num, -(parentsAt w).odd.den) : Site) := by
    simp [CorrectedLQ.affQ, hphaseW, altAff, altQ0Coeff, coeffAffine]
  have hQaff : Q.aff = ((1, -2) : Site) := by
    change q0Aff u .q1Plus + CorrectedLQ.affQ w false = _
    rw [hqaff, zero_add, hpaff, hpw]
  have hstrip : stripTrailing Digit.three u = u := by decide
  have hreg : regsAt u = (some v, some v) := by simpa [u, v] using ConnectedAltL.regs_snoc_one v
  have hodo : H.odo = (f v).aOdd := by
    change regOdo D.S (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven)
      (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [hstrip, hreg]
    exact congrArg JSlice.aOdd (JointRot.below_of_lt f u v (by simp [u, v]))
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hm : z - H.off ∈ (f v).aOdd.dom := by
      have h := JointRot.mem_placed.mp hz
      rwa [hodo] at h
    have hv := halt.2.1 _ hm
    change H.odo.val (z - H.off) + dotS H.aff z = _
    rw [hodo, hv, hHoff, haff.1]
  · intro z hz
    have hm : z - Q.off ∈ (f v).tEven.dom := JointRot.mem_placed.mp hz
    have hv := hstd.2.2.2 _ hm
    change (f v).tEven.val (z - Q.off) + dotS Q.aff z = _
    rw [hv, hQoff', hQaff]
  · intro z hz
    have hm : z - R.off ∈ (f v).tOdd.dom := JointRot.mem_placed.mp hz
    have hv := hstd.2.1 _ hm
    change (f v).tOdd.val (z - R.off) + dotS R.aff z = _
    rw [hv, hRoff', haff.2]

set_option maxHeartbeats 400000 in
/-- The two calibration differences and the odd-overlap difference have
the stated physical values. -/
theorem contact_differences (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ([Digit.one, Digit.three] : Word).length) :
    let u : Word := [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f []).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    let R := stdPiece (f []).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
    pieceVal H (5, 9) - pieceVal Q (5, 9) = -8 ∧
      pieceVal Q (2, 8) - pieceVal R (2, 8) = 17 ∧
      pieceVal H (4, 12) - pieceVal R (4, 12) = 9 := by
  let u : Word := [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f []).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  let R := stdPiece (f []).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
  obtain ⟨_, hh, hqh, _, hqq, hrq, _⟩ :=
    LOppAltZeroOneEmptyContact.calibration_placements D hS hB f hg
  obtain ⟨hhr, hrr⟩ := LOppAltZeroOneEmptyContact.odd_contact_placements D hS hB f hg
  obtain ⟨hH, hQ, hR⟩ := actual_values D hS hA f hg
  change ((5, 9) : Site) ∈ H.placed at hh
  change ((5, 9) : Site) ∈ Q.placed at hqh
  change ((2, 8) : Site) ∈ Q.placed at hqq
  change ((2, 8) : Site) ∈ R.placed at hrq
  change ((4, 12) : Site) ∈ H.placed at hhr
  change ((4, 12) : Site) ∈ R.placed at hrr
  change ∀ z ∈ H.placed, pieceVal H z =
    paperNearStairAltValue 3 (z - (5, 9) + (0, 1)) + dotS (2, -4) z at hH
  change ∀ z ∈ Q.placed, pieceVal Q z =
    paperStairValue 3 (z - (3, 5)) + dotS (1, -2) z at hQ
  change ∀ z ∈ R.placed, pieceVal R z =
    paperNearStairValue 3 (z - (0, 8) + (0, 1)) + dotS (2, -5) z at hR
  have hHh : pieceVal H (5, 9) = -26 := by
    calc
      _ = paperNearStairAltValue 3 ((5, 9) - (5, 9) + (0, 1)) + dotS (2, -4) (5, 9) := hH (5, 9) hh
      _ = -26 := by norm_num [Prod.mk_sub_mk, Prod.mk_add_mk, dotS, EvenPlusPairs.nsav_eq]
  have hQh : pieceVal Q (5, 9) = -18 := by
    calc
      _ = paperStairValue 3 ((5, 9) - (3, 5)) + dotS (1, -2) (5, 9) := hQ (5, 9) hqh
      _ = -18 := by norm_num [Prod.mk_sub_mk, dotS, paperStairValue]
  have hQq : pieceVal Q (2, 8) = -19 := by
    calc
      _ = paperStairValue 3 ((2, 8) - (3, 5)) + dotS (1, -2) (2, 8) := hQ (2, 8) hqq
      _ = -19 := by norm_num [Prod.mk_sub_mk, dotS, paperStairValue]
  have hRq : pieceVal R (2, 8) = -36 := by
    calc
      _ = paperNearStairValue 3 ((2, 8) - (0, 8) + (0, 1)) + dotS (2, -5) (2, 8) := hR (2, 8) hrq
      _ = -36 := by norm_num [Prod.mk_sub_mk, Prod.mk_add_mk, dotS, EvenPlusPairs.nsv_eq]
  have hHr : pieceVal H (4, 12) = -45 := by
    calc
      _ = paperNearStairAltValue 3 ((4, 12) - (5, 9) + (0, 1)) + dotS (2, -4) (4, 12) := hH (4, 12) hhr
      _ = -45 := by norm_num [Prod.mk_sub_mk, Prod.mk_add_mk, dotS, EvenPlusPairs.nsav_eq]
  have hRr : pieceVal R (4, 12) = -54 := by
    calc
      _ = paperNearStairValue 3 ((4, 12) - (0, 8) + (0, 1)) + dotS (2, -5) (4, 12) := hR (4, 12) hrr
      _ = -54 := by norm_num [Prod.mk_sub_mk, Prod.mk_add_mk, dotS, EvenPlusPairs.nsv_eq]
  change pieceVal H (5, 9) - pieceVal Q (5, 9) = -8 ∧
    pieceVal Q (2, 8) - pieceVal R (2, 8) = 17 ∧
    pieceVal H (4, 12) - pieceVal R (4, 12) = 9
  exact ⟨by linarith only [hHh, hQh], by linarith only [hQq, hRq],
    by linarith only [hHr, hRr]⟩

end FLatticePaper.Tiles.LOppAltZeroOneEmptyReadings
