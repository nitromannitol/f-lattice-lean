import FLatticePaper.Tiles.LOppAltZeroOneThreesContact
import FLatticePaper.Tiles.CorrectedBaseHeads
import FLatticePaper.Tiles.SwapBaseTiles

/-! # Physical readings after threes and one

The actual head and register-copy readings use the base values and the
affine factors in the common physical frame.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneThreesReadings

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadColumn CorrectedHeadHeights

set_option maxHeartbeats 400000 in
/-- The four actual pieces read the base values in the indicated charts. -/
theorem actual_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let H := head D f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
    (∀ z ∈ (H 0).placed, pieceVal (H 0) z =
      paperLadderAltValue d (z - (2 * d + 2, d + 4) - (1, 1)) + dotS (1, -d) z) ∧
    (∀ z ∈ (H 1).placed, pieceVal (H 1) z =
      paperLadderAltValue d (z - (d + 3, 2 * d + 5) - (1, 1)) + dotS (2, -2 * d) z) ∧
    (∀ z ∈ Q.placed, pieceVal Q z =
      paperStairValue (d + 1) (z - (d + 1, d + 3)) + dotS (1, -d) z) ∧
    (∀ z ∈ R.placed, pieceVal R z =
      paperLadderValue d (z - (2 - d, 2 * d + 4)) + dotS (2, -2 * d - 1) z) := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let H := head D f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
  have hv : v.length < w.length := by simp [v, u, w]
  have hbase : IsBase v := AltRotStep.isBase_replicate_three (m + 1)
  have hPB := SwapBaseTiles.base_tiles_paper D hS f w.length hg v hv hbase
  have hAB : PaperAltBaseCond v (f v).aOdd (f v).aEven :=
    ConnectedL.base_alt_cond D hA f v (hg v hv).1 hbase
  have hstd := hPB.2.1 (m + 1) (by omega) rfl
  have halt := hAB.2.1 (m + 1) (by omega) rfl
  have hframe := LOppAltZeroOneThreesFrame.positions D f m
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    (H 0).off = ((2 * d + 2, d + 4) : Site) ∧
    (H 1).off = ((d + 3, 2 * d + 5) : Site) ∧ _ ∧
    P.off + q0Off u .q1Plus = ((d + 1, d + 3) : Site) ∧
    P.off + q0Off u .p1DMinus = ((2 - d, 2 * d + 4) : Site) at hframe
  obtain ⟨_, _, _, _, _, _, _, _, hH0, hH1, _, hQoff, hRoff⟩ := hframe
  have hQoff' : Q.off = ((d + 1, d + 3) : Site) := by
    change q0Off u .q1Plus + P.off = _
    rw [add_comm, hQoff]
  have hRoff' : R.off = ((2 - d, 2 * d + 4) : Site) := by
    change q0Off u .p1DMinus + P.off = _
    rw [add_comm, hRoff]
  have haff := LOppAltZeroOneThreesFrame.overlap_affines D f m
  change (H 0).aff = ((1, -d) : Site) ∧ (H 1).aff = ((2, -2 * d) : Site) ∧
    Q.aff = ((1, -d) : Site) ∧ R.aff = ((2, -2 * d - 1) : Site) at haff
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hodo (i : ℕ) : (H i).odo = (f v).aOdd := by
    change regOdo D.S _ _ (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [hstrip, hreg]
    exact congrArg JSlice.aOdd (JointRot.below_of_lt f u v (by simp [u]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hm : z - (H 0).off ∈ (f v).aOdd.dom := by
      have h := JointRot.mem_placed.mp hz
      rwa [hodo] at h
    have hv := halt.2.1 _ hm
    change (H 0).odo.val (z - (H 0).off) + dotS (H 0).aff z = _
    rw [hodo, hv, hH0, haff.1]
  · intro z hz
    have hm : z - (H 1).off ∈ (f v).aOdd.dom := by
      have h := JointRot.mem_placed.mp hz
      rwa [hodo] at h
    have hv := halt.2.1 _ hm
    change (H 1).odo.val (z - (H 1).off) + dotS (H 1).aff z = _
    rw [hodo, hv, hH1, haff.2.1]
  · intro z hz
    have hm : z - Q.off ∈ (f v).tEven.dom := JointRot.mem_placed.mp hz
    have hv := hstd.2.2.2 _ hm
    have he : 2 * ((m + 1 : ℕ) : ℤ) + 3 = d + 1 := by dsimp [d]; ring
    rw [he] at hv
    change (f v).tEven.val (z - Q.off) + dotS Q.aff z = _
    rw [hv, hQoff', haff.2.2.1]
  · intro z hz
    have hm : z - R.off ∈ (f v).tOdd.dom := JointRot.mem_placed.mp hz
    have hv := hstd.2.1 _ hm
    change (f v).tOdd.val (z - R.off) + dotS R.aff z = _
    rw [hv, hRoff', haff.2.2.2]

set_option maxHeartbeats 400000 in
/-- The physical increments tie the short contact to the added head and
the added head to the selected odd copy. -/
theorem contact_increments (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let zS : Site := (d + 4, 2 * d + 3)
    let zC : Site := (d + 4, 2 * d + 5)
    let zH : Site := (d + 3, 2 * d + 5)
    let zQ : Site := (d + 2, 2 * d + 5)
    let H := head D f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
    pieceVal (H 0) zC - pieceVal (H 0) zS = -4 * d + 1 ∧
      pieceVal (H 1) zH - pieceVal (H 1) zC = -2 ∧
      pieceVal Q zS - pieceVal Q zH = 4 * d + 1 ∧
      (pieceVal (H 1) zH - pieceVal Q zH) +
        (pieceVal Q zQ - pieceVal R zQ) = 2 * d + 5 := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let zS : Site := (d + 4, 2 * d + 3)
  let zC : Site := (d + 4, 2 * d + 5)
  let zH : Site := (d + 3, 2 * d + 5)
  let zQ : Site := (d + 2, 2 * d + 5)
  let H := head D f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
  have hd : 4 ≤ d := by dsimp [d]; omega
  obtain ⟨hs0, hsQ, _, hc0, hc1, hh1, hhQ, _, hqQ, hqR, _⟩ :=
    LOppAltZeroOneThreesContact.contact_placements D hS hB f m hg
  obtain ⟨h0, h1, hQ, hR⟩ := actual_values D hS hA f m hg
  have h0S : pieceVal (H 0) zS =
      paperLadderAltValue d (zS - (2 * d + 2, d + 4) - (1, 1)) + dotS (1, -d) zS :=
    h0 zS hs0
  have h0C : pieceVal (H 0) zC =
      paperLadderAltValue d (zC - (2 * d + 2, d + 4) - (1, 1)) + dotS (1, -d) zC :=
    h0 zC hc0
  have h1C : pieceVal (H 1) zC =
      paperLadderAltValue d (zC - (d + 3, 2 * d + 5) - (1, 1)) + dotS (2, -2 * d) zC :=
    h1 zC hc1
  have h1H : pieceVal (H 1) zH =
      paperLadderAltValue d (zH - (d + 3, 2 * d + 5) - (1, 1)) + dotS (2, -2 * d) zH :=
    h1 zH hh1
  have hQS : pieceVal Q zS =
      paperStairValue (d + 1) (zS - (d + 1, d + 3)) + dotS (1, -d) zS := hQ zS hsQ
  have hQH : pieceVal Q zH =
      paperStairValue (d + 1) (zH - (d + 1, d + 3)) + dotS (1, -d) zH := hQ zH hhQ
  have hQQ : pieceVal Q zQ =
      paperStairValue (d + 1) (zQ - (d + 1, d + 3)) + dotS (1, -d) zQ := hQ zQ hqQ
  have hRQ : pieceVal R zQ =
      paperLadderValue d (zQ - (2 - d, 2 * d + 4)) + dotS (2, -2 * d - 1) zQ := hR zQ hqR
  have e0S : zS - ((2 * d + 2, d + 4) : Site) - (1, 1) = (1 - d, d - 2) := by
    apply Prod.ext <;> simp [zS] <;> ring
  have e0C : zC - ((2 * d + 2, d + 4) : Site) - (1, 1) = (1 - d, d) := by
    apply Prod.ext <;> simp [zC] <;> ring
  have e1C : zC - ((d + 3, 2 * d + 5) : Site) - (1, 1) = (0, -1) := by
    apply Prod.ext <;> simp [zC]
  have e1H : zH - ((d + 3, 2 * d + 5) : Site) - (1, 1) = (-1, -1) := by
    apply Prod.ext <;> simp [zH]
  have eQS : zS - ((d + 1, d + 3) : Site) = (3, d) := by
    apply Prod.ext <;> first | (simp [zS]; ring) | simp [zS]
  have eQH : zH - ((d + 1, d + 3) : Site) = (2, d + 2) := by
    apply Prod.ext <;> first | (simp [zH]; ring) | simp [zH]
  have eQQ : zQ - ((d + 1, d + 3) : Site) = (1, d + 2) := by
    apply Prod.ext <;> first | (simp [zQ]; ring) | simp [zQ]
  have eRQ : zQ - ((2 - d, 2 * d + 4) : Site) = (2 * d, 1) := by
    apply Prod.ext <;> first | (simp [zQ]; ring) | simp [zQ]
  rw [e0S] at h0S
  rw [e0C] at h0C
  rw [e1C] at h1C
  rw [e1H] at h1H
  rw [eQS] at hQS
  rw [eQH] at hQH
  rw [eQQ] at hQQ
  rw [eRQ] at hRQ
  have hfirst := LOppAltZeroOneThreesValues.first_head_increment d hd
  have hadd := LOppAltZeroOneThreesValues.added_contact_values d hd
  have heven := LOppAltZeroOneThreesValues.even_contact_increment d hd
  have hadj := LOppAltZeroOneThreesValues.even_adjacent_values d hd
  have hodd := LOppAltZeroOneThreesValues.odd_contact_value d hd
  have ha0 : dotS (1, -d) zC - dotS (1, -d) zS = -2 * d := by
    simp [dotS, zC, zS]
    ring
  have ha1 : dotS (2, -2 * d) zH - dotS (2, -2 * d) zC = -2 := by
    simp [dotS, zH, zC]
    ring
  have haQ : dotS (1, -d) zS - dotS (1, -d) zH = 2 * d + 1 := by
    simp [dotS, zS, zH]
    ring
  have haQR : dotS (2, -2 * d) zH - dotS (1, -d) zH +
      (dotS (1, -d) zQ - dotS (2, -2 * d - 1) zQ) = 2 * d + 6 := by
    simp [dotS, zH, zQ]
    ring
  change pieceVal (H 0) zC - pieceVal (H 0) zS = -4 * d + 1 ∧
    pieceVal (H 1) zH - pieceVal (H 1) zC = -2 ∧
    pieceVal Q zS - pieceVal Q zH = 4 * d + 1 ∧
    (pieceVal (H 1) zH - pieceVal Q zH) +
      (pieceVal Q zQ - pieceVal R zQ) = 2 * d + 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [h0S, h0C, hfirst, ha0]
  · linarith only [h1C, h1H, hadd.1, hadd.2, ha1]
  · linarith only [hQS, hQH, heven, haQ]
  · linarith only [h1H, hQH, hQQ, hRQ, hadd.1, hadj, hodd, haQR]

set_option maxHeartbeats 400000 in
/-- The actual added head and selected odd register copy differ by the
same constant on their whole overlap. -/
theorem added_odd_difference (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
    ∀ z ∈ H.placed, z ∈ R.placed → pieceVal H z - pieceVal R z = 2 * d + 5 := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let H := head D f u true true 1
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
  have hd : 4 ≤ d := by dsimp [d]; omega
  have hv : v.length < w.length := by simp [v, u, w]
  have hJ := (hg v hv).1
  have hOdd : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v hJ).1, hS]
    rfl
  have hAlt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := hJ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hframe := LOppAltZeroOneThreesFrame.positions D f m
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    H.off = ((d + 3, 2 * d + 5) : Site) ∧ _ ∧ _ ∧
    P.off + q0Off u .p1DMinus = ((2 - d, 2 * d + 4) : Site) at hframe
  obtain ⟨_, _, _, _, _, _, _, _, _, hHoff, _, _, hRoff⟩ := hframe
  have hRoff' : R.off = ((2 - d, 2 * d + 4) : Site) := by
    change q0Off u .p1DMinus + P.off = _
    rw [add_comm, hRoff]
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hodo : H.odo = (f v).aOdd := by
    change regOdo D.S _ _ (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [hstrip, hreg]
    exact congrArg JSlice.aOdd (JointRot.below_of_lt f u v (by simp [u]))
  change ∀ z ∈ H.placed, z ∈ R.placed → pieceVal H z - pieceVal R z = 2 * d + 5
  intro z hzH hzR
  have hHchart : LOppAltZeroOneThreesChart.headChart d (z - (d + 3, 2 * d + 5)) := by
    apply (LOppAltZeroOneThreesDomains.base_domains m _).2.2.mp
    have h := JointRot.mem_placed.mp hzH
    rwa [hodo, hHoff, hAlt] at h
  have hRchart : LOppAltZeroOneThreesChart.oddChart d (z - (2 - d, 2 * d + 4)) := by
    apply (LOppAltZeroOneThreesDomains.base_domains m _).1.mp
    have h := JointRot.mem_placed.mp hzR
    change z - R.off ∈ (f v).tOdd.dom at h
    rwa [hRoff', hOdd] at h
  have hseg := LOppAltZeroOneThreesChart.added_odd_segment d hd z hHchart hRchart
  let t : ℤ := d + 3 - z.1
  have ht : 1 ≤ t := by dsimp [t]; omega
  have ht' : t ≤ d - 2 := by dsimp [t]; omega
  have eH : z - ((d + 3, 2 * d + 5) : Site) - (1, 1) = (-t - 1, t) := by
    apply Prod.ext <;> first | (simp [t]; omega) | simp [t]
  have eR : z - ((2 - d, 2 * d + 4) : Site) = (2 * d + 1 - t, t + 2) := by
    apply Prod.ext <;> simp [t] <;> omega
  obtain ⟨_, hH, _, hR⟩ := actual_values D hS hA f m hg
  have h1 := hH z hzH
  have h2 := hR z hzR
  rw [eH] at h1
  rw [eR] at h2
  have hs := LOppAltZeroOneThreesValues.segment_with_affine d t z.1 z.2 hd ht ht'
    (by dsimp [t]; omega) hseg.1
  simp only [dotS] at h1 h2
  nlinarith [h1, h2, hs]

end FLatticePaper.Tiles.LOppAltZeroOneThreesReadings
