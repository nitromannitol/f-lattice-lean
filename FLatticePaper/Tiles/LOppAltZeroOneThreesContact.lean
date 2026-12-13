import FLatticePaper.Tiles.LOppAltZeroOneThreesShort

/-! # Physical contacts after threes and one

The selected standard copies are actual pieces of the opposite tile, and
the calibration sites lie in the pieces used by the value comparisons.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneThreesContact

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadColumn CorrectedHeadHeights
open LOppAltZeroOneThreesChart

set_option maxHeartbeats 400000 in
/-- The selected even-register copy lies in the opposite piece and has one
reading constant there. -/
theorem row_copy_reading (D : JointData) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    ∃ k : ℤ, ∀ z ∈ Q.placed, z ∈ P.placed ∧ pieceVal P z = pieceVal Q z + k := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  let T := stdPiece (f v).tEven (q0Off u .q1Plus) (q0Aff u .q1Plus)
  have hu : u.length < w.length := by simp [u, w]
  have hnb : ¬ IsBase u := by
    rintro (h | h | h)
    · simp [u] at h
    · have he := h Digit.one (by simp [u]); cases he
    · have he := h Digit.one (by simp [u]); cases he
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hbelow : below f u v = f v := JointRot.below_of_lt f u v (by simp [u])
  have hentry : (tEP D f u)[4]? = some T := by
    simp [T, tEP, tileEvenPieces, hreg, regOdo, hbelow, u]
  have hmem : T ∈ tEP D f u := List.mem_of_getElem? hentry
  have hR : RespectsPieces (f u).tEven (tEP D f u) := ((hg u hu).1.2.2.1.2.1 hnb).2.1
  obtain ⟨k, hk⟩ := LTransport.transport_val (f u).tEven (tEP D f u) hR T hmem rfl P.off P.aff
  have hmove : { T with off := T.off + P.off, aff := T.aff + P.aff } = Q := rfl
  refine ⟨k, ?_⟩
  intro z hz
  have hz' : z - P.off ∈ T.placed := by
    apply JointRot.mem_placed.mpr
    have h := JointRot.mem_placed.mp hz
    change z - (q0Off u .q1Plus + P.off) ∈ (f v).tEven.dom at h
    have he : z - P.off - T.off = z - (q0Off u .q1Plus + P.off) := by
      dsimp [T, stdPiece]
      abel
    rwa [he]
  have hdom : z - P.off ∈ (f u).tEven.dom := by
    rw [hR.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨T, hmem, hz'⟩
  have hplaced : z ∈ P.placed := JointRot.mem_placed.mpr hdom
  have hval := hk z hz'
  rw [hmove] at hval
  change pieceVal Q z + k = pieceVal P z at hval
  exact ⟨hplaced, hval.symm⟩

set_option maxHeartbeats 400000 in
/-- The selected odd-register copy lies in the opposite piece and has one
reading constant there. -/
theorem odd_copy_reading (D : JointData) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
    ∃ k : ℤ, ∀ z ∈ Q.placed, z ∈ P.placed ∧ pieceVal P z = pieceVal Q z + k := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
  let T := stdPiece (f v).tOdd (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
  have hu : u.length < w.length := by simp [u, w]
  have hnb : ¬ IsBase u := by
    rintro (h | h | h)
    · simp [u] at h
    · have he := h Digit.one (by simp [u]); cases he
    · have he := h Digit.one (by simp [u]); cases he
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hbelow : below f u v = f v := JointRot.below_of_lt f u v (by simp [u])
  have hentry : (tEP D f u)[2]? = some T := by
    simp [T, tEP, tileEvenPieces, hreg, regOdo, hbelow, u]
  have hmem : T ∈ tEP D f u := List.mem_of_getElem? hentry
  have hR : RespectsPieces (f u).tEven (tEP D f u) := ((hg u hu).1.2.2.1.2.1 hnb).2.1
  obtain ⟨k, hk⟩ := LTransport.transport_val (f u).tEven (tEP D f u) hR T hmem rfl P.off P.aff
  have hmove : { T with off := T.off + P.off, aff := T.aff + P.aff } = Q := rfl
  refine ⟨k, ?_⟩
  intro z hz
  have hz' : z - P.off ∈ T.placed := by
    apply JointRot.mem_placed.mpr
    have h := JointRot.mem_placed.mp hz
    change z - (q0Off u .p1DMinus + P.off) ∈ (f v).tOdd.dom at h
    have he : z - P.off - T.off = z - (q0Off u .p1DMinus + P.off) := by
      dsimp [T, stdPiece]
      abel
    rwa [he]
  have hdom : z - P.off ∈ (f u).tEven.dom := by
    rw [hR.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨T, hmem, hz'⟩
  have hplaced : z ∈ P.placed := JointRot.mem_placed.mpr hdom
  have hval := hk z hz'
  rw [hmove] at hval
  change pieceVal Q z + k = pieceVal P z at hval
  exact ⟨hplaced, hval.symm⟩

set_option maxHeartbeats 400000 in
/-- The two short contacts and the two calibration contacts lie in the
actual placed heads, register copies, and opposite tile. -/
theorem contact_placements (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (m : ℕ)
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
    zS ∈ (H 0).placed ∧ zS ∈ Q.placed ∧ zS ∈ P.placed ∧
      zC ∈ (H 0).placed ∧ zC ∈ (H 1).placed ∧
      zH ∈ (H 1).placed ∧ zH ∈ Q.placed ∧ zH ∈ P.placed ∧
      zQ ∈ Q.placed ∧ zQ ∈ R.placed ∧ zQ ∈ P.placed := by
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
  have hv : v.length < w.length := by simp [v, u, w]
  have hJ := (hg v hv).1
  have hOdd : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v hJ).1, hS]
    rfl
  have hEven : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
  have hAlt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := hJ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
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
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hHeadOdo (i : ℕ) : (H i).odo = (f v).aOdd := by
    change regOdo D.S _ _ (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [hstrip, hreg]
    exact congrArg JSlice.aOdd (JointRot.below_of_lt f u v (by simp [u]))
  have mH0 (z : Site) (h : headChart d (z - (2 * d + 2, d + 4))) : z ∈ (H 0).placed := by
    apply JointRot.mem_placed.mpr
    rw [hHeadOdo, hH0, hAlt]
    exact (LOppAltZeroOneThreesDomains.base_domains m _).2.2.mpr h
  have mH1 (z : Site) (h : headChart d (z - (d + 3, 2 * d + 5))) : z ∈ (H 1).placed := by
    apply JointRot.mem_placed.mpr
    rw [hHeadOdo, hH1, hAlt]
    exact (LOppAltZeroOneThreesDomains.base_domains m _).2.2.mpr h
  have mQ (z : Site) (h : evenChart d (z - (d + 1, d + 3))) : z ∈ Q.placed := by
    apply JointRot.mem_placed.mpr
    rw [hQoff']
    change z - (d + 1, d + 3) ∈ (f v).tEven.dom
    rw [hEven]
    exact (LOppAltZeroOneThreesDomains.base_domains m _).2.1.mpr h
  have mR (z : Site) (h : oddChart d (z - (2 - d, 2 * d + 4))) : z ∈ R.placed := by
    apply JointRot.mem_placed.mpr
    rw [hRoff']
    change z - (2 - d, 2 * d + 4) ∈ (f v).tOdd.dom
    rw [hOdd]
    exact (LOppAltZeroOneThreesDomains.base_domains m _).1.mpr h
  have hc := short_and_head_contacts d hd
  have hh := calibration_points d hd
  have hs0 := mH0 zS hc.1
  have hsQ := mQ zS hc.2.1
  have hc0 := mH0 zC hc.2.2.1
  have hc1 := mH1 zC hc.2.2.2
  have hh1 := mH1 zH hh.1
  have hhQ := mQ zH hh.2.1
  have hqQ := mQ zQ hh.2.2.1
  have hqR := mR zQ hh.2.2.2
  obtain ⟨_, hrow⟩ := row_copy_reading D f m hg
  exact ⟨hs0, hsQ, (hrow zS hsQ).1, hc0, hc1, hh1, hhQ,
    (hrow zH hhQ).1, hqQ, hqR, (hrow zQ hqQ).1⟩

set_option maxHeartbeats 400000 in
/-- The actual added head meets the selected even copy only at its
calibration point. -/
theorem added_even_contact (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let d : ℤ := 2 * (m + 1 : ℕ) + 2
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    ∀ z ∈ H.placed, z ∈ Q.placed → z = (d + 3, 2 * d + 5) := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  let H := head D f u true true 1
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  have hd : 4 ≤ d := by dsimp [d]; omega
  have hv : v.length < w.length := by simp [v, u, w]
  have hJ := (hg v hv).1
  have hEven : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
  have hAlt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := hJ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hframe := LOppAltZeroOneThreesFrame.positions D f m
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    H.off = ((d + 3, 2 * d + 5) : Site) ∧ _ ∧
    P.off + q0Off u .q1Plus = ((d + 1, d + 3) : Site) ∧ _ at hframe
  obtain ⟨_, _, _, _, _, _, _, _, _, hHoff, _, hQoff, _⟩ := hframe
  have hQoff' : Q.off = ((d + 1, d + 3) : Site) := by
    change q0Off u .q1Plus + P.off = _
    rw [add_comm, hQoff]
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hodo : H.odo = (f v).aOdd := by
    change regOdo D.S _ _ (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [hstrip, hreg]
    exact congrArg JSlice.aOdd (JointRot.below_of_lt f u v (by simp [u]))
  change ∀ z : Site, z ∈ H.placed → z ∈ Q.placed → z = (d + 3, 2 * d + 5)
  intro z hzH hzQ
  have hhead : headChart d (z - (d + 3, 2 * d + 5)) := by
    apply (LOppAltZeroOneThreesDomains.base_domains m _).2.2.mp
    have h := JointRot.mem_placed.mp hzH
    rwa [hodo, hHoff, hAlt] at h
  have hrow : evenChart d (z - (d + 1, d + 3)) := by
    apply (LOppAltZeroOneThreesDomains.base_domains m _).2.1.mp
    have h := JointRot.mem_placed.mp hzQ
    rw [hQoff'] at h
    change z - (d + 1, d + 3) ∈ (f v).tEven.dom at h
    rwa [hEven] at h
  exact LOppAltZeroOneThreesChart.added_even_contact d hd z hhead hrow

end FLatticePaper.Tiles.LOppAltZeroOneThreesContact
