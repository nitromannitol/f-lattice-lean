import FLatticePaper.Tiles.LOppAltZeroOneTwosOddValues
import FLatticePaper.Tiles.LOppAltZeroRowOneValues

/-! # The two physical calibration points after twos and one

The selected even register is an actual piece of the opposite entry. The
two chart contacts therefore have the required placed-domain witnesses.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneTwosContact

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadColumn CorrectedHeadHeights
open LOppAltZeroOneTwosChart

set_option maxHeartbeats 400000 in
/-- The selected even-register copy lies in the opposite piece and has one
reading constant there. -/
theorem row_copy_reading (D : JointData) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.two ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.two
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    ∃ k : ℤ, ∀ z ∈ Q.placed, z ∈ P.placed ∧ pieceVal P z = pieceVal Q z + k := by
  let v := List.replicate (m + 1) Digit.two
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
/-- The chart calibration points lie in the actual head and register
pieces, including the physical opposite entry. -/
theorem calibration_placements (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.two ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.two
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let d : ℤ := 2 * (m + 1 : ℕ) + 3
    let zH : Site := (2 * d - 1, 4 * d - 3)
    let zQ : Site := (d - 1, 4 * d - 4)
    let H := head D f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
    zH ∈ (H 0).placed ∧ zH ∈ (H 1).placed ∧ zH ∈ Q.placed ∧ zH ∈ P.placed ∧
      zQ ∈ Q.placed ∧ zQ ∈ R.placed ∧ zQ ∈ P.placed := by
  let v := List.replicate (m + 1) Digit.two
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 3
  let zH : Site := (2 * d - 1, 4 * d - 3)
  let zQ : Site := (d - 1, 4 * d - 4)
  let H := head D f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
  have hd : 5 ≤ d := by dsimp [d]; omega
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
  have hframe := LOppAltZeroOneTwosFrame.positions D f m
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    (H 0).off = ((2 * d, 3 * d - 3) : Site) ∧
    (H 1).off = ((2 * d - 1, 4 * d - 3) : Site) ∧ _ ∧
    P.off + q0Off u .q1Plus = ((d, 2 * d - 1) : Site) ∧
    P.off + q0Off u .p1DMinus = ((d - 3, 4 * d - 4) : Site) at hframe
  obtain ⟨_, _, _, _, _, _, _, _, hH0, hH1, _, hQoff, hRoff⟩ := hframe
  have hQoff' : Q.off = ((d, 2 * d - 1) : Site) := by
    change q0Off u .q1Plus + P.off = _
    rw [add_comm, hQoff]
  have hRoff' : R.off = ((d - 3, 4 * d - 4) : Site) := by
    change q0Off u .p1DMinus + P.off = _
    rw [add_comm, hRoff]
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hHeadOdo (i : ℕ) : (H i).odo = (f v).aOdd := by
    change regOdo D.S _ _ (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [hstrip, hreg]
    exact congrArg JSlice.aOdd (JointRot.below_of_lt f u v (by simp [u]))
  have hcharts := calibration_points d hd
  change headChart d (zH - (2 * d, 3 * d - 3)) ∧
    headChart d (zH - (2 * d - 1, 4 * d - 3)) ∧
    evenChart d (zH - (d, 2 * d - 1)) ∧
    evenChart d (zQ - (d, 2 * d - 1)) ∧
    oddChart d (zQ - (d - 3, 4 * d - 4)) at hcharts
  have hH0' : zH ∈ (H 0).placed := by
    apply JointRot.mem_placed.mpr
    rw [hHeadOdo, hH0, hAlt]
    exact (LOppAltZeroOneTwosDomains.base_domains m _).2.2.mpr hcharts.1
  have hH1' : zH ∈ (H 1).placed := by
    apply JointRot.mem_placed.mpr
    rw [hHeadOdo, hH1, hAlt]
    exact (LOppAltZeroOneTwosDomains.base_domains m _).2.2.mpr hcharts.2.1
  have hQH : zH ∈ Q.placed := by
    apply JointRot.mem_placed.mpr
    rw [hQoff']
    change zH - (d, 2 * d - 1) ∈ (f v).tEven.dom
    rw [hEven]
    exact (LOppAltZeroOneTwosDomains.base_domains m _).2.1.mpr hcharts.2.2.1
  have hQQ : zQ ∈ Q.placed := by
    apply JointRot.mem_placed.mpr
    rw [hQoff']
    change zQ - (d, 2 * d - 1) ∈ (f v).tEven.dom
    rw [hEven]
    exact (LOppAltZeroOneTwosDomains.base_domains m _).2.1.mpr hcharts.2.2.2.1
  have hRQ : zQ ∈ R.placed := by
    apply JointRot.mem_placed.mpr
    rw [hRoff']
    change zQ - (d - 3, 4 * d - 4) ∈ (f v).tOdd.dom
    rw [hOdd]
    exact (LOppAltZeroOneTwosDomains.base_domains m _).1.mpr hcharts.2.2.2.2
  obtain ⟨_, hrow⟩ := row_copy_reading D f m hg
  exact ⟨hH0', hH1', hQH, (hrow zH hQH).1, hQQ, hRQ, (hrow zQ hQQ).1⟩

set_option maxHeartbeats 400000 in
/-- The affine factor of the selected even-register copy. -/
theorem row_overlap_affine (D : JointData) (f : Word → JSlice) (m : ℕ) :
    let v := List.replicate (m + 1) Digit.two
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let j : ℤ := m + 1
    q0Aff u .q1Plus + CorrectedLQ.affQ w false = (j + 1, -(j + 2)) := by
  let v := List.replicate (m + 1) Digit.two
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let j : ℤ := m + 1
  have ha : q0Aff u .q1Plus + CorrectedLQ.affQ w false = aP2 v + aQ2 v :=
    (LOppAltZeroRowOneValues.case_affines D f v).2
  have hvp := BaseTileProps.parents_two (m + 1)
  change parentsAt v = _ at hvp
  change q0Aff u .q1Plus + CorrectedLQ.affQ w false = (j + 1, -(j + 2))
  rw [ha]
  apply Prod.ext <;> first | (simp [aP2, aQ2, offsetA, hvp, j]; ring) |
    simp [aP2, aQ2, offsetA, hvp, j]

end FLatticePaper.Tiles.LOppAltZeroOneTwosContact
