import FLatticePaper.Tiles.LOppAltZeroOneEmptyShort

/-! # The selected even-register overlap after the empty base and one

On the selected even copy, the added head is already inside the first head,
so the whole overlap uses the short comparison constant.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneEmptyRow

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadColumn CorrectedHeadHeights
open LOppAltZeroOneEmptyChart

set_option maxHeartbeats 400000 in
/-- On the selected even copy, the added head lies inside the first head. -/
theorem added_head_in_first (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ((([] : Word) ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := ([] : Word)
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    ∀ z ∈ (head D f u true true 1).placed, z ∈ Q.placed → z ∈ (head D f u true true 0).placed := by
  let v := ([] : Word)
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 3
  let H := head D f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  have hv : v.length < w.length := by simp [v, u, w]
  have hJ := (hg v hv).1
  have hEven : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
  have hAlt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := hJ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hframe := LOppAltZeroOneEmptyFrame.positions D f 0
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    (H 0).off = ((2 * d, 3 * d - 3) : Site) ∧
    (H 1).off = ((2 * d - 1, 4 * d - 3) : Site) ∧ _ ∧
    P.off + q0Off u .q1Plus = ((d, 2 * d - 1) : Site) ∧ _ at hframe
  obtain ⟨_, _, _, _, _, _, _, _, hH0, hH1, _, hQoff, _⟩ := hframe
  have hQoff' : Q.off = ((d, 2 * d - 1) : Site) := by
    change q0Off u .q1Plus + P.off = _
    rw [add_comm, hQoff]
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hreg : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hHeadOdo (i : ℕ) : (H i).odo = (f v).aOdd := by
    change regOdo D.S (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven)
      (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [hstrip, hreg]
    exact congrArg JSlice.aOdd (JointRot.below_of_lt f u v (by simp [u]))
  change ∀ z ∈ (H 1).placed, z ∈ Q.placed → z ∈ (H 0).placed
  intro z hzH hzQ
  have hhead : headChart (z - (2 * d - 1, 4 * d - 3)) := by
    apply (LOppAltZeroOneEmptyDomains.base_domains _).2.2.mp
    have h := JointRot.mem_placed.mp hzH
    rwa [hHeadOdo, hH1, hAlt] at h
  have hrow : evenChart (z - (d, 2 * d - 1)) := by
    apply (LOppAltZeroOneEmptyDomains.base_domains _).2.1.mp
    have h := JointRot.mem_placed.mp hzQ
    change z - Q.off ∈ (f v).tEven.dom at h
    rwa [hQoff', hEven] at h
  have hfirst := added_even_in_first z hhead hrow
  apply JointRot.mem_placed.mpr
  rw [hHeadOdo, hH0, hAlt]
  exact (LOppAltZeroOneEmptyDomains.base_domains _).2.2.mpr hfirst

set_option maxHeartbeats 400000 in
/-- The stem and both head overlaps on the actual selected even copy share
the short comparison constant. -/
theorem selected_even_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice)
    (hg : GoodBelow D f ((([] : Word) ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := ([] : Word)
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let S := stdPiece (f v).tOdd (ConnectedAltL.eStemPos u true 0 + evenOff u true true)
      (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) + outerAff u true true)
    let H := head D f u true true
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    ∃ c : ℤ, ∀ z ∈ Q.placed, z ∈ P.placed →
      (z ∈ S.placed ∨ z ∈ (H 0).placed ∨ z ∈ (H 1).placed) →
        pieceVal L z - pieceVal P z = c := by
  obtain ⟨c, hc⟩ := LOppAltZeroOneEmptyShort.stem_and_head_comparison D hS hA hB f hg
  refine ⟨c, ?_⟩
  intro z hq hp hs
  rcases hs with hs | hh | hh
  · exact hc z (Or.inl hs) hp
  · exact hc z (Or.inr hh) hp
  · exact hc z (Or.inr (added_head_in_first D hS hB f hg z hh hq)) hp

set_option maxHeartbeats 400000 in
/-- The actual added-head and odd-register overlap is a single site. -/
theorem added_odd_contact (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ([Digit.one, Digit.three] : Word).length) :
    let u : Word := [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let R := stdPiece (f []).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
    ∀ z ∈ (head D f u true true 1).placed, z ∈ R.placed → z = (4, 12) := by
  let v : Word := []
  let u : Word := [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
  have hv : v.length < w.length := by simp [v, u, w]
  have hJ := (hg v hv).1
  have hOdd : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v hJ).1, hS]
    rfl
  have hAlt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := hJ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hf := LOppAltZeroOneEmptyFrame.positions D f 0
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    H.off = ((5, 9) : Site) ∧ _ ∧ _ ∧ P.off + q0Off u .p1DMinus = ((0, 8) : Site) at hf
  obtain ⟨_, _, _, _, _, _, _, _, _, hHoff, _, _, hRoff⟩ := hf
  have hRoff' : R.off = ((0, 8) : Site) := by
    change q0Off u .p1DMinus + P.off = _
    rw [add_comm, hRoff]
  have hstrip : stripTrailing Digit.three u = u := by decide
  have hreg : regsAt u = (some v, some v) := by simpa [u, v] using ConnectedAltL.regs_snoc_one v
  have hodo : H.odo = (f v).aOdd := by
    change regOdo D.S (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven)
      (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [hstrip, hreg]
    exact congrArg JSlice.aOdd (JointRot.below_of_lt f u v (by simp [u, v]))
  change ∀ z ∈ H.placed, z ∈ R.placed → z = (4, 12)
  intro z hzH hzR
  have hhead : headChart (z - (5, 9)) := by
    apply (LOppAltZeroOneEmptyDomains.base_domains _).2.2.mp
    have h := JointRot.mem_placed.mp hzH
    rwa [hodo, hHoff, hAlt] at h
  have hodd : oddChart (z - (0, 8)) := by
    apply (LOppAltZeroOneEmptyDomains.base_domains _).1.mp
    have h := JointRot.mem_placed.mp hzR
    change z - R.off ∈ (f v).tOdd.dom at h
    rwa [hRoff', hOdd] at h
  exact LOppAltZeroOneEmptyChart.added_odd_contact z hhead hodd

end FLatticePaper.Tiles.LOppAltZeroOneEmptyRow
