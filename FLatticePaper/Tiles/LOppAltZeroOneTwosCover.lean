import FLatticePaper.Tiles.LOppAltZeroOneTwosDomains

/-! # The actual exit-one overlap after twos

The positive correction and opposite even entry meet only on the selected
even-register copy or on the odd copy beneath the added head.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneTwosCover

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadColumn CorrectedHeadHeights
open LOppAltZeroOneTwosChart

set_option maxHeartbeats 400000 in
/-- The actual overlap is covered by the first even-register copy and the
second odd-register copy, with their actual correction pieces. -/
theorem actual_overlap_cover (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.two ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.two
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let S := stdPiece (f v).tOdd (ConnectedAltL.eStemPos u true 0 + evenOff u true true)
      (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) + outerAff u true true)
    let H := head D f u true true
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
    ∀ z ∈ L.placed, z ∈ P.placed →
      (z ∈ Q.placed ∧ (z ∈ S.placed ∨ z ∈ (H 0).placed ∨ z ∈ (H 1).placed)) ∨
        (z ∈ R.placed ∧ z ∈ (H 1).placed) := by
  let v := List.replicate (m + 1) Digit.two
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 3
  let L := outer f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let S := stdPiece (f v).tOdd (ConnectedAltL.eStemPos u true 0 + evenOff u true true)
    (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) + outerAff u true true)
  let H := head D f u true true
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  let R := stdPiece (f v).tOdd (q0Off u .p1DMinus + P.off) (q0Aff u .p1DMinus + P.aff)
  have hd : 5 ≤ d := by dsimp [d]; omega
  have hv : v.length < w.length := by simp [v, u, w]
  have hu : u.length < w.length := by simp [u, w]
  have hJ := (hg v hv).1
  have hOdd : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v hJ).1, hS]
    rfl
  have hEven : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
  have hAlt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := hJ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hU : (f u).tEven.dom = evenTile u := CorrectedLQFam.tEven_dom D hS f u (hg u hu).1
  have hframe := LOppAltZeroOneTwosFrame.positions D f m
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    S.off = ((d + 1, d - 1) : Site) ∧ _ ∧
    (H 0).off = ((2 * d, 3 * d - 3) : Site) ∧
    (H 1).off = ((2 * d - 1, 4 * d - 3) : Site) ∧
    P.off = ((-1, d) : Site) ∧
    P.off + q0Off u .q1Plus = ((d, 2 * d - 1) : Site) ∧
    P.off + q0Off u .p1DMinus = ((d - 3, 4 * d - 4) : Site) at hframe
  obtain ⟨_, _, _, _, _, _, hSoff, _, hH0, hH1, hPoff, hQoff, hRoff⟩ := hframe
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
  dsimp only
  intro z hzL hzP
  have hL := LOppAltZeroOneTwosDomains.correction_in_chart D hS hB f m hg z hzL
  have hp : z - CorrectedLQ.offQ w false ∈ evenTile u := by
    have h := JointRot.mem_placed.mp hzP
    change z - CorrectedLQ.offQ w false ∈ (f u).tEven.dom at h
    rwa [hU] at h
  have hOpp := LOppAltZeroOneTwosDomains.opposite_in_chart D f m z hp
  have hgeo := overlap_cover d hd z hL hOpp
  have mS : oddChart d (z - (d + 1, d - 1)) → z ∈ S.placed := by
    intro h
    apply JointRot.mem_placed.mpr
    rw [hSoff]
    change z - _ ∈ (f v).tOdd.dom
    rw [hOdd]
    exact (LOppAltZeroOneTwosDomains.base_domains m _).1.mpr h
  have mQ : evenChart d (z - (d, 2 * d - 1)) → z ∈ Q.placed := by
    intro h
    apply JointRot.mem_placed.mpr
    rw [hQoff']
    change z - _ ∈ (f v).tEven.dom
    rw [hEven]
    exact (LOppAltZeroOneTwosDomains.base_domains m _).2.1.mpr h
  have mR : oddChart d (z - (d - 3, 4 * d - 4)) → z ∈ R.placed := by
    intro h
    apply JointRot.mem_placed.mpr
    rw [hRoff']
    change z - _ ∈ (f v).tOdd.dom
    rw [hOdd]
    exact (LOppAltZeroOneTwosDomains.base_domains m _).1.mpr h
  have mH0 : headChart d (z - (2 * d, 3 * d - 3)) → z ∈ (H 0).placed := by
    intro h
    apply JointRot.mem_placed.mpr
    rw [hHeadOdo, hH0, hAlt]
    exact (LOppAltZeroOneTwosDomains.base_domains m _).2.2.mpr h
  have mH1 : headChart d (z - (2 * d - 1, 4 * d - 3)) → z ∈ (H 1).placed := by
    intro h
    apply JointRot.mem_placed.mpr
    rw [hHeadOdo, hH1, hAlt]
    exact (LOppAltZeroOneTwosDomains.base_domains m _).2.2.mpr h
  rcases hgeo with ⟨hq, hs | hh | hh⟩ | ⟨hr, hh⟩
  · exact Or.inl ⟨mQ hq, Or.inl (mS hs)⟩
  · exact Or.inl ⟨mQ hq, Or.inr (Or.inl (mH0 hh))⟩
  · exact Or.inl ⟨mQ hq, Or.inr (Or.inr (mH1 hh))⟩
  · exact Or.inr ⟨mR hr, mH1 hh⟩

end FLatticePaper.Tiles.LOppAltZeroOneTwosCover
