import FLatticePaper.Tiles.LOppAltZeroOneTwosShort

/-! # The selected even-register overlap after twos and one

On the selected even copy, the added head is already inside the first head,
so the whole overlap uses the short comparison constant.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneTwosRow

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadColumn CorrectedHeadHeights
open LOppAltZeroOneTwosChart

set_option maxHeartbeats 400000 in
/-- On the selected even copy, the added head lies inside the first head. -/
theorem added_head_in_first (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.two ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.two
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    ∀ z ∈ (head D f u true true 1).placed, z ∈ Q.placed → z ∈ (head D f u true true 0).placed := by
  let v := List.replicate (m + 1) Digit.two
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let d : ℤ := 2 * (m + 1 : ℕ) + 3
  let H := head D f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  have hd : 5 ≤ d := by dsimp [d]; omega
  have hv : v.length < w.length := by simp [v, u, w]
  have hJ := (hg v hv).1
  have hEven : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
  have hAlt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := hJ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hframe := LOppAltZeroOneTwosFrame.positions D f m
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
    change regOdo D.S _ _ (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [hstrip, hreg]
    exact congrArg JSlice.aOdd (JointRot.below_of_lt f u v (by simp [u]))
  change ∀ z ∈ (H 1).placed, z ∈ Q.placed → z ∈ (H 0).placed
  intro z hzH hzQ
  have hhead : headChart d (z - (2 * d - 1, 4 * d - 3)) := by
    apply (LOppAltZeroOneTwosDomains.base_domains m _).2.2.mp
    have h := JointRot.mem_placed.mp hzH
    rwa [hHeadOdo, hH1, hAlt] at h
  have hrow : evenChart d (z - (d, 2 * d - 1)) := by
    apply (LOppAltZeroOneTwosDomains.base_domains m _).2.1.mp
    have h := JointRot.mem_placed.mp hzQ
    change z - Q.off ∈ (f v).tEven.dom at h
    rwa [hQoff', hEven] at h
  have hfirst := (added_even_segment d hd z hhead hrow).2.2.2
  apply JointRot.mem_placed.mpr
  rw [hHeadOdo, hH0, hAlt]
  exact (LOppAltZeroOneTwosDomains.base_domains m _).2.2.mpr hfirst

set_option maxHeartbeats 400000 in
/-- The stem and both head overlaps on the actual selected even copy share
the short comparison constant. -/
theorem selected_even_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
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
    ∃ c : ℤ, ∀ z ∈ Q.placed, z ∈ P.placed →
      (z ∈ S.placed ∨ z ∈ (H 0).placed ∨ z ∈ (H 1).placed) →
        pieceVal L z - pieceVal P z = c := by
  obtain ⟨c, hc⟩ := LOppAltZeroOneTwosShort.stem_and_head_comparison D hS hA hB f m hg
  refine ⟨c, ?_⟩
  intro z hq hp hs
  rcases hs with hs | hh | hh
  · exact hc z (Or.inl hs) hp
  · exact hc z (Or.inr hh) hp
  · exact hc z (Or.inr (added_head_in_first D hS hB f m hg z hh hq)) hp

end FLatticePaper.Tiles.LOppAltZeroOneTwosRow
