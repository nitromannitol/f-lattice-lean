import FLatticePaper.Tiles.LOppAltZeroOneThreesValues

/-! # The short pieces of the pure-three exit-one overlap

The positive stem and first head belong to the short correction in the
same frame. Their overlap with the opposite entry uses one value constant.
-/

namespace FLatticePaper.Tiles.LOppAltZeroOneThreesShort

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly CorrectedHeadColumn CorrectedHeadHeights

set_option maxHeartbeats 400000 in
/-- On the entire short part of the positive correction, the actual
opposite even entry has one difference after a nonempty run of threes. -/
theorem pure_threes_short (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three]).length) :
    let u := List.replicate (m + 1) Digit.three ++ [Digit.one]
    let L := outer f u true true
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    ∃ c : ℤ, ∀ z, z - L.off ∈ ((f u).lEven true false).dom → z - C ∈ (f u).tEven.dom →
      pieceVal L z - ((f u).tEven.val (z - C) + dotS a z) = c := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  have hnb : ¬ IsBase u := by
    rintro (h | h | h)
    · simp [u] at h
    · have he := h Digit.one (by simp [u])
      cases he
    · have he := h Digit.one (by simp [u])
      cases he
  have hn : ¬ IsBase (u ++ [Digit.three]) := by
    rintro (h | h | h)
    · simp [u] at h
    · have he := h Digit.one (by simp [u])
      cases he
    · have he := h Digit.one (by simp [u])
      cases he
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hpair := CorrectedLQOppStd0.opp_std0 D hS hA hB
    CorrectedLQOppStdAssembly.opp_sub_std f u hg hnb hn hdef (by simp [u]) true
  exact LOppAltZeroOneTwosValues.short_comparison D hS hA f v hg hpair


set_option maxHeartbeats 400000 in
/-- The actual positive stem lies in the short correction. -/
theorem stem_in_short (D : JointData) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.one]
    let L := outer f u true true
    let S := stdPiece (f v).tOdd (ConnectedAltL.eStemPos u true 0 + evenOff u true true)
      (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) + outerAff u true true)
    ∀ z ∈ S.placed, z - L.off ∈ ((f u).lEven true false).dom := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  let L := outer f u true true
  let S := stdPiece (f v).tOdd (ConnectedAltL.eStemPos u true 0 + evenOff u true true)
    (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) + outerAff u true true)
  let T := JointRot.eStem D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven) u true 0
  have hu : u.length < ((v ++ [Digit.one]) ++ [Digit.three]).length := by simp [u]
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hR := ((hg u hu).1.2.2.2.2 true false hdef).1
  have hm : T ∈ evenLPieces D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
      (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u true false := by
    dsimp only [T]
    rw [JointRot.evenLPieces_split]
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by simp [hcount]), rfl⟩
  have hodo : T.odo = (f v).tOdd := by
    change regOdo D.S _ _ (regsAt (stripTrailing Digit.three u)).1 true = _
    rw [show stripTrailing Digit.three u = u by simp [u, JointRot.stripTrailing_snoc],
      show regsAt u = (some v, some v) from ConnectedAltL.regs_snoc_one v]
    exact congrArg JSlice.tOdd (JointRot.below_of_lt f u v (by simp [u]))
  change ∀ z ∈ S.placed, z - L.off ∈ ((f u).lEven true false).dom
  intro z hz
  have hplaced : z - L.off ∈ T.placed := by
    apply JointRot.mem_placed.mpr
    have h := JointRot.mem_placed.mp hz
    change z - (ConnectedAltL.eStemPos u true 0 + evenOff u true true) ∈ (f v).tOdd.dom at h
    rw [hodo]
    have he : z - L.off - T.off = z - (ConnectedAltL.eStemPos u true 0 + evenOff u true true) := by
      change z - evenOff u true true - ConnectedAltL.eStemPos u true 0 = _
      abel
    rwa [he]
  rw [hR.1]
  exact JointGlue.mem_pieceUnion.mpr ⟨T, hm, hplaced⟩

set_option maxHeartbeats 400000 in
/-- The first actual positive head lies in the short correction. -/
theorem first_head_in_short (D : JointData) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three]).length) :
    let u := List.replicate (m + 1) Digit.three ++ [Digit.one]
    let L := outer f u true true
    ∀ z ∈ (head D f u true true 0).placed, z - L.off ∈ ((f u).lEven true false).dom := by
  let v := List.replicate (m + 1) Digit.three
  let u := v ++ [Digit.one]
  let L := outer f u true true
  let H := head D f u true true 0
  let T := JointRot.eHead D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
    (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u true 0
  have hu : u.length < ((v ++ [Digit.one]) ++ [Digit.three]).length := by simp [u]
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hcount : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hR := ((hg u hu).1.2.2.2.2 true false hdef).1
  have hm : T ∈ evenLPieces D.S (fun t => (below f u t).tOdd) (fun t => (below f u t).tEven)
      (fun t => (below f u t).aOdd) (fun t => (below f u t).aEven) u true false := by
    dsimp only [T]
    rw [JointRot.evenLPieces_split]
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by simp [hcount]), rfl⟩
  change ∀ z ∈ H.placed, z - L.off ∈ ((f u).lEven true false).dom
  intro z hz
  have hplaced : z - L.off ∈ T.placed := by
    apply JointRot.mem_placed.mpr
    have h := JointRot.mem_placed.mp hz
    change z - (T.off + L.off) ∈ T.odo.dom at h
    have he : z - L.off - T.off = z - (T.off + L.off) := by abel
    rwa [he]
  rw [hR.1]
  exact JointGlue.mem_pieceUnion.mpr ⟨T, hm, hplaced⟩

/-- The actual stem and first head have the same comparison constant with
the opposite even entry. -/
theorem stem_and_head_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.one]) ++ [Digit.three]).length) :
    let v := List.replicate (m + 1) Digit.three
    let u := v ++ [Digit.one]
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ (u ++ [Digit.three]) false)
      (CorrectedLQ.affQ (u ++ [Digit.three]) false)
    let S := stdPiece (f v).tOdd (ConnectedAltL.eStemPos u true 0 + evenOff u true true)
      (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) + outerAff u true true)
    ∃ c : ℤ, ∀ z, (z ∈ S.placed ∨ z ∈ (head D f u true true 0).placed) → z ∈ P.placed →
      pieceVal L z - pieceVal P z = c := by
  obtain ⟨c, hc⟩ := pure_threes_short D hS hA hB f m hg
  refine ⟨c, ?_⟩
  intro z hz hp
  have hshort := hz.elim (stem_in_short D f m hg z) (first_head_in_short D f m hg z)
  have hq := JointRot.mem_placed.mp hp
  have h := hc z hshort hq
  simpa [pieceVal, stdPiece] using h

end FLatticePaper.Tiles.LOppAltZeroOneThreesShort
