import FLatticePaper.Tiles.CorrectedLQOppAlt
import FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseStemValues

/-! # The positive alternate opposite overlap after a two

The stem and bridge in the elongated placement have the same relative
position to the opposite even tile as in the short standard placement.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoGeometry

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly CorrectedHeadHeights

/-- The opposite alternate offset differs from the positive elongated offset
by the same vector as the opposite standard offset from the short offset. -/
theorem opposite_offset (u : Word) :
    CorrectedLQ.offQ (u ++ [Digit.three]) false =
      CorrectedHeadColumn.evenOff u true true +
        CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true := by
  have h := CorrectedLQOppAlt.rel_off u true
  have hoff : CorrectedLQOpp.oppOff (u ++ [Digit.three]) true -
      CorrectedHeadColumn.evenOff u true false =
      CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true := by
    rw [CorrectedLQOppStd.oppOff_eq]
    abel
  rw [hoff] at h
  exact h

/-- The compared elongated correction and opposite even tile are entries
zero and two of the actual alternate even decomposition. -/
theorem positive_entries (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    let w := u ++ [Digit.three]
    (aEP D f w)[0]? = some (outer f u true true) ∧
    (aEP D f w)[2]? = some
      (stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)) := by
  let u := v ++ [Digit.two]
  let w := u ++ [Digit.three]
  have hr1 : (regsAt u).1 = some v := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    rfl
  have hr : regsAt w = (some v, some u) := by
    rw [show w = u ++ [Digit.three] from rfl, WeakStepPaper.regsAt_snoc]
    simp [regStep, hr1]
  have hv : v.length < w.length := by simp [w, u]
  have hL := (CorrectedLQ.aEP_entries D f u v hr hv true).1
  have hQ := (CorrectedLQ.aEP_entries D f u v hr hv false).2
  change (aEP D f w)[0]? = some (outer f u true true) ∧
    (aEP D f w)[2]? = some
      (stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false))
  constructor
  · simpa [w, CorrectedLQ.offL, CorrectedLQ.affL, outer,
      CorrectedHeadColumn.evenOff, outerAff] using hL
  · exact hQ

/-- The positive physical bridge is disjoint from the opposite even tile. -/
theorem bridge_disjoint (v q : Word) (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (z : Site) :
    let u := v ++ [Digit.two]
    z - (TileHalfTurnL.eBridgePos u true + CorrectedHeadColumn.evenOff u true true) ∈ evenTile q →
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∉ evenTile u := by
  dsimp only
  let u := v ++ [Digit.two]
  let Os := CorrectedHeadColumn.evenOff u true false
  let Ol := CorrectedHeadColumn.evenOff u true true
  let E := CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  let z' := z - Ol + Os
  change z - (TileHalfTurnL.eBridgePos u true + Ol) ∈ evenTile q →
    z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∉ evenTile u
  intro hb ho
  have hb' : z' - (TileHalfTurnL.eBridgePos u true + Os) ∈ evenTile q := by
    have he : z' - (TileHalfTurnL.eBridgePos u true + Os) =
        z - (TileHalfTurnL.eBridgePos u true + Ol) := by dsimp [z']; abel
    rw [he]
    exact hb
  have ho' : z' - (Os + E) ∈ evenTile u := by
    have he : z' - (Os + E) = z - CorrectedLQ.offQ (u ++ [Digit.three]) false := by
      rw [opposite_offset u]
      dsimp [z', Ol, E]
      abel
    rw [he]
    exact ho
  exact CorrectedLQOppTwoNonbaseBridge.bridge_disjoint v q hv hq true z' hb' ho'

/-- The actual placed bridge odometer is disjoint from entry two of the
alternate even decomposition. -/
theorem placed_bridge_disjoint (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let B := stdPiece (f q).tEven
      (TileHalfTurnL.eBridgePos u true + CorrectedHeadColumn.evenOff u true true)
      (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eBridgeC u true) + outerAff u true true)
    ∀ z ∈ B.placed, z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∉ (f u).tEven.dom := by
  dsimp only
  let u := v ++ [Digit.two]
  let B := stdPiece (f q).tEven
    (TileHalfTurnL.eBridgePos u true + CorrectedHeadColumn.evenOff u true true)
    (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eBridgeC u true) + outerAff u true true)
  have hql : q.length < n := lt_trans (JointInduction.regsAt_lt v q (Or.inr hq))
    (lt_trans (by simp) hlen)
  have hqdom : (f q).tEven.dom = evenTile q := by
    rw [(WeakStepAssembly.slice_domains D f q (hg q hql).1).2, hS]
    rfl
  have hudom : (f u).tEven.dom = evenTile u := CorrectedLQFam.tEven_dom D hS f u (hg u hlen).1
  intro z hz ho
  have hb : z - (TileHalfTurnL.eBridgePos u true + CorrectedHeadColumn.evenOff u true true) ∈ evenTile q := by
    have h := (LTransport.mem_placed_std _ _ _ _).1 hz
    simpa [B, stdPiece, hqdom] using h
  exact bridge_disjoint v q hv hq z hb (hudom ▸ ho)

/-- In the positive elongated frame the stem meets the opposite even child
only through its selected even-register copy. -/
theorem placed_stem_only_q (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let O := CorrectedHeadColumn.evenOff u true true
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let S := stdPiece (f v).tOdd (ConnectedAltL.eStemPos u true 0 + O)
      (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) + outerAff u true true)
    ∀ z ∈ S.placed, z - C ∈ (f u).tEven.dom →
      z - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom := by
  dsimp only
  let u := v ++ [Digit.two]
  let Os := CorrectedHeadColumn.evenOff u true false
  let Ol := CorrectedHeadColumn.evenOff u true true
  let E := CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let S := stdPiece (f v).tOdd (ConnectedAltL.eStemPos u true 0 + Ol)
    (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) + outerAff u true true)
  let S' := CorrectedLQOppTwoNonbaseStemValues.placedStem f v
  change ∀ z ∈ S.placed, z - C ∈ (f u).tEven.dom →
    z - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom
  intro z hz ho
  let z' := z - Ol + Os
  have hs : z' ∈ S'.placed := by
    apply (LTransport.mem_placed_std _ _ _ _).2
    have h := (LTransport.mem_placed_std _ _ _ _).1 hz
    change z' - (ConnectedAltL.eStemPos u true 0 + Os) ∈ (f v).tOdd.dom
    have he : z' - (ConnectedAltL.eStemPos u true 0 + Os) =
        z - (ConnectedAltL.eStemPos u true 0 + Ol) := by dsimp [z']; abel
    rw [he]
    exact h
  have ho' : z' - (Os + E) ∈ (f u).tEven.dom := by
    have he : z' - (Os + E) = z - C := by
      dsimp [C]
      rw [opposite_offset u]
      dsimp [z', Ol, E]
      abel
    rw [he]
    exact ho
  have h := CorrectedLQOppTwoNonbaseStem.placed_stem_opposite_only_q
    D hS f v q hv hq n hg hlen z' hs ho'
  have he : z' - (Os + E + q0Off u .q1Plus) = z - (C + q0Off u .q1Plus) := by
    dsimp [C]
    rw [opposite_offset u]
    dsimp [z', Ol, E]
    abel
  rw [he] at h
  exact h

end FLatticePaper.Tiles.LOppAltZeroTwoGeometry
