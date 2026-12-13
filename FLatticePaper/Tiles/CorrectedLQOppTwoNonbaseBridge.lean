import FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseP

/-! # The bridge against the opposite even copy

The bridge of a short correction after a nonbase predecessor and a two
is disjoint from the opposite even copy, in either sign and phase.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseBridge

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps LCorrecRecursion CorrectedHeadHeights

/-- The actual bridge of the short correction does not meet the opposite
standard even tile. The register `q` may be the empty word. -/
theorem bridge_disjoint (v q : Word) (hv : ¬ IsBase v)
    (hq : (regsAt v).2 = some q) (plus : Bool) (z : Site) :
    let u := v ++ [Digit.two]
    let C := CorrectedHeadColumn.evenOff u plus false +
      CorrectedLQOppStd.oppStd (u ++ [Digit.three]) plus
    z - (TileHalfTurnL.eBridgePos u plus + CorrectedHeadColumn.evenOff u plus false) ∈ evenTile q →
      z - C ∉ evenTile u := by
  dsimp only
  cases v with
  | nil => exact (hv (Or.inl rfl)).elim
  | cons d ds =>
    let v : Word := d :: ds
    let u := v ++ [Digit.two]
    let O := CorrectedHeadColumn.evenOff u plus false
    let C := O + CorrectedLQOppStd.oppStd (u ++ [Digit.three]) plus
    change z - (TileHalfTurnL.eBridgePos u plus + O) ∈ evenTile q → z - C ∉ evenTile u
    have pre : CorrectedEvenPlacement.stemPrefix u = v ++ [CorrectedPlacementFrames.exit false] := by
      simp [u, CorrectedEvenPlacement.stemPrefix, JointRot.stripTrailing_snoc,
        CorrectedPlacementFrames.exit]
    have hpre : CorrectedEvenPlacement.stemPrefix u = u := by
      simpa [CorrectedPlacementFrames.exit, u] using pre
    have hreg : (regsAt u).2 = some q := by
      rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
      simpa [regStep] using hq
    intro hz
    have hy : z - O - TileHalfTurnL.eBridgePos u plus ∈ bridgeE (CorrectedEvenPlacement.stemPrefix u) := by
      rw [hpre]
      have he : z - O - TileHalfTurnL.eBridgePos u plus =
          z - (TileHalfTurnL.eBridgePos u plus + O) := by abel
      rw [he]
      simpa [bridgeE, hreg, regOdo, domOdo] using hz
    have hd := LOpp2Short.bridge_disjoint d ds u hv pre plus (z - O) hy
    change z - O - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) plus ∉ evenTile u at hd
    have he : z - O - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) plus = z - C := by
      dsimp only [C]
      abel
    rwa [he] at hd

/-- The same disjointness holds for the actual placed bridge odometer and
the actual standard even child. -/
theorem placed_bridge_disjoint (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n)
    (plus : Bool) :
    let u := v ++ [Digit.two]
    let B := stdPiece (f q).tEven
      (TileHalfTurnL.eBridgePos u plus + CorrectedHeadColumn.evenOff u plus false)
      (TileHalfTurnL.eAffAt u plus (TileHalfTurnL.eBridgeC u plus) + outerAff u plus false)
    let C := CorrectedHeadColumn.evenOff u plus false +
      CorrectedLQOppStd.oppStd (u ++ [Digit.three]) plus
    ∀ z ∈ B.placed, z - C ∉ (f u).tEven.dom := by
  dsimp only
  let u := v ++ [Digit.two]
  let B := stdPiece (f q).tEven
    (TileHalfTurnL.eBridgePos u plus + CorrectedHeadColumn.evenOff u plus false)
    (TileHalfTurnL.eAffAt u plus (TileHalfTurnL.eBridgeC u plus) + outerAff u plus false)
  let C := CorrectedHeadColumn.evenOff u plus false +
    CorrectedLQOppStd.oppStd (u ++ [Digit.three]) plus
  change ∀ z ∈ B.placed, z - C ∉ (f u).tEven.dom
  have hqv : q.length < v.length := JointInduction.regsAt_lt v q (Or.inr hq)
  have hql : q.length < n := lt_trans hqv (lt_trans (by simp) hlen)
  have hqdom : (f q).tEven.dom = evenTile q := by
    rw [(WeakStepAssembly.slice_domains D f q (hg q hql).1).2, hS]
    rfl
  have hudom : (f u).tEven.dom = evenTile u := CorrectedLQFam.tEven_dom D hS f u (hg u hlen).1
  intro z hz
  have hzq : z - (TileHalfTurnL.eBridgePos u plus + CorrectedHeadColumn.evenOff u plus false) ∈
      evenTile q := by
    have h := (LTransport.mem_placed_std _ _ _ _).1 hz
    simpa [B, stdPiece, hqdom] using h
  rw [hudom]
  exact bridge_disjoint v q hv hq plus z hzq

end FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseBridge
