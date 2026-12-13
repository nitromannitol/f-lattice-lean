import FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseStem
import FLatticePaper.Tiles.MixedCompatEdges

/-! # Standard traces for the opposite stem

The positive stem uses the top horizontal trace of the odd predecessor. The
selected even register uses its bottom horizontal trace.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseStemTraces

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly SiteStrings

/-- The top odd trace is affine with the predecessor's vertical factor, and
the bottom even trace is constant. -/
theorem standard_traces (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = PaperAltBaseCond) (f : Word → JSlice)
    (v q : Word) (n : ℕ) (hg : GoodBelow D f n)
    (hv : v.length < n) (hq : q.length < n) :
    let P := (parentsAt v).current .odd
    let X := texV1Odd P
    let Y := texV2 P
    ∃ cP cQ : ℤ,
      (∀ x ∈ (f v).tOdd.dom,
        MixedCompatEdges.edge (hWordOf v false) (hWordOf (swapW v) true) X Y .hMinus x →
        (f v).tOdd.val x = dotS (aP2 (v ++ [Digit.two])) x + cP) ∧
      (∀ y ∈ F2Word.walk 0 (gH (hWordOf q true)),
        (f q).tEven.val y = cQ) := by
  dsimp only
  let P := (parentsAt v).current .odd
  let X := texV1Odd P
  let Y := texV2 P
  have hs : (swapW v).length < n := by rw [JointRot.length_swapW]; exact hv
  have hJ : ∀ w : Word, w.length ≤ v.length → IsJointSlice D f w := by
    intro w hw
    exact (hg w (lt_of_le_of_lt hw hv)).1
  have slopes := family_slopes D f v.length hJ (baseSlopes_paper D hS hA) v le_rfl
  have slopesR := family_slopes D f v.length hJ (baseSlopes_paper D hS hA) (swapW v)
    (by rw [JointRot.length_swapW])
  have respects := WeakStepAssembly.slice_respects D f v (hg v hv).1
  have respectsR := WeakStepAssembly.slice_respects D f (swapW v) (hg (swapW v) hs).1
  have half := (hg v hv).2.2.1.2.2.1
  have rotation := (hg v hv).2.2.2.1.1
  have hhalf : TileHalfTurn (f v).tOdd X (P.num - P.den, P.num + P.den) (P.num, -P.den) := by
    simpa [X, P, texV2, offsetA] using half
  have hrot : TileRotation (f v).tOdd (f (swapW v)).tEven X := by
    simpa [X, P] using rotation
  obtain ⟨cP, hcP⟩ := MixedCompatEdges.four_edges (f v).tOdd (f (swapW v)).tEven
    (hWordOf v false) (vWordOf v false) (hWordOf (swapW v) true) (vWordOf (swapW v) true)
    X P.num P.den (hWordOf_head_last v false).1 (hWordOf_head_last v false).2
    (hWordOf_head_last (swapW v) true).1 (hWordOf_head_last (swapW v) true).2
    respects.1 respectsR.2 slopes.1 slopesR.2.1 hhalf hrot .hMinus
  have hJq : ∀ w : Word, w.length ≤ q.length → IsJointSlice D f w := by
    intro w hw
    exact (hg w (lt_of_le_of_lt hw hq)).1
  have slopesQ := family_slopes D f q.length hJq (baseSlopes_paper D hS hA) q le_rfl
  obtain ⟨cQ, hcQ⟩ := slopesQ.2.1
  have respectsQ := WeakStepAssembly.slice_respects D f q (hg q hq).1
  have hbottom := MixedCompatEdges.bottom (f q).tEven (hWordOf q true)
    (hWordOf_head_last q true).1 (hWordOf_head_last q true).2 respectsQ.2.2.1 cQ hcQ
  have ha : aP2 (v ++ [Digit.two]) = (P.num, -P.den) := by
    simp [aP2, P, parentsAt_append_singleton, Parents.step, offsetA]
  refine ⟨cP, cQ, ?_, hbottom⟩
  intro x hx he
  have h := hcP x hx (by simpa [X, Y, P, texV2] using he)
  simp only [MixedCompatEdges.edgeHeight] at h
  rw [ha]
  linarith

end FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseStemTraces
