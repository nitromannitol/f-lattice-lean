import FLatticePaper.Tiles.WeakAltCrossMaskAgreement
import FLatticePaper.Tiles.WeakAltReflectedUse

/-! The forward and globally reflected cross comparisons of the even alternate copies. -/

namespace FLatticePaper.Tiles.WeakAltTrueReflectedCross

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.JointFamilyPaper FLatticePaper.Tiles.ClosedPathAlt
open FLatticePaper.Tiles.WeakAltPartialPairBridge FLatticePaper.Tiles.WeakAltCentralContacts
open FLatticePaper.Tiles.WeakAltCoherentHalfTurn FLatticePaper.Tiles.WeakAltReflectedUse
open FLatticePaper.Tiles.AltCorrectedNodeEven FLatticePaper.Tiles.SurgicalWeak

/-- The first original Q-copy offset is the phase-selected odd-parent vector. -/
theorem first_original_offset (w : Word) :
    placedOffset w 0 = if phase w = 1 then texV1Odd (parentsAt w).odd else 0 := by
  by_cases hph : phase w = 1
  · obtain ⟨hD, -, -, -⟩ := altEven_of w hph
    simp [placedOffset, hD, hph]
  · obtain ⟨hD, -, -, -⟩ := altEven_ef w hph
    simp [placedOffset, hD, hph]

/-- The exact closed-path constant in the form consumed by the forward comparison. -/
theorem forward_constant (w : Word) (κ : ℕ → ℤ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant w -
      dotS (affS w) (shiftQ w + placedOffset w 0)) :
    κ 1 - κ 0 = AltShiftValues.shiftQConstant w -
      ClosedPathSum.dot2 (affS w)
        (shiftQ w + if phase w = 1 then texV1Odd (parentsAt w).odd else 0) := by
  simpa [first_original_offset, ClosedPathSum.dot2, dotS] using h01

/-- The global half-turn sends the first Q-copy offset to kept-copy offset `2`. -/
theorem reflected_first_offset (w : Word) :
    copyOffset w 2 = AltGlueEven.De w - centre w - copyOffset w 0 := by
  have h := paired_offsets w 0 (by decide)
  simpa [turnIndex, parentCentre, placedOffset, copyOffset, evenCopyIdx,
    centre, AltGlueOdd.Cq] using h

/-- A reflected mask at kept index `2` becomes the first mask at index `0`. -/
theorem reflected_mask_to_first (w u : Word) (x : Site)
    (hx : x - copyOffset w 2 ∈ oppositeMask w u) :
    (AltGlueEven.De w - x) - copyOffset w 0 ∈ firstMask w u := by
  change centre w - (x - copyOffset w 2) ∈ firstMask w u at hx
  have he : (AltGlueEven.De w - x) - copyOffset w 0 =
      centre w - (x - copyOffset w 2) := by
    rw [reflected_first_offset]
    abel
  rwa [he]

/-- The forward `(0,1)` comparison with the canonical closed-path constant. -/
theorem forward_comparison (f : Word → JSlice) (v u1 u2 : Word)
    (hw : ¬ Standard.IsBase (v ++ [Digit.three]))
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2)) (κ : ℕ → ℤ)
    (hA : EvenAgreement (v ++ [Digit.three]) u1 u2 (f u1).tOdd (f u2).tEven κ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant (v ++ [Digit.three]) -
      dotS (affS (v ++ [Digit.three]))
        (shiftQ (v ++ [Digit.three]) + placedOffset (v ++ [Digit.three]) 0))
    (z : Site)
    (hz0 : z - copyOffset (v ++ [Digit.three]) 0 ∈ firstMask (v ++ [Digit.three]) u2)
    (hz1 : z - copyOffset (v ++ [Digit.three]) 1 ∈ (f u2).tEven.dom) :
    keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 0 z =
      keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 1 z := by
  have h := WeakAltCrossMaskAgreement.forward_cross_mask_agree f v u1 u2 hw hg hr κ hA
    (forward_constant _ κ h01) z hz0 hz1
  simpa [keptField, placedField, evenCopyIdx] using h

/-- The globally reflected comparison on the actual `(2,3)` masks, with the same constants. -/
theorem reflected_comparison (f : Word → JSlice) (v u1 u2 : Word)
    (hw : ¬ Standard.IsBase (v ++ [Digit.three]))
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2)) (κ : ℕ → ℤ)
    (hA : EvenAgreement (v ++ [Digit.three]) u1 u2 (f u1).tOdd (f u2).tEven κ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant (v ++ [Digit.three]) -
      dotS (affS (v ++ [Digit.three]))
        (shiftQ (v ++ [Digit.three]) + placedOffset (v ++ [Digit.three]) 0))
    (hturn : KeptHalfTurn (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ)
    (x : Site)
    (hx2 : x - copyOffset (v ++ [Digit.three]) 2 ∈ oppositeMask (v ++ [Digit.three]) u2)
    (hx3 : x - copyOffset (v ++ [Digit.three]) 3 ∈ (f u2).tEven.dom) :
    keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 2 x =
      keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 3 x := by
  let w := v ++ [Digit.three]
  let y := AltGlueEven.De w - x
  have hu : (regsAt w).2 = some u2 := by rw [hr]
  have hlu := regsAt_lt w u2 (Or.inr hu)
  have hR := (WeakStepAssembly.slice_respects paperJointData f u2 (hg u2 hlu).1).2
  have hy0 : y - copyOffset w 0 ∈ firstMask w u2 := reflected_mask_to_first w u2 x hx2
  have hy0dom : y - copyOffset w 0 ∈ (f u2).tEven.dom :=
    mask_subset_parent f w u2 hR _ hy0
  have h3 := hturn 3 (by decide) x (by
    simpa [keptOffset, keptParent, placedOffset, placedParent, copyOffset, evenCopyIdx] using hx3)
  have hy1dom : y - copyOffset w 1 ∈ (f u2).tEven.dom := by
    simpa [y, keptTurnIndex, keptOffset, keptParent, placedOffset, placedParent,
      copyOffset, evenCopyIdx] using h3.1
  have heq := forward_comparison f v u1 u2 hw hg hr κ hA h01 y hy0 hy1dom
  have href := reflected_cross_copy_agreement w (f u1).tOdd (f u2).tEven κ hturn y
    (by simpa [copyOffset, evenCopyIdx] using hy0dom)
    (by simpa [copyOffset, evenCopyIdx] using hy1dom) heq
  have hback : AltGlueEven.De w - y = x := by dsimp [y]; abel
  rw [hback] at href
  exact href.2.2

/-- One set of exact closed-path constants supplies both required Q cross comparisons. -/
theorem paper_forward_and_reflected (f : Word → JSlice) (v u1 u2 : Word)
    (hw : ¬ Standard.IsBase (v ++ [Digit.three]))
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2)) :
    ∃ κ : ℕ → ℤ,
      EvenAgreement (v ++ [Digit.three]) u1 u2 (f u1).tOdd (f u2).tEven κ ∧
      κ 1 - κ 0 = AltShiftValues.shiftQConstant (v ++ [Digit.three]) -
        dotS (affS (v ++ [Digit.three]))
          (shiftQ (v ++ [Digit.three]) + placedOffset (v ++ [Digit.three]) 0) ∧
      κ 3 - κ 2 = AltShiftValues.shiftQConstant (v ++ [Digit.three]) -
        dotS (affS (v ++ [Digit.three]))
          (shiftQ (v ++ [Digit.three]) + placedOffset (v ++ [Digit.three]) 2) ∧
      PhaseCentralAgreement (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ ∧
      KeptHalfTurn (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ ∧
      (∀ z, z - copyOffset (v ++ [Digit.three]) 0 ∈ firstMask (v ++ [Digit.three]) u2 →
        z - copyOffset (v ++ [Digit.three]) 1 ∈ (f u2).tEven.dom →
        keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 0 z =
          keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 1 z) ∧
      (∀ z, z - copyOffset (v ++ [Digit.three]) 2 ∈ oppositeMask (v ++ [Digit.three]) u2 →
        z - copyOffset (v ++ [Digit.three]) 3 ∈ (f u2).tEven.dom →
        keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 2 z =
          keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 3 z) := by
  obtain ⟨κ, hA, h01, h23, hc, ht⟩ :=
    paper_lastThree_exact_kept_halfTurn f v u1 u2 hg hw hr
  refine ⟨κ, hA, h01, h23, hc, ht, ?_, ?_⟩
  · exact fun z hz0 hz1 => forward_comparison f v u1 u2 hw hg hr κ hA h01 z hz0 hz1
  · exact fun z hz2 hz3 => reflected_comparison f v u1 u2 hw hg hr κ hA h01 ht z hz2 hz3

end FLatticePaper.Tiles.WeakAltTrueReflectedCross
