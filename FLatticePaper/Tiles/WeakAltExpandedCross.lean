import FLatticePaper.Tiles.WeakAltExpandedMasks
import FLatticePaper.Tiles.WeakAltTrueReflectedCross
import FLatticePaper.Tiles.WeakAltTwoParityMarkRotation

/-! The expanded vertical marks cannot create a new contact with the other full even register. -/

namespace FLatticePaper.Tiles.WeakAltExpandedCross

open FLatticePaper.Farey FLatticePaper.Construction
open Standard (IsBase evenTile)
open StandardClause (fracEven)
open SiteInduction SiteStrings
open JointFamily JointInduction JointFamilyPaper ClosedPathAlt
open WeakAltExpandedMasks WeakAltVerticalWindow WeakAltPartialPairBridge
open WeakAltReflectedUse WeakAltCoherentHalfTurn WeakAltCentralContacts
open WeakAltTrueReflectedCross
open SurgicalWeak (regsAt)

/-- The enlarged opposite partial carries the reflected marks of the first partial. -/
def expandedOppositeMask (w u : Word) : Set Site :=
  {z | centre w - z ∈ expandedFirstMask w u}

/-- The right and left enlarged sides have the same description as the two rotated horizontal strings. -/
theorem expanded_charts (w u : Word) (hu : (regsAt w).2 = some u) :
    rightMarks u = WeakAltTwoParityMarkRotation.expandedRight u ∧
    leftMarks u = WeakAltTwoParityMarkRotation.expandedLeft u := by
  have hc : centre w = halfTurnCentre (evenTile u) := by
    rw [StdHalfTurnCentre.stdCentre_even]
    simp [centre, (WeakStepAssembly.regsAt_parents w).2 u hu]
  constructor
  · ext z
    simp only [Set.mem_setOf_eq, rightMarks, WeakAltTwoParityMarkRotation.expandedRight,
      WeakAltRotatedSideSites.registerTurn, eq_comm]
  · ext z
    have hr : z ∈ leftMarks u ↔ centre w - z ∈ rightMarks u := by
      calc
        z ∈ leftMarks u ↔ centre w - (centre w - z) ∈ leftMarks u := by
          rw [show centre w - (centre w - z) = z by abel]
        _ ↔ centre w - z ∈ rightMarks u := left_marks_reflection w u hu _
    rw [hr]
    constructor
    · rintro ⟨x, hx, he⟩
      change x ∈ placedSites (hStringAt (hWordOf (Standard.swapW u) false) (0, 0)) at hx
      refine ⟨halfTurnCentre (Standard.oddTile (Standard.swapW u)) - x,
        (ReflectedCoverConverse.hRev_halfTurn_odd (Standard.swapW u) _).2 (by simpa using hx), ?_⟩
      rw [WeakAltRotatedSideSites.registerTurn_halfTurn, ← hc]
      have he' : centre w - z = WeakAltRotatedSideSites.registerTurn u x := by
        simpa [WeakAltRotatedSideSites.registerTurn, ← add_sub_assoc] using he
      rw [← he']
      abel
    · rintro ⟨x, hx, he⟩
      refine ⟨halfTurnCentre (Standard.oddTile (Standard.swapW u)) - x, ?_, ?_⟩
      · exact (ReflectedCoverConverse.hRev_halfTurn_odd (Standard.swapW u) x).1 hx
      · change centre w - z =
          WeakAltRotatedSideSites.registerTurn u (halfTurnCentre (Standard.oddTile (Standard.swapW u)) - x)
        rw [WeakAltRotatedSideSites.registerTurn_halfTurn, ← hc, he]

/-- Ordinary selected marks are still required by the expanded first partial. -/
theorem firstMask_subset (w u : Word) (hu : (regsAt w).2 = some u) :
    firstMask w u ⊆ expandedFirstMask w u := by
  intro z hz
  rcases hz with hh | hv
  · exact Or.inl hh
  · right
    obtain ⟨hR, hL⟩ := expanded_charts w u hu
    by_cases hph : phase w = 1
    · simp only [if_pos hph] at hv ⊢
      rw [hR]
      exact WeakAltTwoParityMarkRotation.even_forward_vertical_subset_expandedRight u _ hv
    · simp only [if_neg hph] at hv ⊢
      rw [hL]
      exact WeakAltTwoParityMarkRotation.even_reverse_vertical_subset_expandedLeft u _ hv

/-- Any new vertical mark is outside the displaced full even register at kept index one. -/
theorem expanded_vertical_window (w u : Word) (hw : ¬ IsBase w)
    (hu : (regsAt w).2 = some u) (z : Site)
    (hz : if phase w = 1 then z ∈ rightMarks u else z ∈ leftMarks u) :
    ¬ InH (parentsAt w).even (z - (copyOffset w 1 - copyOffset w 0)) := by
  intro hQ
  let q := (parentsAt w).even
  let p := (parentsAt w).odd
  obtain ⟨-, -, hn, hd, -, -, -⟩ := AltPieces.parents_facts hw
  change 0 < q.num at hn
  change q.num < q.den at hd
  have bound (x : Site) (hx : x ∈ leftMarks u) :
      sCo q x < 5 * q.den + 2 * q.num - 2 := by
    have hb := left_marks_grade w u hu x hx
    have hlt : max (5 * q.den - q.num) (3 * q.den + 3 * q.num) <
        5 * q.den + 2 * q.num := by
      apply max_lt <;> omega
    change sCo q x ≤ max (5 * q.den - q.num) (3 * q.den + 3 * q.num) - 2 at hb
    omega
  obtain ⟨hA, hB⟩ := odd_vector_grades w hw
  change 6 * q.den + 2 * q.num ≤ sCo q (texV1Odd p) at hA
  change sCo q (texV2 p) = if phase w = 1 then 2 else -2 at hB
  by_cases hph : phase w = 1
  · simp only [if_pos hph] at hz hB
    rw [WeakAltCrossMaskAgreement.forward_copy_offset, if_pos hph] at hQ
    have hupp := (even_window w hw _ hQ).2
    change sCo q (z - (texV2 p - texV1Odd p)) ≤ tOf q + 2 * q.num + q.den at hupp
    rw [AltShiftGeom.sCo_sub, AltShiftGeom.sCo_sub, hB] at hupp
    have hLeft := bound (centre w - z) ((left_marks_reflection w u hu z).2 hz)
    have hcentre : sCo q (centre w) = tOf q + 2 * q.num := by
      simp only [centre, q, sCo, tOf, texV1Even, texV2, Prod.fst_add, Prod.snd_add]
      ring
    rw [AltShiftGeom.sCo_sub, hcentre] at hLeft
    omega
  · simp only [if_neg hph] at hz hB
    rw [WeakAltCrossMaskAgreement.forward_copy_offset, if_neg hph] at hQ
    have hl := (even_window w hw _ hQ).1
    change -q.den ≤ sCo q (z - (texV1Odd p + texV2 p)) at hl
    rw [AltShiftGeom.sCo_sub, AltShiftGeom.sCo_add, hB] at hl
    exact (not_lt_of_ge (show 5 * q.den + 2 * q.num - 2 ≤ sCo q z by omega)) (bound z hz)

/-- The enlarged first partial has the same forward comparisons with the actual full copy. -/
theorem forward_expanded (f : Word → JSlice) (v u1 u2 : Word)
    (hw : ¬ IsBase (v ++ [Digit.three]))
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2)) (κ : ℕ → ℤ)
    (hA : EvenAgreement (v ++ [Digit.three]) u1 u2 (f u1).tOdd (f u2).tEven κ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant (v ++ [Digit.three]) -
      dotS (affS (v ++ [Digit.three])) (shiftQ (v ++ [Digit.three]) + placedOffset (v ++ [Digit.three]) 0))
    (x : Site)
    (h0 : x - copyOffset (v ++ [Digit.three]) 0 ∈ expandedFirstMask (v ++ [Digit.three]) u2)
    (h1 : x - copyOffset (v ++ [Digit.three]) 1 ∈ (f u2).tEven.dom) :
    keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 0 x =
      keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 1 x := by
  let w := v ++ [Digit.three]
  rcases h0 with hh | hv
  · exact forward_comparison f v u1 u2 hw hg hr κ hA h01 x (Or.inl hh) h1
  · have hu : (regsAt w).2 = some u2 := by rw [hr]
    have hlu := regsAt_lt w u2 (Or.inr hu)
    have hd : (f u2).tEven.dom = (Standard.stateAt w).tEven := by
      rw [(WeakStepAssembly.slice_domains paperJointData f u2 (hg u2 hlu).1).2, paper_S]
      exact ((WeakStepPaper.regsAt_tiles w).2.2.1 u2 hu).symm
    rw [hd] at h1
    have he : (x - copyOffset w 0) - (copyOffset w 1 - copyOffset w 0) = x - copyOffset w 1 := by
      abel
    exact False.elim (expanded_vertical_window w u2 hw hu _ hv (by rw [he]; exact (AltGlueOdd.mem_tEven_iff hw _).1 h1))

/-- The half-turn gives the enlarged reflected comparison from the same constants. -/
theorem reflected_expanded (f : Word → JSlice) (v u1 u2 : Word)
    (hw : ¬ IsBase (v ++ [Digit.three]))
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2)) (κ : ℕ → ℤ)
    (hA : EvenAgreement (v ++ [Digit.three]) u1 u2 (f u1).tOdd (f u2).tEven κ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant (v ++ [Digit.three]) -
      dotS (affS (v ++ [Digit.three])) (shiftQ (v ++ [Digit.three]) + placedOffset (v ++ [Digit.three]) 0))
    (ht : KeptHalfTurn (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ)
    (x : Site)
    (hm2 : x - copyOffset (v ++ [Digit.three]) 2 ∈ expandedOppositeMask (v ++ [Digit.three]) u2)
    (hd2 : x - keptOffset (v ++ [Digit.three]) 2 ∈ (f u2).tEven.dom)
    (hd3 : x - keptOffset (v ++ [Digit.three]) 3 ∈ (f u2).tEven.dom) :
    keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 2 x =
      keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 3 x := by
  let w := v ++ [Digit.three]
  let y := AltGlueEven.De w - x
  have he : y - copyOffset w 0 = centre w - (x - copyOffset w 2) := by
    rw [reflected_first_offset]
    dsimp [y]
    abel
  have hm0 : y - copyOffset w 0 ∈ expandedFirstMask w u2 := by
    rw [he]
    exact hm2
  obtain ⟨-, ht2⟩ := ht 2 (by decide) x hd2
  obtain ⟨hy1, ht3⟩ := ht 3 (by decide) x hd3
  have hy1' : y - copyOffset w 1 ∈ (f u2).tEven.dom := hy1
  have h := forward_expanded f v u1 u2 hw hg hr κ hA h01 y hm0 hy1'
  change 2 * (keptField w (f u1).tOdd (f u2).tEven κ 0 y -
      keptField w (f u1).tOdd (f u2).tEven κ 2 x) = _ at ht2
  change 2 * (keptField w (f u1).tOdd (f u2).tEven κ 1 y -
      keptField w (f u1).tOdd (f u2).tEven κ 3 x) = _ at ht3
  linarith

end FLatticePaper.Tiles.WeakAltExpandedCross
