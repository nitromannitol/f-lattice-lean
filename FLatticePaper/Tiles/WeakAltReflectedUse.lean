import FLatticePaper.Tiles.WeakAltCoherentHalfTurn
import FLatticePaper.Tiles.JointFamilyPaper

/-! # Reflected comparisons for the corrected even alternate copies

The common half-turn transports comparisons in the corrected copy order, using the same constants as the closed path. -/

namespace FLatticePaper.Tiles.WeakAltReflectedUse

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.JointFamilyPaper FLatticePaper.Tiles.ClosedPathAlt
open FLatticePaper.Tiles.WeakAltCoherentHalfTurn FLatticePaper.Tiles.WeakAltCentralContacts
open FLatticePaper.Tiles.AltCorrectedNodeEven FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.Standard (IsBase)

/-- The partner of a copy in the corrected kept-copy order. -/
def keptTurnIndex : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | 4 => 5
  | 5 => 4
  | i => i

/-- The physical field of a copy in the corrected kept-copy order. -/
def keptField (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) (i : ℕ) (z : Site) : ℤ :=
  placedField w P Q κ (evenCopyIdx i) z

/-- The offset of the full parent copy in the corrected kept-copy order. -/
def keptOffset (w : Word) (i : ℕ) : Site := placedOffset w (evenCopyIdx i)

/-- The parent of a copy in the corrected kept-copy order. -/
def keptParent (P Q : PartialOdometer) (i : ℕ) : PartialOdometer := placedParent P Q (evenCopyIdx i)

/-- The half-turn pairing commutes with the permutation from kept to original order. -/
theorem keptTurnIndex_to_original (i : ℕ) (hi : i < 6) :
    turnIndex (evenCopyIdx i) = evenCopyIdx (keptTurnIndex i) := by
  interval_cases i <;> rfl

/-- The kept-order pairing is an involution. -/
theorem keptTurnIndex_involutive (i : ℕ) (hi : i < 6) : keptTurnIndex (keptTurnIndex i) = i := by
  interval_cases i <;> rfl

/-- The common identity on the full standard parent copies in corrected kept-copy order. -/
def KeptHalfTurn (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) : Prop :=
  ∀ i < 6, ∀ z, z - keptOffset w i ∈ (keptParent P Q i).dom →
    (AltGlueEven.De w - z) - keptOffset w (keptTurnIndex i) ∈ (keptParent P Q i).dom ∧
      2 * (keptField w P Q κ (keptTurnIndex i) (AltGlueEven.De w - z) - keptField w P Q κ i z) =
        dotS (altE w) (AltGlueEven.De w) - 2 * dotS (altE w) z

/-- The common half-turn in the original order, transported to the corrected kept-copy order. -/
theorem keptHalfTurn_of_original (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (h : ∀ i < 6, ∀ z, z - placedOffset w i ∈ (placedParent P Q i).dom →
      (AltGlueEven.De w - z) - placedOffset w (turnIndex i) ∈ (placedParent P Q i).dom ∧
        2 * (placedField w P Q κ (turnIndex i) (AltGlueEven.De w - z) - placedField w P Q κ i z) =
          dotS (altE w) (AltGlueEven.De w) - 2 * dotS (altE w) z) : KeptHalfTurn w P Q κ := by
  intro i hi z hz
  have hcopy := h (evenCopyIdx i) (evenCopyIdx_lt i hi) z hz
  rw [keptTurnIndex_to_original i hi] at hcopy
  exact hcopy

/-- The matched central translation returned with the phase's exact closed-path constants. -/
def PhaseCentralAgreement (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) : Prop :=
  if phase w = 1 then
    ∀ x, placedField w P Q κ 1 (x + (texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even)) =
      placedField w P Q κ 2 x
  else
    ∀ x, placedField w P Q κ 2 (x + (texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even)) =
      placedField w P Q κ 1 x

/-- A good family supplies the exact closed-path constants together with the common kept-copy half-turn. -/
theorem paper_lastThree_exact_kept_halfTurn (f : Word → JSlice) (v u1 u2 : Word)
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hw : ¬ IsBase (v ++ [Digit.three]))
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2)) :
    ∃ κ : ℕ → ℤ,
      EvenAgreement (v ++ [Digit.three]) u1 u2 (f u1).tOdd (f u2).tEven κ ∧
      κ 1 - κ 0 = AltShiftValues.shiftQConstant (v ++ [Digit.three]) -
        dotS (affS (v ++ [Digit.three])) (shiftQ (v ++ [Digit.three]) + placedOffset (v ++ [Digit.three]) 0) ∧
      κ 3 - κ 2 = AltShiftValues.shiftQConstant (v ++ [Digit.three]) -
        dotS (affS (v ++ [Digit.three])) (shiftQ (v ++ [Digit.three]) + placedOffset (v ++ [Digit.three]) 2) ∧
      PhaseCentralAgreement (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ ∧
      KeptHalfTurn (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ := by
  let w := v ++ [Digit.three]
  have hr1 : (regsAt w).1 = some u1 := by rw [hr]
  have hr2 : (regsAt w).2 = some u2 := by rw [hr]
  have l1 := JointInduction.regsAt_lt w u1 (Or.inl hr1)
  have l2 := JointInduction.regsAt_lt w u2 (Or.inr hr2)
  have hp := (WeakStepAssembly.regsAt_parents w).1 u1 hr1
  have hq := (WeakStepAssembly.regsAt_parents w).2 u2 hr2
  obtain ⟨_, hdP, -, hhP⟩ := AltSevenFamily.regOdd_data paperJointData paper_S paper_altBase f _ hg u1 l1
  obtain ⟨_, hdQ, -, hhQ⟩ := AltSevenFamily.regEven_data paperJointData paper_S paper_altBase f _ hg u2 l2
  rw [← hp] at hhP
  rw [← hq] at hhQ
  have hP : TileHalfTurnStd.RawHT (f u1).tOdd (AltGlueOdd.Cp w) (aP2 w) := by
    simpa [TileHalfTurnStd.RawHT, AltGlueOdd.Cp, aP2, offsetA] using hhP
  have hQ : TileHalfTurnStd.RawHT (f u2).tEven (AltGlueOdd.Cq w) (aQ2 w) := by
    simpa [TileHalfTurnStd.RawHT, AltGlueOdd.Cq, aQ2, offsetA] using hhQ
  have finish (κ : ℕ → ℤ) (hA : EvenAgreement w u1 u2 (f u1).tOdd (f u2).tEven κ)
      (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 0))
      (h23 : κ 3 - κ 2 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 2))
      (hc : PhaseCentralAgreement w (f u1).tOdd (f u2).tEven κ) :
      ∃ κ : ℕ → ℤ, EvenAgreement w u1 u2 (f u1).tOdd (f u2).tEven κ ∧
        κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 0) ∧
        κ 3 - κ 2 = AltShiftValues.shiftQConstant w - dotS (affS w) (shiftQ w + placedOffset w 2) ∧
        PhaseCentralAgreement w (f u1).tOdd (f u2).tEven κ ∧ KeptHalfTurn w (f u1).tOdd (f u2).tEven κ := by
    refine ⟨κ, hA, h01, h23, hc, ?_⟩
    apply keptHalfTurn_of_original
    exact coherent_from_exact_agreement w u1 u2 _ _ κ hp hq hdP hdQ hP hQ hA h01 h23
  by_cases hph : phase w = 1
  · obtain ⟨κ, hA, h01, h23, hc⟩ := goodBelow_odd_first_closed_with_central
      paperJointData paper_S paper_altBase f w u1 u2 hg hw hr hph
    have hd := (altEven_of w hph).1
    apply finish κ hA
    · simpa [placedOffset, hd, ClosedPathSum.dot2, dotS] using h01
    · simpa [placedOffset, hd, ClosedPathSum.dot2, dotS] using h23
    · simpa [PhaseCentralAgreement, hph, placedField] using hc
  · obtain ⟨κ, hA, h01, h23, hc⟩ := goodBelow_even_first_closed_with_central
      paperJointData paper_S paper_altBase f w u1 u2 hg hw hr hph
    have hd := (altEven_ef w hph).1
    apply finish κ hA
    · simpa [placedOffset, hd, ClosedPathSum.dot2, dotS] using h01
    · simpa [placedOffset, hd, ClosedPathSum.dot2, dotS] using h23
    · simpa [PhaseCentralAgreement, hph, placedField] using hc

/-- A half-turn partner is a copy of the same parent. -/
theorem keptParent_turn (P Q : PartialOdometer) (i : ℕ) (hi : i < 6) :
    keptParent P Q (keptTurnIndex i) = keptParent P Q i := by
  interval_cases i <;> rfl

/-- An equality on two full parent copies transfers to their actual reflected copies. -/
theorem kept_reflected_agreement (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (hturn : KeptHalfTurn w P Q κ) (i j : ℕ) (hi : i < 6) (hj : j < 6) (z : Site)
    (hzi : z - keptOffset w i ∈ (keptParent P Q i).dom)
    (hzj : z - keptOffset w j ∈ (keptParent P Q j).dom)
    (heq : keptField w P Q κ i z = keptField w P Q κ j z) :
    (AltGlueEven.De w - z) - keptOffset w (keptTurnIndex i) ∈ (keptParent P Q (keptTurnIndex i)).dom ∧
    (AltGlueEven.De w - z) - keptOffset w (keptTurnIndex j) ∈ (keptParent P Q (keptTurnIndex j)).dom ∧
    keptField w P Q κ (keptTurnIndex i) (AltGlueEven.De w - z) =
      keptField w P Q κ (keptTurnIndex j) (AltGlueEven.De w - z) := by
  obtain ⟨hmi, hvi⟩ := hturn i hi z hzi
  obtain ⟨hmj, hvj⟩ := hturn j hj z hzj
  refine ⟨?_, ?_, ?_⟩
  · simpa [keptParent_turn P Q i hi] using hmi
  · simpa [keptParent_turn P Q j hj] using hmj
  · exact (reflected_comparison_of_common_halfTurn _ _ _ _ _ _ _ hvi hvj).1 heq

/-- The forward Q-copy comparison `(0,1)` transfers to the reflected cross pair `(2,3)`. -/
theorem reflected_cross_copy_agreement (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (hturn : KeptHalfTurn w P Q κ) (z : Site)
    (hz0 : z - (altEvenD w).getD 0 0 ∈ Q.dom)
    (hz1 : z - (altEvenD w).getD 2 0 ∈ Q.dom)
    (heq : keptField w P Q κ 0 z = keptField w P Q κ 1 z) :
    (AltGlueEven.De w - z) - (altEvenD w).getD 3 0 ∈ Q.dom ∧
    (AltGlueEven.De w - z) - (altEvenD w).getD 1 0 ∈ Q.dom ∧
    keptField w P Q κ 2 (AltGlueEven.De w - z) = keptField w P Q κ 3 (AltGlueEven.De w - z) := by
  have h := kept_reflected_agreement w P Q κ hturn 0 1 (by decide) (by decide) z
    (by simpa [keptOffset, keptParent, placedOffset, placedParent, evenCopyIdx] using hz0)
    (by simpa [keptOffset, keptParent, placedOffset, placedParent, evenCopyIdx] using hz1) heq
  simpa [keptTurnIndex, keptOffset, keptParent, placedOffset, placedParent, evenCopyIdx] using h

/-- A mixed seam comparison `(0,4)` transfers to the reflected mixed seam `(2,5)`. -/
theorem reflected_mixed_seam_agreement (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (hturn : KeptHalfTurn w P Q κ) (z : Site)
    (hz0 : z - (altEvenD w).getD 0 0 ∈ Q.dom)
    (hz4 : z - (altEvenR w).getD 0 0 ∈ P.dom)
    (heq : keptField w P Q κ 0 z = keptField w P Q κ 4 z) :
    (AltGlueEven.De w - z) - (altEvenD w).getD 3 0 ∈ Q.dom ∧
    (AltGlueEven.De w - z) - (altEvenR w).getD 1 0 ∈ P.dom ∧
    keptField w P Q κ 2 (AltGlueEven.De w - z) = keptField w P Q κ 5 (AltGlueEven.De w - z) := by
  have h := kept_reflected_agreement w P Q κ hturn 0 4 (by decide) (by decide) z
    (by simpa [keptOffset, keptParent, placedOffset, placedParent, evenCopyIdx] using hz0)
    (by simpa [keptOffset, keptParent, placedOffset, placedParent, evenCopyIdx] using hz4) heq
  simpa [keptTurnIndex, keptOffset, keptParent, placedOffset, placedParent, evenCopyIdx] using h

/-- The forward singleton on the even-first `(1,2)` odd parent reflects to the cross pair `(2,3)`. -/
theorem reflected_forward_singleton (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (hph : phase w ≠ 1) (hpnum : (parentsAt w).odd.num = 1) (hpden : (parentsAt w).odd.den = 2)
    (hturn : KeptHalfTurn w P Q κ)
    (h5 : ((5, 5) : Site) ∈ Q.dom) (h2 : ((2, 0) : Site) ∈ Q.dom)
    (hforward : Q.val (5, 5) + κ 0 = Q.val (2, 0) + dotS (1, -2) (5, 5) + κ 2) :
    (AltGlueEven.De w - (5, 5)) - (altEvenD w).getD 3 0 ∈ Q.dom ∧
    (AltGlueEven.De w - (5, 5)) - (altEvenD w).getD 1 0 ∈ Q.dom ∧
    keptField w P Q κ 2 (AltGlueEven.De w - (5, 5)) =
      keptField w P Q κ 3 (AltGlueEven.De w - (5, 5)) := by
  obtain ⟨hD, -, hAf, -⟩ := altEven_ef w hph
  apply reflected_cross_copy_agreement w P Q κ hturn (5, 5)
  · simpa [hD] using h5
  · simpa [hD, texV1Odd, texV2, hpnum, hpden] using h2
  · simpa [keptField, placedField, placedAltEven, evenCopyIdx, hD, hAf,
      texV1Odd, texV2, hpnum, hpden, ClosedPathSum.dot2, dotS] using hforward

end FLatticePaper.Tiles.WeakAltReflectedUse
