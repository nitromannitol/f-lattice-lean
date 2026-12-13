import FLatticePaper.Tiles.WeakStepPaper
import FLatticePaper.Tiles.MixedFromCells
import FLatticePaper.Tiles.ClosedPathCycle
import FLatticePaper.Tiles.GlueRespectsStd
import FLatticePaper.Tiles.GlueRespectsAll
import FLatticePaper.Tiles.HKappaAssembly
import FLatticePaper.Tiles.EvenStandardInstance
import FLatticePaper.Tiles.ClosedWalkEven
import FLatticePaper.Tiles.WeakCorrectedEvenOverlap
import FLatticePaper.Tiles.WeakCorrectedCornersEven
import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.TileSlopeZeroPaper
import FLatticePaper.Tiles.VerticalH2
import FLatticePaper.Tiles.StdPseudoAnchoredSets
import FLatticePaper.Tiles.AltItem3

/-! # First-vector compatibility of the glued even child -/

namespace FLatticePaper.Tiles.WeakEvenSideFields

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalWeak SiteInduction ChildGlue
open FLatticePaper.Tiles.GlueRegister FLatticePaper.Tiles.GlueRespectsStd FLatticePaper.Tiles.GlueRespectsAll
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.ClosedPathAssembly (placedEven affEven)

/-- The two triples of copies consisting of one doubled odd parent and one even parent. -/
def EvenSideGroup (first : Bool) (i : ℕ) : Prop :=
  if first then i = 0 ∨ i = 1 ∨ i = 5 else i = 2 ∨ i = 3 ∨ i = 4

/-- The indices of the full copies along the left vertical string. -/
def EvenLeftCopies (w : Word) (i : ℕ) : Prop :=
  if phase w = 1 then EvenSideGroup true i else EvenSideGroup false i

/-- The indices of the full copies along the right vertical string. -/
def EvenRightCopies (w : Word) (i : ℕ) : Prop :=
  if phase w = 1 then EvenSideGroup false i else EvenSideGroup true i

/-- Either triple of even-child copies has a common extension on its full domains. -/
theorem even_side_group_glue (w u1 u2 : Word) (hw : ¬ IsBase w)
    (hreg : regsAt w = (some u1, some u2)) (first : Bool)
    (values : ℕ → Site → ℤ) (hm : MarksAgreeEven w u1 u2 values)
    (hd : DoubledAgreeEven w u1 u2 dblEven values) :
    ∃ field : Site → ℤ, ∀ i, EvenSideGroup first i →
      ∀ x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) i, field x = values i x := by
  let D := pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2)
  let M := pieceSet (evenP w) (evenQ w) (marksOdd u1) (marksEven u2)
  let K := fun i : ℕ => {x : Site | EvenSideGroup first i ∧ x ∈ D i}
  have hP := (WeakStepPaper.regsAt_tiles w).1 u1 (by rw [hreg])
  have hQ := (WeakStepPaper.regsAt_tiles w).2.2.1 u2 (by rw [hreg])
  have hmix := copies_mixed (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) (marksOdd u1) (marksEven u2)
      (MixedFromCells.mixedEven_all w hw u1 u2 hP hQ)
  have h01 : ∀ x ∈ D 0, x ∈ D 1 → values 0 x = values 1 x := by
    exact hd 0 1
      (by norm_num [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length])
      (by norm_num [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length])
      (by decide) (by simp [pieceFlag, ClosedPathCycle.evenP_length]) (by simp [dblEven])
  have h23 : ∀ x ∈ D 2, x ∈ D 3 → values 2 x = values 3 x := by
    exact hd 2 3
      (by norm_num [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length])
      (by norm_num [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length])
      (by decide) (by simp [pieceFlag, ClosedPathCycle.evenP_length]) (by simp [dblEven])
  obtain ⟨field, hfield⟩ := glue_sets ((evenP w).length + (evenQ w).length) K D M (pieceFlag (evenP w)) values
    (fun _ _ hx => hx.2) hmix hm (by
      intro i j _ _ hne hflag x hi hj
      have hpair : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
        have hig : EvenSideGroup first i := hi.1
        have hjg : EvenSideGroup first j := hj.1
        cases first <;> simp only [EvenSideGroup, Bool.false_eq_true, ↓reduceIte] at hig hjg
        all_goals
          rcases hig with rfl | rfl | rfl <;> rcases hjg with rfl | rfl | rfl <;>
            simp [pieceFlag, ClosedPathCycle.evenP_length] at hne hflag ⊢
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h01 x hi.2 hj.2
      · exact (h01 x hj.2 hi.2).symm
      · exact h23 x hi.2 hj.2
      · exact (h23 x hj.2 hi.2).symm)
  refine ⟨field, ?_⟩
  intro i hi x hx
  have hil : i < (evenP w).length + (evenQ w).length := by
    rw [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]
    cases first <;> simp [EvenSideGroup] at hi <;> omega
  exact hfield i hil x ⟨hi, hx⟩

/-- Full-domain values, boundary-string respects, and covers for the two even-child side fields. -/
def EvenSideFields (w u1 u2 : Word) (oP oQ : Site → ℤ) (κ : ℕ → ℤ) (left right : Site → ℤ) : Prop :=
  (∀ i, EvenLeftCopies w i → ∀ x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) i,
    left x = placedEven w oP oQ 0 i x + κ i) ∧
  (∀ i, EvenRightCopies w i → ∀ x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) i,
    right x = placedEven w oP oQ 0 i x + κ i) ∧
  RespectsTiles .vertical true (vRevStringAt (vWordOf w true).reverse 0) left ∧
  RespectsTiles .vertical false (vStringAt (vWordOf w true) (lastPosOf (hStringAt (hWordOf w true) 0))) right ∧
  (∀ x ∈ placedSites (vRevStringAt (vWordOf w true).reverse 0),
    ∃ i, EvenLeftCopies w i ∧ x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) i) ∧
  (∀ x ∈ placedSites (vStringAt (vWordOf w true) (lastPosOf (hStringAt (hWordOf w true) 0))),
    ∃ i, EvenRightCopies w i ∧ x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) i)

/-- The two full-copy fields carry the vertical boundary strings of the even child. -/
theorem even_side_fields_of_agreement (w u1 u2 : Word) (hw : ¬ IsBase w)
    (hreg : regsAt w = (some u1, some u2)) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ)
    (κ : ℕ → ℤ)
    (hm : MarksAgreeEven w u1 u2 (fun i x => placedEven w oP oQ 0 i x + κ i))
    (hd : DoubledAgreeEven w u1 u2 dblEven (fun i x => placedEven w oP oQ 0 i x + κ i)) :
    ∃ left right, EvenSideFields w u1 u2 oP oQ κ left right := by
  obtain ⟨fieldA, hA⟩ := even_side_group_glue w u1 u2 hw hreg true _ hm hd
  obtain ⟨fieldB, hB⟩ := even_side_group_glue w u1 u2 hw hreg false _ hm hd
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  have RP := regData_odd u1 _ oP hRP βP hNP
  have RQ := regData_even u2 _ oQ hRQ βQ hNQ
  have hInP : ∀ x ∈ placedSites (fourStrings (hWordOf u1 false) (vWordOf u1 false)), x ∈ (↑(oddTile u1) : Set GInt) := hRP.1
  have hInQ : ∀ x ∈ placedSites (fourStrings (hWordOf u2 true) (vWordOf u2 true)), x ∈ (↑(evenTile u2) : Set GInt) := hRQ.1
  by_cases hph : phase w = 1
  · have hP := ClosedPathAssembly.evenP_of w hph
    have hQ := ClosedPathAssembly.evenQ_of w hph
    have pc0 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 0 = shiftS (tOddSet u1) (0) := by
      simp [pieceSet, hP, hp, hq, add_assoc]
    have pc1 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 1 = shiftS (tOddSet u1) (texV2 (fracOdd u1)) := by
      simp [pieceSet, hP, hp, hq, add_assoc]
    have pc2 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 2 = shiftS (tOddSet u1) (texV1Even (fracEven u2) + texV2 (fracEven u2)) := by
      simp [pieceSet, hP, hp, hq, add_assoc]
    have pc3 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 3 = shiftS (tOddSet u1) (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1)) := by
      simp [pieceSet, hP, hp, hq, add_assoc]
    have pc4 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 4 = shiftS (tEvenSet u2) (texV1Odd (fracOdd u1)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have pc5 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5 = shiftS (tEvenSet u2) (texV2 (fracOdd u1) + texV2 (fracOdd u1)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have m0l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse (0)), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 0 := by
      intro x hx
      rw [pc0]
      exact mem_copy (Standard.oddTile u1) _ _ (in_left (hWordOf u1 false) (vWordOf u1 false) _ hInP) (0) (by rw [GlueChain.vRevStringAt_shift, zero_add]) x hx
    have m1l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse (texV2 (fracOdd u1))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 1 := by
      intro x hx
      rw [pc1]
      exact mem_copy (Standard.oddTile u1) _ _ (in_left (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV2 (fracOdd u1)) (by rw [GlueChain.vRevStringAt_shift, zero_add]) x hx
    have m5l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse (texV2 (fracOdd u1) + texV2 (fracOdd u1))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5 := by
      intro x hx
      rw [pc5]
      exact mem_copy (Standard.evenTile u2) _ _ (in_left (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV2 (fracOdd u1) + texV2 (fracOdd u1)) (by rw [GlueChain.vRevStringAt_shift, zero_add]) x hx
    have m4r : ∀ x ∈ placedSites (vStringAt (vWordOf u2 true) (texV1Odd (fracOdd u1) + (texV1Even (fracEven u2) - (1, 1)))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 4 := by
      intro x hx
      rw [pc4]
      exact mem_copy (Standard.evenTile u2) _ _ (in_right (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV1Odd (fracOdd u1)) (by rw [GlueChain.vStringAt_shift, RQ.pX, add_comm (texV1Even (fracEven u2) - (1, 1)) (texV1Odd (fracOdd u1))]) x hx
    have m2r : ∀ x ∈ placedSites (vStringAt (vWordOf u1 false) (texV1Even (fracEven u2) + texV2 (fracEven u2) + (texV1Odd (fracOdd u1) - (1, 1)))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 2 := by
      intro x hx
      rw [pc2]
      exact mem_copy (Standard.oddTile u1) _ _ (in_right (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV1Even (fracEven u2) + texV2 (fracEven u2)) (by rw [GlueChain.vStringAt_shift, RP.pX, add_comm (texV1Odd (fracOdd u1) - (1, 1)) (texV1Even (fracEven u2) + texV2 (fracEven u2))]) x hx
    have m3r : ∀ x ∈ placedSites (vStringAt (vWordOf u1 false) (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1) + (texV1Odd (fracOdd u1) - (1, 1)))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 3 := by
      intro x hx
      rw [pc3]
      exact mem_copy (Standard.oddTile u1) _ _ (in_right (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1)) (by rw [GlueChain.vStringAt_shift, RP.pX, add_comm (texV1Odd (fracOdd u1) - (1, 1)) (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1))]) x hx
    refine ⟨fieldA, fieldB, ?_⟩
    dsimp only [EvenSideFields]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [EvenLeftCopies, hph] using hA
    · simpa [EvenRightCopies, hph] using hB
    · apply even_of_left_respects w u1 u2 hreg hph _ _ oP oQ hRP βP hNP hRQ βQ hNQ fieldA κ
      · intro x hx
        rw [hA 0 (by simp [EvenSideGroup]) x (m0l x hx)]
        simp [placedEven, pl, ClosedPathSum.dot2, affEven, hP, hp, hq]
      · intro x hx
        rw [hA 1 (by simp [EvenSideGroup]) x (m1l x hx)]
        simp [placedEven, pl, ClosedPathSum.dot2, affEven, hP, hp, hq]; ring
      · intro x hx
        rw [hA 5 (by simp [EvenSideGroup]) x (m5l x hx)]
        simp [placedEven, pl, ClosedPathSum.dot2, affEven, hQ, hp]; ring
    · apply even_of_right_respects w u1 u2 hreg hph _ _ oP oQ hRP βP hNP hRQ βQ hNQ fieldB κ
      · intro x hx
        rw [hB 4 (by simp [EvenSideGroup]) x (m4r x hx)]
        simp [placedEven, pl, ClosedPathSum.dot2, affEven, hQ, hp]
      · intro x hx
        rw [hB 2 (by simp [EvenSideGroup]) x (m2r x hx)]
        simp [placedEven, pl, ClosedPathSum.dot2, affEven, hP, hp, hq]; ring
      · intro x hx
        rw [hB 3 (by simp [EvenSideGroup]) x (m3r x hx)]
        simp [placedEven, pl, ClosedPathSum.dot2, affEven, hP, hp, hq]; ring
    · intro x hx
      have hdecomp := (GlueStringDecomp.even_of w u1 u2 hreg hph).2.1
      rw [hdecomp] at hx
      simp only [ps_append, List.mem_append, or_assoc] at hx
      rcases hx with hfirst | hsecond | hthird
      · exact ⟨0, by simp [EvenLeftCopies, EvenSideGroup, hph], m0l x hfirst⟩
      · exact ⟨1, by simp [EvenLeftCopies, EvenSideGroup, hph], m1l x hsecond⟩
      · exact ⟨5, by simp [EvenLeftCopies, EvenSideGroup, hph], m5l x hthird⟩
    · intro x hx
      have hdecomp := (GlueStringDecomp.even_of w u1 u2 hreg hph).2.2.1
      rw [hdecomp] at hx
      simp only [ps_append, List.mem_append, or_assoc] at hx
      rcases hx with hfirst | hsecond | hthird
      · exact ⟨4, by simp [EvenRightCopies, EvenSideGroup, hph], m4r x hfirst⟩
      · exact ⟨2, by simp [EvenRightCopies, EvenSideGroup, hph], m2r x hsecond⟩
      · exact ⟨3, by simp [EvenRightCopies, EvenSideGroup, hph], m3r x hthird⟩
  · have hP := ClosedPathAssembly.evenP_ef w hph
    have hQ := ClosedPathAssembly.evenQ_ef w hph
    have pc0 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 0 = shiftS (tOddSet u1) (texV1Even (fracEven u2)) := by
      simp [pieceSet, hP, hp, hq]
    have pc1 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 1 = shiftS (tOddSet u1) (texV1Even (fracEven u2) + texV2 (fracOdd u1)) := by
      simp [pieceSet, hP, hp, hq]
    have pc2 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 2 = shiftS (tOddSet u1) (texV2 (fracEven u2)) := by
      simp [pieceSet, hP, hp, hq]
    have pc3 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 3 = shiftS (tOddSet u1) (texV2 (fracEven u2) + texV2 (fracOdd u1)) := by
      simp [pieceSet, hP, hp, hq]
    have pc4 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 4 = shiftS (tEvenSet u2) (0) := by
      simp [pieceSet, hP, hQ, hp, hq]
    have pc5 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5 = shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have m4l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse (0)), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 4 := by
      intro x hx
      rw [pc4]
      exact mem_copy (Standard.evenTile u2) _ _ (in_left (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (0) (by rw [GlueChain.vRevStringAt_shift, zero_add]) x hx
    have m2l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse (texV2 (fracEven u2))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 2 := by
      intro x hx
      rw [pc2]
      exact mem_copy (Standard.oddTile u1) _ _ (in_left (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV2 (fracEven u2)) (by rw [GlueChain.vRevStringAt_shift, zero_add]) x hx
    have m3l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse (texV2 (fracEven u2) + texV2 (fracOdd u1))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 3 := by
      intro x hx
      rw [pc3]
      exact mem_copy (Standard.oddTile u1) _ _ (in_left (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV2 (fracEven u2) + texV2 (fracOdd u1)) (by rw [GlueChain.vRevStringAt_shift, zero_add]) x hx
    have m0r : ∀ x ∈ placedSites (vStringAt (vWordOf u1 false) (texV1Even (fracEven u2) + (texV1Odd (fracOdd u1) - (1, 1)))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 0 := by
      intro x hx
      rw [pc0]
      exact mem_copy (Standard.oddTile u1) _ _ (in_right (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV1Even (fracEven u2)) (by rw [GlueChain.vStringAt_shift, RP.pX, add_comm (texV1Odd (fracOdd u1) - (1, 1)) (texV1Even (fracEven u2))]) x hx
    have m1r : ∀ x ∈ placedSites (vStringAt (vWordOf u1 false) (texV1Even (fracEven u2) + texV2 (fracOdd u1) + (texV1Odd (fracOdd u1) - (1, 1)))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 1 := by
      intro x hx
      rw [pc1]
      exact mem_copy (Standard.oddTile u1) _ _ (in_right (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV1Even (fracEven u2) + texV2 (fracOdd u1)) (by rw [GlueChain.vStringAt_shift, RP.pX, add_comm (texV1Odd (fracOdd u1) - (1, 1)) (texV1Even (fracEven u2) + texV2 (fracOdd u1))]) x hx
    have m5r : ∀ x ∈ placedSites (vStringAt (vWordOf u2 true) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + (texV1Even (fracEven u2) - (1, 1)))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5 := by
      intro x hx
      rw [pc5]
      exact mem_copy (Standard.evenTile u2) _ _ (in_right (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1)) (by rw [GlueChain.vStringAt_shift, RQ.pX, add_comm (texV1Even (fracEven u2) - (1, 1)) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1))]) x hx
    refine ⟨fieldB, fieldA, ?_⟩
    dsimp only [EvenSideFields]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [EvenLeftCopies, hph] using hB
    · simpa [EvenRightCopies, hph] using hA
    · apply even_ef_left_respects w u1 u2 hreg hph _ _ oP oQ hRP βP hNP hRQ βQ hNQ fieldB κ
      · intro x hx
        rw [hB 4 (by simp [EvenSideGroup]) x (m4l x hx)]
        simp [placedEven, pl, ClosedPathSum.dot2, affEven, hQ, hp]
      · intro x hx
        rw [hB 2 (by simp [EvenSideGroup]) x (m2l x hx)]
        simp [placedEven, pl, ClosedPathSum.dot2, affEven, hP, hp, hq]; ring
      · intro x hx
        rw [hB 3 (by simp [EvenSideGroup]) x (m3l x hx)]
        simp [placedEven, pl, ClosedPathSum.dot2, affEven, hP, hp, hq]; ring
    · apply even_ef_right_respects w u1 u2 hreg hph _ _ oP oQ hRP βP hNP hRQ βQ hNQ fieldA κ
      · intro x hx
        rw [hA 0 (by simp [EvenSideGroup]) x (m0r x hx)]
        simp [placedEven, pl, ClosedPathSum.dot2, affEven, hP, hp, hq]
      · intro x hx
        rw [hA 1 (by simp [EvenSideGroup]) x (m1r x hx)]
        simp [placedEven, pl, ClosedPathSum.dot2, affEven, hP, hp, hq]; ring
      · intro x hx
        rw [hA 5 (by simp [EvenSideGroup]) x (m5r x hx)]
        simp [placedEven, pl, ClosedPathSum.dot2, affEven, hQ, hp]; ring
    · intro x hx
      have hdecomp := (GlueStringDecomp.even_ef w u1 u2 hreg hph).2.1
      rw [hdecomp] at hx
      simp only [ps_append, List.mem_append, or_assoc] at hx
      rcases hx with hfirst | hsecond | hthird
      · exact ⟨4, by simp [EvenLeftCopies, EvenSideGroup, hph], m4l x hfirst⟩
      · exact ⟨2, by simp [EvenLeftCopies, EvenSideGroup, hph], m2l x hsecond⟩
      · exact ⟨3, by simp [EvenLeftCopies, EvenSideGroup, hph], m3l x hthird⟩
    · intro x hx
      have hdecomp := (GlueStringDecomp.even_ef w u1 u2 hreg hph).2.2.1
      rw [hdecomp] at hx
      simp only [ps_append, List.mem_append, or_assoc] at hx
      rcases hx with hfirst | hsecond | hthird
      · exact ⟨0, by simp [EvenRightCopies, EvenSideGroup, hph], m0r x hfirst⟩
      · exact ⟨1, by simp [EvenRightCopies, EvenSideGroup, hph], m1r x hsecond⟩
      · exact ⟨5, by simp [EvenRightCopies, EvenSideGroup, hph], m5r x hthird⟩

/-- The side fields for the actual placed values and constants of `GluedChildren`. -/
theorem even_side_fields_of_glued_children (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hw : ¬ IsBase w) (hreg : regsAt w = (some u1, some u2))
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : WeakStepAssembly.GluedChildren f w u1 u2 κo κe go ge)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, (f u1).tOdd.val x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, (f u2).tEven.val x = zTileOdo ZTile.one x + βQ) :
    ∃ left right, EvenSideFields w u1 u2 (f u1).tOdd.val (f u2).tEven.val κe left right := by
  exact even_side_fields_of_agreement w u1 u2 hw hreg (f u1).tOdd.val (f u2).tEven.val
    hRP βP hNP hRQ βQ hNQ κe hglue.2.2.2.1 hglue.2.2.2.2.1

/-- The side fields obtained from the shorter members of a joint family. -/
theorem even_side_fields_of_goodBelow (D : JointFamily.JointData) (hS : D.S = WeakStepPaper.paperS)
    (hsl : WeakStepAssembly.TileSlopeZero D) (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hgood : JointInduction.GoodBelow D f w.length) (hw : ¬ IsBase w)
    (hreg : regsAt w = (some u1, some u2))
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : WeakStepAssembly.GluedChildren f w u1 u2 κo κe go ge) :
    ∃ left right, EvenSideFields w u1 u2 (f u1).tOdd.val (f u2).tEven.val κe left right := by
  have hl1 : u1.length < w.length := JointInduction.regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  obtain ⟨hS1, -⟩ := hgood u1 hl1
  obtain ⟨hS2, -⟩ := hgood u2 hl2
  have hdO : (f u1).tOdd.dom = oddTile u1 := by
    rw [(WeakStepAssembly.slice_domains D f u1 hS1).1, hS]
    rfl
  have hdE : (f u2).tEven.dom = evenTile u2 := by
    rw [(WeakStepAssembly.slice_domains D f u2 hS2).2, hS]
    rfl
  have hRP := (WeakStepAssembly.slice_respects D f u1 hS1).1
  have hRQ := (WeakStepAssembly.slice_respects D f u2 hS2).2
  rw [hdO] at hRP
  rw [hdE] at hRQ
  obtain ⟨⟨βP, hNP⟩, -⟩ := hsl f w.length hgood u1 hl1
  obtain ⟨-, ⟨βQ, hNQ⟩⟩ := hsl f w.length hgood u2 hl2
  exact even_side_fields_of_glued_children f w u1 u2 hw hreg κo κe go ge hglue
    hRP βP (normal_of _ _ hNP) hRQ βQ (normal_of _ _ hNQ)

end FLatticePaper.Tiles.WeakEvenSideFields

namespace FLatticePaper.Tiles

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles.StandardClause
  FLatticePaper.Tiles.CellDerivation FLatticePaper.Tiles.SiteStrings FLatticePaper.Tiles.StandardBoundary
  FLatticePaper.Tiles.TexVPositions FLatticePaper.Tiles.OverlapStrings FLatticePaper.Tiles.Standard
  FLatticePaper.Tiles.StandardAll FLatticePaper.Tiles.CommonExtFamily FLatticePaper.Tiles.CommonExtStandard
  FLatticePaper.Tiles.PointNonNeighbour FLatticePaper.Tiles.CommonExtWitness

/-- The even first-vector difference from separate right and left boundary fields. -/
theorem vertical_kappa_even_of_fields (w : FLatticePaper.Farey.Word) (gR gL : GInt → ℤ)
    (hVr : RespectsTiles Orientation.vertical true (vRevStringAt (vWordOf w true).reverse 0) gL)
    (hVf : RespectsTiles Orientation.vertical false
      (vStringAt (vWordOf w true) (lastPosOf (hStringAt (hWordOf w true) 0))) gR)
    (hcorner : tileAffine gR (ZTile.zero, lastPosOf (hStringAt (hWordOf w true) 0)) =
      tileAffine gL (ZTile.one, 0))
    (H2X : ∀ z, BoundaryVertex (↑(cellTileOf (evenTile w)) : Set GInt) z → z - texV1Even (fracEven w) ∈ evenTile w →
      tileCovers (vStringAt (vWordOf w true) (lastPosOf (hStringAt (hWordOf w true) 0))) z)
    (H2Y : ∀ z, BoundaryVertex ({t : GInt | t - texV1Even (fracEven w) ∈ cellTileOf (evenTile w)} : Set GInt) z → z ∈ evenTile w →
      tileCovers (vRevStringAt (vWordOf w true).reverse (texV1Even (fracEven w))) z) :
    ∃ κ : ℤ, ∀ z : GInt, z ∈ (↑(evenTile w) : Set GInt) → z - texV1Even (fracEven w) ∈ (↑(evenTile w) : Set GInt) →
      gR z - gL (z - texV1Even (fracEven w)) = κ := by
  obtain ⟨FA, P, M, FB, hFAodo, hFB, htsP, htsM, -, hFAts, hFBts, hFAR, hPR, hFBR, hMR, hWP, hWM, hCr, hlin⟩ :=
    vlin_standard_vertical_even_of_fields w gR gL hVr hVf hcorner
  rw [almostV1_evenBottom_eq] at hFB hFBts
  have hFB0 : ∀ k < FB.n, ∀ x ∈ FB.dom k,
      gL (x - texV1Even (fracEven w)) + (0 : GInt).1 * x.1 + (0 : GInt).2 * x.2 = FB.odo k x := by
    intro k hk x hx
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
    exact hFB k hk x hx
  have hadjP : ∀ k, k + 1 < P.n → (∃ x, x ∈ P.dom k ∧ x ∈ P.dom (k + 1)) ∨
      ∃ x, x ∈ P.dom k ∧ ∃ y, y ∈ P.dom (k + 1) ∧ unitApart x y :=
    fun k hk => adj_vStringAt (vWordOf w true) _ P (htsP.trans hFAts) k hk
  have hadjM : ∀ k, k + 1 < M.n → (∃ x, x ∈ M.dom k ∧ x ∈ M.dom (k + 1)) ∨
      ∃ x, x ∈ M.dom k ∧ ∃ y, y ∈ M.dom (k + 1) ∧ unitApart x y :=
    fun k hk => adj_vRevStringAt (vWordOf w true).reverse _ M (htsM.trans hFBts) k hk
  have hcov : ∀ z, (z ∈ (↑(evenTile w) : Set GInt) ∧ z - texV1Even (fracEven w) ∈ (↑(evenTile w) : Set GInt)) →
      (∃ k < FA.n, z ∈ FA.dom k) ∧ (∃ j < FB.n, z ∈ FB.dom j) := by
    intro z hz
    have hO := evenTile_common_in_strings w {z | ∃ k < FA.n, z ∈ FA.dom k} {z | ∃ j < FB.n, z ∈ FB.dom j}
      (fun z' hz' hz'' => (covers_iff_dom FA _ hFAts z').2 (H2X z' hz' hz''))
      (fun z' hz' hz'' => (covers_iff_dom FB _ hFBts z').2 (H2Y z' hz' hz''))
      z (Finset.mem_coe.1 hz.1) (Finset.mem_coe.1 hz.2)
    exact ⟨hO.1, hO.2⟩
  obtain ⟨κ, hκ⟩ := PTFamily.hkappa_of_two_fields gR gL (texV1Even (fracEven w)) 0
    (fun z => z ∈ (↑(evenTile w) : Set GInt) ∧ z - texV1Even (fracEven w) ∈ (↑(evenTile w) : Set GInt))
    FA P M FB Orientation.vertical false true hFAodo hFB0 htsP htsM hFAR hPR hFBR hMR hWP hWM hadjP hadjM
    hCr hcov hlin
  exact ⟨κ, fun z hz1 hz2 => by simpa using hκ z ⟨hz1, hz2⟩⟩

end FLatticePaper.Tiles

namespace FLatticePaper.Tiles.WeakEvenSideFields

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalWeak SiteInduction ChildGlue SiteStrings StandardClause OverlapStrings
open FLatticePaper.Tiles.ClosedPathAssembly (placedEven)

/-- The endpoints of a first-vector edge in the even tile lie on the left and right boundary strings. -/
theorem even_first_overlap_in_strings (w : Word) (x : Site)
    (hx : x ∈ evenTile w) (hxv : x + texV1Even (fracEven w) ∈ evenTile w) :
    x ∈ placedSites (vRevStringAt (vWordOf w true).reverse 0) ∧
      x + texV1Even (fracEven w) ∈ placedSites
        (vStringAt (vWordOf w true) (lastPosOf (hStringAt (hWordOf w true) 0))) := by
  let v := texV1Even (fracEven w)
  let left := vRevStringAt (vWordOf w true).reverse v
  let right := vStringAt (vWordOf w true) (lastPosOf (hStringAt (hWordOf w true) 0))
  have hx' : x + v - v ∈ evenTile w := by simpa using hx
  obtain ⟨hR, hL⟩ := evenTile_common_in_strings w {y | tileCovers right y} {y | tileCovers left y}
    (VerticalH2.vertical_H2X_even w) (VerticalH2.vertical_H2Y_even w) (x + v) hxv hx'
  have hL' := (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers left (x + v)).2 hL
  have hshift := vRevStringAt_add (vWordOf w true).reverse 0 v
  rw [zero_add] at hshift
  rw [show left = vRevStringAt (vWordOf w true).reverse v from rfl,
    hshift, AltItem3.mem_placedSites_map, add_sub_cancel_right] at hL'
  exact ⟨hL', (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers right (x + v)).2 hR⟩

/-- Independent fields on the even child's sides give the first-vector difference of the actual glue
when their corner slopes agree and they give its values on the paired sites. -/
theorem even_lattice_v1_of_side_fields (w : Word) (ge gR gL : Site → ℤ)
    (hL : RespectsTiles .vertical true (vRevStringAt (vWordOf w true).reverse 0) gL)
    (hR : RespectsTiles .vertical false
      (vStringAt (vWordOf w true) (lastPosOf (hStringAt (hWordOf w true) 0))) gR)
    (hcorner : tileAffine gR (ZTile.zero, lastPosOf (hStringAt (hWordOf w true) 0)) =
      tileAffine gL (ZTile.one, 0))
    (hvalues : ∀ x ∈ evenTile w, x + texV1Even (fracEven w) ∈ evenTile w →
      gL x = ge x ∧ gR (x + texV1Even (fracEven w)) = ge (x + texV1Even (fracEven w))) :
    JointFamily.LatticeSelfCompatible (⟨evenTile w, ge⟩ : PartialOdometer) (texV1Even (fracEven w)) 0 := by
  obtain ⟨κ, hκ⟩ := vertical_kappa_even_of_fields w gR gL hL hR hcorner
    (VerticalH2.vertical_H2X_even w) (VerticalH2.vertical_H2Y_even w)
  refine ⟨κ, fun x hx hxv => ?_⟩
  change x ∈ evenTile w at hx
  change x + texV1Even (fracEven w) ∈ evenTile w at hxv
  have h := hκ (x + texV1Even (fracEven w)) (Finset.mem_coe.2 hxv) (by simpa using hx)
  obtain ⟨hl, hr⟩ := hvalues x hx hxv
  rw [add_sub_cancel_right, hl, hr] at h
  simpa [dotS] using h


/-- A copy meeting a first-vector overlap is retained under the appropriate phase condition. -/
private theorem even_first_overlap_copy_kept (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.two)
    (i : ℕ) (hi : i < 6) (x : Site) (hx : x ∈ evenTile w)
    (hlate : (i = 2 ∨ i = 3) →
      (phase w ≠ 1 ∧ x + texV1Even (fracEven w) ∈ evenTile w) ∨
      (phase w = 1 ∧ x - texV1Even (fracEven w) ∈ evenTile w))
    (hcopy : x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) i) :
    x ∈ keptSet (pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2))
      (pieceFlag (evenP w)) dblEven i := by
  interval_cases i
  · exact WeakCorrectedCornersEven.initial_copies_kept w u1 u2 0 (by simp) x hcopy
  · refine ⟨hcopy, ?_⟩
    rintro ⟨j, hj, _, hnd, _⟩
    have hj0 : j = 0 := by omega
    subst j
    exact hnd (by simp [dblEven])
  · exact WeakCorrectedEvenOverlap.late_odd_kept_first_overlap w u1 u2 hreg hlast 2
      (by simp) x hx (hlate (by simp)) hcopy
  · exact WeakCorrectedEvenOverlap.late_odd_kept_first_overlap w u1 u2 hreg hlast 3
      (by simp) x hx (hlate (by simp)) hcopy
  · exact WeakCorrectedCornersEven.initial_copies_kept w u1 u2 4 (by simp) x hcopy
  · exact WeakCorrectedEvenOverlap.even_parent_copy_five_kept w u1 u2 hreg hlast x hcopy

/-- The actual even-child glue is compatible along its first lattice vector after a final two. -/
theorem even_lattice_v1_paper (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hgood : JointInduction.GoodBelow JointFamilyPaper.paperJointData f w.length)
    (hc : JointFamily.CorrectedAfterTwo w) (hreg : regsAt w = (some u1, some u2))
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : WeakStepAssembly.GluedChildren f w u1 u2 κo κe go ge) :
    JointFamily.LatticeSelfCompatible (⟨evenTile w, ge⟩ : PartialOdometer)
      (texV1Even (fracEven w)) 0 := by
  let D := JointFamilyPaper.paperJointData
  have hsl : WeakStepAssembly.TileSlopeZero D :=
    TileSlopeZeroPaper.tileSlopeZero_paper D JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase
  obtain ⟨left, right, hfields⟩ := even_side_fields_of_goodBelow D JointFamilyPaper.paper_S
    hsl f w u1 u2 hgood hc.1 hreg κo κe go ge hglue
  obtain ⟨hLv, hRv, hL, hR, hLcover, hRcover⟩ := hfields
  have hl1 : u1.length < w.length := JointInduction.regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  have hRP := (WeakStepAssembly.slice_respects D f u1 (hgood u1 hl1).1).1
  have hRQ := (WeakStepAssembly.slice_respects D f u2 (hgood u2 hl2).1).2
  have hdO : (f u1).tOdd.dom = oddTile u1 := by
    rw [(WeakStepAssembly.slice_domains D f u1 (hgood u1 hl1).1).1, JointFamilyPaper.paper_S]
    rfl
  have hdE : (f u2).tEven.dom = evenTile u2 := by
    rw [(WeakStepAssembly.slice_domains D f u2 (hgood u2 hl2).1).2, JointFamilyPaper.paper_S]
    rfl
  rw [hdO] at hRP
  rw [hdE] at hRQ
  have hsameL (i : ℕ) (hi : EvenLeftCopies w i) (x : Site)
      (hk : x ∈ keptSet (pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2))
        (pieceFlag (evenP w)) dblEven i) : left x = ge x := by
    have hi6 : i < 6 := by
      by_cases hp : phase w = 1 <;> simp [EvenLeftCopies, EvenSideGroup, hp] at hi <;> omega
    have hil : i < (evenP w).length + (evenQ w).length := by
      rw [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]
      omega
    exact (hLv i hi x hk.1).trans (hglue.2.2.2.2.2 i hil x hk).symm
  have hsameR (i : ℕ) (hi : EvenRightCopies w i) (x : Site)
      (hk : x ∈ keptSet (pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2))
        (pieceFlag (evenP w)) dblEven i) : right x = ge x := by
    have hi6 : i < 6 := by
      by_cases hp : phase w = 1 <;> simp [EvenRightCopies, EvenSideGroup, hp] at hi <;> omega
    have hil : i < (evenP w).length + (evenQ w).length := by
      rw [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]
      omega
    exact (hRv i hi x hk.1).trans (hglue.2.2.2.2.2 i hil x hk).symm
  have hA : ∀ x ∈ placedSites [(WeakCorrectedCornersOdd.stdCorners w true).1], left x = ge x := by
    intro x hx
    by_cases hp : phase w = 1
    · have hk := (WeakCorrectedCornersEven.forward_corners_kept_odd w u1 u2 hreg hp
        (f u1).tOdd.val (f u2).tEven.val hRP hRQ).1 x hx
      exact hsameL 0 (by simp [EvenLeftCopies, EvenSideGroup, hp]) x hk
    · have hk := (WeakCorrectedCornersEven.forward_corners_kept_even w u1 u2 hreg hp
        (f u1).tOdd.val (f u2).tEven.val hRP hRQ).1 x hx
      exact hsameL 4 (by simp [EvenLeftCopies, EvenSideGroup, hp]) x hk
  have hB : ∀ x ∈ placedSites [(WeakCorrectedCornersOdd.stdCorners w true).2.1], right x = ge x := by
    intro x hx
    by_cases hp : phase w = 1
    · have hk := (WeakCorrectedCornersEven.forward_corners_kept_odd w u1 u2 hreg hp
        (f u1).tOdd.val (f u2).tEven.val hRP hRQ).2 x hx
      exact hsameR 4 (by simp [EvenRightCopies, EvenSideGroup, hp]) x hk
    · have hk := (WeakCorrectedCornersEven.forward_corners_kept_even w u1 u2 hreg hp
        (f u1).tOdd.val (f u2).tEven.val hRP hRQ).2 x hx
      exact hsameR 0 (by simp [EvenRightCopies, EvenSideGroup, hp]) x hk
  have hAffineA : tileAffine left (WeakCorrectedCornersOdd.stdCorners w true).1 =
      tileAffine ge (WeakCorrectedCornersOdd.stdCorners w true).1 := by
    unfold tileAffine
    rw [slopeOf_congr left ge _ hA]
  have hAffineB : tileAffine right (WeakCorrectedCornersOdd.stdCorners w true).2.1 =
      tileAffine ge (WeakCorrectedCornersOdd.stdCorners w true).2.1 := by
    unfold tileAffine
    rw [slopeOf_congr right ge _ hB]
  have htypes := WeakCorrectedCornersOdd.corner_types w true
  have hAB := (WeakCorrectedCornersEven.corner_affine_paper f w u1 u2 hgood hreg
    κo κe go ge hglue).1
  have hcorner : tileAffine right
      (ZTile.zero, lastPosOf (hStringAt (hWordOf w true) 0)) =
      tileAffine left (ZTile.one, 0) := by
    rw [← htypes.2.1, ← htypes.1, hAffineB, hAffineA]
    exact sub_eq_zero.mp hAB
  apply even_lattice_v1_of_side_fields w ge right left hL hR hcorner
  intro x hx hxv
  obtain ⟨hxL, hxR⟩ := even_first_overlap_in_strings w x hx hxv
  obtain ⟨i, hi, hcopy⟩ := hLcover x hxL
  have hi6 : i < 6 := by
    by_cases hp : phase w = 1 <;> simp [EvenLeftCopies, EvenSideGroup, hp] at hi <;> omega
  have hlate : (i = 2 ∨ i = 3) →
      (phase w ≠ 1 ∧ x + texV1Even (fracEven w) ∈ evenTile w) ∨
      (phase w = 1 ∧ x - texV1Even (fracEven w) ∈ evenTile w) := by
    intro h23
    by_cases hp : phase w = 1
    · have hg : i = 0 ∨ i = 1 ∨ i = 5 := by
        simpa [EvenLeftCopies, EvenSideGroup, hp] using hi
      omega
    · exact Or.inl ⟨hp, hxv⟩
  have hk := even_first_overlap_copy_kept w u1 u2 hreg hc.2 i hi6 x hx hlate hcopy
  obtain ⟨j, hj, hcopy'⟩ := hRcover (x + texV1Even (fracEven w)) hxR
  have hj6 : j < 6 := by
    by_cases hp : phase w = 1 <;> simp [EvenRightCopies, EvenSideGroup, hp] at hj <;> omega
  have hback : x + texV1Even (fracEven w) - texV1Even (fracEven w) ∈ evenTile w := by
    simpa using hx
  have hlate' : (j = 2 ∨ j = 3) →
      (phase w ≠ 1 ∧ (x + texV1Even (fracEven w)) + texV1Even (fracEven w) ∈ evenTile w) ∨
      (phase w = 1 ∧ (x + texV1Even (fracEven w)) - texV1Even (fracEven w) ∈ evenTile w) := by
    intro h23
    by_cases hp : phase w = 1
    · exact Or.inr ⟨hp, hback⟩
    · have hg : j = 0 ∨ j = 1 ∨ j = 5 := by
        simpa [EvenRightCopies, EvenSideGroup, hp] using hj
      omega
  have hk' := even_first_overlap_copy_kept w u1 u2 hreg hc.2 j hj6
    (x + texV1Even (fracEven w)) hxv hlate' hcopy'
  exact ⟨hsameL i hi x hk, hsameR j hj (x + texV1Even (fracEven w)) hk'⟩

end FLatticePaper.Tiles.WeakEvenSideFields
