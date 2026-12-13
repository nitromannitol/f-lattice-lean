import FLatticePaper.Tiles.WeakCorrectedEvenOverlap
import FLatticePaper.Tiles.WeakCorrectedCornersEven
import FLatticePaper.Tiles.GlueRespectsAll

/-! # Horizontal fields for the weak even child

The lower field is the weak glue. The upper field joins the two full copies supporting
the reversed horizontal string, and agrees with the weak glue on the second-vector overlap
and on the upper-right corner tile.
-/

namespace FLatticePaper.Tiles.WeakCorrectedEvenHorizontal

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SiteStrings FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.ChildGlue FLatticePaper.Tiles.WeakStepAssembly
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.GlueRespectsStd
open FLatticePaper.Tiles.GlueRespectsAll FLatticePaper.Tiles.GlueRegister
open FLatticePaper.Tiles.WeakCorrectedCornersEven
open FLatticePaper.Tiles.WeakCorrectedCornersOdd (stdCorners)
open FLatticePaper.Tiles.WeakCorrectedEvenOverlap
open FLatticePaper.Tiles.ClosedPathAssembly (placedEven affEven)
open FLatticePaper.Tiles.SiteInduction (shiftS)

/-- The full upper copies of the odd and even parents, joined along their mixed overlap. -/
noncomputable def upperField (f : Word → JSlice) (w u1 u2 : Word) (κe : ℕ → ℤ) : GInt → ℤ := by
  classical
  exact fun x => if x ∈ evenCopy w u1 u2 3 then
    placedEven w (f u1).tOdd.val (f u2).tEven.val 0 3 x + κe 3
  else
    placedEven w (f u1).tOdd.val (f u2).tEven.val 0 5 x + κe 5

/-- The two upper placed values agree on their full mixed-parent overlap. -/
theorem upper_copies_agree (f : Word → JSlice) (w u1 u2 : Word)
    (hw : ¬ IsBase w) (hreg : regsAt w = (some u1, some u2))
    (κo κe : ℕ → ℤ) (go ge : GInt → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge)
    (x : GInt) (h3 : x ∈ evenCopy w u1 u2 3) (h5 : x ∈ evenCopy w u1 u2 5) :
    placedEven w (f u1).tOdd.val (f u2).tEven.val 0 3 x + κe 3 =
      placedEven w (f u1).tOdd.val (f u2).tEven.val 0 5 x + κe 5 := by
  have hT1 := (WeakStepPaper.regsAt_tiles w).1 u1 (by rw [hreg])
  have hT2 := (WeakStepPaper.regsAt_tiles w).2.2.1 u2 (by rw [hreg])
  have hlen : (evenP w).length + (evenQ w).length = 6 := by
    rw [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]
  have hfl : pieceFlag (evenP w) 3 ≠ pieceFlag (evenP w) 5 := by
    simp [pieceFlag, ClosedPathCycle.evenP_length]
  obtain ⟨m3, m5⟩ := ChildGlue.copies_mixed (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2)
    (SiteInduction.marksOdd u1) (SiteInduction.marksEven u2)
    (fun a ha b hb z h1 h2 => MixedFromCells.mixedEven_all w hw u1 u2 hT1 hT2 a ha b hb z h1 h2)
    3 5 (by omega) (by omega) hfl x h3 h5
  exact hglue.2.2.2.1 3 5 (by omega) (by omega) hfl x m3 m5

/-- The upper field is the placed value on either of its full copies. -/
theorem upperField_on_copy (f : Word → JSlice) (w u1 u2 : Word)
    (hw : ¬ IsBase w) (hreg : regsAt w = (some u1, some u2))
    (κo κe : ℕ → ℤ) (go ge : GInt → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge)
    (i : ℕ) (hi : i = 3 ∨ i = 5) (x : GInt) (hx : x ∈ evenCopy w u1 u2 i) :
    upperField f w u1 u2 κe x = placedEven w (f u1).tOdd.val (f u2).tEven.val 0 i x + κe i := by
  classical
  rcases hi with rfl | rfl
  · simp [upperField, hx]
  · by_cases h3 : x ∈ evenCopy w u1 u2 3
    · simpa [upperField, h3] using upper_copies_agree f w u1 u2 hw hreg κo κe go ge hglue x h3 hx
    · simp [upperField, h3]

/-- The upper field equals the weak glue at upper sites of the second-vector overlap. -/
theorem upperField_on_overlap (f : Word → JSlice) (w u1 u2 : Word)
    (hw : ¬ IsBase w) (hreg : regsAt w = (some u1, some u2))
    (hlast : w.getLast? = some Digit.two)
    (κo κe : ℕ → ℤ) (go ge : GInt → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge)
    (x : GInt) (hx : x ∈ evenCopy w u1 u2 3 ∨ x ∈ evenCopy w u1 u2 5)
    (hxv : x - texV2 (fracEven w) ∈ evenTile w) : upperField f w u1 u2 κe x = ge x := by
  rcases hx with h3 | h5
  · rw [upperField_on_copy f w u1 u2 hw hreg κo κe go ge hglue 3 (by simp) x h3]
    exact (late_odd_values_second_overlap f w u1 u2 hreg hlast κo κe go ge hglue 3 (by simp) x hxv h3).symm
  · rw [upperField_on_copy f w u1 u2 hw hreg κo κe go ge hglue 5 (by simp) x h5]
    exact (even_parent_copy_five_values f w u1 u2 hreg hlast κo κe go ge hglue x h5).symm

/-- The actual weak glue agrees with the first copy of either parent. -/
theorem weak_on_lower_copy (f : Word → JSlice) (w u1 u2 : Word)
    (κo κe : ℕ → ℤ) (go ge : GInt → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge)
    (i : ℕ) (hi : i = 0 ∨ i = 4) (x : GInt) (hx : x ∈ evenCopy w u1 u2 i) :
    ge x = placedEven w (f u1).tOdd.val (f u2).tEven.val 0 i x + κe i := by
  have hn : i < (evenP w).length + (evenQ w).length := by
    rw [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]
    rcases hi with rfl | rfl <;> omega
  exact hglue.2.2.2.2.2 i hn x (initial_copies_kept w u1 u2 i hi x hx)

/-- On the upper-right corner tile the upper field equals the actual weak glue. -/
theorem upperField_on_corner (f : Word → JSlice) (w u1 u2 : Word)
    (hw : ¬ IsBase w) (hreg : regsAt w = (some u1, some u2))
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val)
    (κo κe : ℕ → ℤ) (go ge : GInt → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge)
    (x : GInt) (hx : x ∈ placedSites [(stdCorners w true).2.2.1]) :
    upperField f w u1 u2 κe x = ge x := by
  by_cases hph : phase w = 1
  · have hk := (reverse_corners_kept_odd w u1 u2 hreg hph _ _ hRP hRQ).1 x hx
    have hv := hglue.2.2.2.2.2 3 (by simp [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]) x hk
    exact (upperField_on_copy f w u1 u2 hw hreg κo κe go ge hglue 3 (by simp) x hk.1).trans hv.symm
  · have hk := (reverse_corners_kept_even w u1 u2 hreg hph _ _ hRP hRQ).1 x hx
    have hv := hglue.2.2.2.2.2 5 (by simp [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]) x hk
    exact (upperField_on_copy f w u1 u2 hw hreg κo κe go ge hglue 5 (by simp) x hk.1).trans hv.symm

/-- The lower and upper horizontal fields in the even phase. -/
theorem horizontal_fields_ef (f : Word → JSlice) (w u1 u2 : Word)
    (hw : ¬ IsBase w) (hreg : regsAt w = (some u1, some u2)) (hph : phase w ≠ 1)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, (f u1).tOdd.val x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, (f u2).tEven.val x = zTileOdo ZTile.one x + βQ)
    (κo κe : ℕ → ℤ) (go ge : GInt → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    RespectsTiles .horizontal false (hStringAt (hWordOf w true) 0) ge ∧
      RespectsTiles .horizontal true
        (hRevStringAt (hWordOf w true).reverse (lastPosOf (vRevStringAt (vWordOf w true).reverse 0)))
          (upperField f w u1 u2 κe) ∧
      ∀ x ∈ placedSites (hRevStringAt (hWordOf w true).reverse
        (lastPosOf (vRevStringAt (vWordOf w true).reverse 0))),
          x ∈ evenCopy w u1 u2 3 ∨ x ∈ evenCopy w u1 u2 5 := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.evenP_ef w hph
  have hQ := ClosedPathAssembly.evenQ_ef w hph
  have RP := regData_odd u1 _ (f u1).tOdd.val hRP βP hNP
  have RQ := regData_even u2 _ (f u2).tEven.val hRQ βQ hNQ
  obtain ⟨-, -, -, dtop⟩ := GlueStringDecomp.even_ef w u1 u2 hreg hph
  have hInP : ∀ y ∈ placedSites (fourStrings (hWordOf u1 false) (vWordOf u1 false)), y ∈ (↑(oddTile u1) : Set GInt) := hRP.1
  have hInQ : ∀ y ∈ placedSites (fourStrings (hWordOf u2 true) (vWordOf u2 true)), y ∈ (↑(evenTile u2) : Set GInt) := hRQ.1
  have pc0 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 0 = shiftS (tOddSet u1) (texV1Even (fracEven u2)) := by
    simp [pieceSet, hP, hp, hq]
  have pc3 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 3 = shiftS (tOddSet u1) (texV2 (fracEven u2) + texV2 (fracOdd u1)) := by
    simp [pieceSet, hP, hp, hq]
  have pc4 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 4 = shiftS (tEvenSet u2) (0) := by
    simp [pieceSet, hP, hQ, hp, hq]
  have pc5 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5 = shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1)) := by
    simp [pieceSet, hP, hQ, hp, hq, add_assoc]
  have m0b : ∀ x ∈ placedSites (hStringAt (hWordOf u1 false) (texV1Even (fracEven u2))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 0 := by
    intro x hx
    rw [pc0]
    exact mem_copy (Standard.oddTile u1) _ _ (in_bot (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV1Even (fracEven u2)) (by rw [GlueChain.hStringAt_shift, zero_add]) x hx
  have m4b : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (0)), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 4 := by
    intro x hx
    rw [pc4]
    exact mem_copy (Standard.evenTile u2) _ _ (in_bot (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (0) (by rw [GlueChain.hStringAt_shift, zero_add]) x hx
  have m3t : ∀ x ∈ placedSites (hRevStringAt (hWordOf u1 false).reverse (texV2 (fracEven u2) + texV2 (fracOdd u1) + (texV2 (fracOdd u1) + (1, -2)))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 3 := by
    intro x hx
    rw [pc3]
    exact mem_copy (Standard.oddTile u1) _ _ (in_top (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV2 (fracEven u2) + texV2 (fracOdd u1)) (by rw [GlueChain.hRevStringAt_shift, RP.pY, add_comm (texV2 (fracOdd u1) + (1, -2)) (texV2 (fracEven u2) + texV2 (fracOdd u1))]) x hx
  have m5t : ∀ x ∈ placedSites (hRevStringAt (hWordOf u2 true).reverse (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + (texV2 (fracEven u2) + (1, -2)))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5 := by
    intro x hx
    rw [pc5]
    exact mem_copy (Standard.evenTile u2) _ _ (in_top (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1)) (by rw [GlueChain.hRevStringAt_shift, RQ.pY, add_comm (texV2 (fracEven u2) + (1, -2)) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1))]) x hx
  have hbot := even_ef_bottom w u1 u2 hreg hph _ _ (f u1).tOdd.val (f u2).tEven.val
    hRP βP hNP hRQ βQ hNQ ge κe
    (fun x hx => by
      rw [weak_on_lower_copy f w u1 u2 κo κe go ge hglue 4 (by simp) x (m4b x hx)]
      simp [placedEven, pl, ClosedPathSum.dot2, affEven, hQ, hp])
    (fun x hx => by
      rw [weak_on_lower_copy f w u1 u2 κo κe go ge hglue 0 (by simp) x (m0b x hx)]
      simp [placedEven, pl, ClosedPathSum.dot2, affEven, hP, hp, hq])
  have htop := even_ef_top w u1 u2 hreg hph _ _ (f u1).tOdd.val (f u2).tEven.val
    hRP βP hNP hRQ βQ hNQ (upperField f w u1 u2 κe) κe
    (fun x hx => by
      rw [upperField_on_copy f w u1 u2 hw hreg κo κe go ge hglue 3 (by simp) x (m3t x hx)]
      simp [placedEven, pl, ClosedPathSum.dot2, affEven, hP, hp, hq]; ring)
    (fun x hx => by
      rw [upperField_on_copy f w u1 u2 hw hreg κo κe go ge hglue 5 (by simp) x (m5t x hx)]
      simp [placedEven, pl, ClosedPathSum.dot2, affEven, hQ, hp]; ring)
  refine ⟨hbot, htop, ?_⟩
  intro x hx
  rw [dtop] at hx
  simp only [ps_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact Or.inl (m3t x hx)
  · exact Or.inr (m5t x hx)

/-- The lower and upper horizontal fields in the odd phase. -/
theorem horizontal_fields_of (f : Word → JSlice) (w u1 u2 : Word)
    (hw : ¬ IsBase w) (hreg : regsAt w = (some u1, some u2)) (hph : phase w = 1)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, (f u1).tOdd.val x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, (f u2).tEven.val x = zTileOdo ZTile.one x + βQ)
    (κo κe : ℕ → ℤ) (go ge : GInt → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    RespectsTiles .horizontal false (hStringAt (hWordOf w true) 0) ge ∧
      RespectsTiles .horizontal true
        (hRevStringAt (hWordOf w true).reverse (lastPosOf (vRevStringAt (vWordOf w true).reverse 0)))
          (upperField f w u1 u2 κe) ∧
      ∀ x ∈ placedSites (hRevStringAt (hWordOf w true).reverse
        (lastPosOf (vRevStringAt (vWordOf w true).reverse 0))),
          x ∈ evenCopy w u1 u2 3 ∨ x ∈ evenCopy w u1 u2 5 := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.evenP_of w hph
  have hQ := ClosedPathAssembly.evenQ_of w hph
  have RP := regData_odd u1 _ (f u1).tOdd.val hRP βP hNP
  have RQ := regData_even u2 _ (f u2).tEven.val hRQ βQ hNQ
  obtain ⟨-, -, -, dtop⟩ := GlueStringDecomp.even_of w u1 u2 hreg hph
  have hInP : ∀ y ∈ placedSites (fourStrings (hWordOf u1 false) (vWordOf u1 false)), y ∈ (↑(oddTile u1) : Set GInt) := hRP.1
  have hInQ : ∀ y ∈ placedSites (fourStrings (hWordOf u2 true) (vWordOf u2 true)), y ∈ (↑(evenTile u2) : Set GInt) := hRQ.1
  have pc0 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 0 = shiftS (tOddSet u1) (0) := by
    simp [pieceSet, hP, hp, hq, add_assoc]
  have pc3 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 3 = shiftS (tOddSet u1) (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1)) := by
    simp [pieceSet, hP, hp, hq, add_assoc]
  have pc4 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 4 = shiftS (tEvenSet u2) (texV1Odd (fracOdd u1)) := by
    simp [pieceSet, hP, hQ, hp, hq, add_assoc]
  have pc5 : pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5 = shiftS (tEvenSet u2) (texV2 (fracOdd u1) + texV2 (fracOdd u1)) := by
    simp [pieceSet, hP, hQ, hp, hq, add_assoc]
  have m0b : ∀ x ∈ placedSites (hStringAt (hWordOf u1 false) (0)), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 0 := by
    intro x hx
    rw [pc0]
    exact mem_copy (Standard.oddTile u1) _ _ (in_bot (hWordOf u1 false) (vWordOf u1 false) _ hInP) (0) (by rw [GlueChain.hStringAt_shift, zero_add]) x hx
  have m4b : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (texV1Odd (fracOdd u1))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 4 := by
    intro x hx
    rw [pc4]
    exact mem_copy (Standard.evenTile u2) _ _ (in_bot (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV1Odd (fracOdd u1)) (by rw [GlueChain.hStringAt_shift, zero_add]) x hx
  have m3t : ∀ x ∈ placedSites (hRevStringAt (hWordOf u1 false).reverse (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1) + (texV2 (fracOdd u1) + (1, -2)))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 3 := by
    intro x hx
    rw [pc3]
    exact mem_copy (Standard.oddTile u1) _ _ (in_top (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1)) (by rw [GlueChain.hRevStringAt_shift, RP.pY, add_comm (texV2 (fracOdd u1) + (1, -2)) (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1))]) x hx
  have m5t : ∀ x ∈ placedSites (hRevStringAt (hWordOf u2 true).reverse (texV2 (fracOdd u1) + texV2 (fracOdd u1) + (texV2 (fracEven u2) + (1, -2)))), x ∈ pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2) 5 := by
    intro x hx
    rw [pc5]
    exact mem_copy (Standard.evenTile u2) _ _ (in_top (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV2 (fracOdd u1) + texV2 (fracOdd u1)) (by rw [GlueChain.hRevStringAt_shift, RQ.pY, add_comm (texV2 (fracEven u2) + (1, -2)) (texV2 (fracOdd u1) + texV2 (fracOdd u1))]) x hx
  have hbot := even_of_bottom w u1 u2 hreg hph _ _ (f u1).tOdd.val (f u2).tEven.val
    hRP βP hNP hRQ βQ hNQ ge κe
    (fun x hx => by
      rw [weak_on_lower_copy f w u1 u2 κo κe go ge hglue 0 (by simp) x (m0b x hx)]
      simp [placedEven, pl, ClosedPathSum.dot2, affEven, hP, hp, hq])
    (fun x hx => by
      rw [weak_on_lower_copy f w u1 u2 κo κe go ge hglue 4 (by simp) x (m4b x hx)]
      simp [placedEven, pl, ClosedPathSum.dot2, affEven, hQ, hp])
  have htop := even_of_top w u1 u2 hreg hph _ _ (f u1).tOdd.val (f u2).tEven.val
    hRP βP hNP hRQ βQ hNQ (upperField f w u1 u2 κe) κe
    (fun x hx => by
      rw [upperField_on_copy f w u1 u2 hw hreg κo κe go ge hglue 5 (by simp) x (m5t x hx)]
      simp [placedEven, pl, ClosedPathSum.dot2, affEven, hQ, hp]; ring)
    (fun x hx => by
      rw [upperField_on_copy f w u1 u2 hw hreg κo κe go ge hglue 3 (by simp) x (m3t x hx)]
      simp [placedEven, pl, ClosedPathSum.dot2, affEven, hP, hp, hq]; ring)
  refine ⟨hbot, htop, ?_⟩
  intro x hx
  rw [dtop] at hx
  simp only [ps_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact Or.inr (m5t x hx)
  · exact Or.inl (m3t x hx)


/-- The two horizontal fields of the weak even child after a final `2`. -/
theorem horizontal_fields (f : Word → JSlice) (w u1 u2 : Word)
    (hw : ¬ IsBase w) (hreg : regsAt w = (some u1, some u2))
    (hlast : w.getLast? = some Digit.two)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, (f u1).tOdd.val x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, (f u2).tEven.val x = zTileOdo ZTile.one x + βQ)
    (κo κe : ℕ → ℤ) (go ge : GInt → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    RespectsTiles .horizontal false (hStringAt (hWordOf w true) 0) ge ∧
      RespectsTiles .horizontal true
        (hRevStringAt (hWordOf w true).reverse (lastPosOf (vRevStringAt (vWordOf w true).reverse 0)))
          (upperField f w u1 u2 κe) ∧
      (∀ x ∈ placedSites (hRevStringAt (hWordOf w true).reverse
        (lastPosOf (vRevStringAt (vWordOf w true).reverse 0))),
          x - texV2 (fracEven w) ∈ evenTile w → upperField f w u1 u2 κe x = ge x) ∧
      (∀ x ∈ placedSites [(stdCorners w true).2.2.1], upperField f w u1 u2 κe x = ge x) := by
  have hfields : RespectsTiles .horizontal false (hStringAt (hWordOf w true) 0) ge ∧
      RespectsTiles .horizontal true
        (hRevStringAt (hWordOf w true).reverse (lastPosOf (vRevStringAt (vWordOf w true).reverse 0)))
          (upperField f w u1 u2 κe) ∧
      ∀ x ∈ placedSites (hRevStringAt (hWordOf w true).reverse
        (lastPosOf (vRevStringAt (vWordOf w true).reverse 0))),
          x ∈ evenCopy w u1 u2 3 ∨ x ∈ evenCopy w u1 u2 5 := by
    by_cases hph : phase w = 1
    · exact horizontal_fields_of f w u1 u2 hw hreg hph hRP βP hNP hRQ βQ hNQ κo κe go ge hglue
    · exact horizontal_fields_ef f w u1 u2 hw hreg hph hRP βP hNP hRQ βQ hNQ κo κe go ge hglue
  refine ⟨hfields.1, hfields.2.1, ?_, ?_⟩
  · intro x hx hxv
    exact upperField_on_overlap f w u1 u2 hw hreg hlast κo κe go ge hglue x (hfields.2.2 x hx) hxv
  · exact upperField_on_corner f w u1 u2 hw hreg hRP hRQ κo κe go ge hglue

end FLatticePaper.Tiles.WeakCorrectedEvenHorizontal
