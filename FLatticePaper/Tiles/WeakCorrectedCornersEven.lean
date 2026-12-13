import FLatticePaper.Tiles.WeakCorrectedCornersOdd
import FLatticePaper.Tiles.WeakStandardCornerRestrictionsCore

/-! # Corners of the kept even-child glue

The four corner tiles are identified with the indicated translated parent corners, including
any enlargement of the upper-right tile. The retained sites support the affine comparison.
-/

namespace FLatticePaper.Tiles.WeakCorrectedCornersEven

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SiteStrings FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.ChildGlue FLatticePaper.Tiles.WeakStepAssembly
open FLatticePaper.Tiles.WeakCorrectedCornersOdd
open FLatticePaper.Tiles.WeakStandardCornerRestrictionsCore

/-- In the even phase, the even-child corners come from copies `4, 0, 5, 3`. -/
theorem corner_embeddings_even (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w ≠ 1) :
    (stdCorners w true).1 = shiftCorner (stdCorners u2 true).1 0 ∧
    (stdCorners w true).2.1 = shiftCorner (stdCorners u1 false).2.1 (texV1Even (fracEven u2)) ∧
    (stdCorners w true).2.2.1 = shiftCorner (stdCorners u2 true).2.2.1 (texV1Odd (fracOdd u1) + (texV2 (fracOdd u1) + texV2 (fracOdd u1))) ∧
    (stdCorners w true).2.2.2 = shiftCorner (stdCorners u1 false).2.2.2 (texV2 (fracEven u2) + texV2 (fracOdd u1)) := by
  obtain ⟨hbot, -, -, htop⟩ := GlueStringDecomp.even_ef w u1 u2 hreg hph
  have hP : hWordOf u1 false ≠ [] := GlueStringDecomp.hWord_ne u1 false
  have hQ : hWordOf u2 true ≠ [] := GlueStringDecomp.hWord_ne u2 true
  have hP' : (hWordOf u1 false).reverse ≠ [] := by simpa using hP
  have hQ' : (hWordOf u2 true).reverse ≠ [] := by simpa using hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (hStringAt (hWordOf w true) 0).headD (ZTile.zero, 0) =
      shiftCorner ((hStringAt (hWordOf u2 true) 0).headD (ZTile.zero, 0)) 0
    rw [hbot, WeakCorrectedCornersOdd.head_append _ _ _ (GlueStringDecomp.hStringAt_ne _ _ hQ)]
    simp [shiftCorner]
  · change (hStringAt (hWordOf w true) 0).getLastD (ZTile.zero, 0) =
      shiftCorner ((hStringAt (hWordOf u1 false) 0).getLastD (ZTile.zero, 0)) _
    rw [hbot, WeakCorrectedCornersOdd.last_append _ _ _ (GlueStringDecomp.hStringAt_ne _ _ hP)]
    have hs := GlueChain.hStringAt_shift (hWordOf u1 false) 0 (texV1Even (fracEven u2))
    simp only [zero_add] at hs
    rw [← hs, WeakCorrectedCornersOdd.last_shift _ _ (GlueStringDecomp.hStringAt_ne _ _ hP)]
  · change (hRevStringAt (hWordOf w true).reverse (lastPosOf (vRevStringAt (vWordOf w true).reverse 0))).getLastD
      (ZTile.zero, 0) = shiftCorner ((hRevStringAt (hWordOf u2 true).reverse
        (lastPosOf (vRevStringAt (vWordOf u2 true).reverse 0))).getLastD (ZTile.zero, 0)) _
    rw [htop, WeakCorrectedCornersOdd.last_append _ _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hQ')]
    rw [GlueStringDecomp.lp_left_even]
    have hs : hRevStringAt (hWordOf u2 true).reverse (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + (texV2 (fracEven u2) + (1, -2))) =
        (hRevStringAt (hWordOf u2 true).reverse (texV2 (fracEven u2) + (1, -2))).map
          (fun t => (t.1, t.2 + (texV1Odd (fracOdd u1) + (texV2 (fracOdd u1) + texV2 (fracOdd u1))))) := by
      rw [GlueChain.hRevStringAt_shift]
      congr 1
      abel
    rw [hs, WeakCorrectedCornersOdd.last_shift _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hQ')]
    simp only [zero_add]
  · change (hRevStringAt (hWordOf w true).reverse (lastPosOf (vRevStringAt (vWordOf w true).reverse 0))).headD
      (ZTile.zero, 0) = shiftCorner ((hRevStringAt (hWordOf u1 false).reverse
        (lastPosOf (vRevStringAt (vWordOf u1 false).reverse 0))).headD (ZTile.zero, 0)) _
    rw [htop, WeakCorrectedCornersOdd.head_append _ _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hP')]
    rw [GlueStringDecomp.lp_left_odd]
    have hs : hRevStringAt (hWordOf u1 false).reverse (texV2 (fracEven u2) + texV2 (fracOdd u1) + (texV2 (fracOdd u1) + (1, -2))) =
        (hRevStringAt (hWordOf u1 false).reverse (texV2 (fracOdd u1) + (1, -2))).map
          (fun t => (t.1, t.2 + (texV2 (fracEven u2) + texV2 (fracOdd u1)))) := by
      rw [GlueChain.hRevStringAt_shift]
      congr 1
      abel
    rw [hs, WeakCorrectedCornersOdd.head_shift _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hP')]
    simp only [zero_add]

/-- In the odd phase, the even-child corners come from copies `0, 4, 3, 5`. -/
theorem corner_embeddings_odd (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w = 1) :
    (stdCorners w true).1 = shiftCorner (stdCorners u1 false).1 0 ∧
    (stdCorners w true).2.1 = shiftCorner (stdCorners u2 true).2.1 (texV1Odd (fracOdd u1)) ∧
    (stdCorners w true).2.2.1 = shiftCorner (stdCorners u1 false).2.2.1 (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1)) ∧
    (stdCorners w true).2.2.2 = shiftCorner (stdCorners u2 true).2.2.2 (texV2 (fracOdd u1) + texV2 (fracOdd u1)) := by
  obtain ⟨hbot, -, -, htop⟩ := GlueStringDecomp.even_of w u1 u2 hreg hph
  have hP : hWordOf u1 false ≠ [] := GlueStringDecomp.hWord_ne u1 false
  have hQ : hWordOf u2 true ≠ [] := GlueStringDecomp.hWord_ne u2 true
  have hP' : (hWordOf u1 false).reverse ≠ [] := by simpa using hP
  have hQ' : (hWordOf u2 true).reverse ≠ [] := by simpa using hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (hStringAt (hWordOf w true) 0).headD (ZTile.zero, 0) =
      shiftCorner ((hStringAt (hWordOf u1 false) 0).headD (ZTile.zero, 0)) 0
    rw [hbot, WeakCorrectedCornersOdd.head_append _ _ _ (GlueStringDecomp.hStringAt_ne _ _ hP)]
    simp [shiftCorner]
  · change (hStringAt (hWordOf w true) 0).getLastD (ZTile.zero, 0) =
      shiftCorner ((hStringAt (hWordOf u2 true) 0).getLastD (ZTile.zero, 0)) _
    rw [hbot, WeakCorrectedCornersOdd.last_append _ _ _ (GlueStringDecomp.hStringAt_ne _ _ hQ)]
    have hs := GlueChain.hStringAt_shift (hWordOf u2 true) 0 (texV1Odd (fracOdd u1))
    simp only [zero_add] at hs
    rw [← hs, WeakCorrectedCornersOdd.last_shift _ _ (GlueStringDecomp.hStringAt_ne _ _ hQ)]
  · change (hRevStringAt (hWordOf w true).reverse (lastPosOf (vRevStringAt (vWordOf w true).reverse 0))).getLastD
      (ZTile.zero, 0) = shiftCorner ((hRevStringAt (hWordOf u1 false).reverse
        (lastPosOf (vRevStringAt (vWordOf u1 false).reverse 0))).getLastD (ZTile.zero, 0)) _
    rw [htop, WeakCorrectedCornersOdd.last_append _ _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hP')]
    rw [GlueStringDecomp.lp_left_odd]
    have hs : hRevStringAt (hWordOf u1 false).reverse (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1) + (texV2 (fracOdd u1) + (1, -2))) =
        (hRevStringAt (hWordOf u1 false).reverse (texV2 (fracOdd u1) + (1, -2))).map
          (fun t => (t.1, t.2 + (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1)))) := by
      rw [GlueChain.hRevStringAt_shift]
      congr 1
      abel
    rw [hs, WeakCorrectedCornersOdd.last_shift _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hP')]
    simp only [zero_add]
  · change (hRevStringAt (hWordOf w true).reverse (lastPosOf (vRevStringAt (vWordOf w true).reverse 0))).headD
      (ZTile.zero, 0) = shiftCorner ((hRevStringAt (hWordOf u2 true).reverse
        (lastPosOf (vRevStringAt (vWordOf u2 true).reverse 0))).headD (ZTile.zero, 0)) _
    rw [htop, WeakCorrectedCornersOdd.head_append _ _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hQ')]
    rw [GlueStringDecomp.lp_left_even]
    have hs : hRevStringAt (hWordOf u2 true).reverse (texV2 (fracOdd u1) + texV2 (fracOdd u1) + (texV2 (fracEven u2) + (1, -2))) =
        (hRevStringAt (hWordOf u2 true).reverse (texV2 (fracEven u2) + (1, -2))).map
          (fun t => (t.1, t.2 + (texV2 (fracOdd u1) + texV2 (fracOdd u1)))) := by
      rw [GlueChain.hRevStringAt_shift]
      congr 1
      abel
    rw [hs, WeakCorrectedCornersOdd.head_shift _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hQ')]
    simp only [zero_add]

/-- The full copies in the even child's decomposition. -/
abbrev evenCopy (w u1 u2 : Word) : ℕ → Set Site :=
  pieceSet (evenP w) (evenQ w) (tOddSet u1) (tEvenSet u2)

/-- The retained part of each copy in the even child's decomposition. -/
abbrev evenKept (w u1 u2 : Word) : ℕ → Set Site :=
  keptSet (evenCopy w u1 u2) (pieceFlag (evenP w)) dblEven

/-- The first copy of each parent is retained in full. -/
theorem initial_copies_kept (w u1 u2 : Word) (i : ℕ) (hi : i = 0 ∨ i = 4)
    (x : Site) (hx : x ∈ evenCopy w u1 u2 i) : x ∈ evenKept w u1 u2 i := by
  refine ⟨hx, ?_⟩
  rintro ⟨j, hj, hf, hd, _⟩
  rcases hi with rfl | rfl
  · omega
  · interval_cases j <;> simp [pieceFlag, ClosedPathCycle.evenP_length] at hf

/-- The forward corners of an even-phase child lie in their specified retained copies. -/
theorem forward_corners_kept_even (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w ≠ 1) (oP oQ : Site → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ) :
    (∀ x ∈ placedSites [(stdCorners w true).1], x ∈ evenKept w u1 u2 4) ∧
    (∀ x ∈ placedSites [(stdCorners w true).2.1], x ∈ evenKept w u1 u2 0) := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.evenP_ef w hph
  have hQ := ClosedPathAssembly.evenQ_ef w hph
  have hc := corner_embeddings_even w u1 u2 hreg hph
  have hQin := (corner_sites_in_domain u2 true (evenTile u2) oQ hRQ).1
  have hPin := (corner_sites_in_domain u1 false (oddTile u1) oP hRP).2.1
  have pc4 : evenCopy w u1 u2 4 = SiteInduction.shiftS (tEvenSet u2) 0 := by
    simp [evenCopy, pieceSet, hP, hQ, hp, hq]
  have pc0 : evenCopy w u1 u2 0 = SiteInduction.shiftS (tOddSet u1) (texV1Even (fracEven u2)) := by
    simp [evenCopy, pieceSet, hP, hq]
  constructor
  · intro x hx
    apply initial_copies_kept w u1 u2 4 (by simp)
    rw [hc.1] at hx
    rw [pc4]
    exact WeakCorrectedCornersOdd.shift_corner_subset _ _ _ hQin x hx
  · intro x hx
    apply initial_copies_kept w u1 u2 0 (by simp)
    rw [hc.2.1] at hx
    rw [pc0]
    exact WeakCorrectedCornersOdd.shift_corner_subset _ _ _ hPin x hx

/-- The forward corners of an odd-phase child lie in their specified retained copies. -/
theorem forward_corners_kept_odd (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w = 1) (oP oQ : Site → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ) :
    (∀ x ∈ placedSites [(stdCorners w true).1], x ∈ evenKept w u1 u2 0) ∧
    (∀ x ∈ placedSites [(stdCorners w true).2.1], x ∈ evenKept w u1 u2 4) := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.evenP_of w hph
  have hQ := ClosedPathAssembly.evenQ_of w hph
  have hc := corner_embeddings_odd w u1 u2 hreg hph
  have hPin := (corner_sites_in_domain u1 false (oddTile u1) oP hRP).1
  have hQin := (corner_sites_in_domain u2 true (evenTile u2) oQ hRQ).2.1
  have pc0 : evenCopy w u1 u2 0 = SiteInduction.shiftS (tOddSet u1) 0 := by
    simp [evenCopy, pieceSet, hP, hq]
  have pc4 : evenCopy w u1 u2 4 = SiteInduction.shiftS (tEvenSet u2) (texV1Odd (fracOdd u1)) := by
    simp [evenCopy, pieceSet, hP, hQ, hp, hq]
  constructor
  · intro x hx
    apply initial_copies_kept w u1 u2 0 (by simp)
    rw [hc.1] at hx
    rw [pc0]
    exact WeakCorrectedCornersOdd.shift_corner_subset _ _ _ hPin x hx
  · intro x hx
    apply initial_copies_kept w u1 u2 4 (by simp)
    rw [hc.2.1] at hx
    rw [pc4]
    exact WeakCorrectedCornersOdd.shift_corner_subset _ _ _ hQin x hx

/-- The reversed corners of an even-phase child lie in copies `5` and `3`. -/
theorem reverse_corners_in_copies_even (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w ≠ 1) (oP oQ : Site → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ) :
    (∀ x ∈ placedSites [(stdCorners w true).2.2.1], x ∈ evenCopy w u1 u2 5) ∧
    (∀ x ∈ placedSites [(stdCorners w true).2.2.2], x ∈ evenCopy w u1 u2 3) := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.evenP_ef w hph
  have hQ := ClosedPathAssembly.evenQ_ef w hph
  have hc := corner_embeddings_even w u1 u2 hreg hph
  have hQin := (corner_sites_in_domain u2 true (evenTile u2) oQ hRQ).2.2.1
  have hPin := (corner_sites_in_domain u1 false (oddTile u1) oP hRP).2.2.2
  have pc5 : evenCopy w u1 u2 5 = SiteInduction.shiftS (tEvenSet u2)
      (texV1Odd (fracOdd u1) + (texV2 (fracOdd u1) + texV2 (fracOdd u1))) := by
    simp [evenCopy, pieceSet, hP, hQ, hp, hq]
  have pc3 : evenCopy w u1 u2 3 = SiteInduction.shiftS (tOddSet u1)
      (texV2 (fracEven u2) + texV2 (fracOdd u1)) := by
    simp [evenCopy, pieceSet, hP, hq, hp]
  constructor
  · intro x hx
    rw [hc.2.2.1] at hx
    rw [pc5]
    exact WeakCorrectedCornersOdd.shift_corner_subset _ _ _ hQin x hx
  · intro x hx
    rw [hc.2.2.2] at hx
    rw [pc3]
    exact WeakCorrectedCornersOdd.shift_corner_subset _ _ _ hPin x hx

/-- The reversed corners of an odd-phase child lie in copies `3` and `5`. -/
theorem reverse_corners_in_copies_odd (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w = 1) (oP oQ : Site → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ) :
    (∀ x ∈ placedSites [(stdCorners w true).2.2.1], x ∈ evenCopy w u1 u2 3) ∧
    (∀ x ∈ placedSites [(stdCorners w true).2.2.2], x ∈ evenCopy w u1 u2 5) := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.evenP_of w hph
  have hQ := ClosedPathAssembly.evenQ_of w hph
  have hc := corner_embeddings_odd w u1 u2 hreg hph
  have hPin := (corner_sites_in_domain u1 false (oddTile u1) oP hRP).2.2.1
  have hQin := (corner_sites_in_domain u2 true (evenTile u2) oQ hRQ).2.2.2
  have pc3 : evenCopy w u1 u2 3 = SiteInduction.shiftS (tOddSet u1)
      (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1)) := by
    simp [evenCopy, pieceSet, hP, hq, hp, add_assoc]
  have pc5 : evenCopy w u1 u2 5 = SiteInduction.shiftS (tEvenSet u2)
      (texV2 (fracOdd u1) + texV2 (fracOdd u1)) := by
    simp [evenCopy, pieceSet, hP, hQ, hp, hq, add_assoc]
  constructor
  · intro x hx
    rw [hc.2.2.1] at hx
    rw [pc3]
    exact WeakCorrectedCornersOdd.shift_corner_subset _ _ _ hPin x hx
  · intro x hx
    rw [hc.2.2.2] at hx
    rw [pc5]
    exact WeakCorrectedCornersOdd.shift_corner_subset _ _ _ hQin x hx

/-- The reversed corners of an even-phase child lie in their specified retained copies. -/
theorem reverse_corners_kept_even (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w ≠ 1) (oP oQ : Site → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ) :
    (∀ x ∈ placedSites [(stdCorners w true).2.2.1], x ∈ evenKept w u1 u2 5) ∧
    (∀ x ∈ placedSites [(stdCorners w true).2.2.2], x ∈ evenKept w u1 u2 3) := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.evenP_ef w hph
  have hQ := ClosedPathAssembly.evenQ_ef w hph
  have hc := corner_embeddings_even w u1 u2 hreg hph
  have hin := reverse_corners_in_copies_even w u1 u2 hreg hph oP oQ hRP hRQ
  have hpl := SiteHullOdd.curO_pos_lt u1
  change 0 < (fracOdd u1).num ∧ (fracOdd u1).num < (fracOdd u1).den at hpl
  have hql := SiteHullEven.curE_pos_lt u2
  change 0 < (fracEven u2).num ∧ (fracEven u2).num < (fracEven u2).den at hql
  have pc0 : evenCopy w u1 u2 0 = SiteInduction.shiftS (tOddSet u1) (texV1Even (fracEven u2)) := by
    simp [evenCopy, pieceSet, hP, hq]
  have pc1 : evenCopy w u1 u2 1 = SiteInduction.shiftS (tOddSet u1)
      (texV1Even (fracEven u2) + texV2 (fracOdd u1)) := by
    simp [evenCopy, pieceSet, hP, hp, hq]
  have pc4 : evenCopy w u1 u2 4 = SiteInduction.shiftS (tEvenSet u2) 0 := by
    simp [evenCopy, pieceSet, hP, hQ, hp, hq]
  have no4 : ∀ x ∈ placedSites [(stdCorners w true).2.2.1], x ∈ evenCopy w u1 u2 4 → False := by
    intro x hx hxj
    rw [hc.2.2.1] at hx
    have hlow := corner_c_y_lower u2 true _ x hx
    rw [pc4] at hxj
    have hbox := ClosedPathExcluded.box_shift_even u2 0 x hxj
    simp only [firstVector, secondVector, if_true, texV1Odd, texV1Even, texV2,
      Prod.snd_add, Prod.snd_zero] at hlow hbox
    simp at hbox
    omega
  have no0 : ∀ x ∈ placedSites [(stdCorners w true).2.2.2], x ∈ evenCopy w u1 u2 0 → False := by
    intro x hx hxj
    rw [hc.2.2.2] at hx
    have hup := corner_d_x_upper u1 false _ x hx
    rw [pc0] at hxj
    have hbox := ClosedPathExcluded.box_shift_odd u1 _ x hxj
    simp only [secondVector, Bool.false_eq_true, if_false, texV1Even, texV2,
      Prod.fst_add] at hup hbox
    simp at hbox
    omega
  have no1 : ∀ x ∈ placedSites [(stdCorners w true).2.2.2], x ∈ evenCopy w u1 u2 1 → False := by
    intro x hx hxj
    rw [hc.2.2.2] at hx
    have hup := corner_d_x_upper u1 false _ x hx
    rw [pc1] at hxj
    have hbox := ClosedPathExcluded.box_shift_odd u1 _ x hxj
    simp only [secondVector, Bool.false_eq_true, if_false, texV1Even, texV2,
      Prod.fst_add] at hup hbox
    simp at hbox
    omega
  constructor
  · intro x hx
    apply GlueRespectsAll.kept_of _ _ _ 5 x (hin.1 x hx)
    intro j hj hf hd hxj
    interval_cases j <;> first
      | (simp [pieceFlag, ClosedPathCycle.evenP_length] at hf; done)
      | exact no4 x hx hxj
  · intro x hx
    apply GlueRespectsAll.kept_of _ _ _ 3 x (hin.2 x hx)
    intro j hj hf hd hxj
    interval_cases j <;> first
      | (simp [dblEven] at hd; done)
      | exact no0 x hx hxj
      | exact no1 x hx hxj

/-- The reversed corners of an odd-phase child lie in their specified retained copies. -/
theorem reverse_corners_kept_odd (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w = 1) (oP oQ : Site → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ) :
    (∀ x ∈ placedSites [(stdCorners w true).2.2.1], x ∈ evenKept w u1 u2 3) ∧
    (∀ x ∈ placedSites [(stdCorners w true).2.2.2], x ∈ evenKept w u1 u2 5) := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.evenP_of w hph
  have hQ := ClosedPathAssembly.evenQ_of w hph
  have hc := corner_embeddings_odd w u1 u2 hreg hph
  have hin := reverse_corners_in_copies_odd w u1 u2 hreg hph oP oQ hRP hRQ
  have hpl := SiteHullOdd.curO_pos_lt u1
  change 0 < (fracOdd u1).num ∧ (fracOdd u1).num < (fracOdd u1).den at hpl
  have hql := SiteHullEven.curE_pos_lt u2
  change 0 < (fracEven u2).num ∧ (fracEven u2).num < (fracEven u2).den at hql
  have pc0 : evenCopy w u1 u2 0 = SiteInduction.shiftS (tOddSet u1) 0 := by
    simp [evenCopy, pieceSet, hP, hq]
  have pc1 : evenCopy w u1 u2 1 = SiteInduction.shiftS (tOddSet u1) (texV2 (fracOdd u1)) := by
    simp [evenCopy, pieceSet, hP, hp]
  have pc4 : evenCopy w u1 u2 4 = SiteInduction.shiftS (tEvenSet u2) (texV1Odd (fracOdd u1)) := by
    simp [evenCopy, pieceSet, hP, hQ, hp, hq]
  have no0 : ∀ x ∈ placedSites [(stdCorners w true).2.2.1], x ∈ evenCopy w u1 u2 0 → False := by
    intro x hx hxj
    rw [hc.2.2.1] at hx
    have hlow := corner_c_y_lower u1 false _ x hx
    rw [pc0] at hxj
    have hbox := ClosedPathExcluded.box_shift_odd u1 0 x hxj
    simp only [firstVector, secondVector, Bool.false_eq_true, if_false, texV1Odd, texV1Even, texV2,
      Prod.snd_add, Prod.snd_zero] at hlow hbox
    simp at hbox
    omega
  have no1 : ∀ x ∈ placedSites [(stdCorners w true).2.2.1], x ∈ evenCopy w u1 u2 1 → False := by
    intro x hx hxj
    rw [hc.2.2.1] at hx
    have hlow := corner_c_y_lower u1 false _ x hx
    rw [pc1] at hxj
    have hbox := ClosedPathExcluded.box_shift_odd u1 _ x hxj
    simp only [firstVector, secondVector, Bool.false_eq_true, if_false, texV1Odd, texV1Even, texV2,
      Prod.snd_add] at hlow hbox
    simp at hbox
    omega
  have no4 : ∀ x ∈ placedSites [(stdCorners w true).2.2.2], x ∈ evenCopy w u1 u2 4 → False := by
    intro x hx hxj
    rw [hc.2.2.2] at hx
    have hup := corner_d_x_upper u2 true _ x hx
    rw [pc4] at hxj
    have hbox := ClosedPathExcluded.box_shift_even u2 _ x hxj
    simp only [secondVector, if_true, texV1Odd, texV2, Prod.fst_add] at hup hbox
    simp at hbox
    omega
  constructor
  · intro x hx
    apply GlueRespectsAll.kept_of _ _ _ 3 x (hin.1 x hx)
    intro j hj hf hd hxj
    interval_cases j <;> first
      | (simp [dblEven] at hd; done)
      | exact no0 x hx hxj
      | exact no1 x hx hxj
  · intro x hx
    apply GlueRespectsAll.kept_of _ _ _ 5 x (hin.2 x hx)
    intro j hj hf hd hxj
    interval_cases j <;> first
      | (simp [pieceFlag, ClosedPathCycle.evenP_length] at hf; done)
      | exact no4 x hx hxj

/-- A retained copy gives both the affine comparison and transport of its corner values. -/
theorem tileAffine_and_restriction_imp_of_kept_glue (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) (i : ℕ)
    (hi : i < (evenP w).length + (evenQ w).length)
    (o : Site → ℤ) (t : ZTile × Site) (v a : Site)
    (hkeep : ∀ x ∈ placedSites [shiftCorner t v], x ∈ evenKept w u1 u2 i)
    (hplaced : ∀ x ∈ placedSites [shiftCorner t v],
      ClosedPathAssembly.placedEven w (f u1).tOdd.val (f u2).tEven.val 0 i x =
        o (x - v) + a.1 * x.1 + a.2 * x.2) :
    tileAffine ge (shiftCorner t v) = tileAffine o t + ((a.1 : ℚ), (a.2 : ℚ)) ∧
      (CornerRestriction o t → CornerRestriction ge (shiftCorner t v)) := by
  have hval : ∀ x ∈ placedSites [shiftCorner t v],
      ge x = o (x - v) + a.1 * x.1 + a.2 * x.2 + κe i := by
    intro x hx
    rw [hglue.2.2.2.2.2 i hi x (hkeep x hx), hplaced x hx]
  refine ⟨tileAffine_shift_of_values o ge t v a (κe i) hval, ?_⟩
  intro hparent
  exact corner_restriction_translate o ge t v a (κe i) hparent hval

/-- A retained corner inherits the affine factor and field restriction of its parent. -/
theorem tileAffine_and_restriction_of_kept_glue (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) (i : ℕ)
    (hi : i < (evenP w).length + (evenQ w).length)
    (o : Site → ℤ) (t : ZTile × Site) (v a : Site)
    (hparent : CornerRestriction o t)
    (hkeep : ∀ x ∈ placedSites [shiftCorner t v], x ∈ evenKept w u1 u2 i)
    (hplaced : ∀ x ∈ placedSites [shiftCorner t v],
      ClosedPathAssembly.placedEven w (f u1).tOdd.val (f u2).tEven.val 0 i x =
        o (x - v) + a.1 * x.1 + a.2 * x.2) :
    tileAffine ge (shiftCorner t v) = tileAffine o t + ((a.1 : ℚ), (a.2 : ℚ)) ∧
      CornerRestriction ge (shiftCorner t v) := by
  have h := tileAffine_and_restriction_imp_of_kept_glue f w u1 u2 κo κe go ge hglue i hi o t v a hkeep hplaced
  exact ⟨h.1, h.2 hparent⟩

/-- A retained even-child corner inherits its parent's affine factor and its copy's factor. -/
theorem tileAffine_of_kept_glue (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) (i : ℕ)
    (hi : i < (evenP w).length + (evenQ w).length)
    (o : Site → ℤ) (t : ZTile × Site) (v a : Site)
    (hkeep : ∀ x ∈ placedSites [shiftCorner t v], x ∈ evenKept w u1 u2 i)
    (hplaced : ∀ x ∈ placedSites [shiftCorner t v],
      ClosedPathAssembly.placedEven w (f u1).tOdd.val (f u2).tEven.val 0 i x =
        o (x - v) + a.1 * x.1 + a.2 * x.2) :
    tileAffine ge (shiftCorner t v) = tileAffine o t + ((a.1 : ℚ), (a.2 : ℚ)) := by
  exact (tileAffine_and_restriction_imp_of_kept_glue f w u1 u2 κo κe go ge hglue i hi o t v a hkeep hplaced).1

/-- The kept even-child glue has the three corner-affine differences when the parent
odometers respect their strings and are normalized at the first tile. -/
theorem corner_affine_and_restrictions_of_normalized_parents (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2))
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, (f u1).tOdd.val x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, (f u2).tEven.val x = zTileOdo ZTile.one x + βQ)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    CornerAffineStatement (hWordOf w true) (vWordOf w true) (fracEven w).num (fracEven w).den ge ∧
      CornerRestrictions w true ge := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hn : (fracEven w).num = 2 * (fracOdd u1).num + (fracEven u2).num := by
    simp [fracEven, Parents.current, Parents.combine, hp, hq]
  have hd : (fracEven w).den = 2 * (fracOdd u1).den + (fracEven u2).den := by
    simp [fracEven, Parents.current, Parents.combine, hp, hq]
  obtain ⟨hPA, hPB, hPC, hPD⟩ := GlueCorners.register_corners_odd u1 _ (f u1).tOdd.val hRP βP hNP
  obtain ⟨hQA, hQB, hQC, hQD⟩ := GlueCorners.register_corners_even u2 _ (f u2).tEven.val hRQ βQ hNQ
  have hparentP := corner_restrictions_of_respects u1 false (oddTile u1) (f u1).tOdd.val hRP
  have hparentQ := corner_restrictions_of_respects u2 true (evenTile u2) (f u2).tEven.val hRQ
  let aP : Site := ((fracOdd u1).num, -(fracOdd u1).den)
  let aQ : Site := ((fracEven u2).num, -(fracEven u2).den)
  by_cases hph : phase w = 1
  · have hP := ClosedPathAssembly.evenP_of w hph
    have hQ := ClosedPathAssembly.evenQ_of w hph
    have emb := corner_embeddings_odd w u1 u2 hreg hph
    have kf := forward_corners_kept_odd w u1 u2 hreg hph _ _ hRP hRQ
    have kr := reverse_corners_kept_odd w u1 u2 hreg hph _ _ hRP hRQ
    have hA : (tileAffine ge (stdCorners w true).1 =
        tileAffine (f u1).tOdd.val (stdCorners u1 false).1 + ((0 : ℚ), (0 : ℚ))) ∧
        CornerRestriction ge (stdCorners w true).1 := by
      rw [emb.1]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 0
        (by simp [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]) (f u1).tOdd.val (stdCorners u1 false).1 0 0 hparentP.1 ?_ ?_
      · intro x hx
        apply kf.1 x
        rw [emb.1]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedEven, ClosedPathSum.dot2, ClosedPathAssembly.affEven, hP]
    have hB : (tileAffine ge (stdCorners w true).2.1 =
        tileAffine (f u2).tEven.val (stdCorners u2 true).2.1 + ((0 : ℚ), (0 : ℚ))) ∧
        CornerRestriction ge (stdCorners w true).2.1 := by
      rw [emb.2.1]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 4
        (by simp [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]) (f u2).tEven.val (stdCorners u2 true).2.1 (texV1Odd (fracOdd u1)) 0 hparentQ.2.1 ?_ ?_
      · intro x hx
        apply kf.2 x
        rw [emb.2.1]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedEven, ClosedPathSum.dot2, ClosedPathAssembly.affEven, hQ, hp]
    have hC : (tileAffine ge (stdCorners w true).2.2.1 =
        tileAffine (f u1).tOdd.val (stdCorners u1 false).2.2.1 + ((((aP + aQ)).1 : ℚ), (((aP + aQ)).2 : ℚ))) ∧
        CornerRestriction ge (stdCorners w true).2.2.1 := by
      rw [emb.2.2.1]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 3
        (by simp [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]) (f u1).tOdd.val (stdCorners u1 false).2.2.1 (texV1Even (fracEven u2) + texV2 (fracEven u2) + texV2 (fracOdd u1)) (aP + aQ) hparentP.2.2.1 ?_ ?_
      · intro x hx
        apply kr.1 x
        rw [emb.2.2.1]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedEven, ClosedPathSum.dot2, ClosedPathAssembly.affEven, aP, aQ, hP, hp, hq]; ring
    have hD : (tileAffine ge (stdCorners w true).2.2.2 =
        tileAffine (f u2).tEven.val (stdCorners u2 true).2.2.2 + ((((aP + aP)).1 : ℚ), (((aP + aP)).2 : ℚ))) ∧
        CornerRestriction ge (stdCorners w true).2.2.2 := by
      rw [emb.2.2.2]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 5
        (by simp [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]) (f u2).tEven.val (stdCorners u2 true).2.2.2 (texV2 (fracOdd u1) + texV2 (fracOdd u1)) (aP + aP) hparentQ.2.2.2 ?_ ?_
      · intro x hx
        apply kr.2 x
        rw [emb.2.2.2]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedEven, ClosedPathSum.dot2, ClosedPathAssembly.affEven, aP, hQ, hp]; ring
    refine ⟨?_, ?_⟩
    · unfold CornerAffineStatement
      change (tileAffine ge (stdCorners w true).2.1 - tileAffine ge (stdCorners w true).1 = 0) ∧
        (tileAffine ge (stdCorners w true).2.2.1 - tileAffine ge (stdCorners w true).2.2.2 = ((-1 : ℚ), (0 : ℚ))) ∧
        (tileAffine ge (stdCorners w true).2.2.1 - tileAffine ge (stdCorners w true).2.1 =
          (((fracEven w).num : ℚ) - 1, 1 - ((fracEven w).den : ℚ)))
      constructor
      · rw [hB.1, hA.1, hQB, hPA]
        simp
      · constructor
        · rw [hC.1, hD.1, hPC, hQD]
          ext <;> simp [aP, aQ] <;> ring
        · rw [hC.1, hB.1, hPC, hQB, hn, hd]
          ext <;> simp [aP, aQ] <;> ring
    · exact ⟨hA.2, hB.2, hC.2, hD.2⟩
  · have hP := ClosedPathAssembly.evenP_ef w hph
    have hQ := ClosedPathAssembly.evenQ_ef w hph
    have emb := corner_embeddings_even w u1 u2 hreg hph
    have kf := forward_corners_kept_even w u1 u2 hreg hph _ _ hRP hRQ
    have kr := reverse_corners_kept_even w u1 u2 hreg hph _ _ hRP hRQ
    have hA : (tileAffine ge (stdCorners w true).1 =
        tileAffine (f u2).tEven.val (stdCorners u2 true).1 + ((0 : ℚ), (0 : ℚ))) ∧
        CornerRestriction ge (stdCorners w true).1 := by
      rw [emb.1]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 4
        (by simp [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]) (f u2).tEven.val (stdCorners u2 true).1 0 0 hparentQ.1 ?_ ?_
      · intro x hx
        apply kf.1 x
        rw [emb.1]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedEven, ClosedPathSum.dot2, ClosedPathAssembly.affEven, hQ]
    have hB : (tileAffine ge (stdCorners w true).2.1 =
        tileAffine (f u1).tOdd.val (stdCorners u1 false).2.1 + ((0 : ℚ), (0 : ℚ))) ∧
        CornerRestriction ge (stdCorners w true).2.1 := by
      rw [emb.2.1]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 0
        (by simp [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]) (f u1).tOdd.val (stdCorners u1 false).2.1 (texV1Even (fracEven u2)) 0 hparentP.2.1 ?_ ?_
      · intro x hx
        apply kf.2 x
        rw [emb.2.1]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedEven, ClosedPathSum.dot2, ClosedPathAssembly.affEven, hP, hq]
    have hC : (tileAffine ge (stdCorners w true).2.2.1 =
        tileAffine (f u2).tEven.val (stdCorners u2 true).2.2.1 + ((((aP + aP)).1 : ℚ), (((aP + aP)).2 : ℚ))) ∧
        CornerRestriction ge (stdCorners w true).2.2.1 := by
      rw [emb.2.2.1]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 5
        (by simp [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]) (f u2).tEven.val (stdCorners u2 true).2.2.1 (texV1Odd (fracOdd u1) + (texV2 (fracOdd u1) + texV2 (fracOdd u1))) (aP + aP) hparentQ.2.2.1 ?_ ?_
      · intro x hx
        apply kr.1 x
        rw [emb.2.2.1]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedEven, ClosedPathSum.dot2, ClosedPathAssembly.affEven, aP, hQ, hp]; ring
    have hD : (tileAffine ge (stdCorners w true).2.2.2 =
        tileAffine (f u1).tOdd.val (stdCorners u1 false).2.2.2 + ((((aP + aQ)).1 : ℚ), (((aP + aQ)).2 : ℚ))) ∧
        CornerRestriction ge (stdCorners w true).2.2.2 := by
      rw [emb.2.2.2]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 3
        (by simp [ClosedPathCycle.evenP_length, ClosedPathCycle.evenQ_length]) (f u1).tOdd.val (stdCorners u1 false).2.2.2 (texV2 (fracEven u2) + texV2 (fracOdd u1)) (aP + aQ) hparentP.2.2.2 ?_ ?_
      · intro x hx
        apply kr.2 x
        rw [emb.2.2.2]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedEven, ClosedPathSum.dot2, ClosedPathAssembly.affEven, aP, aQ, hP, hp, hq]; ring
    refine ⟨?_, ?_⟩
    · unfold CornerAffineStatement
      change (tileAffine ge (stdCorners w true).2.1 - tileAffine ge (stdCorners w true).1 = 0) ∧
        (tileAffine ge (stdCorners w true).2.2.1 - tileAffine ge (stdCorners w true).2.2.2 = ((-1 : ℚ), (0 : ℚ))) ∧
        (tileAffine ge (stdCorners w true).2.2.1 - tileAffine ge (stdCorners w true).2.1 =
          (((fracEven w).num : ℚ) - 1, 1 - ((fracEven w).den : ℚ)))
      constructor
      · rw [hB.1, hA.1, hPB, hQA]
        simp
      · constructor
        · rw [hC.1, hD.1, hQC, hPD]
          ext <;> simp [aP, aQ] <;> ring
        · rw [hC.1, hB.1, hQC, hPB, hn, hd]
          ext <;> simp [aP] <;> ring
    · exact ⟨hA.2, hB.2, hC.2, hD.2⟩



/-- The corner-affine differences of the kept even-child glue. -/
theorem corner_affine_of_normalized_parents (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2))
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, (f u1).tOdd.val x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, (f u2).tEven.val x = zTileOdo ZTile.one x + βQ)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    CornerAffineStatement (hWordOf w true) (vWordOf w true) (fracEven w).num (fracEven w).den ge := by
  exact (corner_affine_and_restrictions_of_normalized_parents f w u1 u2 hreg hRP βP hNP
    hRQ βQ hNQ κo κe go ge hglue).1

/-- The paper's kept even-child glue has the three source corner-affine differences. -/
theorem corner_affine_and_restrictions_paper (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hgood : JointInduction.GoodBelow JointFamilyPaper.paperJointData f w.length)
    (hreg : regsAt w = (some u1, some u2)) (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    CornerAffineStatement (hWordOf w true) (vWordOf w true) (fracEven w).num (fracEven w).den ge ∧
      CornerRestrictions w true ge := by
  have hl1 : u1.length < w.length := JointInduction.regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  obtain ⟨hS1, -⟩ := hgood u1 hl1
  obtain ⟨hS2, -⟩ := hgood u2 hl2
  have hdO : (f u1).tOdd.dom = oddTile u1 := by
    rw [(slice_domains _ _ _ hS1).1, JointFamilyPaper.paper_S]
    rfl
  have hdE : (f u2).tEven.dom = evenTile u2 := by
    rw [(slice_domains _ _ _ hS2).2, JointFamilyPaper.paper_S]
    rfl
  have hRP := (slice_respects _ _ _ hS1).1
  have hRQ := (slice_respects _ _ _ hS2).2
  rw [hdO] at hRP
  rw [hdE] at hRQ
  have hnorm := TileSlopeZeroPaper.tileSlopeZero_paper JointFamilyPaper.paperJointData
    JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f w.length hgood
  obtain ⟨⟨βP, hNP⟩, -⟩ := hnorm u1 hl1
  obtain ⟨-, ⟨βQ, hNQ⟩⟩ := hnorm u2 hl2
  exact corner_affine_and_restrictions_of_normalized_parents f w u1 u2 hreg hRP βP (GlueRespectsAll.normal_of _ _ hNP)
    hRQ βQ (GlueRespectsAll.normal_of _ _ hNQ) κo κe go ge hglue

/-- The paper's kept even-child glue has the source corner-affine differences. -/
theorem corner_affine_paper (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hgood : JointInduction.GoodBelow JointFamilyPaper.paperJointData f w.length)
    (hreg : regsAt w = (some u1, some u2)) (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    CornerAffineStatement (hWordOf w true) (vWordOf w true) (fracEven w).num (fracEven w).den ge := by
  exact (corner_affine_and_restrictions_paper f w u1 u2 hgood hreg κo κe go ge hglue).1

end FLatticePaper.Tiles.WeakCorrectedCornersEven
