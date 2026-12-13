import FLatticePaper.Tiles.GlueRespectsAll
import FLatticePaper.Tiles.GlueFull
import FLatticePaper.Tiles.GlueCorners
import FLatticePaper.Tiles.AltLSides
import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.WeakStandardCornerRestrictionsCore

/-! # Corners of the kept odd-child glue

The corners of a standard odd child are corners of the indicated copies of its registers.
These identities retain the zero-one tile type as well as its position.
-/

namespace FLatticePaper.Tiles.WeakCorrectedCornersOdd

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SiteStrings FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.ChildGlue FLatticePaper.Tiles.WeakStepAssembly
open FLatticePaper.Tiles.GlueRespectsAll (fourStrings)
open FLatticePaper.Tiles.WeakStandardCornerRestrictionsCore

/-- The four zero-one corner tiles of a standard child. -/
abbrev stdCorners (w : Word) (even : Bool) := cornerTiles (hWordOf w even) (vWordOf w even) 0

/-- Translate a placed zero-one tile. -/
def shiftCorner (t : ZTile × Site) (v : Site) : ZTile × Site := (t.1, t.2 + v)

/-- The head of an append is the head of its nonempty first list. -/
theorem head_append {α : Type} (xs ys : List α) (d : α) (h : xs ≠ []) :
    (xs ++ ys).headD d = xs.headD d := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons x xs => rfl

/-- The last element of an append is the last element of its nonempty second list. -/
theorem last_append {α : Type} (xs ys : List α) (d : α) (h : ys ≠ []) :
    (xs ++ ys).getLastD d = ys.getLastD d := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ h]

/-- The first placed tile commutes with translating a nonempty list. -/
theorem head_shift (ts : List (ZTile × Site)) (v : Site) (h : ts ≠ []) :
    (ts.map (fun t => (t.1, t.2 + v))).headD (ZTile.zero, 0) =
      shiftCorner (ts.headD (ZTile.zero, 0)) v := by
  cases ts with
  | nil => exact (h rfl).elim
  | cons t ts => cases t; rfl

/-- The last placed tile commutes with translating a nonempty list. -/
theorem last_shift (ts : List (ZTile × Site)) (v : Site) (h : ts ≠ []) :
    (ts.map (fun t => (t.1, t.2 + v))).getLastD (ZTile.zero, 0) =
      shiftCorner (ts.getLastD (ZTile.zero, 0)) v := by
  obtain ⟨t, ht⟩ : ∃ t, ts.getLast? = some t := Option.isSome_iff_exists.mp (by simpa using h)
  simp [List.getLastD_eq_getLast?, List.getLast?_map, ht, shiftCorner]

/-- The first and last forward corners and the two reversed corners have the prescribed
zero-one tile types. -/
theorem corner_types (w : Word) (even : Bool) :
    (stdCorners w even).1 = (ZTile.one, 0) ∧
    (stdCorners w even).2.1 = (ZTile.zero, lastPosOf (hStringAt (hWordOf w even) 0)) ∧
    (stdCorners w even).2.2.2 =
      (ZTile.zero, lastPosOf (vRevStringAt (vWordOf w even).reverse 0)) ∧
    ∃ t : ZTile, (t = ZTile.one ∨ t = ZTile.oneD) ∧
      (stdCorners w even).2.2.1 =
        (t, lastPosOf (hRevStringAt (hWordOf w even).reverse
          (lastPosOf (vRevStringAt (vWordOf w even).reverse 0)))) := by
  have hh := (hWordOf_head_last w even).1
  have hl := (hWordOf_head_last w even).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact GlueEnds.bot_head _ 0 hh
  · exact GlueEnds.bot_last _ 0 hl
  · exact GlueEnds.top_head _ _ (by rw [List.head?_reverse]; exact hl)
  · exact GlueEnds.top_last _ _ (by rw [List.getLast?_reverse]; exact hh)

private theorem head_mem {α : Type} (xs : List α) (d : α) (h : xs ≠ []) : xs.headD d ∈ xs := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons x xs => simp

private theorem singleton_covered {ts : List (ZTile × Site)} {t : ZTile × Site}
    (ht : t ∈ ts) {x : Site} (hx : x ∈ placedSites [t]) : x ∈ placedSites ts := by
  unfold placedSites at *
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  exact List.mem_flatMap.mpr ⟨t, ht, hx⟩

/-- Every site of each standard corner tile lies in the domain of a parent respecting its strings. -/
theorem corner_sites_in_domain (w : Word) (even : Bool) (T : Finset Site) (o : Site → ℤ)
    (hR : RespectsAnchored T (hWordOf w even) (vWordOf w even) o) :
    (∀ x ∈ placedSites [(stdCorners w even).1], x ∈ T) ∧
    (∀ x ∈ placedSites [(stdCorners w even).2.1], x ∈ T) ∧
    (∀ x ∈ placedSites [(stdCorners w even).2.2.1], x ∈ T) ∧
    (∀ x ∈ placedSites [(stdCorners w even).2.2.2], x ∈ T) := by
  let h := hStringAt (hWordOf w even) 0
  let r := hRevStringAt (hWordOf w even).reverse (lastPosOf (vRevStringAt (vWordOf w even).reverse 0))
  have hw : hWordOf w even ≠ [] := GlueStringDecomp.hWord_ne w even
  have hh : h ≠ [] := GlueStringDecomp.hStringAt_ne _ _ hw
  have hr : r ≠ [] := GlueStringDecomp.hRevStringAt_ne _ _ (by simpa using hw)
  have hA : h.headD (ZTile.zero, 0) ∈ h := head_mem _ _ hh
  have hB : h.getLastD (ZTile.zero, 0) ∈ h := AltLSides.getLastD_mem' _ _ hh
  have hC : r.getLastD (ZTile.zero, 0) ∈ r := AltLSides.getLastD_mem' _ _ hr
  have hD : r.headD (ZTile.zero, 0) ∈ r := head_mem _ _ hr
  have hin : ∀ x ∈ placedSites (fourStrings (hWordOf w even) (vWordOf w even)), x ∈ (↑T : Set Site) := hR.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact GlueRespectsAll.in_bot _ _ _ hin x (singleton_covered hA hx)
  · intro x hx
    exact GlueRespectsAll.in_bot _ _ _ hin x (singleton_covered hB hx)
  · intro x hx
    exact GlueRespectsAll.in_top _ _ _ hin x (singleton_covered hC hx)
  · intro x hx
    exact GlueRespectsAll.in_top _ _ _ hin x (singleton_covered hD hx)

/-- The first lattice vector of a standard child, indexed by its parity. -/
def firstVector (w : Word) (even : Bool) : Site :=
  if even then texV1Even (fracEven w) else texV1Odd (fracOdd w)

/-- The second lattice vector of a standard child, indexed by its parity. -/
def secondVector (w : Word) (even : Bool) : Site :=
  if even then texV2 (fracEven w) else texV2 (fracOdd w)

/-- The upper-right corner is a one-tile, possibly enlarged, at the standard corner. -/
theorem corner_c_position (w : Word) (even : Bool) :
    ∃ t : ZTile, (t = ZTile.one ∨ t = ZTile.oneD) ∧
      (stdCorners w even).2.2.1 = (t, firstVector w even + secondVector w even + (0, -2)) := by
  obtain ⟨t, ht, hc⟩ := (corner_types w even).2.2.2
  refine ⟨t, ht, ?_⟩
  cases even with
  | false =>
    rw [GlueStringDecomp.lp_top_odd, GlueStringDecomp.lp_left_odd, zero_add] at hc
    have hpos : texV2 (fracOdd w) + (1, -2) + (texV1Odd (fracOdd w) - (1, 1)) + (0, 1) =
        texV1Odd (fracOdd w) + texV2 (fracOdd w) + (0, -2) := by
      ext <;> simp <;> ring
    rw [hpos] at hc
    simpa [firstVector, secondVector] using hc
  | true =>
    rw [GlueStringDecomp.lp_top_even, GlueStringDecomp.lp_left_even, zero_add] at hc
    have hpos : texV2 (fracEven w) + (1, -2) + (texV1Even (fracEven w) - (1, 1)) + (0, 1) =
        texV1Even (fracEven w) + texV2 (fracEven w) + (0, -2) := by
      ext <;> simp <;> ring
    rw [hpos] at hc
    simpa [firstVector, secondVector] using hc

/-- The left upper corner is a zero-tile at the standard corner. -/
theorem corner_d_position (w : Word) (even : Bool) :
    (stdCorners w even).2.2.2 = (ZTile.zero, secondVector w even + (1, -2)) := by
  have hd := (corner_types w even).2.2.1
  cases even with
  | false =>
    rw [GlueStringDecomp.lp_left_odd, zero_add] at hd
    exact hd
  | true =>
    rw [GlueStringDecomp.lp_left_even, zero_add] at hd
    exact hd

private theorem tile_shape_y_lower (t : ZTile) (x : Site) (hx : x ∈ tileShape t) : -1 ≤ x.2 := by
  cases t <;> simp only [tileShape, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem tile_shape_x_upper (t : ZTile) (x : Site) (hx : x ∈ tileShape t) : x.1 ≤ 1 := by
  cases t <;> simp only [tileShape, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- A site of a translated upper-right corner has the stated lower height bound. -/
theorem corner_c_y_lower (w : Word) (even : Bool) (v x : Site)
    (hx : x ∈ placedSites [shiftCorner (stdCorners w even).2.2.1 v]) :
    (firstVector w even + secondVector w even + v).2 - 3 ≤ x.2 := by
  obtain ⟨t, -, hc⟩ := corner_c_position w even
  rw [hc] at hx
  simp only [placedSites_single, shiftCorner, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' := tile_shape_y_lower t y hy
  simp only [Prod.snd_add] at *
  omega

/-- A site of a translated left upper corner has the stated upper horizontal bound. -/
theorem corner_d_x_upper (w : Word) (even : Bool) (v x : Site)
    (hx : x ∈ placedSites [shiftCorner (stdCorners w even).2.2.2 v]) :
    x.1 ≤ (secondVector w even + v).1 + 2 := by
  rw [corner_d_position] at hx
  simp only [placedSites_single, shiftCorner, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' := tile_shape_x_upper ZTile.zero y hy
  simp only [Prod.fst_add] at *
  omega

/-- In the even phase, the odd-child corners come from copies `2, 0, 5, 1`, respectively. -/
theorem corner_embeddings_even (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w ≠ 1) :
    (stdCorners w false).1 = shiftCorner (stdCorners u2 true).1 0 ∧
    (stdCorners w false).2.1 = shiftCorner (stdCorners u1 false).2.1
      (texV1Even (fracEven u2) + texV1Even (fracEven u2)) ∧
    (stdCorners w false).2.2.1 = shiftCorner (stdCorners u2 true).2.2.1
      (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) ∧
    (stdCorners w false).2.2.2 = shiftCorner (stdCorners u1 false).2.2.2 (texV2 (fracEven u2)) := by
  obtain ⟨hbot, -, -, htop⟩ := GlueStringDecomp.odd_ef w u1 u2 hreg hph
  have hP : hWordOf u1 false ≠ [] := GlueStringDecomp.hWord_ne u1 false
  have hQ : hWordOf u2 true ≠ [] := GlueStringDecomp.hWord_ne u2 true
  have hP' : (hWordOf u1 false).reverse ≠ [] := by simpa using hP
  have hQ' : (hWordOf u2 true).reverse ≠ [] := by simpa using hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (hStringAt (hWordOf w false) 0).headD (ZTile.zero, 0) =
      shiftCorner ((hStringAt (hWordOf u2 true) 0).headD (ZTile.zero, 0)) 0
    rw [hbot, List.append_assoc, head_append _ _ _ (GlueStringDecomp.hStringAt_ne _ _ hQ)]
    simp [shiftCorner]
  · change (hStringAt (hWordOf w false) 0).getLastD (ZTile.zero, 0) =
      shiftCorner ((hStringAt (hWordOf u1 false) 0).getLastD (ZTile.zero, 0)) _
    rw [hbot, last_append _ _ _ (GlueStringDecomp.hStringAt_ne _ _ hP)]
    have hs := GlueChain.hStringAt_shift (hWordOf u1 false) 0
      (texV1Even (fracEven u2) + texV1Even (fracEven u2))
    simp only [zero_add] at hs
    rw [← hs, last_shift _ _ (GlueStringDecomp.hStringAt_ne _ _ hP)]
  · change (hRevStringAt (hWordOf w false).reverse (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))).getLastD
      (ZTile.zero, 0) = shiftCorner ((hRevStringAt (hWordOf u2 true).reverse
        (lastPosOf (vRevStringAt (vWordOf u2 true).reverse 0))).getLastD (ZTile.zero, 0)) _
    rw [htop, last_append _ _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hQ')]
    rw [GlueStringDecomp.lp_left_even]
    have hs : hRevStringAt (hWordOf u2 true).reverse
        (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2) +
          (texV2 (fracEven u2) + (1, -2))) =
        (hRevStringAt (hWordOf u2 true).reverse (texV2 (fracEven u2) + (1, -2))).map
          (fun t => (t.1, t.2 + (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)))) := by
      rw [GlueChain.hRevStringAt_shift, add_comm (texV2 (fracEven u2) + (1, -2))
        (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2))]
    rw [hs, last_shift _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hQ')]
    simp only [zero_add]
  · change (hRevStringAt (hWordOf w false).reverse (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))).headD
      (ZTile.zero, 0) = shiftCorner ((hRevStringAt (hWordOf u1 false).reverse
        (lastPosOf (vRevStringAt (vWordOf u1 false).reverse 0))).headD (ZTile.zero, 0)) _
    rw [htop, List.append_assoc, head_append _ _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hP')]
    rw [GlueStringDecomp.lp_left_odd]
    have hs : hRevStringAt (hWordOf u1 false).reverse
        (texV2 (fracEven u2) + (texV2 (fracOdd u1) + (1, -2))) =
        (hRevStringAt (hWordOf u1 false).reverse (texV2 (fracOdd u1) + (1, -2))).map
          (fun t => (t.1, t.2 + texV2 (fracEven u2))) := by
      rw [GlueChain.hRevStringAt_shift, add_comm (texV2 (fracOdd u1) + (1, -2)) (texV2 (fracEven u2))]
    rw [hs, head_shift _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hP')]
    simp only [zero_add]

/-- In the odd phase, the odd-child corners come from copies `0, 3, 1, 4`, respectively. -/
theorem corner_embeddings_odd (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w = 1) :
    (stdCorners w false).1 = shiftCorner (stdCorners u1 false).1 0 ∧
    (stdCorners w false).2.1 = shiftCorner (stdCorners u2 true).2.1
      (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) ∧
    (stdCorners w false).2.2.1 = shiftCorner (stdCorners u1 false).2.2.1
      (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) ∧
    (stdCorners w false).2.2.2 = shiftCorner (stdCorners u2 true).2.2.2 (texV2 (fracOdd u1)) := by
  obtain ⟨hbot, -, -, htop⟩ := GlueStringDecomp.odd_of w u1 u2 hreg hph
  have hP : hWordOf u1 false ≠ [] := GlueStringDecomp.hWord_ne u1 false
  have hQ : hWordOf u2 true ≠ [] := GlueStringDecomp.hWord_ne u2 true
  have hP' : (hWordOf u1 false).reverse ≠ [] := by simpa using hP
  have hQ' : (hWordOf u2 true).reverse ≠ [] := by simpa using hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (hStringAt (hWordOf w false) 0).headD (ZTile.zero, 0) =
      shiftCorner ((hStringAt (hWordOf u1 false) 0).headD (ZTile.zero, 0)) 0
    rw [hbot, List.append_assoc, head_append _ _ _ (GlueStringDecomp.hStringAt_ne _ _ hP)]
    simp [shiftCorner]
  · change (hStringAt (hWordOf w false) 0).getLastD (ZTile.zero, 0) =
      shiftCorner ((hStringAt (hWordOf u2 true) 0).getLastD (ZTile.zero, 0)) _
    rw [hbot, last_append _ _ _ (GlueStringDecomp.hStringAt_ne _ _ hQ)]
    have hs := GlueChain.hStringAt_shift (hWordOf u2 true) 0
      (texV1Odd (fracOdd u1) + texV1Even (fracEven u2))
    simp only [zero_add] at hs
    rw [← hs, last_shift _ _ (GlueStringDecomp.hStringAt_ne _ _ hQ)]
  · change (hRevStringAt (hWordOf w false).reverse (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))).getLastD
      (ZTile.zero, 0) = shiftCorner ((hRevStringAt (hWordOf u1 false).reverse
        (lastPosOf (vRevStringAt (vWordOf u1 false).reverse 0))).getLastD (ZTile.zero, 0)) _
    rw [htop, last_append _ _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hP')]
    rw [GlueStringDecomp.lp_left_odd]
    have hs : hRevStringAt (hWordOf u1 false).reverse
        (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2) +
          (texV2 (fracOdd u1) + (1, -2))) =
        (hRevStringAt (hWordOf u1 false).reverse (texV2 (fracOdd u1) + (1, -2))).map
          (fun t => (t.1, t.2 + (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)))) := by
      rw [GlueChain.hRevStringAt_shift, add_comm (texV2 (fracOdd u1) + (1, -2))
        (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2))]
    rw [hs, last_shift _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hP')]
    simp only [zero_add]
  · change (hRevStringAt (hWordOf w false).reverse (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))).headD
      (ZTile.zero, 0) = shiftCorner ((hRevStringAt (hWordOf u2 true).reverse
        (lastPosOf (vRevStringAt (vWordOf u2 true).reverse 0))).headD (ZTile.zero, 0)) _
    rw [htop, List.append_assoc, head_append _ _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hQ')]
    rw [GlueStringDecomp.lp_left_even]
    have hs : hRevStringAt (hWordOf u2 true).reverse
        (texV2 (fracOdd u1) + (texV2 (fracEven u2) + (1, -2))) =
        (hRevStringAt (hWordOf u2 true).reverse (texV2 (fracEven u2) + (1, -2))).map
          (fun t => (t.1, t.2 + texV2 (fracOdd u1))) := by
      rw [GlueChain.hRevStringAt_shift, add_comm (texV2 (fracEven u2) + (1, -2)) (texV2 (fracOdd u1))]
    rw [hs, head_shift _ _ (GlueStringDecomp.hRevStringAt_ne _ _ hQ')]
    simp only [zero_add]

/-- A translated corner stays in the translate of a tile containing the original corner. -/
theorem shift_corner_subset (t : ZTile × Site) (v : Site) (T : Finset Site)
    (hin : ∀ x ∈ placedSites [t], x ∈ T) :
    ∀ x ∈ placedSites [shiftCorner t v], x ∈ SiteInduction.shiftS (↑T : Set Site) v := by
  intro x hx
  simp only [placedSites_single, shiftCorner, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y + t.2, ?_, ?_⟩
  · apply hin
    rw [placedSites_single]
    exact List.mem_map.2 ⟨y, hy, rfl⟩
  · simp [add_assoc]

/-- The first odd-parent copy and the first doubled even-parent pair are retained in full. -/
theorem first_copies_kept (w u1 u2 : Word) (i : ℕ) (hi : i = 0 ∨ i = 2 ∨ i = 3)
    (x : Site) (hx : x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) i) :
    x ∈ keptSet (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2))
      (pieceFlag (oddP w)) (dblOdd w) i := by
  refine ⟨hx, ?_⟩
  rintro ⟨j, hj, hf, hd, _⟩
  rcases hi with rfl | rfl | rfl
  · omega
  · interval_cases j <;> simp [pieceFlag, ClosedPathCycle.oddP_length] at hf
  · interval_cases j <;> simp [pieceFlag, dblOdd, ClosedPathCycle.oddP_length] at *

/-- The forward corners of an even-phase odd child lie in their specified retained copies. -/
theorem forward_corners_kept_even (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w ≠ 1) (oP oQ : Site → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ) :
    (∀ x ∈ placedSites [(stdCorners w false).1], x ∈ keptSet
      (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)) (pieceFlag (oddP w)) (dblOdd w) 2) ∧
    (∀ x ∈ placedSites [(stdCorners w false).2.1], x ∈ keptSet
      (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)) (pieceFlag (oddP w)) (dblOdd w) 0) := by
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hP := ClosedPathAssembly.oddP_ef w hph
  have hQ := ClosedPathAssembly.oddQ_ef w hph
  have hc := corner_embeddings_even w u1 u2 hreg hph
  have hQin := (corner_sites_in_domain u2 true (evenTile u2) oQ hRQ).1
  have hPin := (corner_sites_in_domain u1 false (oddTile u1) oP hRP).2.1
  have pc2 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 =
      SiteInduction.shiftS (tEvenSet u2) 0 := by simp [pieceSet, hP, hQ, hp, hq]
  have pc0 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 =
      SiteInduction.shiftS (tOddSet u1) (texV1Even (fracEven u2) + texV1Even (fracEven u2)) := by
    simp [pieceSet, hP, hq]
  constructor
  · intro x hx
    apply first_copies_kept w u1 u2 2 (by simp)
    rw [hc.1] at hx
    rw [pc2]
    exact shift_corner_subset _ _ _ hQin x hx
  · intro x hx
    apply first_copies_kept w u1 u2 0 (by simp)
    rw [hc.2.1] at hx
    rw [pc0]
    exact shift_corner_subset _ _ _ hPin x hx

/-- The forward corners of an odd-phase odd child lie in their specified retained copies. -/
theorem forward_corners_kept_odd (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w = 1) (oP oQ : Site → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ) :
    (∀ x ∈ placedSites [(stdCorners w false).1], x ∈ keptSet
      (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)) (pieceFlag (oddP w)) (dblOdd w) 0) ∧
    (∀ x ∈ placedSites [(stdCorners w false).2.1], x ∈ keptSet
      (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)) (pieceFlag (oddP w)) (dblOdd w) 3) := by
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hP := ClosedPathAssembly.oddP_of w hph
  have hQ := ClosedPathAssembly.oddQ_of w hph
  have hc := corner_embeddings_odd w u1 u2 hreg hph
  have hPin := (corner_sites_in_domain u1 false (oddTile u1) oP hRP).1
  have hQin := (corner_sites_in_domain u2 true (evenTile u2) oQ hRQ).2.1
  have pc0 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 =
      SiteInduction.shiftS (tOddSet u1) 0 := by simp [pieceSet, hP, hq]
  have pc3 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 =
      SiteInduction.shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) := by
    simp [pieceSet, hP, hQ, hp, hq, add_assoc]
  constructor
  · intro x hx
    apply first_copies_kept w u1 u2 0 (by simp)
    rw [hc.1] at hx
    rw [pc0]
    exact shift_corner_subset _ _ _ hPin x hx
  · intro x hx
    apply first_copies_kept w u1 u2 3 (by simp)
    rw [hc.2.1] at hx
    rw [pc3]
    exact shift_corner_subset _ _ _ hQin x hx

/-- The reversed corners of an even-phase odd child lie in copies `5` and `1`. -/
theorem reverse_corners_in_copies_even (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w ≠ 1) (oP oQ : Site → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ) :
    (∀ x ∈ placedSites [(stdCorners w false).2.2.1],
      x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 5) ∧
    (∀ x ∈ placedSites [(stdCorners w false).2.2.2],
      x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 1) := by
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hP := ClosedPathAssembly.oddP_ef w hph
  have hQ := ClosedPathAssembly.oddQ_ef w hph
  have hc := corner_embeddings_even w u1 u2 hreg hph
  have hQin := (corner_sites_in_domain u2 true (evenTile u2) oQ hRQ).2.2.1
  have hPin := (corner_sites_in_domain u1 false (oddTile u1) oP hRP).2.2.2
  have pc5 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 5 =
      SiteInduction.shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) := by
    simp [pieceSet, hP, hQ, hp, hq, add_assoc]
  have pc1 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 1 =
      SiteInduction.shiftS (tOddSet u1) (texV2 (fracEven u2)) := by simp [pieceSet, hP, hq]
  constructor
  · intro x hx
    rw [hc.2.2.1] at hx
    rw [pc5]
    exact shift_corner_subset _ _ _ hQin x hx
  · intro x hx
    rw [hc.2.2.2] at hx
    rw [pc1]
    exact shift_corner_subset _ _ _ hPin x hx

/-- The reversed corners of an odd-phase odd child lie in copies `1` and `4`. -/
theorem reverse_corners_in_copies_odd (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w = 1) (oP oQ : Site → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ) :
    (∀ x ∈ placedSites [(stdCorners w false).2.2.1],
      x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 1) ∧
    (∀ x ∈ placedSites [(stdCorners w false).2.2.2],
      x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 4) := by
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hP := ClosedPathAssembly.oddP_of w hph
  have hQ := ClosedPathAssembly.oddQ_of w hph
  have hc := corner_embeddings_odd w u1 u2 hreg hph
  have hPin := (corner_sites_in_domain u1 false (oddTile u1) oP hRP).2.2.1
  have hQin := (corner_sites_in_domain u2 true (evenTile u2) oQ hRQ).2.2.2
  have pc1 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 1 =
      SiteInduction.shiftS (tOddSet u1)
        (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) := by
    simp [pieceSet, hP, hq, add_assoc]
  have pc4 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 4 =
      SiteInduction.shiftS (tEvenSet u2) (texV2 (fracOdd u1)) := by
    simp [pieceSet, hP, hQ, hp, hq, add_assoc]
  constructor
  · intro x hx
    rw [hc.2.2.1] at hx
    rw [pc1]
    exact shift_corner_subset _ _ _ hPin x hx
  · intro x hx
    rw [hc.2.2.2] at hx
    rw [pc4]
    exact shift_corner_subset _ _ _ hQin x hx

/-- The reversed corners of an even-phase odd child lie in their specified retained copies. -/
theorem reverse_corners_kept_even (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w ≠ 1) (oP oQ : Site → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ) :
    (∀ x ∈ placedSites [(stdCorners w false).2.2.1], x ∈ keptSet
      (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)) (pieceFlag (oddP w)) (dblOdd w) 5) ∧
    (∀ x ∈ placedSites [(stdCorners w false).2.2.2], x ∈ keptSet
      (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)) (pieceFlag (oddP w)) (dblOdd w) 1) := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.oddP_ef w hph
  have hQ := ClosedPathAssembly.oddQ_ef w hph
  have hc := corner_embeddings_even w u1 u2 hreg hph
  have hin := reverse_corners_in_copies_even w u1 u2 hreg hph oP oQ hRP hRQ
  have hpl := SiteHullOdd.curO_pos_lt u1
  change 0 < (fracOdd u1).num ∧ (fracOdd u1).num < (fracOdd u1).den at hpl
  have hql := SiteHullEven.curE_pos_lt u2
  change 0 < (fracEven u2).num ∧ (fracEven u2).num < (fracEven u2).den at hql
  have pc0 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 =
      SiteInduction.shiftS (tOddSet u1) (texV1Even (fracEven u2) + texV1Even (fracEven u2)) := by
    simp [pieceSet, hP, hq]
  have pc2 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 =
      SiteInduction.shiftS (tEvenSet u2) 0 := by simp [pieceSet, hP, hQ, hp, hq]
  have pc3 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 =
      SiteInduction.shiftS (tEvenSet u2) (texV1Even (fracEven u2)) := by
    simp [pieceSet, hP, hQ, hp, hq]
  have no2 : ∀ x ∈ placedSites [(stdCorners w false).2.2.1],
      x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 → False := by
    intro x hx hxj
    rw [hc.2.2.1] at hx
    have hlow := corner_c_y_lower u2 true _ x hx
    rw [pc2] at hxj
    have hbox := ClosedPathExcluded.box_shift_even u2 0 x hxj
    simp only [firstVector, secondVector, if_true, texV1Odd, texV1Even, texV2,
      Prod.snd_add, Prod.snd_zero] at hlow hbox
    simp at hbox
    omega
  have no3 : ∀ x ∈ placedSites [(stdCorners w false).2.2.1],
      x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 → False := by
    intro x hx hxj
    rw [hc.2.2.1] at hx
    have hlow := corner_c_y_lower u2 true _ x hx
    rw [pc3] at hxj
    have hbox := ClosedPathExcluded.box_shift_even u2 (texV1Even (fracEven u2)) x hxj
    simp only [firstVector, secondVector, if_true, texV1Odd, texV1Even, texV2,
      Prod.snd_add] at hlow hbox
    simp at hbox
    omega
  have no0 : ∀ x ∈ placedSites [(stdCorners w false).2.2.2],
      x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 → False := by
    intro x hx hxj
    rw [hc.2.2.2] at hx
    have hup := corner_d_x_upper u1 false _ x hx
    rw [pc0] at hxj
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
      | (simp [pieceFlag, ClosedPathCycle.oddP_length] at hf; done)
      | (simp [dblOdd, ClosedPathCycle.oddP_length] at hd; done)
      | exact no2 x hx hxj
      | exact no3 x hx hxj
  · intro x hx
    apply GlueRespectsAll.kept_of _ _ _ 1 x (hin.2 x hx)
    intro j hj hf hd hxj
    interval_cases j
    exact no0 x hx hxj

/-- The reversed corners of an odd-phase odd child lie in their specified retained copies. -/
theorem reverse_corners_kept_odd (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2))
    (hph : phase w = 1) (oP oQ : Site → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ) :
    (∀ x ∈ placedSites [(stdCorners w false).2.2.1], x ∈ keptSet
      (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)) (pieceFlag (oddP w)) (dblOdd w) 1) ∧
    (∀ x ∈ placedSites [(stdCorners w false).2.2.2], x ∈ keptSet
      (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)) (pieceFlag (oddP w)) (dblOdd w) 4) := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.oddP_of w hph
  have hQ := ClosedPathAssembly.oddQ_of w hph
  have hc := corner_embeddings_odd w u1 u2 hreg hph
  have hin := reverse_corners_in_copies_odd w u1 u2 hreg hph oP oQ hRP hRQ
  have hpl := SiteHullOdd.curO_pos_lt u1
  change 0 < (fracOdd u1).num ∧ (fracOdd u1).num < (fracOdd u1).den at hpl
  have hql := SiteHullEven.curE_pos_lt u2
  change 0 < (fracEven u2).num ∧ (fracEven u2).num < (fracEven u2).den at hql
  have pc0 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 =
      SiteInduction.shiftS (tOddSet u1) 0 := by simp [pieceSet, hP, hq]
  have pc2 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 =
      SiteInduction.shiftS (tEvenSet u2) (texV1Odd (fracOdd u1)) := by
    simp [pieceSet, hP, hQ, hp, hq]
  have pc3 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 =
      SiteInduction.shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) := by
    simp [pieceSet, hP, hQ, hp, hq]
  have no0 : ∀ x ∈ placedSites [(stdCorners w false).2.2.1],
      x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 → False := by
    intro x hx hxj
    rw [hc.2.2.1] at hx
    have hlow := corner_c_y_lower u1 false _ x hx
    rw [pc0] at hxj
    have hbox := ClosedPathExcluded.box_shift_odd u1 0 x hxj
    simp only [firstVector, secondVector, Bool.false_eq_true, if_false, texV1Odd, texV1Even, texV2,
      Prod.snd_add, Prod.snd_zero] at hlow hbox
    simp at hbox
    omega
  have no2 : ∀ x ∈ placedSites [(stdCorners w false).2.2.2],
      x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 → False := by
    intro x hx hxj
    rw [hc.2.2.2] at hx
    have hup := corner_d_x_upper u2 true _ x hx
    rw [pc2] at hxj
    have hbox := ClosedPathExcluded.box_shift_even u2 _ x hxj
    simp only [secondVector, if_true, texV1Odd, texV2, Prod.fst_add] at hup hbox
    simp at hbox
    omega
  have no3 : ∀ x ∈ placedSites [(stdCorners w false).2.2.2],
      x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 → False := by
    intro x hx hxj
    rw [hc.2.2.2] at hx
    have hup := corner_d_x_upper u2 true _ x hx
    rw [pc3] at hxj
    have hbox := ClosedPathExcluded.box_shift_even u2 _ x hxj
    simp only [secondVector, if_true, texV1Odd, texV1Even, texV2,
      Prod.fst_add] at hup hbox
    simp at hbox
    omega
  constructor
  · intro x hx
    apply GlueRespectsAll.kept_of _ _ _ 1 x (hin.1 x hx)
    intro j hj hf hd hxj
    interval_cases j
    exact no0 x hx hxj
  · intro x hx
    apply GlueRespectsAll.kept_of _ _ _ 4 x (hin.2 x hx)
    intro j hj hf hd hxj
    interval_cases j <;> first
      | (simp [pieceFlag, ClosedPathCycle.oddP_length] at hf; done)
      | exact no2 x hx hxj
      | exact no3 x hx hxj

/-- Translating a corner and adding an affine term shifts its affine factor by that term. -/
theorem tileAffine_shift_of_values (o g : Site → ℤ) (t : ZTile × Site) (v a : Site) (b : ℤ)
    (h : ∀ x ∈ placedSites [shiftCorner t v],
      g x = o (x - v) + a.1 * x.1 + a.2 * x.2 + b) :
    tileAffine g (shiftCorner t v) = tileAffine o t + ((a.1 : ℚ), (a.2 : ℚ)) := by
  have hsites : placedSites [shiftCorner t v] = (placedSites [t]).map (· + v) := by
    cases t with
    | mk ty pos => simp [shiftCorner, placedSites_single, List.map_map, Function.comp_def, add_assoc]
  have hne : unitSquares (placedSites [t]) ≠ [] := by
    rw [placedSites_single, chain_unitSquares_map_add]
    intro hnil
    exact unitSquares_tileShape_ne t.1 (List.map_eq_nil_iff.mp hnil)
  unfold tileAffine
  rw [slopeOf_congr _ _ _ h, hsites, slopeOf_translate_affine _ _ _ _ _ hne]
  simp only [shiftCorner]
  abel

/-- Values on a retained corner come from the prescribed parent copy. -/
private theorem corner_values_of_kept_glue (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) (i : ℕ)
    (hi : i < (oddP w).length + (oddQ w).length)
    (o : Site → ℤ) (t : ZTile × Site) (v a : Site)
    (hkeep : ∀ x ∈ placedSites [shiftCorner t v], x ∈ keptSet
      (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)) (pieceFlag (oddP w)) (dblOdd w) i)
    (hplaced : ∀ x ∈ placedSites [shiftCorner t v],
      ClosedPathAssembly.placedOdd w (f u1).tOdd.val (f u2).tEven.val 0 i x =
        o (x - v) + a.1 * x.1 + a.2 * x.2) :
    ∀ x ∈ placedSites [shiftCorner t v],
      go x = o (x - v) + a.1 * x.1 + a.2 * x.2 + κo i := by
  intro x hx
  rw [hglue.2.2.1 i hi x (hkeep x hx), hplaced x hx]

/-- A corner on a kept copy inherits the affine factor of that copy's parent. -/
theorem tileAffine_of_kept_glue (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) (i : ℕ)
    (hi : i < (oddP w).length + (oddQ w).length)
    (o : Site → ℤ) (t : ZTile × Site) (v a : Site)
    (hkeep : ∀ x ∈ placedSites [shiftCorner t v], x ∈ keptSet
      (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)) (pieceFlag (oddP w)) (dblOdd w) i)
    (hplaced : ∀ x ∈ placedSites [shiftCorner t v],
      ClosedPathAssembly.placedOdd w (f u1).tOdd.val (f u2).tEven.val 0 i x =
        o (x - v) + a.1 * x.1 + a.2 * x.2) :
    tileAffine go (shiftCorner t v) = tileAffine o t + ((a.1 : ℚ), (a.2 : ℚ)) := by
  exact tileAffine_shift_of_values o go t v a (κo i)
    (corner_values_of_kept_glue f w u1 u2 κo κe go ge hglue i hi o t v a hkeep hplaced)

/-- A retained corner has both the translated values and the translated affine factor. -/
private theorem tileAffine_and_restriction_of_kept_glue (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) (i : ℕ)
    (hi : i < (oddP w).length + (oddQ w).length)
    (o : Site → ℤ) (t : ZTile × Site) (v a : Site)
    (hparent : CornerRestriction o t)
    (hkeep : ∀ x ∈ placedSites [shiftCorner t v], x ∈ keptSet
      (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)) (pieceFlag (oddP w)) (dblOdd w) i)
    (hplaced : ∀ x ∈ placedSites [shiftCorner t v],
      ClosedPathAssembly.placedOdd w (f u1).tOdd.val (f u2).tEven.val 0 i x =
        o (x - v) + a.1 * x.1 + a.2 * x.2) :
    tileAffine go (shiftCorner t v) = tileAffine o t + ((a.1 : ℚ), (a.2 : ℚ)) ∧
      CornerRestriction go (shiftCorner t v) := by
  have hval := corner_values_of_kept_glue f w u1 u2 κo κe go ge hglue i hi o t v a hkeep hplaced
  exact ⟨tileAffine_shift_of_values o go t v a (κo i) hval,
    corner_restriction_translate o go t v a (κo i) hparent hval⟩

/-- The kept odd-child glue has the corner affine differences and full corner values. -/
theorem corner_affine_and_restrictions_of_normalized_parents (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2))
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, (f u1).tOdd.val x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, (f u2).tEven.val x = zTileOdo ZTile.one x + βQ)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    CornerAffineStatement (hWordOf w false) (vWordOf w false) (fracOdd w).num (fracOdd w).den go ∧
      CornerRestrictions w false go := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hn : (fracOdd w).num = (fracOdd u1).num + (fracEven u2).num := by
    simp [fracOdd, Parents.current, Parents.combine, hp, hq]
  have hd : (fracOdd w).den = (fracOdd u1).den + (fracEven u2).den := by
    simp [fracOdd, Parents.current, Parents.combine, hp, hq]
  obtain ⟨hPA, hPB, hPC, hPD⟩ := GlueCorners.register_corners_odd u1 _ (f u1).tOdd.val hRP βP hNP
  obtain ⟨hQA, hQB, hQC, hQD⟩ := GlueCorners.register_corners_even u2 _ (f u2).tEven.val hRQ βQ hNQ
  have hPR := corner_restrictions_of_respects u1 false (oddTile u1) (f u1).tOdd.val hRP
  have hQR := corner_restrictions_of_respects u2 true (evenTile u2) (f u2).tEven.val hRQ
  by_cases hph : phase w = 1
  · have hP := ClosedPathAssembly.oddP_of w hph
    have hQ := ClosedPathAssembly.oddQ_of w hph
    have emb := corner_embeddings_odd w u1 u2 hreg hph
    have kf := forward_corners_kept_odd w u1 u2 hreg hph _ _ hRP hRQ
    have kr := reverse_corners_kept_odd w u1 u2 hreg hph _ _ hRP hRQ
    have hA : (tileAffine go (stdCorners w false).1 =
        tileAffine (f u1).tOdd.val (stdCorners u1 false).1 + ((0 : ℚ), (0 : ℚ))) ∧
        CornerRestriction go (stdCorners w false).1 := by
      rw [emb.1]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 0
        (by simp [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]) (f u1).tOdd.val (stdCorners u1 false).1 0 0 (hPR.1) ?_ ?_
      · intro x hx
        apply kf.1 x
        rw [emb.1]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedOdd, ClosedPathSum.dot2, ClosedPathAssembly.affOdd, hP, hq]
    have hB : (tileAffine go (stdCorners w false).2.1 =
        tileAffine (f u2).tEven.val (stdCorners u2 true).2.1 + ((0 : ℚ), (0 : ℚ))) ∧
        CornerRestriction go (stdCorners w false).2.1 := by
      rw [emb.2.1]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 3
        (by simp [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]) (f u2).tEven.val (stdCorners u2 true).2.1 (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) 0 (hQR.2.1) ?_ ?_
      · intro x hx
        apply kf.2 x
        rw [emb.2.1]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedOdd, ClosedPathSum.dot2, ClosedPathAssembly.affOdd, hQ, hp, hq]
    have hC : (tileAffine go (stdCorners w false).2.2.1 =
        tileAffine (f u1).tOdd.val (stdCorners u1 false).2.2.1 + ((((fracEven u2).num : ℤ) : ℚ), ((-(fracEven u2).den : ℤ) : ℚ))) ∧
        CornerRestriction go (stdCorners w false).2.2.1 := by
      rw [emb.2.2.1]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 1
        (by simp [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]) (f u1).tOdd.val (stdCorners u1 false).2.2.1 (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) ((fracEven u2).num, -(fracEven u2).den) (hPR.2.2.1) ?_ ?_
      · intro x hx
        apply kr.1 x
        rw [emb.2.2.1]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedOdd, ClosedPathSum.dot2, ClosedPathAssembly.affOdd, hP, hq]; ring
    have hD : (tileAffine go (stdCorners w false).2.2.2 =
        tileAffine (f u2).tEven.val (stdCorners u2 true).2.2.2 + ((((fracOdd u1).num : ℤ) : ℚ), ((-(fracOdd u1).den : ℤ) : ℚ))) ∧
        CornerRestriction go (stdCorners w false).2.2.2 := by
      rw [emb.2.2.2]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 4
        (by simp [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]) (f u2).tEven.val (stdCorners u2 true).2.2.2 (texV2 (fracOdd u1)) ((fracOdd u1).num, -(fracOdd u1).den) (hQR.2.2.2) ?_ ?_
      · intro x hx
        apply kr.2 x
        rw [emb.2.2.2]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedOdd, ClosedPathSum.dot2, ClosedPathAssembly.affOdd, hQ, hp, hq]; ring
    have hrestrict : CornerRestrictions w false go := ⟨hA.2, hB.2, hC.2, hD.2⟩
    refine ⟨?_, hrestrict⟩
    unfold CornerAffineStatement
    change (tileAffine go (stdCorners w false).2.1 - tileAffine go (stdCorners w false).1 = 0) ∧
      (tileAffine go (stdCorners w false).2.2.1 - tileAffine go (stdCorners w false).2.2.2 = ((-1 : ℚ), (0 : ℚ))) ∧
      (tileAffine go (stdCorners w false).2.2.1 - tileAffine go (stdCorners w false).2.1 =
        (((fracOdd w).num : ℚ) - 1, 1 - ((fracOdd w).den : ℚ)))
    constructor
    · rw [hB.1, hA.1, hQB, hPA]
      simp
    · constructor
      · rw [hC.1, hD.1, hPC, hQD]
        ext <;> simp <;> ring
      · rw [hC.1, hB.1, hPC, hQB, hn, hd]
        ext <;> simp <;> ring
  · have hP := ClosedPathAssembly.oddP_ef w hph
    have hQ := ClosedPathAssembly.oddQ_ef w hph
    have emb := corner_embeddings_even w u1 u2 hreg hph
    have kf := forward_corners_kept_even w u1 u2 hreg hph _ _ hRP hRQ
    have kr := reverse_corners_kept_even w u1 u2 hreg hph _ _ hRP hRQ
    have hA : (tileAffine go (stdCorners w false).1 =
        tileAffine (f u2).tEven.val (stdCorners u2 true).1 + ((0 : ℚ), (0 : ℚ))) ∧
        CornerRestriction go (stdCorners w false).1 := by
      rw [emb.1]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 2
        (by simp [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]) (f u2).tEven.val (stdCorners u2 true).1 0 0 (hQR.1) ?_ ?_
      · intro x hx
        apply kf.1 x
        rw [emb.1]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedOdd, ClosedPathSum.dot2, ClosedPathAssembly.affOdd, hQ, hp, hq]
    have hB : (tileAffine go (stdCorners w false).2.1 =
        tileAffine (f u1).tOdd.val (stdCorners u1 false).2.1 + ((0 : ℚ), (0 : ℚ))) ∧
        CornerRestriction go (stdCorners w false).2.1 := by
      rw [emb.2.1]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 0
        (by simp [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]) (f u1).tOdd.val (stdCorners u1 false).2.1 (texV1Even (fracEven u2) + texV1Even (fracEven u2)) 0 (hPR.2.1) ?_ ?_
      · intro x hx
        apply kf.2 x
        rw [emb.2.1]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedOdd, ClosedPathSum.dot2, ClosedPathAssembly.affOdd, hP, hq]
    have hC : (tileAffine go (stdCorners w false).2.2.1 =
        tileAffine (f u2).tEven.val (stdCorners u2 true).2.2.1 + ((((fracOdd u1).num : ℤ) : ℚ), ((-(fracOdd u1).den : ℤ) : ℚ))) ∧
        CornerRestriction go (stdCorners w false).2.2.1 := by
      rw [emb.2.2.1]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 5
        (by simp [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]) (f u2).tEven.val (stdCorners u2 true).2.2.1 (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) ((fracOdd u1).num, -(fracOdd u1).den) (hQR.2.2.1) ?_ ?_
      · intro x hx
        apply kr.1 x
        rw [emb.2.2.1]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedOdd, ClosedPathSum.dot2, ClosedPathAssembly.affOdd, hQ, hp, hq]; ring
    have hD : (tileAffine go (stdCorners w false).2.2.2 =
        tileAffine (f u1).tOdd.val (stdCorners u1 false).2.2.2 + ((((fracEven u2).num : ℤ) : ℚ), ((-(fracEven u2).den : ℤ) : ℚ))) ∧
        CornerRestriction go (stdCorners w false).2.2.2 := by
      rw [emb.2.2.2]
      refine tileAffine_and_restriction_of_kept_glue f w u1 u2 κo κe go ge hglue 1
        (by simp [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]) (f u1).tOdd.val (stdCorners u1 false).2.2.2 (texV2 (fracEven u2)) ((fracEven u2).num, -(fracEven u2).den) (hPR.2.2.2) ?_ ?_
      · intro x hx
        apply kr.2 x
        rw [emb.2.2.2]
        exact hx
      · intro x _
        simp [ClosedPathAssembly.placedOdd, ClosedPathSum.dot2, ClosedPathAssembly.affOdd, hP, hq]; ring
    have hrestrict : CornerRestrictions w false go := ⟨hA.2, hB.2, hC.2, hD.2⟩
    refine ⟨?_, hrestrict⟩
    unfold CornerAffineStatement
    change (tileAffine go (stdCorners w false).2.1 - tileAffine go (stdCorners w false).1 = 0) ∧
      (tileAffine go (stdCorners w false).2.2.1 - tileAffine go (stdCorners w false).2.2.2 = ((-1 : ℚ), (0 : ℚ))) ∧
      (tileAffine go (stdCorners w false).2.2.1 - tileAffine go (stdCorners w false).2.1 =
        (((fracOdd w).num : ℚ) - 1, 1 - ((fracOdd w).den : ℚ)))
    constructor
    · rw [hB.1, hA.1, hPB, hQA]
      simp
    · constructor
      · rw [hC.1, hD.1, hQC, hPD]
        ext <;> simp <;> ring
      · rw [hC.1, hB.1, hQC, hPB, hn, hd]
        ext <;> simp <;> ring

/-- The kept odd-child glue has the three corner-affine differences when its register
odometers respect their strings and are normalized at the first tile. -/
theorem corner_affine_of_normalized_parents (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2))
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, (f u1).tOdd.val x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, (f u2).tEven.val x = zTileOdo ZTile.one x + βQ)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    CornerAffineStatement (hWordOf w false) (vWordOf w false) (fracOdd w).num (fracOdd w).den go :=
  (corner_affine_and_restrictions_of_normalized_parents f w u1 u2 hreg hRP βP hNP
    hRQ βQ hNQ κo κe go ge hglue).1

/-- The paper's kept odd-child glue has the corner affine differences and full corner values. -/
theorem corner_affine_and_restrictions_paper (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hgood : JointInduction.GoodBelow JointFamilyPaper.paperJointData f w.length)
    (hreg : regsAt w = (some u1, some u2)) (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    CornerAffineStatement (hWordOf w false) (vWordOf w false) (fracOdd w).num (fracOdd w).den go ∧
      CornerRestrictions w false go := by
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

/-- The paper's kept odd-child glue has the three source corner-affine differences. -/
theorem corner_affine_paper (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hgood : JointInduction.GoodBelow JointFamilyPaper.paperJointData f w.length)
    (hreg : regsAt w = (some u1, some u2)) (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    CornerAffineStatement (hWordOf w false) (vWordOf w false) (fracOdd w).num (fracOdd w).den go :=
  (corner_affine_and_restrictions_paper f w u1 u2 hgood hreg κo κe go ge hglue).1

end FLatticePaper.Tiles.WeakCorrectedCornersOdd
