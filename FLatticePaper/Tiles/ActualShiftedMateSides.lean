import FLatticePaper.Tiles.AltShiftGeom
import FLatticePaper.Tiles.ClosedPathAlt
import FLatticePaper.Tiles.WeakCorrectedLatticeV2
import FLatticePaper.Tiles.WeakEvenSideFields

/-! # The actual shifted standard-parent overlap sides -/

namespace FLatticePaper.Tiles.ActualShiftedMateSides

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalWeak SiteStrings ClosedPathAlt StandardClause

/-- An overlap of the two full odd-register copies is on the forward horizontal
side in the shifted chart and on the reverse horizontal side in the first chart. -/
theorem odd_shifted_mate_sides (w u1 u2 : Word) (hw : ¬ IsBase w)
    (hreg : regsAt w = (some u1, some u2)) (x : Site)
    (hx : x ∈ oddTile u1) (hy : x + shiftP w ∈ oddTile u1) :
    x ∈ placedSites (sideString (hWordOf u1 false) (vWordOf u1 false) 0 .hPlus) ∧
    x + shiftP w ∈ placedSites (sideString (hWordOf u1 false) (vWordOf u1 false) 0 .hMinus) := by
  have hT : (stateAt w).tOdd = oddTile u1 :=
    (WeakStepPaper.regsAt_tiles w).1 u1 (by rw [hreg])
  have hp : (parentsAt w).odd = fracOdd u1 :=
    (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hgeo := AltShiftGeom.geomP hw x
    ((AltGlueOdd.mem_tOdd_iff hw x).1 (by simpa only [hT] using hx))
    ((AltGlueOdd.mem_tOdd_iff hw (x + shiftP w)).1 (by simpa only [hT] using hy))
  have hxV : x + texV2 (fracOdd u1) ∈ oddTile u1 := by
    have h := (AltGlueOdd.mem_tOdd_iff hw _).2 hgeo.1
    rwa [hT, hp] at h
  have hyV : x + shiftP w - texV2 (fracOdd u1) ∈ oddTile u1 := by
    have h := (AltGlueOdd.mem_tOdd_iff hw _).2 hgeo.2
    rwa [hT, hp] at h
  have hbottom := (WeakCorrectedLatticeV2.horizontal_overlap_in_strings u1 x hx hxV).1
  have htop := (WeakCorrectedLatticeV2.horizontal_overlap_in_strings u1 (x + shiftP w - texV2 (fracOdd u1)) hyV
    (by simpa only [sub_add_cancel] using hy)).2
  constructor
  · simpa only [sideString] using hbottom
  · simpa only [sideString, sub_add_cancel] using htop

/-- An overlap of the two full even-register copies is on opposite vertical
sides, with the phase choosing which side lies in each local chart. -/
theorem even_shifted_mate_sides (w u1 u2 : Word) (hw : ¬ IsBase w)
    (hreg : regsAt w = (some u1, some u2)) (x : Site)
    (hx : x ∈ evenTile u2) (hy : x + shiftQ w ∈ evenTile u2) :
    (phase w = 1 →
      x ∈ placedSites (sideString (hWordOf u2 true) (vWordOf u2 true) 0 .vMinus) ∧
      x + shiftQ w ∈ placedSites (sideString (hWordOf u2 true) (vWordOf u2 true) 0 .vPlus)) ∧
    (phase w ≠ 1 →
      x ∈ placedSites (sideString (hWordOf u2 true) (vWordOf u2 true) 0 .vPlus) ∧
      x + shiftQ w ∈ placedSites (sideString (hWordOf u2 true) (vWordOf u2 true) 0 .vMinus)) := by
  have hT : (stateAt w).tEven = evenTile u2 :=
    (WeakStepPaper.regsAt_tiles w).2.2.1 u2 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 :=
    (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  have hgeo := AltShiftGeom.geomQ hw x
    ((AltGlueOdd.mem_tEven_iff hw x).1 (by simpa only [hT] using hx))
    ((AltGlueOdd.mem_tEven_iff hw (x + shiftQ w)).1 (by simpa only [hT] using hy))
  constructor
  · intro hph
    obtain ⟨hxu, hyu⟩ := hgeo.1 hph
    have hxU : x + texV1Even (fracEven u2) ∈ evenTile u2 := by
      have h := (AltGlueOdd.mem_tEven_iff hw _).2 hxu
      rwa [hT, hq] at h
    have hyU : x + shiftQ w - texV1Even (fracEven u2) ∈ evenTile u2 := by
      have h := (AltGlueOdd.mem_tEven_iff hw _).2 hyu
      rwa [hT, hq] at h
    have hleft := (WeakEvenSideFields.even_first_overlap_in_strings u2 x hx hxU).1
    have hright := (WeakEvenSideFields.even_first_overlap_in_strings u2
      (x + shiftQ w - texV1Even (fracEven u2)) hyU (by simpa only [sub_add_cancel] using hy)).2
    constructor
    · simpa only [sideString] using hleft
    · simpa only [sideString, sub_add_cancel] using hright
  · intro hph
    obtain ⟨hxu, hyu⟩ := hgeo.2 hph
    have hxU : x - texV1Even (fracEven u2) ∈ evenTile u2 := by
      have h := (AltGlueOdd.mem_tEven_iff hw _).2 hxu
      rwa [hT, hq] at h
    have hyU : x + shiftQ w + texV1Even (fracEven u2) ∈ evenTile u2 := by
      have h := (AltGlueOdd.mem_tEven_iff hw _).2 hyu
      rwa [hT, hq] at h
    have hright := (WeakEvenSideFields.even_first_overlap_in_strings u2
      (x - texV1Even (fracEven u2)) hxU (by simpa only [sub_add_cancel] using hx)).2
    have hleft := (WeakEvenSideFields.even_first_overlap_in_strings u2 (x + shiftQ w) hy hyU).1
    constructor
    · simpa only [sideString, sub_add_cancel] using hright
    · simpa only [sideString] using hleft

/-- The odd alternate child's actual full-copy pairs, indexed by 0/1 or 2/3,
meet on the marked and opposite horizontal sides. -/
theorem odd_full_placed_mate_sides (w u1 u2 : Word) (hw : ¬ IsBase w)
    (hreg : regsAt w = (some u1, some u2)) (i : ℕ) (hi : i = 0 ∨ i = 2) (z : Site)
    (hfirst : z ∈ Standard.shift (oddTile u1) ((altOddD w).getD i 0))
    (hsecond : z ∈ Standard.shift (oddTile u1) ((altOddD w).getD (i + 1) 0)) :
    z - (altOddD w).getD (i + 1) 0 ∈
        placedSites (sideString (hWordOf u1 false) (vWordOf u1 false) 0 .hPlus) ∧
    z - (altOddD w).getD i 0 ∈
        placedSites (sideString (hWordOf u1 false) (vWordOf u1 false) 0 .hMinus) := by
  have hoff : (altOddD w).getD (i + 1) 0 = shiftP w + (altOddD w).getD i 0 := by
    rcases hi with rfl | rfl <;> rfl
  rw [hoff] at hsecond
  rw [Standard.mem_shift] at hfirst hsecond
  have he : z - (shiftP w + (altOddD w).getD i 0) + shiftP w =
      z - (altOddD w).getD i 0 := by abel
  have h := odd_shifted_mate_sides w u1 u2 hw hreg
    (z - (shiftP w + (altOddD w).getD i 0)) hsecond (by rwa [he])
  simpa only [hoff, he] using h

/-- The even alternate child's actual full-copy pairs, indexed by 0/1 or 2/3,
meet on the phase-selected and opposite vertical sides. -/
theorem even_full_placed_mate_sides (w u1 u2 : Word) (hw : ¬ IsBase w)
    (hreg : regsAt w = (some u1, some u2)) (i : ℕ) (hi : i = 0 ∨ i = 2) (z : Site)
    (hfirst : z ∈ Standard.shift (evenTile u2) ((altEvenD w).getD i 0))
    (hsecond : z ∈ Standard.shift (evenTile u2) ((altEvenD w).getD (i + 1) 0)) :
    (phase w = 1 →
      z - (altEvenD w).getD (i + 1) 0 ∈
          placedSites (sideString (hWordOf u2 true) (vWordOf u2 true) 0 .vMinus) ∧
      z - (altEvenD w).getD i 0 ∈
          placedSites (sideString (hWordOf u2 true) (vWordOf u2 true) 0 .vPlus)) ∧
    (phase w ≠ 1 →
      z - (altEvenD w).getD (i + 1) 0 ∈
          placedSites (sideString (hWordOf u2 true) (vWordOf u2 true) 0 .vPlus) ∧
      z - (altEvenD w).getD i 0 ∈
          placedSites (sideString (hWordOf u2 true) (vWordOf u2 true) 0 .vMinus)) := by
  have hoff : (altEvenD w).getD (i + 1) 0 = shiftQ w + (altEvenD w).getD i 0 := by
    rcases hi with rfl | rfl <;> rfl
  rw [hoff] at hsecond
  rw [Standard.mem_shift] at hfirst hsecond
  have he : z - (shiftQ w + (altEvenD w).getD i 0) + shiftQ w =
      z - (altEvenD w).getD i 0 := by abel
  have h := even_shifted_mate_sides w u1 u2 hw hreg
    (z - (shiftQ w + (altEvenD w).getD i 0)) hsecond (by rwa [he])
  simpa only [hoff, he] using h


end FLatticePaper.Tiles.ActualShiftedMateSides
