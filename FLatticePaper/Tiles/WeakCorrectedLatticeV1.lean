import FLatticePaper.Tiles.GlueFull
import FLatticePaper.Tiles.VerticalH2
import FLatticePaper.Tiles.GlueRespectsAll
import FLatticePaper.Tiles.GlueColumns
import FLatticePaper.Tiles.JointFamilyPaper

/-! # First lattice vector for a glued odd child

The overlap of an odd tile with its first lattice translate is covered by both vertical strings.
The kept copies cover the odd tile, and comparison of their placed values on the overlap is
sufficient for first-vector compatibility. The forward horizontal string and the two vertical
strings of the paper's glued odd child after a final `3` respect their words, yielding compatibility
for its first lattice vector.
-/

namespace FLatticePaper.Tiles.WeakCorrectedLatticeV1

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SiteStrings FLatticePaper.Tiles.TexVPositions
open FLatticePaper.Tiles.OverlapStrings FLatticePaper.Tiles.ChildGlue
open FLatticePaper.Tiles.WeakStepAssembly FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.ClosedPathAssembly (placedOdd affOdd)
open FLatticePaper.Tiles.GlueRegister FLatticePaper.Tiles.GlueRespectsStd
open FLatticePaper.Tiles.GlueRespectsAll
open FLatticePaper.Tiles.SiteInduction (shiftS)

/-- Both vertical strings cover every site in the first-vector overlap. -/
theorem overlap_in_vertical_strings (w : Word) (z : Site)
    (hz : z ∈ oddTile w) (hzv : z - texV1Odd (fracOdd w) ∈ oddTile w) :
    tileCovers (vStringAt (vWordOf w false) (lastPosOf (hStringAt (hWordOf w false) 0))) z ∧
    tileCovers (vRevStringAt (vWordOf w false).reverse (texV1Odd (fracOdd w))) z :=
  oddTile_common_in_strings w _ _ (VerticalH2.vertical_H2X_odd w)
    (VerticalH2.vertical_H2Y_odd w) z hz hzv

/-- The kept copies cover every site of a nonbase odd child. -/
theorem odd_kept_cover (w u1 u2 : Word) (hw : ¬ IsBase w)
    (hreg : regsAt w = (some u1, some u2)) (z : Site) (hz : z ∈ oddTile w) :
    ∃ i < (oddP w).length + (oddQ w).length,
      z ∈ keptSet (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2))
        (pieceFlag (oddP w)) (dblOdd w) i := by
  have hT1 := (WeakStepPaper.regsAt_tiles w).1 u1 (by rw [hreg])
  have hT2 := (WeakStepPaper.regsAt_tiles w).2.2.1 u2 (by rw [hreg])
  obtain ⟨i, hi, hzi⟩ := (GlueFull.oddTile_union w u1 u2 hw hT1 hT2 z).1 hz
  have hcopy : z ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) i := by
    simp only [pieceSet, ClosedPathCycle.oddP_length, GlueFull.offO] at *
    split_ifs at hzi ⊢ with h <;> simpa [SiteInduction.shiftS, tOddSet, tEvenSet, sub_eq_add_neg] using hzi
  obtain ⟨j, hji, hzj⟩ := kept_cover _ _ _ i z hcopy
  refine ⟨j, ?_, hzj⟩
  rw [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]
  omega

/-- Comparing placed values on pairs of kept copies proves first-vector compatibility. -/
theorem lattice_of_kept_pair_comparison (f : Word → JSlice) (w u1 u2 : Word)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ) (hw : ¬ IsBase w)
    (hreg : regsAt w = (some u1, some u2))
    (hglue : GluedChildren f w u1 u2 κo κe go ge)
    (hpair : ∃ c : ℤ, ∀ i j, i < (oddP w).length + (oddQ w).length →
      j < (oddP w).length + (oddQ w).length → ∀ x,
      x ∈ keptSet (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2))
        (pieceFlag (oddP w)) (dblOdd w) i →
      x + texV1Odd (fracOdd w) ∈ keptSet
        (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2))
        (pieceFlag (oddP w)) (dblOdd w) j →
      (placedOdd w (f u1).tOdd.val (f u2).tEven.val 0 j (x + texV1Odd (fracOdd w)) + κo j) -
        (placedOdd w (f u1).tOdd.val (f u2).tEven.val 0 i x + κo i) = c) :
    LatticeSelfCompatible (⟨oddTile w, go⟩ : PartialOdometer) (texV1Odd (fracOdd w)) 0 := by
  obtain ⟨c, hc⟩ := hpair
  refine ⟨c, ?_⟩
  intro x hx hxv
  obtain ⟨i, hi, hxi⟩ := odd_kept_cover w u1 u2 hw hreg x hx
  obtain ⟨j, hj, hxj⟩ := odd_kept_cover w u1 u2 hw hreg _ hxv
  have hg := hglue.2.2.1
  change go (x + texV1Odd (fracOdd w)) - go x - dotS 0 x = c
  rw [hg j hj _ hxj, hg i hi _ hxi]
  simpa [dotS] using hc i j hi hj x hxi hxj

/-- The first odd-parent copy and both copies of the first doubled even-parent piece are kept in full. -/
theorem odd_glue_on_first_copies (f : Word → JSlice) (w u1 u2 : Word)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) (i : ℕ) (hi : i = 0 ∨ i = 2 ∨ i = 3)
    (x : Site) (hx : x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) i) :
    go x = placedOdd w (f u1).tOdd.val (f u2).tEven.val 0 i x + κo i := by
  have hn : i < (oddP w).length + (oddQ w).length := by
    rw [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]
    rcases hi with rfl | rfl | rfl <;> omega
  apply hglue.2.2.1 i hn x
  refine ⟨hx, ?_⟩
  rintro ⟨j, hj, hf, hd, _⟩
  rcases hi with rfl | rfl | rfl
  · omega
  · interval_cases j <;> simp [pieceFlag, ClosedPathCycle.oddP_length] at hf
  · interval_cases j <;> simp [pieceFlag, dblOdd, ClosedPathCycle.oddP_length] at *

private theorem odd_ef_bottom_of_values (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) (hph : phase w ≠ 1)
    (TP TQ : Finset GInt) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored TP (hWordOf u1 false) (vWordOf u1 false) oP) (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored TQ (hWordOf u2 true) (vWordOf u2 true) oQ) (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ)
    (g : GInt → ℤ) (κ : ℕ → ℤ)
    (v2b : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (0)), g x = pl oQ (0) (0) (κ 2) x)
    (v3b : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (texV1Even (fracEven u2))), g x = pl oQ (texV1Even (fracEven u2)) (0) (κ 3) x)
    (v0b : ∀ x ∈ placedSites (hStringAt (hWordOf u1 false) (texV1Even (fracEven u2) + texV1Even (fracEven u2))), g x = pl oP (texV1Even (fracEven u2) + texV1Even (fracEven u2)) (0) (κ 0) x)
    : RespectsTiles .horizontal false (hStringAt (hWordOf w false) 0) g := by
  obtain ⟨dbot, -, -, -⟩ := GlueStringDecomp.odd_ef w u1 u2 hreg hph
  have RP := regData_odd u1 TP oP hRP βP hNP
  have RQ := regData_even u2 TQ oQ hRQ βQ hNQ
  obtain ⟨-, ⟨FbP, hbPts, hbPv, hbPR⟩, _, _, _⟩ := id hRP
  obtain ⟨bP0, bP1, bP2, bP3, bP4⟩ := bot_family RP FbP hbPts hbPv
  obtain ⟨-, ⟨FbQ, hbQts, hbQv, hbQR⟩, _, _, _⟩ := id hRQ
  obtain ⟨bQ0, bQ1, bQ2, bQ3, bQ4⟩ := bot_family RQ FbQ hbQts hbQv
  refine respects_three .horizontal false g (hStringAt (hWordOf w false) 0) FbQ FbQ FbP oQ oQ oP (0) (texV1Even (fracEven u2)) (texV1Even (fracEven u2) + texV1Even (fracEven u2)) (0) (0) (0) (κ 2) (κ 3) (κ 0)
    hbQv hbQR bQ0
    hbQv hbQR bQ0
    hbPv hbPR bP0
    (by rw [tss FbQ _ _ (0) (0) (κ 2) hbQts (by rw [GlueChain.hStringAt_shift, zero_add]), tss FbQ _ _ (texV1Even (fracEven u2)) (0) (κ 3) hbQts (by rw [GlueChain.hStringAt_shift, zero_add]), tss FbP _ _ (texV1Even (fracEven u2) + texV1Even (fracEven u2)) (0) (κ 0) hbPts (by rw [GlueChain.hStringAt_shift, zero_add]), dbot]) ?_ ?_ ?_ ?_ ?_
  · exact vals FbQ _ _ oQ g (0) (0) (κ 2) hbQts (by rw [GlueChain.hStringAt_shift, zero_add]) v2b
  · exact vals FbQ _ _ oQ g (texV1Even (fracEven u2)) (0) (κ 3) hbQts (by rw [GlueChain.hStringAt_shift, zero_add]) v3b
  · exact vals FbP _ _ oP g (texV1Even (fracEven u2) + texV1Even (fracEven u2)) (0) (κ 0) hbPts (by rw [GlueChain.hStringAt_shift, zero_add]) v0b
  · refine GlueSeams.seam_bot _ _ (texV1Even (fracEven u2) - (1, 1) + (0)) (tile_last _ _ _ _ _ _ bQ0 bQ3) ?_ ?_
    · rw [tile_first _ _ _ _ _ _ bQ0 bQ1]
      exact tile_eq (by ext <;> (simp; try ring))
    · rw [GlueSeams.placed_a, a_last, bQ2, bQ4]
  · refine GlueSeams.seam_bot _ _ (texV1Even (fracEven u2) - (1, 1) + (texV1Even (fracEven u2))) (tile_last _ _ _ _ _ _ bQ0 bQ3) ?_ ?_
    · rw [tile_first _ _ _ _ _ _ bP0 bP1]
      exact tile_eq (by ext <;> (simp; try ring))
    · rw [GlueSeams.placed_a, a_last, bP2, bQ4]


private theorem odd_of_bottom_of_values (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) (hph : phase w = 1)
    (TP TQ : Finset GInt) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored TP (hWordOf u1 false) (vWordOf u1 false) oP) (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored TQ (hWordOf u2 true) (vWordOf u2 true) oQ) (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ)
    (g : GInt → ℤ) (κ : ℕ → ℤ)
    (v0b : ∀ x ∈ placedSites (hStringAt (hWordOf u1 false) (0)), g x = pl oP (0) (0) (κ 0) x)
    (v2b : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (texV1Odd (fracOdd u1))), g x = pl oQ (texV1Odd (fracOdd u1)) (0) (κ 2) x)
    (v3b : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2))), g x = pl oQ (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) (0) (κ 3) x)
    : RespectsTiles .horizontal false (hStringAt (hWordOf w false) 0) g := by
  obtain ⟨dbot, -, -, -⟩ := GlueStringDecomp.odd_of w u1 u2 hreg hph
  have RP := regData_odd u1 TP oP hRP βP hNP
  have RQ := regData_even u2 TQ oQ hRQ βQ hNQ
  obtain ⟨-, ⟨FbP, hbPts, hbPv, hbPR⟩, _, _, _⟩ := id hRP
  obtain ⟨bP0, bP1, bP2, bP3, bP4⟩ := bot_family RP FbP hbPts hbPv
  obtain ⟨-, ⟨FbQ, hbQts, hbQv, hbQR⟩, _, _, _⟩ := id hRQ
  obtain ⟨bQ0, bQ1, bQ2, bQ3, bQ4⟩ := bot_family RQ FbQ hbQts hbQv
  refine respects_three .horizontal false g (hStringAt (hWordOf w false) 0) FbP FbQ FbQ oP oQ oQ (0) (texV1Odd (fracOdd u1)) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) (0) (0) (0) (κ 0) (κ 2) (κ 3)
    hbPv hbPR bP0
    hbQv hbQR bQ0
    hbQv hbQR bQ0
    (by rw [tss FbP _ _ (0) (0) (κ 0) hbPts (by rw [GlueChain.hStringAt_shift, zero_add]), tss FbQ _ _ (texV1Odd (fracOdd u1)) (0) (κ 2) hbQts (by rw [GlueChain.hStringAt_shift, zero_add]), tss FbQ _ _ (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) (0) (κ 3) hbQts (by rw [GlueChain.hStringAt_shift, zero_add]), dbot]) ?_ ?_ ?_ ?_ ?_
  · exact vals FbP _ _ oP g (0) (0) (κ 0) hbPts (by rw [GlueChain.hStringAt_shift, zero_add]) v0b
  · exact vals FbQ _ _ oQ g (texV1Odd (fracOdd u1)) (0) (κ 2) hbQts (by rw [GlueChain.hStringAt_shift, zero_add]) v2b
  · exact vals FbQ _ _ oQ g (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) (0) (κ 3) hbQts (by rw [GlueChain.hStringAt_shift, zero_add]) v3b
  · refine GlueSeams.seam_bot _ _ (texV1Odd (fracOdd u1) - (1, 1) + (0)) (tile_last _ _ _ _ _ _ bP0 bP3) ?_ ?_
    · rw [tile_first _ _ _ _ _ _ bQ0 bQ1]
      exact tile_eq (by ext <;> (simp; try ring))
    · rw [GlueSeams.placed_a, a_last, bQ2, bP4]
  · refine GlueSeams.seam_bot _ _ (texV1Even (fracEven u2) - (1, 1) + (texV1Odd (fracOdd u1))) (tile_last _ _ _ _ _ _ bQ0 bQ3) ?_ ?_
    · rw [tile_first _ _ _ _ _ _ bQ0 bQ1]
      exact tile_eq (by ext <;> (simp; try ring))
    · rw [GlueSeams.placed_a, a_last, bQ2, bQ4]


private theorem odd_ef_vertical_of_values (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) (hph : phase w ≠ 1)
    (TP TQ : Finset GInt) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored TP (hWordOf u1 false) (vWordOf u1 false) oP) (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored TQ (hWordOf u2 true) (vWordOf u2 true) oQ) (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ)
    (g : GInt → ℤ) (κ : ℕ → ℤ)
    (v2l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse (0)), g x = pl oQ (0) (0) (κ 2) x)
    (v1l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse (texV2 (fracEven u2))), g x = pl oP (texV2 (fracEven u2)) (((fracEven u2).num, -(fracEven u2).den)) (κ 1) x)
    (v0r : ∀ x ∈ placedSites (vStringAt (vWordOf u1 false) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + (texV1Odd (fracOdd u1) - (1, 1)))), g x = pl oP (texV1Even (fracEven u2) + texV1Even (fracEven u2)) (0) (κ 0) x)
    (v5r : ∀ x ∈ placedSites (vStringAt (vWordOf u2 true) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2) + (texV1Even (fracEven u2) - (1, 1)))), g x = pl oQ (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den)) (κ 5) x)
    : RespectsTiles .vertical true (vRevStringAt (vWordOf w false).reverse 0) g ∧
      RespectsTiles .vertical false (vStringAt (vWordOf w false) (lastPosOf (hStringAt (hWordOf w false) 0))) g := by
  obtain ⟨-, dleft, dright, -⟩ := GlueStringDecomp.odd_ef w u1 u2 hreg hph
  have RP := regData_odd u1 TP oP hRP βP hNP
  have RQ := regData_even u2 TQ oQ hRQ βQ hNQ
  obtain ⟨-, _, _, ⟨FlP, hlPts, hlPv, hlPR⟩, ⟨FrP, hrPts, hrPv, hrPR⟩⟩ := id hRP
  obtain ⟨lP0, lP1, lP2, lP3, lP4⟩ := left_family RP FlP hlPts hlPv
  obtain ⟨rP0, rP1, rP2, rP3, rP4⟩ := right_family RP FrP hrPts hrPv
  obtain ⟨-, _, _, ⟨FlQ, hlQts, hlQv, hlQR⟩, ⟨FrQ, hrQts, hrQv, hrQR⟩⟩ := id hRQ
  obtain ⟨lQ0, lQ1, lQ2, lQ3, lQ4⟩ := left_family RQ FlQ hlQts hlQv
  obtain ⟨rQ0, rQ1, rQ2, rQ3, rQ4⟩ := right_family RQ FrQ hrQts hrQv
  refine ⟨?_, ?_⟩
  · refine respects_two .vertical true g (vRevStringAt (vWordOf w false).reverse 0) FlQ FlP oQ oP (0) (texV2 (fracEven u2)) (0) (((fracEven u2).num, -(fracEven u2).den)) (κ 2) (κ 1)
      hlQv hlQR lQ0
      hlPv hlPR lP0
      (by rw [tss FlQ _ _ (0) (0) (κ 2) hlQts (by rw [GlueChain.vRevStringAt_shift, zero_add]), tss FlP _ _ (texV2 (fracEven u2)) (((fracEven u2).num, -(fracEven u2).den)) (κ 1) hlPts (by rw [GlueChain.vRevStringAt_shift, zero_add]), dleft]) ?_ ?_ ?_
    · exact vals FlQ _ _ oQ g (0) (0) (κ 2) hlQts (by rw [GlueChain.vRevStringAt_shift, zero_add]) v2l
    · exact vals FlP _ _ oP g (texV2 (fracEven u2)) (((fracEven u2).num, -(fracEven u2).den)) (κ 1) hlPts (by rw [GlueChain.vRevStringAt_shift, zero_add]) v1l
    · refine GlueSeams.seam_left _ _ (texV2 (fracEven u2) + (1, -2) + (0)) (tile_last _ _ _ _ _ _ lQ0 lQ3) ?_ ?_
      · rw [tile_first _ _ _ _ _ _ lP0 lP1]
        exact tile_eq (by ext <;> (simp; try ring))
      · rw [GlueSeams.placed_a, a_last, lP2, lQ4]
        ext <;> (simp; try ring)
  · refine respects_two .vertical false g (vStringAt (vWordOf w false) (lastPosOf (hStringAt (hWordOf w false) 0))) FrP FrQ oP oQ (texV1Even (fracEven u2) + texV1Even (fracEven u2)) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) (0) (((fracOdd u1).num, -(fracOdd u1).den)) (κ 0) (κ 5)
      hrPv hrPR rP0
      hrQv hrQR rQ0
      (by rw [tss FrP _ _ (texV1Even (fracEven u2) + texV1Even (fracEven u2)) (0) (κ 0) hrPts (by rw [GlueChain.vStringAt_shift, RP.pX, add_comm (texV1Odd (fracOdd u1) - (1, 1)) (texV1Even (fracEven u2) + texV1Even (fracEven u2))]), tss FrQ _ _ (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den)) (κ 5) hrQts (by rw [GlueChain.vStringAt_shift, RQ.pX, add_comm (texV1Even (fracEven u2) - (1, 1)) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2))]), dright]) ?_ ?_ ?_
    · exact vals FrP _ _ oP g (texV1Even (fracEven u2) + texV1Even (fracEven u2)) (0) (κ 0) hrPts (by rw [GlueChain.vStringAt_shift, RP.pX, add_comm (texV1Odd (fracOdd u1) - (1, 1)) (texV1Even (fracEven u2) + texV1Even (fracEven u2))]) v0r
    · exact vals FrQ _ _ oQ g (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den)) (κ 5) hrQts (by rw [GlueChain.vStringAt_shift, RQ.pX, add_comm (texV1Even (fracEven u2) - (1, 1)) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2))]) v5r
    · refine GlueSeams.seam_right _ _ (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + (0, -2) + (texV1Even (fracEven u2) + texV1Even (fracEven u2))) (tile_last _ _ _ _ _ _ rP0 rP3) ?_ ?_
      · rw [tile_first _ _ _ _ _ _ rQ0 rQ1]
        exact tile_eq (by ext <;> (simp; try ring))
      · rw [GlueSeams.placed_a, a_last, rQ2, rP4]
        ext <;> (simp; try ring)


private theorem odd_of_vertical_of_values (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) (hph : phase w = 1)
    (TP TQ : Finset GInt) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored TP (hWordOf u1 false) (vWordOf u1 false) oP) (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored TQ (hWordOf u2 true) (vWordOf u2 true) oQ) (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ)
    (g : GInt → ℤ) (κ : ℕ → ℤ)
    (v0l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse (0)), g x = pl oP (0) (0) (κ 0) x)
    (v4l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse (texV2 (fracOdd u1))), g x = pl oQ (texV2 (fracOdd u1)) (((fracOdd u1).num, -(fracOdd u1).den)) (κ 4) x)
    (v3r : ∀ x ∈ placedSites (vStringAt (vWordOf u2 true) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2) + (texV1Even (fracEven u2) - (1, 1)))), g x = pl oQ (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) (0) (κ 3) x)
    (v1r : ∀ x ∈ placedSites (vStringAt (vWordOf u1 false) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2) + (texV1Odd (fracOdd u1) - (1, 1)))), g x = pl oP (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) (((fracEven u2).num, -(fracEven u2).den)) (κ 1) x)
    : RespectsTiles .vertical true (vRevStringAt (vWordOf w false).reverse 0) g ∧
      RespectsTiles .vertical false (vStringAt (vWordOf w false) (lastPosOf (hStringAt (hWordOf w false) 0))) g := by
  obtain ⟨-, dleft, dright, -⟩ := GlueStringDecomp.odd_of w u1 u2 hreg hph
  have RP := regData_odd u1 TP oP hRP βP hNP
  have RQ := regData_even u2 TQ oQ hRQ βQ hNQ
  obtain ⟨-, _, _, ⟨FlP, hlPts, hlPv, hlPR⟩, ⟨FrP, hrPts, hrPv, hrPR⟩⟩ := id hRP
  obtain ⟨lP0, lP1, lP2, lP3, lP4⟩ := left_family RP FlP hlPts hlPv
  obtain ⟨rP0, rP1, rP2, rP3, rP4⟩ := right_family RP FrP hrPts hrPv
  obtain ⟨-, _, _, ⟨FlQ, hlQts, hlQv, hlQR⟩, ⟨FrQ, hrQts, hrQv, hrQR⟩⟩ := id hRQ
  obtain ⟨lQ0, lQ1, lQ2, lQ3, lQ4⟩ := left_family RQ FlQ hlQts hlQv
  obtain ⟨rQ0, rQ1, rQ2, rQ3, rQ4⟩ := right_family RQ FrQ hrQts hrQv
  refine ⟨?_, ?_⟩
  · refine respects_two .vertical true g (vRevStringAt (vWordOf w false).reverse 0) FlP FlQ oP oQ (0) (texV2 (fracOdd u1)) (0) (((fracOdd u1).num, -(fracOdd u1).den)) (κ 0) (κ 4)
      hlPv hlPR lP0
      hlQv hlQR lQ0
      (by rw [tss FlP _ _ (0) (0) (κ 0) hlPts (by rw [GlueChain.vRevStringAt_shift, zero_add]), tss FlQ _ _ (texV2 (fracOdd u1)) (((fracOdd u1).num, -(fracOdd u1).den)) (κ 4) hlQts (by rw [GlueChain.vRevStringAt_shift, zero_add]), dleft]) ?_ ?_ ?_
    · exact vals FlP _ _ oP g (0) (0) (κ 0) hlPts (by rw [GlueChain.vRevStringAt_shift, zero_add]) v0l
    · exact vals FlQ _ _ oQ g (texV2 (fracOdd u1)) (((fracOdd u1).num, -(fracOdd u1).den)) (κ 4) hlQts (by rw [GlueChain.vRevStringAt_shift, zero_add]) v4l
    · refine GlueSeams.seam_left _ _ (texV2 (fracOdd u1) + (1, -2) + (0)) (tile_last _ _ _ _ _ _ lP0 lP3) ?_ ?_
      · rw [tile_first _ _ _ _ _ _ lQ0 lQ1]
        exact tile_eq (by ext <;> (simp; try ring))
      · rw [GlueSeams.placed_a, a_last, lQ2, lP4]
        ext <;> (simp; try ring)
  · refine respects_two .vertical false g (vStringAt (vWordOf w false) (lastPosOf (hStringAt (hWordOf w false) 0))) FrQ FrP oQ oP (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) (0) (((fracEven u2).num, -(fracEven u2).den)) (κ 3) (κ 1)
      hrQv hrQR rQ0
      hrPv hrPR rP0
      (by rw [tss FrQ _ _ (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) (0) (κ 3) hrQts (by rw [GlueChain.vStringAt_shift, RQ.pX, add_comm (texV1Even (fracEven u2) - (1, 1)) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2))]), tss FrP _ _ (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) (((fracEven u2).num, -(fracEven u2).den)) (κ 1) hrPts (by rw [GlueChain.vStringAt_shift, RP.pX, add_comm (texV1Odd (fracOdd u1) - (1, 1)) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2))]), dright]) ?_ ?_ ?_
    · exact vals FrQ _ _ oQ g (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) (0) (κ 3) hrQts (by rw [GlueChain.vStringAt_shift, RQ.pX, add_comm (texV1Even (fracEven u2) - (1, 1)) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2))]) v3r
    · exact vals FrP _ _ oP g (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) (((fracEven u2).num, -(fracEven u2).den)) (κ 1) hrPts (by rw [GlueChain.vStringAt_shift, RP.pX, add_comm (texV1Odd (fracOdd u1) - (1, 1)) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2))]) v1r
    · refine GlueSeams.seam_right _ _ (texV1Even (fracEven u2) + texV2 (fracEven u2) + (0, -2) + (texV1Odd (fracOdd u1) + texV1Even (fracEven u2))) (tile_last _ _ _ _ _ _ rQ0 rQ3) ?_ ?_
      · rw [tile_first _ _ _ _ _ _ rP0 rP1]
        exact tile_eq (by ext <;> (simp; try ring))
      · rw [GlueSeams.placed_a, a_last, rP2, rQ4]
        ext <;> (simp; try ring)


/-- The forward horizontal string of the actual glue respects the child word when both
register odometers have zero-slope first-tile normalisations. -/
theorem odd_bottom_of_normalized_parents (f : Word → JSlice) (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2))
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, (f u1).tOdd.val x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, (f u2).tEven.val x = zTileOdo ZTile.one x + βQ)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    RespectsTiles .horizontal false (hStringAt (hWordOf w false) 0) go := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hInP : ∀ y ∈ placedSites (fourStrings (hWordOf u1 false) (vWordOf u1 false)),
      y ∈ (↑(oddTile u1) : Set GInt) := hRP.1
  have hInQ : ∀ y ∈ placedSites (fourStrings (hWordOf u2 true) (vWordOf u2 true)),
      y ∈ (↑(evenTile u2) : Set GInt) := hRQ.1
  by_cases hph : phase w = 1
  · have hP := ClosedPathAssembly.oddP_of w hph
    have hQ := ClosedPathAssembly.oddQ_of w hph
    have pc0 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 = shiftS (tOddSet u1) (0) := by
      simp [pieceSet, hP, hq, add_assoc]
    have pc2 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 = shiftS (tEvenSet u2) (texV1Odd (fracOdd u1)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have pc3 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 = shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have m0b : ∀ x ∈ placedSites (hStringAt (hWordOf u1 false) (0)), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 := by
      intro x hx
      rw [pc0]
      exact mem_copy (Standard.oddTile u1) _ _ (in_bot (hWordOf u1 false) (vWordOf u1 false) _ hInP) (0) (by rw [GlueChain.hStringAt_shift, zero_add]) x hx
    have m2b : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (texV1Odd (fracOdd u1))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 := by
      intro x hx
      rw [pc2]
      exact mem_copy (Standard.evenTile u2) _ _ (in_bot (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV1Odd (fracOdd u1)) (by rw [GlueChain.hStringAt_shift, zero_add]) x hx
    have m3b : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 := by
      intro x hx
      rw [pc3]
      exact mem_copy (Standard.evenTile u2) _ _ (in_bot (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) (by rw [GlueChain.hStringAt_shift, zero_add]) x hx
    refine odd_of_bottom_of_values w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ go κo ?_ ?_ ?_
    · intro x hx
      rw [odd_glue_on_first_copies f w u1 u2 κo κe go ge hglue 0 (by simp) x (m0b x hx)]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hP, hq]
    · intro x hx
      rw [odd_glue_on_first_copies f w u1 u2 κo κe go ge hglue 2 (by simp) x (m2b x hx)]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hQ, hp, hq]
    · intro x hx
      rw [odd_glue_on_first_copies f w u1 u2 κo κe go ge hglue 3 (by simp) x (m3b x hx)]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hQ, hp, hq]
  · have hP := ClosedPathAssembly.oddP_ef w hph
    have hQ := ClosedPathAssembly.oddQ_ef w hph
    have pc0 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 = shiftS (tOddSet u1) (texV1Even (fracEven u2) + texV1Even (fracEven u2)) := by
      simp [pieceSet, hP, hq]
    have pc2 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 = shiftS (tEvenSet u2) (0) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have pc3 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 = shiftS (tEvenSet u2) (texV1Even (fracEven u2)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have m0b : ∀ x ∈ placedSites (hStringAt (hWordOf u1 false) (texV1Even (fracEven u2) + texV1Even (fracEven u2))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 := by
      intro x hx
      rw [pc0]
      exact mem_copy (Standard.oddTile u1) _ _ (in_bot (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV1Even (fracEven u2) + texV1Even (fracEven u2)) (by rw [GlueChain.hStringAt_shift, zero_add]) x hx
    have m2b : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (0)), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 := by
      intro x hx
      rw [pc2]
      exact mem_copy (Standard.evenTile u2) _ _ (in_bot (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (0) (by rw [GlueChain.hStringAt_shift, zero_add]) x hx
    have m3b : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (texV1Even (fracEven u2))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 := by
      intro x hx
      rw [pc3]
      exact mem_copy (Standard.evenTile u2) _ _ (in_bot (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV1Even (fracEven u2)) (by rw [GlueChain.hStringAt_shift, zero_add]) x hx
    refine odd_ef_bottom_of_values w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ go κo ?_ ?_ ?_
    · intro x hx
      rw [odd_glue_on_first_copies f w u1 u2 κo κe go ge hglue 2 (by simp) x (m2b x hx)]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hQ, hp, hq]
    · intro x hx
      rw [odd_glue_on_first_copies f w u1 u2 κo κe go ge hglue 3 (by simp) x (m3b x hx)]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hQ, hp, hq]
    · intro x hx
      rw [odd_glue_on_first_copies f w u1 u2 κo κe go ge hglue 0 (by simp) x (m0b x hx)]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hP, hq]

/-- After a final `3`, the reversed vertical block of the second odd-parent copy avoids the
first odd-parent copy in the even phase. -/
theorem odd_ef_left_avoids_first (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hph : phase w ≠ 1)
    (hlast : w.getLast? = some Digit.three) (x : Site)
    (hx : x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse (texV2 (fracEven u2))))
    (hx0 : x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0) : False := by
  have hw : w ≠ [] := by
    intro he
    subst w
    simp [regsAt, regRun] at hreg
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.oddP_ef w hph
  have pc0 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 =
      shiftS (tOddSet u1) (texV1Even (fracEven u2) + texV1Even (fracEven u2)) := by
    simp [pieceSet, hP, hq]
  rw [pc0] at hx0
  have bj := ClosedPathExcluded.box_shift_odd u1 _ x hx0
  have dj := ClosedPathDiagonal.diag_shift_odd u1 _ x hx0
  simp only [texV1Even, Prod.fst_add, Prod.snd_add] at bj dj
  have hb := GlueBlockBounds.left_lin _ _ (by simpa using GlueStringDecomp.vWord_odd_ne u1) x hx
  rw [GlueStringDecomp.lp_left_odd] at hb
  simp only [texV2, Prod.fst_add, Prod.snd_add] at hb
  obtain ⟨p, q, f1, f2, f3, f4, f5, f6, hs, h1, h2, h3⟩ := GlueBlockBounds.last_facts w hw
  have hlast3 := h3 hlast
  rw [hp, hq] at hlast3
  have hpl := SiteHullOdd.curO_pos_lt u1
  have hql := SiteHullEven.curE_pos_lt u2
  omega

/-- After a final `3`, the right block of copy 5 avoids even-parent copy 2 in the even phase. -/
theorem odd_ef_right_avoids_first_even (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hph : phase w ≠ 1)
    (hlast : w.getLast? = some Digit.three) (x : Site)
    (hx : x ∈ placedSites (vStringAt (vWordOf u2 true)
      (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2) +
        (texV1Even (fracEven u2) - (1, 1)))))
    (hx2 : x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2) : False := by
  have hw : w ≠ [] := by
    intro he
    subst w
    simp [regsAt, regRun] at hreg
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.oddP_ef w hph
  have hQ := ClosedPathAssembly.oddQ_ef w hph
  have pc2 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 =
      shiftS (tEvenSet u2) 0 := by
    simp [pieceSet, hP, hQ, hp, hq, add_assoc]
  rw [pc2] at hx2
  have bj := ClosedPathExcluded.box_shift_even u2 _ x hx2
  have dj := ClosedPathDiagonal.diag_shift_even u2 _ x hx2
  simp only [Prod.fst_zero, Prod.snd_zero] at bj dj
  have hb := GlueBlockBounds.right_lin _ _ (GlueStringDecomp.vWord_even_ne u2) x hx
  rw [GlueStringDecomp.lp_right_even] at hb
  simp only [texV1Odd, texV1Even, texV2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hb
  obtain ⟨p, q, f1, f2, f3, f4, f5, f6, hs, h1, h2, h3⟩ := GlueBlockBounds.last_facts w hw
  have hlast3 := h3 hlast
  rw [hp, hq] at hlast3
  have hpl := SiteHullOdd.curO_pos_lt u1
  have hql := SiteHullEven.curE_pos_lt u2
  omega

/-- After a final `3`, the right block of copy 1 avoids odd-parent copy 0 in the odd phase. -/
theorem odd_of_right_avoids_first (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hph : phase w = 1)
    (hlast : w.getLast? = some Digit.three) (x : Site)
    (hx : x ∈ placedSites (vStringAt (vWordOf u1 false)
      (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2) +
        (texV1Odd (fracOdd u1) - (1, 1)))))
    (hx0 : x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0) : False := by
  have hw : w ≠ [] := by
    intro he
    subst w
    simp [regsAt, regRun] at hreg
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.oddP_of w hph
  have pc0 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 = shiftS (tOddSet u1) 0 := by
    simp [pieceSet, hP, hq, add_assoc]
  rw [pc0] at hx0
  have bj := ClosedPathExcluded.box_shift_odd u1 _ x hx0
  have dj := ClosedPathDiagonal.diag_shift_odd u1 _ x hx0
  simp only [Prod.fst_zero, Prod.snd_zero] at bj dj
  have hb := GlueBlockBounds.right_lin _ _ (GlueStringDecomp.vWord_odd_ne u1) x hx
  rw [GlueStringDecomp.lp_right_odd] at hb
  simp only [texV1Odd, texV1Even, texV2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hb
  obtain ⟨p, q, f1, f2, f3, f4, f5, f6, hs, h1, h2, h3⟩ := GlueBlockBounds.last_facts w hw
  have hlast3 := h3 hlast
  rw [hp, hq] at hlast3
  have hpl := SiteHullOdd.curO_pos_lt u1
  have hql := SiteHullEven.curE_pos_lt u2
  omega

/-- After a final `3`, the left block of copy 4 avoids even-parent copy 3 in the odd phase. -/
theorem odd_of_left_avoids_second_even (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hph : phase w = 1)
    (hlast : w.getLast? = some Digit.three) (x : Site)
    (hx : x ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse (texV2 (fracOdd u1))))
    (hx3 : x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3) : False := by
  have hw : w ≠ [] := by
    intro he
    subst w
    simp [regsAt, regRun] at hreg
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.oddP_of w hph
  have hQ := ClosedPathAssembly.oddQ_of w hph
  have pc3 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 =
      shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) := by
    simp [pieceSet, hP, hQ, hp, hq, add_assoc]
  rw [pc3] at hx3
  have bj := ClosedPathExcluded.box_shift_even u2 _ x hx3
  have dj := ClosedPathDiagonal.diag_shift_even u2 _ x hx3
  simp only [texV1Odd, texV1Even, Prod.fst_add, Prod.snd_add] at bj dj
  have hb := GlueBlockBounds.left_lin _ _ (by simpa using GlueStringDecomp.vWord_even_ne u2) x hx
  rw [GlueStringDecomp.lp_left_even] at hb
  simp only [texV2, Prod.fst_add, Prod.snd_add] at hb
  obtain ⟨p, q, f1, f2, f3, f4, f5, f6, hs, h1, h2, h3⟩ := GlueBlockBounds.last_facts w hw
  have hlast3 := h3 hlast
  rw [hp, hq] at hlast3
  have hpl := SiteHullOdd.curO_pos_lt u1
  have hql := SiteHullEven.curE_pos_lt u2
  omega

private theorem right_room (np dp nq dq : ℤ) (hp : 0 < np ∧ np < dp)
    (hq : 0 < nq ∧ nq < dq) :
    dq ^ 2 + 2 * dq * nq - nq ^ 2 + 2 * nq + dq - 2 <
      ((dq + nq) * (nq + 1) + (dq - nq) * (2 * nq + dq - 1) - (4 * dq + nq - 2)) +
        ((dq + nq) * (dp + np) + (dq - nq) * (dp + 3 * np)) := by
  have h1 : 0 ≤ (dq - nq) * (2 * np + 1) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ dq * (2 * np + 2 * dp - 6) := mul_nonneg (by omega) (by omega)
  nlinarith

private theorem left_room (np dp nq dq : ℤ) (hp : 0 < np ∧ np < dp)
    (hq : 0 < nq ∧ nq < dq) (hdet : np * dq - nq * dp = 1) :
    (4 * dq + nq - 2) +
      ((dq + nq) * (np - 3 * dp) + (dq - nq) * (np + dp)) < 2 - dq := by
  have hdp : 2 ≤ dp := by omega
  by_cases hs : dp = 2
  · have hnp : np = 1 := by omega
    rw [hs, hnp] at hdet ⊢
    nlinarith
  · have hd : 3 ≤ dp := by omega
    have h1 : 0 ≤ dq * (2 * dp - 6) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ nq * (2 * dp - 2) := mul_nonneg (by omega) (by omega)
    nlinarith

/-- The right block of copy 5 avoids copy 3 in the even phase. -/
theorem odd_ef_right_avoids_second_even (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hph : phase w ≠ 1) (x : Site)
    (hx : x ∈ placedSites (vStringAt (vWordOf u2 true)
      (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2) +
        (texV1Even (fracEven u2) - (1, 1)))))
    (hx3 : x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3) : False := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.oddP_ef w hph
  have hQ := ClosedPathAssembly.oddQ_ef w hph
  have pc3 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 =
      shiftS (tEvenSet u2) (texV1Even (fracEven u2)) := by
    simp [pieceSet, hP, hQ, hp, hq, add_assoc]
  rw [pc3] at hx3
  have hwin := GlueColumns.window_even u2 _ x hx3
  have hlocal := GlueColumns.shift_vFwd (vWordOf u2 true)
    (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2))
    (texV1Even (fracEven u2) - (1, 1)) _ x rfl hx
  have hband := GlueColumns.right_band_even u2 _ hlocal
  have hroom := right_room (fracOdd u1).num (fracOdd u1).den (fracEven u2).num (fracEven u2).den
    (SiteHullOdd.curO_pos_lt u1) (SiteHullEven.curE_pos_lt u2)
  dsimp only at hwin
  simp only [SiteInduction.sCo, SiteInduction.tOf, texV1Odd, texV1Even, texV2,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hwin hband
  nlinarith [hwin.2.2.2]

/-- The left block of copy 4 avoids copy 2 in the odd phase. -/
theorem odd_of_left_avoids_first_even (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hph : phase w = 1) (x : Site)
    (hx : x ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse (texV2 (fracOdd u1))))
    (hx2 : x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2) : False := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hP := ClosedPathAssembly.oddP_of w hph
  have hQ := ClosedPathAssembly.oddQ_of w hph
  have pc2 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 =
      shiftS (tEvenSet u2) (texV1Odd (fracOdd u1)) := by
    simp [pieceSet, hP, hQ, hp, hq, add_assoc]
  rw [pc2] at hx2
  have hwin := GlueColumns.window_even u2 _ x hx2
  have hlocal := GlueColumns.shift_vRev (vWordOf u2 true).reverse (texV2 (fracOdd u1))
    0 (texV2 (fracOdd u1)) x (by simp) hx
  have hband := GlueColumns.left_band_even u2 _ hlocal
  have hdet := GlueColumns.det_of w u1 u2 hp hq
  rw [hph] at hdet
  norm_num at hdet
  have hroom := left_room (fracOdd u1).num (fracOdd u1).den (fracEven u2).num (fracEven u2).den
    (SiteHullOdd.curO_pos_lt u1) (SiteHullEven.curE_pos_lt u2) hdet
  dsimp only at hwin
  simp only [SiteInduction.sCo, SiteInduction.tOf, texV1Odd, texV2,
    Prod.fst_sub, Prod.snd_sub] at hwin hband
  have hPpos := GlueColumns.pos_odd u1
  have hQpos := GlueColumns.pos_even u2
  have hmargin : 0 ≤ 2 * (fracOdd u1).num * ((fracEven u2).den - (fracEven u2).num) :=
    mul_nonneg (by omega) (by omega)
  nlinarith [hwin.2.2.1, hmargin]

/-- The vertical strings of the actual glued odd child after a final `3`. -/
theorem odd_vertical_of_normalized_parents (f : Word → JSlice) (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.three)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, (f u1).tOdd.val x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, (f u2).tEven.val x = zTileOdo ZTile.one x + βQ)
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    RespectsTiles .vertical true (vRevStringAt (vWordOf w false).reverse 0) go ∧
      RespectsTiles .vertical false (vStringAt (vWordOf w false) (lastPosOf (hStringAt (hWordOf w false) 0))) go := by
  have hp : (parentsAt w).odd = fracOdd u1 := (regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (regsAt_parents w).2 u2 (by rw [hreg])
  have hInP : ∀ y ∈ placedSites (fourStrings (hWordOf u1 false) (vWordOf u1 false)),
      y ∈ (↑(oddTile u1) : Set GInt) := hRP.1
  have hInQ : ∀ y ∈ placedSites (fourStrings (hWordOf u2 true) (vWordOf u2 true)),
      y ∈ (↑(evenTile u2) : Set GInt) := hRQ.1
  have RP := regData_odd u1 _ (f u1).tOdd.val hRP βP hNP
  have RQ := regData_even u2 _ (f u2).tEven.val hRQ βQ hNQ
  by_cases hph : phase w = 1
  · have hP := ClosedPathAssembly.oddP_of w hph
    have hQ := ClosedPathAssembly.oddQ_of w hph
    have pc0 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 = shiftS (tOddSet u1) (0) := by
      simp [pieceSet, hP, hq, add_assoc]
    have pc1 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 1 = shiftS (tOddSet u1) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) := by
      simp [pieceSet, hP, hq, add_assoc]
    have pc3 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 = shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have pc4 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 4 = shiftS (tEvenSet u2) (texV2 (fracOdd u1)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have m0l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse (0)), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 := by
      intro x hx
      rw [pc0]
      exact mem_copy (Standard.oddTile u1) _ _ (in_left (hWordOf u1 false) (vWordOf u1 false) _ hInP) (0) (by rw [GlueChain.vRevStringAt_shift, zero_add]) x hx
    have m4l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse (texV2 (fracOdd u1))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 4 := by
      intro x hx
      rw [pc4]
      exact mem_copy (Standard.evenTile u2) _ _ (in_left (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV2 (fracOdd u1)) (by rw [GlueChain.vRevStringAt_shift, zero_add]) x hx
    have m3r : ∀ x ∈ placedSites (vStringAt (vWordOf u2 true) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2) + (texV1Even (fracEven u2) - (1, 1)))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 3 := by
      intro x hx
      rw [pc3]
      exact mem_copy (Standard.evenTile u2) _ _ (in_right (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) (by rw [GlueChain.vStringAt_shift, RQ.pX, add_comm (texV1Even (fracEven u2) - (1, 1)) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2))]) x hx
    have m1r : ∀ x ∈ placedSites (vStringAt (vWordOf u1 false) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2) + (texV1Odd (fracOdd u1) - (1, 1)))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 1 := by
      intro x hx
      rw [pc1]
      exact mem_copy (Standard.oddTile u1) _ _ (in_right (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) (by rw [GlueChain.vStringAt_shift, RP.pX, add_comm (texV1Odd (fracOdd u1) - (1, 1)) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2))]) x hx
    refine odd_of_vertical_of_values w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ go κo ?_ ?_ ?_ ?_
    · intro x hx
      rw [odd_glue_on_first_copies f w u1 u2 κo κe go ge hglue 0 (by simp) x (m0l x hx)]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hP, hq]
    · intro x hx
      have hk : x ∈ keptSet (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2))
          (pieceFlag (oddP w)) (dblOdd w) 4 := by
        apply kept_of _ _ _ 4 x (m4l x hx)
        intro j hj hf hd hxj
        interval_cases j <;>
          first
          | (simp [pieceFlag, ClosedPathCycle.oddP_length] at hf; done)
          | (simp [dblOdd, ClosedPathCycle.oddP_length] at hd; done)
          | exact odd_of_left_avoids_first_even w u1 u2 hreg hph x hx hxj
          | exact odd_of_left_avoids_second_even w u1 u2 hreg hph hlast x hx hxj
      rw [hglue.2.2.1 4 (by simp [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]) x hk]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hQ, hp, hq]
      ring
    · intro x hx
      rw [odd_glue_on_first_copies f w u1 u2 κo κe go ge hglue 3 (by simp) x (m3r x hx)]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hQ, hp, hq]
    · intro x hx
      have hk : x ∈ keptSet (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2))
          (pieceFlag (oddP w)) (dblOdd w) 1 := by
        apply kept_of _ _ _ 1 x (m1r x hx)
        intro j hj hf hd hxj
        interval_cases j;
          first
          | (simp [pieceFlag, ClosedPathCycle.oddP_length] at hf; done)
          | (simp [dblOdd, ClosedPathCycle.oddP_length] at hd; done)
          | exact odd_of_right_avoids_first w u1 u2 hreg hph hlast x hx hxj
      rw [hglue.2.2.1 1 (by simp [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]) x hk]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hP, hq]
      ring
  · have hP := ClosedPathAssembly.oddP_ef w hph
    have hQ := ClosedPathAssembly.oddQ_ef w hph
    have pc0 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 = shiftS (tOddSet u1) (texV1Even (fracEven u2) + texV1Even (fracEven u2)) := by
      simp [pieceSet, hP, hq]
    have pc1 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 1 = shiftS (tOddSet u1) (texV2 (fracEven u2)) := by
      simp [pieceSet, hP, hq]
    have pc2 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 = shiftS (tEvenSet u2) (0) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have pc5 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 5 = shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have m2l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse (0)), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 2 := by
      intro x hx
      rw [pc2]
      exact mem_copy (Standard.evenTile u2) _ _ (in_left (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (0) (by rw [GlueChain.vRevStringAt_shift, zero_add]) x hx
    have m1l : ∀ x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse (texV2 (fracEven u2))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 1 := by
      intro x hx
      rw [pc1]
      exact mem_copy (Standard.oddTile u1) _ _ (in_left (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV2 (fracEven u2)) (by rw [GlueChain.vRevStringAt_shift, zero_add]) x hx
    have m0r : ∀ x ∈ placedSites (vStringAt (vWordOf u1 false) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + (texV1Odd (fracOdd u1) - (1, 1)))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 0 := by
      intro x hx
      rw [pc0]
      exact mem_copy (Standard.oddTile u1) _ _ (in_right (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV1Even (fracEven u2) + texV1Even (fracEven u2)) (by rw [GlueChain.vStringAt_shift, RP.pX, add_comm (texV1Odd (fracOdd u1) - (1, 1)) (texV1Even (fracEven u2) + texV1Even (fracEven u2))]) x hx
    have m5r : ∀ x ∈ placedSites (vStringAt (vWordOf u2 true) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2) + (texV1Even (fracEven u2) - (1, 1)))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 5 := by
      intro x hx
      rw [pc5]
      exact mem_copy (Standard.evenTile u2) _ _ (in_right (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) (by rw [GlueChain.vStringAt_shift, RQ.pX, add_comm (texV1Even (fracEven u2) - (1, 1)) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2))]) x hx
    refine odd_ef_vertical_of_values w u1 u2 hreg hph _ _ _ _ hRP βP hNP hRQ βQ hNQ go κo ?_ ?_ ?_ ?_
    · intro x hx
      rw [odd_glue_on_first_copies f w u1 u2 κo κe go ge hglue 2 (by simp) x (m2l x hx)]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hQ, hp, hq]
    · intro x hx
      have hk : x ∈ keptSet (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2))
          (pieceFlag (oddP w)) (dblOdd w) 1 := by
        apply kept_of _ _ _ 1 x (m1l x hx)
        intro j hj hf hd hxj
        interval_cases j;
          first
          | (simp [pieceFlag, ClosedPathCycle.oddP_length] at hf; done)
          | (simp [dblOdd, ClosedPathCycle.oddP_length] at hd; done)
          | exact odd_ef_left_avoids_first w u1 u2 hreg hph hlast x hx hxj
      rw [hglue.2.2.1 1 (by simp [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]) x hk]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hP, hq]
      ring
    · intro x hx
      rw [odd_glue_on_first_copies f w u1 u2 κo κe go ge hglue 0 (by simp) x (m0r x hx)]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hP, hq]
    · intro x hx
      have hk : x ∈ keptSet (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2))
          (pieceFlag (oddP w)) (dblOdd w) 5 := by
        apply kept_of _ _ _ 5 x (m5r x hx)
        intro j hj hf hd hxj
        interval_cases j <;>
          first
          | (simp [pieceFlag, ClosedPathCycle.oddP_length] at hf; done)
          | (simp [dblOdd, ClosedPathCycle.oddP_length] at hd; done)
          | exact odd_ef_right_avoids_first_even w u1 u2 hreg hph hlast x hx hxj
          | exact odd_ef_right_avoids_second_even w u1 u2 hreg hph x hx hxj
      rw [hglue.2.2.1 5 (by simp [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]) x hk]
      simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hQ, hp, hq]
      ring

/-- The forward horizontal string of the paper's actual glued odd child respects its word. -/
theorem odd_bottom_paper (f : Word → JSlice) (w u1 u2 : Word)
    (hgood : JointInduction.GoodBelow JointFamilyPaper.paperJointData f w.length)
    (hreg : regsAt w = (some u1, some u2)) (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    RespectsTiles .horizontal false (hStringAt (hWordOf w false) 0) go := by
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
  exact odd_bottom_of_normalized_parents f w u1 u2 hreg hRP βP (normal_of _ _ hNP)
    hRQ βQ (normal_of _ _ hNQ) κo κe go ge hglue

/-- The three forward-horizontal and vertical strings imply first-vector compatibility. -/
theorem lattice_of_three_strings (w : Word) (g : Site → ℤ)
    (hA : RespectsTiles .horizontal false (hStringAt (hWordOf w false) 0) g)
    (hVr : RespectsTiles .vertical true (vRevStringAt (vWordOf w false).reverse 0) g)
    (hVf : RespectsTiles .vertical false
      (vStringAt (vWordOf w false) (lastPosOf (hStringAt (hWordOf w false) 0))) g) :
    LatticeSelfCompatible (⟨oddTile w, g⟩ : PartialOdometer) (texV1Odd (fracOdd w)) 0 := by
  obtain ⟨c, hc⟩ := vertical_kappa_of_three w g hA hVr hVf
    (VerticalH2.vertical_H2X_odd w) (VerticalH2.vertical_H2Y_odd w)
  refine ⟨c, ?_⟩
  intro x hx hxv
  change x ∈ oddTile w at hx
  change x + texV1Odd (fracOdd w) ∈ oddTile w at hxv
  have h := hc (x + texV1Odd (fracOdd w)) (Finset.mem_coe.2 hxv) (by simpa using hx)
  rw [add_sub_cancel_right] at h
  simpa [dotS] using h

/-- The forward horizontal and both vertical strings of the glued paper child after a final `3`. -/
theorem odd_three_strings_paper (f : Word → JSlice) (w u1 u2 : Word)
    (hgood : JointInduction.GoodBelow JointFamilyPaper.paperJointData f w.length)
    (hc : CorrectedAfterThree w) (hreg : regsAt w = (some u1, some u2))
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    RespectsTiles .horizontal false (hStringAt (hWordOf w false) 0) go ∧
      RespectsTiles .vertical true (vRevStringAt (vWordOf w false).reverse 0) go ∧
      RespectsTiles .vertical false (vStringAt (vWordOf w false)
        (lastPosOf (hStringAt (hWordOf w false) 0))) go := by
  refine ⟨odd_bottom_paper f w u1 u2 hgood hreg κo κe go ge hglue, ?_⟩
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
  exact odd_vertical_of_normalized_parents f w u1 u2 hreg hc.2 hRP βP (normal_of _ _ hNP)
    hRQ βQ (normal_of _ _ hNQ) κo κe go ge hglue

/-- First-vector lattice compatibility for the paper's corrected glued odd child. -/
theorem odd_lattice_v1_paper (f : Word → JSlice) (w u1 u2 : Word)
    (hgood : JointInduction.GoodBelow JointFamilyPaper.paperJointData f w.length)
    (hc : CorrectedAfterThree w) (hreg : regsAt w = (some u1, some u2))
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    LatticeSelfCompatible (⟨oddTile w, go⟩ : PartialOdometer) (texV1Odd ((parentsAt w).current .odd)) 0 := by
  obtain ⟨hA, hVr, hVf⟩ := odd_three_strings_paper f w u1 u2 hgood hc hreg κo κe go ge hglue
  exact lattice_of_three_strings w go hA hVr hVf

end FLatticePaper.Tiles.WeakCorrectedLatticeV1
