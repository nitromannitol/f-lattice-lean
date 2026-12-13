import FLatticePaper.Tiles.GlueRespectsStd
import FLatticePaper.Tiles.GlueStringDecomp

/-! # (a) of `lemma:weak_alternate_odometer_properties` for the glued weak alternates

At an alternate child that is not corrected, each half string of the alternate tile (`rev(w_v)` and `w_v` of the odd alternate
child, `w_h` and `rev(w_h)` of the even one) is the concatenation of two whole strings of the same kind of two standard copies
of the registers (numerics `tmp-w6/chk23.py`, every uncorrected alternate child of length at most 6). It is the string of the same
kind of the standard child, translated, with both blocks translated and their affine factors shifted by one common vector
(`tmp-w6/chk24.py`), so its seams are those of the standard child. With the values of the glued odometer on the two copies, the
half string is respected (`GlueRegister.respects_two`, `GlueSeams`). This file has the four two-block lemmas, one for each kind of
string. -/

namespace FLatticePaper.Tiles.AltGlueRespects

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.GlueRegister
open FLatticePaper.Tiles.GlueRespectsStd
open FLatticePaper.Tiles.SurgicalWeak (RespectsAnchored)

/-! ### Two blocks of register strings -/

/-- **Two bottom strings** `w_h`: the register strings at `off1` and `off2`, the second starting where the first ends. -/
theorem h_two (g : GInt → ℤ) {wh1 wv1 wh2 wv2 : BinaryWord} {o1 o2 : GInt → ℤ} {X1 Y1 X2 Y2 : GInt} {n1 d1 n2 d2 : ℤ}
    (R1 : RegData wh1 wv1 o1 X1 Y1 n1 d1) (R2 : RegData wh2 wv2 o2 X2 Y2 n2 d2) {T1 T2 : Finset GInt}
    (hR1 : RespectsAnchored T1 wh1 wv1 o1) (hR2 : RespectsAnchored T2 wh2 wv2 o2) (off1 off2 a1 a2 : GInt) (c1 c2 : ℤ)
    (hpos : (0 : GInt) + off2 = X1 - (1, 1) + off1 + (1, 1)) (haff : a2 = a1)
    (v1 : ∀ x ∈ placedSites (hStringAt wh1 off1), g x = pl o1 off1 a1 c1 x)
    (v2 : ∀ x ∈ placedSites (hStringAt wh2 off2), g x = pl o2 off2 a2 c2 x) :
    RespectsTiles .horizontal false (hStringAt wh1 off1 ++ hStringAt wh2 off2) g := by
  obtain ⟨-, ⟨F1, h1ts, h1v, h1R⟩, -, -, -⟩ := id hR1
  obtain ⟨-, ⟨F2, h2ts, h2v, h2R⟩, -, -, -⟩ := id hR2
  obtain ⟨r10, -, -, r13, r14⟩ := bot_family R1 F1 h1ts h1v
  obtain ⟨r20, r21, r22, -, -⟩ := bot_family R2 F2 h2ts h2v
  have e1 : (hStringAt wh1 0).map (fun p => (p.1, p.2 + off1)) = hStringAt wh1 off1 := by
    rw [GlueChain.hStringAt_shift, zero_add]
  have e2 : (hStringAt wh2 0).map (fun p => (p.1, p.2 + off2)) = hStringAt wh2 off2 := by
    rw [GlueChain.hStringAt_shift, zero_add]
  refine respects_two .horizontal false g _ F1 F2 o1 o2 off1 off2 a1 a2 c1 c2 h1v h1R r10 h2v h2R r20
    (by rw [tss F1 _ _ off1 a1 c1 h1ts e1, tss F2 _ _ off2 a2 c2 h2ts e2])
    (vals F1 _ _ o1 g off1 a1 c1 h1ts e1 v1) (vals F2 _ _ o2 g off2 a2 c2 h2ts e2 v2) ?_
  refine GlueSeams.seam_bot _ _ (X1 - (1, 1) + off1) (tile_last _ _ _ _ _ _ r10 r13) ?_ ?_
  · rw [tile_first _ _ _ _ _ _ r20 r21]
    exact tile_eq hpos
  · rw [GlueSeams.placed_a, a_last, r22, r14, haff]

/-- **Two top strings** `rev(w_h)`. -/
theorem hRev_two (g : GInt → ℤ) {wh1 wv1 wh2 wv2 : BinaryWord} {o1 o2 : GInt → ℤ} {X1 Y1 X2 Y2 : GInt} {n1 d1 n2 d2 : ℤ}
    (R1 : RegData wh1 wv1 o1 X1 Y1 n1 d1) (R2 : RegData wh2 wv2 o2 X2 Y2 n2 d2) {T1 T2 : Finset GInt}
    (hR1 : RespectsAnchored T1 wh1 wv1 o1) (hR2 : RespectsAnchored T2 wh2 wv2 o2) (off1 off2 a1 a2 : GInt) (c1 c2 : ℤ)
    (hpos : Y2 + (1, -2) + off2 = X1 + Y1 + (0, -2) + off1 + (1, 0))
    (haff : ((n2 : ℤ), 1 - d2) + a2 = ((n1 : ℤ) - 1, 1 - d1) + a1 + (1, 0))
    (v1 : ∀ x ∈ placedSites (hRevStringAt wh1.reverse (Y1 + (1, -2) + off1)), g x = pl o1 off1 a1 c1 x)
    (v2 : ∀ x ∈ placedSites (hRevStringAt wh2.reverse (Y2 + (1, -2) + off2)), g x = pl o2 off2 a2 c2 x) :
    RespectsTiles .horizontal true
      (hRevStringAt wh1.reverse (Y1 + (1, -2) + off1) ++ hRevStringAt wh2.reverse (Y2 + (1, -2) + off2)) g := by
  obtain ⟨-, -, ⟨F1, h1ts, h1v, h1R⟩, -, -⟩ := id hR1
  obtain ⟨-, -, ⟨F2, h2ts, h2v, h2R⟩, -, -⟩ := id hR2
  obtain ⟨r10, -, -, r13, r14⟩ := top_family R1 F1 h1ts h1v
  obtain ⟨r20, r21, r22, -, -⟩ := top_family R2 F2 h2ts h2v
  have e1 : (hRevStringAt wh1.reverse (lastPosOf (vRevStringAt wv1.reverse 0))).map (fun p => (p.1, p.2 + off1)) =
      hRevStringAt wh1.reverse (Y1 + (1, -2) + off1) := by
    rw [GlueChain.hRevStringAt_shift, R1.pY]
  have e2 : (hRevStringAt wh2.reverse (lastPosOf (vRevStringAt wv2.reverse 0))).map (fun p => (p.1, p.2 + off2)) =
      hRevStringAt wh2.reverse (Y2 + (1, -2) + off2) := by
    rw [GlueChain.hRevStringAt_shift, R2.pY]
  refine respects_two .horizontal true g _ F1 F2 o1 o2 off1 off2 a1 a2 c1 c2 h1v h1R r10 h2v h2R r20
    (by rw [tss F1 _ _ off1 a1 c1 h1ts e1, tss F2 _ _ off2 a2 c2 h2ts e2])
    (vals F1 _ _ o1 g off1 a1 c1 h1ts e1 v1) (vals F2 _ _ o2 g off2 a2 c2 h2ts e2 v2) ?_
  obtain ⟨t, ht, hl⟩ := r13
  refine GlueSeams.seam_top _ _ (X1 + Y1 + (0, -2) + off1) t ht (tile_last _ _ _ _ _ _ r10 hl) ?_ ?_
  · rw [tile_first _ _ _ _ _ _ r20 r21]
    exact tile_eq hpos
  · rw [GlueSeams.placed_a, a_last, r22, r14]
    exact haff

/-- **Two left strings** `rev(w_v)`. -/
theorem vRev_two (g : GInt → ℤ) {wh1 wv1 wh2 wv2 : BinaryWord} {o1 o2 : GInt → ℤ} {X1 Y1 X2 Y2 : GInt} {n1 d1 n2 d2 : ℤ}
    (R1 : RegData wh1 wv1 o1 X1 Y1 n1 d1) (R2 : RegData wh2 wv2 o2 X2 Y2 n2 d2) {T1 T2 : Finset GInt}
    (hR1 : RespectsAnchored T1 wh1 wv1 o1) (hR2 : RespectsAnchored T2 wh2 wv2 o2) (off1 off2 a1 a2 : GInt) (c1 c2 : ℤ)
    (hpos : (0 : GInt) + off2 = Y1 + (1, -2) + off1 + (-1, 2))
    (haff : (0 : GInt) + a2 = ((n1 : ℤ), 1 - d1) + a1 + (0, -1))
    (v1 : ∀ x ∈ placedSites (vRevStringAt wv1.reverse off1), g x = pl o1 off1 a1 c1 x)
    (v2 : ∀ x ∈ placedSites (vRevStringAt wv2.reverse off2), g x = pl o2 off2 a2 c2 x) :
    RespectsTiles .vertical true (vRevStringAt wv1.reverse off1 ++ vRevStringAt wv2.reverse off2) g := by
  obtain ⟨-, -, -, ⟨F1, h1ts, h1v, h1R⟩, -⟩ := id hR1
  obtain ⟨-, -, -, ⟨F2, h2ts, h2v, h2R⟩, -⟩ := id hR2
  obtain ⟨r10, -, -, r13, r14⟩ := left_family R1 F1 h1ts h1v
  obtain ⟨r20, r21, r22, -, -⟩ := left_family R2 F2 h2ts h2v
  have e1 : (vRevStringAt wv1.reverse 0).map (fun p => (p.1, p.2 + off1)) = vRevStringAt wv1.reverse off1 := by
    rw [GlueChain.vRevStringAt_shift, zero_add]
  have e2 : (vRevStringAt wv2.reverse 0).map (fun p => (p.1, p.2 + off2)) = vRevStringAt wv2.reverse off2 := by
    rw [GlueChain.vRevStringAt_shift, zero_add]
  refine respects_two .vertical true g _ F1 F2 o1 o2 off1 off2 a1 a2 c1 c2 h1v h1R r10 h2v h2R r20
    (by rw [tss F1 _ _ off1 a1 c1 h1ts e1, tss F2 _ _ off2 a2 c2 h2ts e2])
    (vals F1 _ _ o1 g off1 a1 c1 h1ts e1 v1) (vals F2 _ _ o2 g off2 a2 c2 h2ts e2 v2) ?_
  refine GlueSeams.seam_left _ _ (Y1 + (1, -2) + off1) (tile_last _ _ _ _ _ _ r10 r13) ?_ ?_
  · rw [tile_first _ _ _ _ _ _ r20 r21]
    exact tile_eq hpos
  · rw [GlueSeams.placed_a, a_last, r22, r14]
    exact haff

/-- **Two right strings** `w_v`. -/
theorem v_two (g : GInt → ℤ) {wh1 wv1 wh2 wv2 : BinaryWord} {o1 o2 : GInt → ℤ} {X1 Y1 X2 Y2 : GInt} {n1 d1 n2 d2 : ℤ}
    (R1 : RegData wh1 wv1 o1 X1 Y1 n1 d1) (R2 : RegData wh2 wv2 o2 X2 Y2 n2 d2) {T1 T2 : Finset GInt}
    (hR1 : RespectsAnchored T1 wh1 wv1 o1) (hR2 : RespectsAnchored T2 wh2 wv2 o2) (off1 off2 a1 a2 : GInt) (c1 c2 : ℤ)
    (hpos : X2 - (1, 1) + off2 = X1 + Y1 + (0, -2) + off1 + (-1, 1))
    (haff : (0 : GInt) + a2 = ((n1 : ℤ) - 1, 1 - d1) + a1 + (1, -1))
    (v1 : ∀ x ∈ placedSites (vStringAt wv1 (X1 - (1, 1) + off1)), g x = pl o1 off1 a1 c1 x)
    (v2 : ∀ x ∈ placedSites (vStringAt wv2 (X2 - (1, 1) + off2)), g x = pl o2 off2 a2 c2 x) :
    RespectsTiles .vertical false (vStringAt wv1 (X1 - (1, 1) + off1) ++ vStringAt wv2 (X2 - (1, 1) + off2)) g := by
  obtain ⟨-, -, -, -, ⟨F1, h1ts, h1v, h1R⟩⟩ := id hR1
  obtain ⟨-, -, -, -, ⟨F2, h2ts, h2v, h2R⟩⟩ := id hR2
  obtain ⟨r10, -, -, r13, r14⟩ := right_family R1 F1 h1ts h1v
  obtain ⟨r20, r21, r22, -, -⟩ := right_family R2 F2 h2ts h2v
  have e1 : (vStringAt wv1 (lastPosOf (hStringAt wh1 0))).map (fun p => (p.1, p.2 + off1)) =
      vStringAt wv1 (X1 - (1, 1) + off1) := by
    rw [GlueChain.vStringAt_shift, R1.pX]
  have e2 : (vStringAt wv2 (lastPosOf (hStringAt wh2 0))).map (fun p => (p.1, p.2 + off2)) =
      vStringAt wv2 (X2 - (1, 1) + off2) := by
    rw [GlueChain.vStringAt_shift, R2.pX]
  refine respects_two .vertical false g _ F1 F2 o1 o2 off1 off2 a1 a2 c1 c2 h1v h1R r10 h2v h2R r20
    (by rw [tss F1 _ _ off1 a1 c1 h1ts e1, tss F2 _ _ off2 a2 c2 h2ts e2])
    (vals F1 _ _ o1 g off1 a1 c1 h1ts e1 v1) (vals F2 _ _ o2 g off2 a2 c2 h2ts e2 v2) ?_
  refine GlueSeams.seam_right _ _ (X1 + Y1 + (0, -2) + off1) (tile_last _ _ _ _ _ _ r10 r13) ?_ ?_
  · rw [tile_first _ _ _ _ _ _ r20 r21]
    exact tile_eq hpos
  · rw [GlueSeams.placed_a, a_last, r22, r14]
    exact haff

/-! ### The half strings of the uncorrected alternate children -/

open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.SurgicalWeak (regsAt)

theorem oddAlt_v_ef (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) (hph : phase w ≠ 1)
    (TP TQ : Finset GInt) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored TP (hWordOf u1 false) (vWordOf u1 false) oP) (βP : ℤ)
    (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored TQ (hWordOf u2 true) (vWordOf u2 true) oQ) (βQ : ℤ)
    (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ) (g : GInt → ℤ) (c1 c2 : ℤ)
    (v1 : ∀ x ∈ placedSites (vStringAt (vWordOf u1 false) (texV1Odd (fracOdd u1) - (1, 1) + (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracOdd u1)))), g x = pl oP (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracOdd u1)) (((fracOdd u1).num, -(fracOdd u1).den)) c1 x)
    (v2 : ∀ x ∈ placedSites (vStringAt (vWordOf u2 true) (texV1Even (fracEven u2) - (1, 1) + (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)))), g x = pl oQ (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den)) c2 x) :
    RespectsTiles .vertical false (vStringAt (vWordOf w false) (lastPosOf (hStringAt (hWordOf w false) 0) + (texV2 (fracOdd u1)))) g := by
  have RP := regData_odd u1 TP oP hRP βP hNP
  have RQ := regData_even u2 TQ oQ hRQ βQ hNQ
  have hdec : vStringAt (vWordOf w false) (lastPosOf (hStringAt (hWordOf w false) 0) + (texV2 (fracOdd u1))) = vStringAt (vWordOf u1 false) (texV1Odd (fracOdd u1) - (1, 1) + (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracOdd u1))) ++ vStringAt (vWordOf u2 true) (texV1Even (fracEven u2) - (1, 1) + (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2))) := by
    have hd := (GlueStringDecomp.odd_ef w u1 u2 hreg hph).2.2.1
    conv_lhs => rw [← GlueChain.vStringAt_shift, hd]
    simp only [List.map_append, GlueChain.vStringAt_shift]
    congr 1 <;> congr 1 <;> abel
  rw [hdec]
  exact v_two g RP RQ hRP hRQ _ _ _ _ c1 c2 (by ext <;> (simp; try ring))
    (by ext <;> (simp; try ring)) v1 v2

theorem oddAlt_vRev_ef (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) (hph : phase w ≠ 1)
    (TP TQ : Finset GInt) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored TP (hWordOf u1 false) (vWordOf u1 false) oP) (βP : ℤ)
    (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored TQ (hWordOf u2 true) (vWordOf u2 true) oQ) (βQ : ℤ)
    (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ) (g : GInt → ℤ) (c1 c2 : ℤ)
    (v1 : ∀ x ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse (0)), g x = pl oQ (0) (0) c1 x)
    (v2 : ∀ x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse (texV2 (fracEven u2))), g x = pl oP (texV2 (fracEven u2)) (((fracEven u2).num, -(fracEven u2).den)) c2 x) :
    RespectsTiles .vertical true (vRevStringAt (vWordOf w false).reverse 0) g := by
  have RP := regData_odd u1 TP oP hRP βP hNP
  have RQ := regData_even u2 TQ oQ hRQ βQ hNQ
  have hdec : vRevStringAt (vWordOf w false).reverse 0 = vRevStringAt (vWordOf u2 true).reverse (0) ++ vRevStringAt (vWordOf u1 false).reverse (texV2 (fracEven u2)) := by
    have hd := (GlueStringDecomp.odd_ef w u1 u2 hreg hph).2.1
    rw [hd]
  rw [hdec]
  exact vRev_two g RQ RP hRQ hRP _ _ _ _ c1 c2 (by ext <;> (simp; try ring))
    (by ext <;> (simp; try ring)) v1 v2

theorem oddAlt_v_of (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) (hph : phase w = 1)
    (TP TQ : Finset GInt) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored TP (hWordOf u1 false) (vWordOf u1 false) oP) (βP : ℤ)
    (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored TQ (hWordOf u2 true) (vWordOf u2 true) oQ) (βQ : ℤ)
    (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ) (g : GInt → ℤ) (c1 c2 : ℤ)
    (v1 : ∀ x ∈ placedSites (vStringAt (vWordOf u2 true) (texV1Even (fracEven u2) - (1, 1) + (texV1Odd (fracOdd u1)))), g x = pl oQ (texV1Odd (fracOdd u1)) (0) c1 x)
    (v2 : ∀ x ∈ placedSites (vStringAt (vWordOf u1 false) (texV1Odd (fracOdd u1) - (1, 1) + (texV1Even (fracEven u2) + texV2 (fracEven u2)))), g x = pl oP (texV1Even (fracEven u2) + texV2 (fracEven u2)) (((fracEven u2).num, -(fracEven u2).den)) c2 x) :
    RespectsTiles .vertical false (vStringAt (vWordOf w false) (lastPosOf (hStringAt (hWordOf w false) 0) + (-texV1Even (fracEven u2)))) g := by
  have RP := regData_odd u1 TP oP hRP βP hNP
  have RQ := regData_even u2 TQ oQ hRQ βQ hNQ
  have hdec : vStringAt (vWordOf w false) (lastPosOf (hStringAt (hWordOf w false) 0) + (-texV1Even (fracEven u2))) = vStringAt (vWordOf u2 true) (texV1Even (fracEven u2) - (1, 1) + (texV1Odd (fracOdd u1))) ++ vStringAt (vWordOf u1 false) (texV1Odd (fracOdd u1) - (1, 1) + (texV1Even (fracEven u2) + texV2 (fracEven u2))) := by
    have hd := (GlueStringDecomp.odd_of w u1 u2 hreg hph).2.2.1
    conv_lhs => rw [← GlueChain.vStringAt_shift, hd]
    simp only [List.map_append, GlueChain.vStringAt_shift]
    congr 1 <;> congr 1 <;> abel
  rw [hdec]
  exact v_two g RQ RP hRQ hRP _ _ _ _ c1 c2 (by ext <;> (simp; try ring))
    (by ext <;> (simp; try ring)) v1 v2

theorem oddAlt_vRev_of (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) (hph : phase w = 1)
    (TP TQ : Finset GInt) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored TP (hWordOf u1 false) (vWordOf u1 false) oP) (βP : ℤ)
    (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored TQ (hWordOf u2 true) (vWordOf u2 true) oQ) (βQ : ℤ)
    (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ) (g : GInt → ℤ) (c1 c2 : ℤ)
    (v1 : ∀ x ∈ placedSites (vRevStringAt (vWordOf u1 false).reverse (texV2 (fracOdd u1) + -texV1Even (fracEven u2))), g x = pl oP (texV2 (fracOdd u1) + -texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den)) c1 x)
    (v2 : ∀ x ∈ placedSites (vRevStringAt (vWordOf u2 true).reverse (texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2))), g x = pl oQ (texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den)) c2 x) :
    RespectsTiles .vertical true (vRevStringAt (vWordOf w false).reverse (0 + (texV2 (fracOdd u1) + -texV1Even (fracEven u2)))) g := by
  have RP := regData_odd u1 TP oP hRP βP hNP
  have RQ := regData_even u2 TQ oQ hRQ βQ hNQ
  have hdec : vRevStringAt (vWordOf w false).reverse (0 + (texV2 (fracOdd u1) + -texV1Even (fracEven u2))) = vRevStringAt (vWordOf u1 false).reverse (texV2 (fracOdd u1) + -texV1Even (fracEven u2)) ++ vRevStringAt (vWordOf u2 true).reverse (texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)) := by
    have hd := (GlueStringDecomp.odd_of w u1 u2 hreg hph).2.1
    conv_lhs => rw [← GlueChain.vRevStringAt_shift, hd]
    simp only [List.map_append, GlueChain.vRevStringAt_shift]
    congr 1 <;> congr 1 <;> abel
  rw [hdec]
  exact vRev_two g RP RQ hRP hRQ _ _ _ _ c1 c2 (by ext <;> (simp; try ring))
    (by ext <;> (simp; try ring)) v1 v2

theorem evenAlt_h_ef (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) (hph : phase w ≠ 1)
    (TP TQ : Finset GInt) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored TP (hWordOf u1 false) (vWordOf u1 false) oP) (βP : ℤ)
    (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored TQ (hWordOf u2 true) (vWordOf u2 true) oQ) (βQ : ℤ)
    (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ) (g : GInt → ℤ) (c1 c2 : ℤ)
    (v1 : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (0)), g x = pl oQ (0) (0) c1 x)
    (v2 : ∀ x ∈ placedSites (hStringAt (hWordOf u1 false) (texV1Even (fracEven u2))), g x = pl oP (texV1Even (fracEven u2)) (0) c2 x) :
    RespectsTiles .horizontal false (hStringAt (hWordOf w true) 0) g := by
  have RP := regData_odd u1 TP oP hRP βP hNP
  have RQ := regData_even u2 TQ oQ hRQ βQ hNQ
  have hdec : hStringAt (hWordOf w true) 0 = hStringAt (hWordOf u2 true) (0) ++ hStringAt (hWordOf u1 false) (texV1Even (fracEven u2)) := by
    have hd := (GlueStringDecomp.even_ef w u1 u2 hreg hph).1
    rw [hd]
  rw [hdec]
  exact h_two g RQ RP hRQ hRP _ _ _ _ c1 c2 (by ext <;> (simp; try ring))
    (by ext <;> (simp; try ring)) v1 v2

theorem evenAlt_hRev_ef (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) (hph : phase w ≠ 1)
    (TP TQ : Finset GInt) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored TP (hWordOf u1 false) (vWordOf u1 false) oP) (βP : ℤ)
    (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored TQ (hWordOf u2 true) (vWordOf u2 true) oQ) (βQ : ℤ)
    (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ) (g : GInt → ℤ) (c1 c2 : ℤ)
    (v1 : ∀ x ∈ placedSites (hRevStringAt (hWordOf u1 false).reverse (texV2 (fracOdd u1) + (1, -2) + (texV2 (fracEven u2) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)))), g x = pl oP (texV2 (fracEven u2) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den) + ((fracEven u2).num, -(fracEven u2).den)) c1 x)
    (v2 : ∀ x ∈ placedSites (hRevStringAt (hWordOf u2 true).reverse (texV2 (fracEven u2) + (1, -2) + (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)))), g x = pl oQ (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den)) c2 x) :
    RespectsTiles .horizontal true (hRevStringAt (hWordOf w true).reverse (lastPosOf (vRevStringAt (vWordOf w true).reverse 0) + (-texV1Even (fracEven u2)))) g := by
  have RP := regData_odd u1 TP oP hRP βP hNP
  have RQ := regData_even u2 TQ oQ hRQ βQ hNQ
  have hdec : hRevStringAt (hWordOf w true).reverse (lastPosOf (vRevStringAt (vWordOf w true).reverse 0) + (-texV1Even (fracEven u2))) = hRevStringAt (hWordOf u1 false).reverse (texV2 (fracOdd u1) + (1, -2) + (texV2 (fracEven u2) + texV2 (fracOdd u1) + -texV1Even (fracEven u2))) ++ hRevStringAt (hWordOf u2 true).reverse (texV2 (fracEven u2) + (1, -2) + (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV2 (fracOdd u1) + -texV1Even (fracEven u2))) := by
    have hd := (GlueStringDecomp.even_ef w u1 u2 hreg hph).2.2.2
    conv_lhs => rw [← GlueChain.hRevStringAt_shift, hd]
    simp only [List.map_append, GlueChain.hRevStringAt_shift]
    congr 1 <;> congr 1 <;> abel
  rw [hdec]
  exact hRev_two g RP RQ hRP hRQ _ _ _ _ c1 c2 (by ext <;> (simp; try ring))
    (by ext <;> (simp; try ring)) v1 v2

theorem evenAlt_h_of (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) (hph : phase w = 1)
    (TP TQ : Finset GInt) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored TP (hWordOf u1 false) (vWordOf u1 false) oP) (βP : ℤ)
    (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored TQ (hWordOf u2 true) (vWordOf u2 true) oQ) (βQ : ℤ)
    (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ) (g : GInt → ℤ) (c1 c2 : ℤ)
    (v1 : ∀ x ∈ placedSites (hStringAt (hWordOf u1 false) (0)), g x = pl oP (0) (0) c1 x)
    (v2 : ∀ x ∈ placedSites (hStringAt (hWordOf u2 true) (texV1Odd (fracOdd u1))), g x = pl oQ (texV1Odd (fracOdd u1)) (0) c2 x) :
    RespectsTiles .horizontal false (hStringAt (hWordOf w true) 0) g := by
  have RP := regData_odd u1 TP oP hRP βP hNP
  have RQ := regData_even u2 TQ oQ hRQ βQ hNQ
  have hdec : hStringAt (hWordOf w true) 0 = hStringAt (hWordOf u1 false) (0) ++ hStringAt (hWordOf u2 true) (texV1Odd (fracOdd u1)) := by
    have hd := (GlueStringDecomp.even_of w u1 u2 hreg hph).1
    rw [hd]
  rw [hdec]
  exact h_two g RP RQ hRP hRQ _ _ _ _ c1 c2 (by ext <;> (simp; try ring))
    (by ext <;> (simp; try ring)) v1 v2

theorem evenAlt_hRev_of (w u1 u2 : Word) (hreg : regsAt w = (some u1, some u2)) (hph : phase w = 1)
    (TP TQ : Finset GInt) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored TP (hWordOf u1 false) (vWordOf u1 false) oP) (βP : ℤ)
    (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored TQ (hWordOf u2 true) (vWordOf u2 true) oQ) (βQ : ℤ)
    (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ) (g : GInt → ℤ) (c1 c2 : ℤ)
    (v1 : ∀ x ∈ placedSites (hRevStringAt (hWordOf u2 true).reverse (texV2 (fracEven u2) + (1, -2) + (texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)))), g x = pl oQ (texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den) + ((fracOdd u1).num, -(fracOdd u1).den)) c1 x)
    (v2 : ∀ x ∈ placedSites (hRevStringAt (hWordOf u1 false).reverse (texV2 (fracOdd u1) + (1, -2) + (texV2 (fracOdd u1) + texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)))), g x = pl oP (texV2 (fracOdd u1) + texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) (((fracOdd u1).num, -(fracOdd u1).den) + ((fracEven u2).num, -(fracEven u2).den)) c2 x) :
    RespectsTiles .horizontal true (hRevStringAt (hWordOf w true).reverse (lastPosOf (vRevStringAt (vWordOf w true).reverse 0) + (texV1Even (fracEven u2)))) g := by
  have RP := regData_odd u1 TP oP hRP βP hNP
  have RQ := regData_even u2 TQ oQ hRQ βQ hNQ
  have hdec : hRevStringAt (hWordOf w true).reverse (lastPosOf (vRevStringAt (vWordOf w true).reverse 0) + (texV1Even (fracEven u2))) = hRevStringAt (hWordOf u2 true).reverse (texV2 (fracEven u2) + (1, -2) + (texV2 (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2))) ++ hRevStringAt (hWordOf u1 false).reverse (texV2 (fracOdd u1) + (1, -2) + (texV2 (fracOdd u1) + texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2))) := by
    have hd := (GlueStringDecomp.even_of w u1 u2 hreg hph).2.2.2
    conv_lhs => rw [← GlueChain.hRevStringAt_shift, hd]
    simp only [List.map_append, GlueChain.hRevStringAt_shift]
    congr 1 <;> congr 1 <;> abel
  rw [hdec]
  exact hRev_two g RQ RP hRQ hRP _ _ _ _ c1 c2 (by ext <;> (simp; try ring))
    (by ext <;> (simp; try ring)) v1 v2

end FLatticePaper.Tiles.AltGlueRespects
