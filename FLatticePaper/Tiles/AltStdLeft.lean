import FLatticePaper.Tiles.AltStdBottom
import FLatticePaper.Tiles.FirstSentenceSurgical
import FLatticePaper.Tiles.VerticalAdjacency
import FLatticePaper.Tiles.VLinVertical
import FLatticePaper.Tiles.LSidesCorner
import FLatticePaper.Tiles.SameParentAlt

/-! # The alternate and the standard odd tile odometers on the left string

The odd alternate tile `T̂(p₀)` of a word `u` that is not a base word is a `w_v(p₀)`-pseudo-square with the reversed vertical
string at `S = altOffsetS u` (`AltItem3.alt_item3_odd`), the left string of the standard tile `T(p₀)` moved by `S`. Both tile
odometers respect it, so on it `o^alt(y + S) - o(y)` is affine (`exists_affine_of_respects_gen`). Its linear part is read on the
first tile of the string: the standard odometer is normalised with slope `0` there; for `W_1` even `S = 0` and so is the alternate
one; for `W_1` odd the first tile at `S` lies in the copy `1` of the alternate decomposition of `u`, placed at `S` with the affine
factor `a_{p₁,2}`, a copy of the odd register (normalised with slope `0`) or, after a `2`, the elongated `-` odd L-correction of
`u` without its last letter, which agrees with the odd tile odometer on its two kept sides. So the linear part is `0` or
`a_{p₁,2}`. -/

namespace FLatticePaper.Tiles.AltStdLeft

open FLatticePaper.Farey
open FLatticePaper.Construction (texV1Odd texV1Even texV2)
open FLatticePaper.Tiles
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointInduction (GoodBelow regsAt_lt)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)

/-- A function respecting a string respects its translate, moved back. -/
theorem respectsTiles_translate (o : Orientation) (rev : Bool) (ts : List (ZTile × GInt)) (T : GInt → ℤ) (s : GInt)
    (h : RespectsTiles o rev ts T) :
    RespectsTiles o rev (ts.map (fun p => (p.1, p.2 - s))) (fun y => T (y + s)) := by
  obtain ⟨F, hts, hv, hr⟩ := h
  refine ⟨F.translate (-s), ?_, fun k hk x hx => ?_, PTFamily.translate_respects F o rev (-s) hr⟩
  · simp only [PTFamily.translate, hts, sub_eq_add_neg]
  · rw [PTFamily.translate_n] at hk
    rw [PTFamily.mem_translate_dom F (-s) k hk, sub_neg_eq_add] at hx
    show T (x + s) = (F.translate (-s)).odo k x
    rw [PTFamily.translate_odo F (-s) k hk, sub_neg_eq_add, hv k hk _ hx]

/-- **Two functions respecting one string differ by an affine function on it.** -/
theorem agree_affine (o : Orientation) (rev : Bool) (ts : List (ZTile × GInt)) (S T : GInt → ℤ)
    (hadj : ∀ F : PTFamily, F.ts = ts → ∀ k, k + 1 < F.n → (∃ x, x ∈ F.dom k ∧ x ∈ F.dom (k + 1)) ∨
      ∃ x, x ∈ F.dom k ∧ ∃ y, y ∈ F.dom (k + 1) ∧ unitApart x y)
    (hS : RespectsTiles o rev ts S) (hT : RespectsTiles o rev ts T) :
    ∃ (a : GInt) (c : ℤ), ∀ x ∈ placedSites ts, T x = S x + a.1 * x.1 + a.2 * x.2 + c := by
  obtain ⟨F, hFts, hFv, hFr⟩ := hS
  obtain ⟨G, hGts, hGv, hGr⟩ := hT
  have hts : G.ts = F.ts := by rw [hGts, hFts]
  have hWF : ∀ k < F.n, ∀ j < F.n, ∀ x ∈ F.dom k, x ∈ F.dom j → F.odo k x = F.odo j x :=
    fun k hk j hj x h1 h2 => by rw [← hFv k hk x h1, hFv j hj x h2]
  have hWG : ∀ k < G.n, ∀ j < G.n, ∀ x ∈ G.dom k, x ∈ G.dom j → G.odo k x = G.odo j x :=
    fun k hk j hj x h1 h2 => by rw [← hGv k hk x h1, hGv j hj x h2]
  obtain ⟨a, c, hac⟩ := PTFamily.exists_affine_of_respects_gen o rev F G hts hFr hGr hWF hWG (hadj F hFts)
  refine ⟨a, c, fun x hx => ?_⟩
  rw [StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers, ← covers_iff_dom F _ hFts] at hx
  obtain ⟨k, hk, hxk⟩ := hx
  have hkG : k < G.n := by rw [PTFamily.n_eq_of_ts F G hts]; exact hk
  have hxG : x ∈ G.dom k := by rw [PTFamily.dom_eq_of_ts F G hts k]; exact hxk
  rw [hGv k hkG x hxG, hFv k hk x hxk, hac k hk x]

/-- The first tile of the left string of a standard odd tile is the one tile at the origin. -/
theorem left_first (u : Word) (x : GInt) (hx : x ∈ tileShape ZTile.one) :
    x ∈ placedSites (vRevStringAt (vWordOf u false).reverse 0) := by
  have hr : (vWordOf u false).reverse.head? = some Letter.q := by
    rw [List.head?_reverse]; exact GlueStringDecomp.vp_last u
  have hne : vRevStringAt (vWordOf u false).reverse 0 ≠ [] :=
    GlueStringDecomp.vRevStringAt_ne _ 0 (by simpa using GlueStringDecomp.vWord_odd_ne u)
  have := LSidesCorner.head_mem _ hne _ _ (vRevStringAt_headD_q _ 0 hr) x hx
  simpa using this

/-- The copy `1` of the alternate odd decomposition at `W_1` odd: at `S = altOffsetS u` with affine factor `a_{p₁,2}`. -/
theorem entry1 (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer) (lO : Word → Bool → Bool → PartialOdometer)
    (u : Word) (hW : W1Odd u = true) :
    (tileAltOddPieces S pO pE aO aE lO u)[1]? =
      some (stdPiece (if decide (u.getLast? = some Digit.two) then lO u.dropLast false true else regOdo S pO pE (regsAt u).1 true)
        (SurgicalAlt.altOffsetS u) (aP2 u)) := by
  have e1 : altOff u (SurgicalAlt.altP0Coeff (W1Odd u) .dsP1Plus) + (SurgicalDict.altShifts (W1Odd u) (vP2 u) (vQ1 u)).1 = SurgicalAlt.altOffsetS u := by
    simp only [SurgicalAlt.altP0Coeff, SurgicalDict.altShifts, altOff, SurgicalAlt.coeffOff, SurgicalAlt.altOffsetS, W1Odd] at *
    simp only [show (phase u == 1) = true from hW, if_true, vP2, vQ1]
    ext <;> simp
  have e2 : altAff u (SurgicalAlt.altP0Coeff (W1Odd u) .dsP1Plus) + aP2 u = aP2 u := by
    simp [hW, SurgicalAlt.altP0Coeff, altAff, SurgicalAlt.coeffAffine]
  simp only [tileAltOddPieces, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, e1, e2]

/-- **The odd alternate and the odd standard tile odometers of a word below the current one agree on the left string of the odd
standard tile**, the alternate one moved by `S = altOffsetS u`, up to the affine term `a_{p₁,2} · y` when `W_1` is odd (for the
paper data, at a word that is not a base word). -/
theorem alt_std_left_of (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (n : ℕ) (hgood : GoodBelow D f n) (u : Word) (hu : u.length < n)
    (hin : ∀ y ∈ placedSites (vRevStringAt (vWordOf u false).reverse 0),
      y + SurgicalAlt.altOffsetS u ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles u)
    (hWb : W1Odd u = true → ¬ IsBase u) :
    ∃ d : ℤ, ∀ y ∈ placedSites (vRevStringAt (vWordOf u false).reverse 0),
      y + SurgicalAlt.altOffsetS u ∈ (f u).aOdd.dom ∧ y ∈ (f u).tOdd.dom ∧
      (f u).aOdd.val (y + SurgicalAlt.altOffsetS u) =
        (f u).tOdd.val y + (if W1Odd u then dotS (aP2 u) y else 0) + d := by
  have hJ := (hgood u hu).1
  have hRt := (WeakStepAssembly.slice_respects D f u hJ).1
  obtain ⟨-, hTn, -, -, -, -, hHV, -, -, -, hado, -⟩ := hJ.2.2.1
  have hRa := hHV.1
  rw [SurgicalAlt.altRevVAnchor, (hAnc u).2, zero_add] at hRa
  have htr : (vRevStringAt (vWordOf u false).reverse (SurgicalAlt.altOffsetS u)).map (fun p => (p.1, p.2 - (SurgicalAlt.altOffsetS u))) =
      vRevStringAt (vWordOf u false).reverse 0 := by
    rw [show (SurgicalAlt.altOffsetS u) = (0 : GInt) + (SurgicalAlt.altOffsetS u) by rw [zero_add], vRevStringAt_add, List.map_map]
    conv_rhs => rw [← List.map_id (vRevStringAt (vWordOf u false).reverse 0)]
    congr 1
    funext p
    simp
  have hRa' := respectsTiles_translate _ _ _ _ (SurgicalAlt.altOffsetS u) hRa
  rw [htr] at hRa'
  obtain ⟨a, c, hac⟩ := agree_affine .vertical true (vRevStringAt (vWordOf u false).reverse 0) (f u).tOdd.val
    (fun y => (f u).aOdd.val (y + (SurgicalAlt.altOffsetS u))) (fun F hF k hk => adj_vRevStringAt _ 0 F hF k hk) hRt.2.2.2.1 hRa'
  -- the domains
  have hdomA : ∀ y ∈ placedSites (vRevStringAt (vWordOf u false).reverse 0), y + (SurgicalAlt.altOffsetS u) ∈ (f u).aOdd.dom := by
    intro y hy
    rw [hado, (hAB u).1]
    exact hin y hy
  have hdomT : ∀ y ∈ placedSites (vRevStringAt (vWordOf u false).reverse 0), y ∈ (f u).tOdd.dom :=
    fun y hy => LSidesOddV.side_mem_dom hRt .vMinus hy
  -- the normalisations on the first tile
  obtain ⟨s1, -, s3, -⟩ := TileHalfTurnInput.slopes_below D hS hA f n hgood u hu
  obtain ⟨β, hNt⟩ := s1
  have hT1 : ∀ t ∈ tileShape ZTile.one, (f u).tOdd.val t = zTileOdo ZTile.one t + β := fun t ht => by
    have := (hNt t ht).2; simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero] at this; linarith
  have p0 : ((0 : ℤ), (0 : ℤ)) ∈ tileShape ZTile.one := by decide
  have p1 : ((1 : ℤ), (0 : ℤ)) ∈ tileShape ZTile.one := by decide
  have p2 : ((0 : ℤ), (1 : ℤ)) ∈ tileShape ZTile.one := by decide
  -- the alternate odometer on the first tile at `(SurgicalAlt.altOffsetS u)`: the one-odometer plus an affine term `e · x` and a constant
  have hA1 : ∃ (e : GInt) (β' : ℤ), e = (if W1Odd u then aP2 u else 0) ∧
      ∀ t ∈ tileShape ZTile.one, (f u).aOdd.val (t + (SurgicalAlt.altOffsetS u)) = zTileOdo ZTile.one t + dotS e (t + (SurgicalAlt.altOffsetS u)) + β' := by
    cases hW : W1Odd u
    · obtain ⟨β', hNa⟩ := s3
      have hS0 : (SurgicalAlt.altOffsetS u) = 0 := by simp [SurgicalAlt.altOffsetS, show (phase u == 1) = false from hW]
      refine ⟨0, β', by simp, fun t ht => ?_⟩
      have := (hNa t ht).2
      simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero] at this
      rw [hS0, add_zero]
      simp only [dotS, Prod.fst_zero, Prod.snd_zero]
      linarith
    · have hnb := hWb hW
      obtain ⟨r1, r2, hreg⟩ := WeakStepAssembly.regsAt_nonbase u hnb
      have e1 := entry1 D.S (fun v => (below f u v).tOdd) (fun v => (below f u v).tEven) (fun v => (below f u v).aOdd)
        (fun v => (below f u v).aEven) (fun v => (below f u v).lOdd) u hW
      obtain ⟨b, hb⟩ := ((hTn hnb).2.2.1).2 _ (List.mem_of_getElem? e1)
      -- the odometer of the copy, normalised on its first tile
      have hq : ∃ (q : PartialOdometer) (β' : ℤ), (if decide (u.getLast? = some Digit.two) then
          (below f u u.dropLast).lOdd false true else regOdo D.S (fun v => (below f u v).tOdd)
            (fun v => (below f u v).tEven) (regsAt u).1 true) = q ∧
          ∀ t ∈ tileShape ZTile.one, t ∈ q.dom ∧ q.val t = zTileOdo ZTile.one t + β' := by
        by_cases hc : u.getLast? = some Digit.two
        · have hvd : u = u.dropLast ++ [Digit.two] := SameParentAlt.eq_snoc_of_getLast u Digit.two hc
          have hdl : u.dropLast.length < u.length := by
            rw [List.length_dropLast]
            have : 0 < u.length := List.length_pos_of_ne_nil (by rintro rfl; simp at hc)
            omega
          have hdef := JointRot.oddLDefined_dropLast hnb hc
          have hLP := ((hgood u.dropLast (by omega)).1.2.2.2).1 false true hdef
          rw [hlS] at hLP
          obtain ⟨-, cL, hcL⟩ := hLP.2
          obtain ⟨sd, -, -, -⟩ := TileHalfTurnInput.slopes_below D hS hA f n hgood u.dropLast (by omega)
          obtain ⟨βd, hNd⟩ := sd
          refine ⟨(f u.dropLast).lOdd false true, βd + cL, ?_, fun t ht => ?_⟩
          · rw [if_pos (by simpa using hc), JointRot.below_of_lt f u _ hdl]
          have hts : t ∈ placedSites (sideString (hWordOf u.dropLast false) (vWordOf u.dropLast false) 0 .hPlus) :=
            AltStdBottom.first_mem _ (hWordOf_head_last u.dropLast false).1 t ht
          obtain ⟨hL, -, hv⟩ := hcL .hPlus (by simp [paperLSides]) t hts
          refine ⟨hL, ?_⟩
          have := (hNd t ht).2
          simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero] at this
          rw [hv]; linarith
        · have hl1 : r1.length < u.length := regsAt_lt u r1 (Or.inl (by rw [hreg]))
          obtain ⟨sr, -, -, -⟩ := TileHalfTurnInput.slopes_below D hS hA f n hgood r1 (by omega)
          obtain ⟨βr, hNr⟩ := sr
          refine ⟨(f r1).tOdd, βr, ?_, fun t ht => ⟨(hNr t ht).1, ?_⟩⟩
          · rw [if_neg (by simpa using hc), hreg]
            simp only [regOdo, JointRot.below_of_lt f u r1 hl1]
          have := (hNr t ht).2
          simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero] at this
          linarith
      obtain ⟨q, β', hqe, hqv⟩ := hq
      refine ⟨aP2 u, β' + b, by simp, fun t ht => ?_⟩
      have hp : t + (SurgicalAlt.altOffsetS u) ∈ (stdPiece q (SurgicalAlt.altOffsetS u) (aP2 u)).placed := Finset.mem_image.2 ⟨t, (hqv t ht).1, rfl⟩
      rw [hqe] at hb
      have := hb _ hp (by simp [stdPiece])
      rw [this]
      simp only [stdPiece, add_sub_cancel_right, (hqv t ht).2]
      ring
  obtain ⟨e, β', he, hA1⟩ := hA1
  -- the linear part is `e`
  have k0 : (f u).aOdd.val (((0 : ℤ), (0 : ℤ)) + (SurgicalAlt.altOffsetS u)) = (f u).tOdd.val ((0 : ℤ), (0 : ℤ)) +
      a.1 * (0 : ℤ) + a.2 * (0 : ℤ) + c := hac _ (left_first u _ p0)
  have k1 : (f u).aOdd.val (((1 : ℤ), (0 : ℤ)) + (SurgicalAlt.altOffsetS u)) = (f u).tOdd.val ((1 : ℤ), (0 : ℤ)) +
      a.1 * (1 : ℤ) + a.2 * (0 : ℤ) + c := hac _ (left_first u _ p1)
  have k2 : (f u).aOdd.val (((0 : ℤ), (1 : ℤ)) + (SurgicalAlt.altOffsetS u)) = (f u).tOdd.val ((0 : ℤ), (1 : ℤ)) +
      a.1 * (0 : ℤ) + a.2 * (1 : ℤ) + c := hac _ (left_first u _ p2)
  rw [hA1 _ p0, hT1 _ p0] at k0
  rw [hA1 _ p1, hT1 _ p1] at k1
  rw [hA1 _ p2, hT1 _ p2] at k2
  simp only [dotS, Prod.fst_add, Prod.snd_add] at k0 k1 k2
  have ha1 : a.1 = e.1 := by simp at k0 k1; linarith
  have ha2 : a.2 = e.2 := by simp at k0 k2; linarith
  refine ⟨c, fun y hy => ⟨hdomA y hy, hdomT y hy, ?_⟩⟩
  have : (f u).aOdd.val (y + (SurgicalAlt.altOffsetS u)) = (f u).tOdd.val y + a.1 * y.1 + a.2 * y.2 + c := hac y hy
  rw [this, ha1, ha2]
  have : (if W1Odd u then dotS (aP2 u) y else 0) = e.1 * y.1 + e.2 * y.2 := by
    rw [he]; split_ifs <;> simp [dotS]
  rw [this]
  ring

/-- `alt_std_left_of` at a word that is not a base word, where the left string lies in the alternate tile at the shift by item
(3). -/
theorem alt_std_left (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (n : ℕ)
    (hgood : GoodBelow D f n) (u : Word) (hu : u.length < n) (hnb : ¬ IsBase u) :
    ∃ d : ℤ, ∀ y ∈ placedSites (vRevStringAt (vWordOf u false).reverse 0),
      y + SurgicalAlt.altOffsetS u ∈ (f u).aOdd.dom ∧ y ∈ (f u).tOdd.dom ∧
      (f u).aOdd.val (y + SurgicalAlt.altOffsetS u) =
        (f u).tOdd.val y + (if W1Odd u then dotS (aP2 u) y else 0) + d := by
  refine alt_std_left_of D hS hA hAB hAnc hlS f n hgood u hu (fun y hy => ?_) (fun _ => hnb)
  refine (AltItem3.alt_item3_odd hnb).1 (y + (SurgicalAlt.altOffsetS u)) ?_
  rw [vPartialTiles, placedSites_append, List.mem_append]
  left
  have h := vRevStringAt_add (vWordOf u false).reverse 0 (SurgicalAlt.altOffsetS u)
  rw [zero_add] at h
  rw [h, AltItem3.mem_placedSites_map, add_sub_cancel_right]
  exact hy

/-- `W_1` is even at a base word. -/
theorem w1Odd_base (u : Word) (hb : IsBase u) : W1Odd u = false := by
  have h : u.count Digit.one = 0 := by
    rcases hb with rfl | h | h
    · rfl
    · exact List.count_eq_zero.2 (fun hm => absurd (h _ hm) (by decide))
    · exact List.count_eq_zero.2 (fun hm => absurd (h _ hm) (by decide))
  simp [W1Odd, phase, h]

end FLatticePaper.Tiles.AltStdLeft
