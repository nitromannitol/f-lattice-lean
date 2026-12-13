import FLatticePaper.Tiles.LSidesOddHT
import FLatticePaper.Tiles.LSidesEvenVDR

/-! # The top side of the elongated `+` odd L-correction at `3^{j+1} 2^k`

The top string of the odd child is the half-turn of its bottom string about `C = v_1 + v_2 + 1 - i`
(`LSidesOddH.top_iff_bottom_odd`). On the pieces of the `-` L-correction that carry the bottom string, the half-turn sends each
piece onto one piece of the `+` correction: a head onto the head of the same index (`TileHalfTurnL.oHead_rel`), the last stem
onto the last stem (`oStem_rel`), and the bridge `T_{0/1}` onto the bridge (`oBridge_rel`; the shifts `(1, -1)` and `(0, -1)` of
the two bridges put them symmetric about the centre `(1, 2)` of `T_{0/1}`). The exceptional points of the first heads lie in the
last stems, which pair; so at a site of the bottom string in the last stem the stem pair applies, and at any other site of a head
the head pair does. The heads, the last stem and the bridge are joined as in `LSidesOddHT`, so the glued `+` correction is the
half-turn of the glued `-` correction on the bottom string, up to one constant; with the bottom side and the half-turn of the
tile odometer this gives the top side. -/

namespace FLatticePaper.Tiles.LSidesOddHTP

open FLatticePaper.Farey
open FLatticePaper.Construction (texV1Odd texV1Even texV2 paperStairAltA)
open FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (PiecesAgree gluedOdo pieceVal)
open FLatticePaper.Tiles.JointInduction (GoodBelow regsAt_lt)
open FLatticePaper.Tiles.WeakStepPaper (paperS)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.LSidesOddV (PlacedEqA wk2 side_mem_dom)
open FLatticePaper.Tiles.LSidesOddH (StrEq qPos hIdx)
open FLatticePaper.Tiles.LSidesOddTriple (tP tU h0T W1T regsT notBaseT isBaseT)
open FLatticePaper.Tiles.ConnectedAltL (oStemPos oHeadPos)
open FLatticePaper.Tiles.TileHalfTurnL (oBridgePos oAffAt oHeadC oStemC oBridgeC)
open FLatticePaper.Tiles.TileHalfTurnStd (RawHT cEven cOdd)
open FLatticePaper.Tiles.LSidesEvenVDR (pair_val top_of_bottom_on)
open FLatticePaper.Tiles.LSidesOddHT (qT tripleBr)

theorem raw_zero : RawHT paperS.zeroO ((1 : ℤ), (2 : ℤ)) ((0 : ℤ), (-1 : ℤ)) := by
  intro z hz
  change z ∈ Standard.zeroTile at hz
  simp only [Standard.zeroTile, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The half-turn image of a copy, back: if `D - y` lies in the copy of `T` at `off'` and `off' = D - C - off`, where the half-turn
of `T` about `C` maps its domain onto itself, then `y` lies in the copy at `off`. -/
theorem placed_inv (T : PartialOdometer) (C a : Site) (HT : RawHT T C a) (D off off' aff aff' : Site)
    (hoff : off' = D - C - off) (y : Site) (h : D - y ∈ (stdPiece T off' aff').placed) :
    y ∈ (stdPiece T off aff).placed := by
  obtain ⟨t, ht, hteq⟩ := Finset.mem_image.1 h
  have hteq' : t + off' = D - y := hteq
  refine Finset.mem_image.2 ⟨C - t, (HT t ht).1, ?_⟩
  show C - t + off = y
  rw [hoff] at hteq'
  have hy : y = D - (t + (D - C - off)) := by rw [hteq']; abel
  rw [hy]; abel

theorem altD_triple (j : ℕ) : altD (tU j) false = ((1 - 2 * (j : ℤ)), (2 * (j : ℤ) + 3)) := by
  have hW := AltStdLeft.w1Odd_base (tU j) (Or.inr (Or.inl fun _ hd => List.eq_of_mem_replicate hd))
  simp only [altD, hW, beq_self_eq_true, if_true, vP1, vP2, vQ2, SpecialCells.parents_threes]
  ext <;> simp [texV1Odd, texV2] <;> ring

/-- **The glued `+` correction is the half-turn of the glued `-` correction on the bottom string**, up to one constant, at
`3^{j+1} 2^k`. -/
theorem oddL_LHT_triple (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (j k : ℕ)
    (hgood : GoodBelow D f (wk2 (tP j) k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk2 (tP j) k)) (wk2 (tP j) k) wo we wao wae tod tev aod aev)
    (hb0 : k = 0 → ∃ E, SurgicalWeak.PaperBaseCond (tP j) tod E) (κm κp : ℕ → ℤ)
    (hagm : PiecesAgree (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κm)
    (hagp : PiecesAgree (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp) :
    ∃ K : ℤ, ∀ z ∈ placedSites (sideString (hWordOf (wk2 (tP j) k) false) (vWordOf (wk2 (tP j) k) false) 0 .hPlus),
      cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - z ∈
          (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).dom ∧
        2 * ((gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).val
              (cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - z) -
            (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κm).val z) =
          dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (wk2 (tP j) k)).current .odd)) z + K := by
  obtain ⟨ht, hs⟩ := LSidesOddV.wk2_trailing (tP j) (h0T j) k
  have hW : W1Odd (wk2 (tP j) k) = false := by
    rw [JointRot.W1Odd_append_replicate (tP j) k Digit.two (by decide), W1T]
  have htr : (!(stripTrailing Digit.two (wk2 (tP j) k)).isEmpty &&
      (stripTrailing Digit.two (wk2 (tP j) k)).all (fun d => decide (d = Digit.three))) = true := by rw [hs]; simp
  have hpreS : stripTrailing Digit.two (wk2 (tP j) k) = tU j ++ [Digit.three] := by
    rw [hs, LSidesOddTriple.tP_snoc]
  have hR : 0 < k → RespectsPieces tod (tileOddPieces D.S (fun u => (below f (wk2 (tP j) k) u).tOdd)
      (fun u => (below f (wk2 (tP j) k) u).tEven) (fun u => (below f (wk2 (tP j) k) u).lEven) (wk2 (tP j) k)) :=
    fun hk => (hT.2.1 (notBaseT j k hk)).1
  obtain ⟨-, -, hcov⟩ := LSidesOddHT.nestedHT D hS hlS f j k tod hgood hb0 hR
  have hlU : (tU j).length < (wk2 (tP j) k).length := by simp [wk2]; omega
  have hb2 : below f (wk2 (tP j) k) (tU j) = f (tU j) := by simp only [below, if_pos hlU]
  obtain ⟨d, hd⟩ := LSidesOddUncond.alt_std_bottom_all D hS hA hAB hAnc f _ hgood (tU j) hlU
  have hr2 : (regsAt (stripTrailing Digit.two (wk2 (tP j) k))).2 = some (tU j) := by rw [hs, regsT]
  have hHd : RawHT (f (tU j)).aEven (altD (tU j) false) (altE (tU j)) :=
    (TileHalfTurnInput.raw_below D hS hA f _ hgood (tU j) hlU).2.2.2
  have hSt : RawHT (f (tU j)).tEven (cEven (parentsAt (stripTrailing Digit.two (wk2 (tP j) k))).even)
      (TileHalfTurnStd.aF (parentsAt (stripTrailing Digit.two (wk2 (tP j) k))).even) :=
    TileHalfTurnInput.raw_reg_even D hS hA f _ hgood _ (tU j) hr2 hlU
  have hz0 : D.S.zeroO = paperS.zeroO := by rw [hS]
  have hpar := SpecialCells.parents_threes (j + 1)
  -- the entries of both corrections
  have hEntry : ∀ b : Bool, (∀ m ≤ k, (LStepAssembly.oddPs D f (wk2 (tP j) k) b true)[m]? =
        some (stdPiece (f (tU j)).tEven (oStemPos (wk2 (tP j) k) b m) (oAffAt (wk2 (tP j) k) b (oStemC (wk2 (tP j) k) b m)))) ∧
      (LStepAssembly.oddPs D f (wk2 (tP j) k) b true)[k + 1]? =
        some (stdPiece paperS.zeroO (oBridgePos (wk2 (tP j) k) b + LCorrections.oddBridgeShift true false b)
          (oAffAt (wk2 (tP j) k) b (oBridgeC (wk2 (tP j) k) b))) := by
    intro b
    obtain ⟨h1, h2⟩ := LSidesOddTriple.oddL_entriesT D.S (fun u => (below f (wk2 (tP j) k) u).tOdd)
      (fun u => (below f (wk2 (tP j) k) u).tEven) (fun u => (below f (wk2 (tP j) k) u).aOdd)
      (fun u => (below f (wk2 (tP j) k) u).aEven) (wk2 (tP j) k) b true htr
    rw [ht] at h1 h2
    simp only [hs, regsT, regOdo, hb2, hW] at h1 h2
    rw [hz0] at h2
    exact ⟨h1, h2⟩
  have hHeads : ∀ (b : Bool) (i : ℕ), i < 2 * (k + 1) → ∃ E : Set Site,
      (LStepAssembly.oddPs D f (wk2 (tP j) k) b true)[k + 1 + 1 + i]? =
        some (⟨(f (tU j)).aEven, oHeadPos (wk2 (tP j) k) b i, oAffAt (wk2 (tP j) k) b (oHeadC (wk2 (tP j) k) b i), E⟩ :
          Piece) ∧
      ∀ x ∈ E, i = 0 ∧ x - oHeadPos (wk2 (tP j) k) b i ∈ paperStairAltA (2 * ((tP j).length : ℤ) + 1) ∧
        x - oStemPos (wk2 (tP j) k) b k ∈ (f (tU j)).tEven.dom := by
    intro b i hi
    obtain ⟨E, hE, hEp⟩ := LSidesOddHT.oddL_headT D.S (fun u => (below f (wk2 (tP j) k) u).tOdd)
      (fun u => (below f (wk2 (tP j) k) u).tEven) (fun u => (below f (wk2 (tP j) k) u).aOdd)
      (fun u => (below f (wk2 (tP j) k) u).aEven) (wk2 (tP j) k) b true i (by rw [ht]; simpa using hi)
    simp only [ht, hs, regsT, regOdo, hb2] at hE hEp
    exact ⟨E, hE, hEp⟩
  choose! EH hEH hEHp using hHeads
  -- the pairs
  have hMH : ∀ i, ∃ M : ℤ, ∀ y ∈ (stdPiece (f (tU j)).aEven (oHeadPos (wk2 (tP j) k) false i)
      (oAffAt (wk2 (tP j) k) false (oHeadC (wk2 (tP j) k) false i))).placed,
      y ∉ (stdPiece (f (tU j)).aEven (oHeadPos (wk2 (tP j) k) false i)
        (oAffAt (wk2 (tP j) k) false (oHeadC (wk2 (tP j) k) false i))).exc →
      cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y ∈ (stdPiece (f (tU j)).aEven (oHeadPos (wk2 (tP j) k) true i)
        (oAffAt (wk2 (tP j) k) true (oHeadC (wk2 (tP j) k) true i))).placed ∧
      cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y ∉ (stdPiece (f (tU j)).aEven (oHeadPos (wk2 (tP j) k) true i)
        (oAffAt (wk2 (tP j) k) true (oHeadC (wk2 (tP j) k) true i))).exc ∧
      2 * (pieceVal (stdPiece (f (tU j)).aEven (oHeadPos (wk2 (tP j) k) true i)
          (oAffAt (wk2 (tP j) k) true (oHeadC (wk2 (tP j) k) true i)))
          (cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y) -
        pieceVal (stdPiece (f (tU j)).aEven (oHeadPos (wk2 (tP j) k) false i)
          (oAffAt (wk2 (tP j) k) false (oHeadC (wk2 (tP j) k) false i))) y) =
        dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (wk2 (tP j) k)).current .odd)) y + M := fun i =>
    TileHalfTurnGlue.std_pair _ _ _ hHd _ _ _ _ _ _
      (TileHalfTurnAlt.flip_off (TileHalfTurnL.oHead_rel _ (tU j) Digit.three (by decide) hpreS i))
      ((add_comm _ _).trans (TileHalfTurnL.oHeadAff_rel _ (tU j) Digit.three (by decide) hpreS i))
  choose MH hMH using hMH
  obtain ⟨MS, hMS⟩ := TileHalfTurnGlue.std_pair _ _ _ hSt _ _ _ _ _ _
    (TileHalfTurnAlt.flip_off (TileHalfTurnL.oStem_rel (wk2 (tP j) k) k))
    ((add_comm _ _).trans (TileHalfTurnL.oStemAff_rel (wk2 (tP j) k) k))
  have hoffB : oBridgePos (wk2 (tP j) k) true + LCorrections.oddBridgeShift true false true =
      cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - ((1 : ℤ), (2 : ℤ)) -
        (oBridgePos (wk2 (tP j) k) false + LCorrections.oddBridgeShift true false false) := by
    have e := TileHalfTurnL.oBridge_rel (wk2 (tP j) k)
    rw [hs, hpar] at e
    rw [e]
    ext <;> (simp [LCorrections.oddBridgeShift, texV1Odd, texV2]; try ring)
  have haffB : oAffAt (wk2 (tP j) k) false (oBridgeC (wk2 (tP j) k) false) +
      oAffAt (wk2 (tP j) k) true (oBridgeC (wk2 (tP j) k) true) =
      TileHalfTurnStd.aF ((parentsAt (wk2 (tP j) k)).current .odd) - ((0 : ℤ), (-1 : ℤ)) := by
    rw [add_comm, TileHalfTurnL.oBridgeAff_rel, hs, hpar]
    rfl
  obtain ⟨MB, hMB⟩ := TileHalfTurnGlue.std_pair paperS.zeroO _ _ raw_zero _ _ _ _ _ _ hoffB haffB
  -- the values of the pairs
  have gH : ∀ i < 2 * (k + 1), ∀ y ∈ (stdPiece (f (tU j)).aEven (oHeadPos (wk2 (tP j) k) false i)
      (oAffAt (wk2 (tP j) k) false (oHeadC (wk2 (tP j) k) false i))).placed, y ∉ EH false i →
      cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y ∉ EH true i →
      cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y ∈
          (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).dom ∧
        2 * ((gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).val
              (cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y) -
            (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κm).val y) =
          dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (wk2 (tP j) k)).current .odd)) y +
            (MH i + 2 * (κp (k + 1 + 1 + i) - κm (k + 1 + 1 + i))) := by
    intro i hi y hy hye hCe
    obtain ⟨hq, -, hrel⟩ := hMH i y hy (by simp [stdPiece])
    exact pair_val _ _ κm κp hagm hagp _ _ _ _ (hEH false i hi) (hEH true i hi) _ _ _ _ hy hye hq hCe hrel
  have gS : ∀ y ∈ (stdPiece (f (tU j)).tEven (oStemPos (wk2 (tP j) k) false k)
      (oAffAt (wk2 (tP j) k) false (oStemC (wk2 (tP j) k) false k))).placed,
      cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y ∈
          (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).dom ∧
        2 * ((gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).val
              (cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y) -
            (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κm).val y) =
          dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (wk2 (tP j) k)).current .odd)) y + (MS + 2 * (κp k - κm k)) := by
    intro y hy
    obtain ⟨hq, hqe, hrel⟩ := hMS y hy (by simp [stdPiece])
    exact pair_val _ _ κm κp hagm hagp _ _ _ _ ((hEntry false).1 k le_rfl) ((hEntry true).1 k le_rfl) _ _ _ _ hy
      (by simp [stdPiece]) hq hqe hrel
  have gB : ∀ y ∈ (stdPiece paperS.zeroO (oBridgePos (wk2 (tP j) k) false + LCorrections.oddBridgeShift true false false)
      (oAffAt (wk2 (tP j) k) false (oBridgeC (wk2 (tP j) k) false))).placed,
      cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y ∈
          (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).dom ∧
        2 * ((gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).val
              (cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y) -
            (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κm).val y) =
          dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (wk2 (tP j) k)).current .odd)) y +
            (MB + 2 * (κp (k + 1) - κm (k + 1))) := by
    intro y hy
    obtain ⟨hq, hqe, hrel⟩ := hMB y hy (by simp [stdPiece])
    exact pair_val _ _ κm κp hagm hagp _ _ _ _ (hEntry false).2 (hEntry true).2 _ _ _ _ hy (by simp [stdPiece]) hq hqe hrel
  -- the exceptional points
  have hEsub : ∀ (b : Bool) (i : ℕ), i < 2 * (k + 1) → ∀ x ∈ EH b i,
      x ∈ (stdPiece (f (tU j)).tEven (oStemPos (wk2 (tP j) k) b k) (oAffAt (wk2 (tP j) k) b (oStemC (wk2 (tP j) k) b k))).placed :=
    fun b i hi x hx => Finset.mem_image.2 ⟨x - oStemPos (wk2 (tP j) k) b k, (hEHp b i hi x hx).2.2, sub_add_cancel _ _⟩
  have hinv : ∀ y, cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y ∈ (stdPiece (f (tU j)).tEven
      (oStemPos (wk2 (tP j) k) true k) (oAffAt (wk2 (tP j) k) true (oStemC (wk2 (tP j) k) true k))).placed →
      y ∈ (stdPiece (f (tU j)).tEven (oStemPos (wk2 (tP j) k) false k)
        (oAffAt (wk2 (tP j) k) false (oStemC (wk2 (tP j) k) false k))).placed :=
    fun y h => placed_inv _ _ _ hSt _ _ _ _ _ (TileHalfTurnAlt.flip_off (TileHalfTurnL.oStem_rel (wk2 (tP j) k) k)) y h
  have gH' : ∀ i < 2 * (k + 1), ∀ y ∈ (stdPiece (f (tU j)).aEven (oHeadPos (wk2 (tP j) k) false i)
      (oAffAt (wk2 (tP j) k) false (oHeadC (wk2 (tP j) k) false i))).placed,
      y ∉ (stdPiece (f (tU j)).tEven (oStemPos (wk2 (tP j) k) false k)
        (oAffAt (wk2 (tP j) k) false (oStemC (wk2 (tP j) k) false k))).placed →
      cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y ∈
          (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).dom ∧
        2 * ((gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).val
              (cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - y) -
            (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κm).val y) =
          dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (wk2 (tP j) k)).current .odd)) y +
            (MH i + 2 * (κp (k + 1 + 1 + i) - κm (k + 1 + 1 + i))) :=
    fun i hi y hy hns => gH i hi y hy (fun hx => hns (hEsub false i hi y hx))
      (fun hx => hns (hinv y (hEsub true i hi _ hx)))
  -- the positions
  have hstemP : oStemPos (wk2 (tP j) k) false k = ((1 : ℤ), (1 : ℤ)) + qPos (tP j) (2 * k + 1) := by
    rw [LSidesOddTriple.stemPosM_eq (tP j) (h0T j) (W1T j), qT]
    simp only [LSidesOddV.vA, LSidesOddV.vU, LSidesOddV.vV, LSidesOddTriple.vB, hpar]
    ext <;> (simp [texV1Odd, texV1Even, texV2]; try ring)
  have hbrS : ((0 : ℤ), (2 : ℤ)) + (oBridgePos (wk2 (tP j) k) false + LCorrections.oddBridgeShift true false false) =
      LSidesOddV.vU (tP j) + oStemPos (wk2 (tP j) k) false k := by
    rw [LSidesOddTriple.bridgePosM_eq (tP j) (h0T j) (W1T j), hstemP, qT]
    ext <;> (simp [LCorrections.oddBridgeShift]; try ring)
  have hhead : ∀ m ≤ 2 * k + 1, oHeadPos (wk2 (tP j) k) false (hIdx (tP j) k m) = qPos (tP j) m ∧
      hIdx (tP j) k m < 2 * (k + 1) := fun m hm => LSidesOddH.head_at (tP j) (h0T j) k m hm
  have hIdxE : ∀ m, hIdx (tP j) k m = 2 * k + 1 - m := fun m => by simp [hIdx, W1T]
  have hD : 2 * ((tP j).length : ℤ) + 1 = 2 * (j : ℤ) + 3 := by simp [tP]; ring
  have hrelH := TileHalfTurnL.oHead_rel (wk2 (tP j) k) (tU j) Digit.three (by decide) hpreS 0
  -- the sites shared by the pieces
  have hq0 : (0 : GInt) ∈ placedSites (hStringAt (hWordOf (tU j) true) 0) := (LSidesOddH.bot_ends_even (tU j)).1
  have hpu : (parentsAt (tP j)).even = StandardClause.fracEven (tU j) :=
    (WeakStepAssembly.regsAt_parents (tP j)).2 (tU j) (by rw [regsT])
  have hqU : LSidesOddV.vU (tP j) ∈ placedSites (hStringAt (hWordOf (tU j) true) 0) := by
    simp only [LSidesOddV.vU, hpu]; exact (LSidesOddH.bot_ends_even (tU j)).2
  have hq11 : ((1 : ℤ), (1 : ℤ)) ∈ placedSites (hStringAt (hWordOf (tU j) true) 0) :=
    AltStdBottom.first_mem _ (hWordOf_head_last (tU j) true).1 _ (by decide)
  obtain ⟨hS0, -⟩ := hgood (tU j) hlU
  have hRE := (WeakStepAssembly.slice_respects D f (tU j) hS0).2
  have h00 : (0 : GInt) ∈ (f (tU j)).tEven.dom := side_mem_dom hRE .hPlus hq0
  have hUd : LSidesOddV.vU (tP j) ∈ (f (tU j)).tEven.dom := side_mem_dom hRE .hPlus hqU
  have hz02 : ((0 : ℤ), (2 : ℤ)) ∈ paperS.zeroO.dom := by show ((0 : ℤ), (2 : ℤ)) ∈ Standard.zeroTile; decide
  have hmemH : ∀ m ≤ 2 * k + 1, ∀ y ∈ placedSites (hStringAt (hWordOf (tU j) true) 0),
      y + qPos (tP j) m ∈ (stdPiece (f (tU j)).aEven (oHeadPos (wk2 (tP j) k) false (hIdx (tP j) k m))
        (oAffAt (wk2 (tP j) k) false (oHeadC (wk2 (tP j) k) false (hIdx (tP j) k m)))).placed :=
    fun m hm y hy => Finset.mem_image.2 ⟨y, (hd y hy).1, by simp only [stdPiece, (hhead m hm).1]⟩
  have hnoexc : ∀ (b : Bool) (i : ℕ), i < 2 * (k + 1) → i ≠ 0 → ∀ x, x ∉ EH b i :=
    fun b i hi hi0 x hx => hi0 (hEHp b i hi x hx).1
  -- the heads, joined along the bottom string
  have step : ∀ m < 2 * k + 1, MH (hIdx (tP j) k m) + 2 * (κp (k + 1 + 1 + hIdx (tP j) k m) - κm (k + 1 + 1 + hIdx (tP j) k m)) =
      MH (hIdx (tP j) k (m + 1)) + 2 * (κp (k + 1 + 1 + hIdx (tP j) k (m + 1)) - κm (k + 1 + 1 + hIdx (tP j) k (m + 1))) := by
    intro m hm
    have hi0 : hIdx (tP j) k m ≠ 0 := by rw [hIdxE]; omega
    have ex : LSidesOddV.vU (tP j) + qPos (tP j) m = 0 + qPos (tP j) (m + 1) := by
      rw [qT, qT]; push_cast; rw [add_smul, one_smul]; abel
    have g1 := gH _ (hhead m (by omega)).2 _ (hmemH m (by omega) _ hqU) (hnoexc false _ (hhead m (by omega)).2 hi0 _)
      (hnoexc true _ (hhead m (by omega)).2 hi0 _)
    rw [ex] at g1
    by_cases hi1 : hIdx (tP j) k (m + 1) = 0
    · have hm1 : m + 1 = 2 * k + 1 := by rw [hIdxE] at hi1; omega
      have hp0 : oHeadPos (wk2 (tP j) k) false 0 = qPos (tP j) (m + 1) := by rw [← hi1]; exact (hhead (m + 1) (by omega)).1
      have g2 := gH _ (hhead (m + 1) (by omega)).2 _ (hmemH (m + 1) (by omega) _ hq0)
        (fun hx => by
          rw [hi1] at hx
          have := (hEHp false 0 (by omega) _ hx).2.1
          rw [hp0, zero_add, sub_self, hD] at this
          simp [paperStairAltA] at this; omega)
        (fun hx => by
          rw [hi1] at hx
          have := (hEHp true 0 (by omega) _ hx).2.1
          have e : cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - (0 + qPos (tP j) (m + 1)) -
              oHeadPos (wk2 (tP j) k) true 0 = altD (tU j) false := by
            rw [TileHalfTurnAlt.flip_off hrelH, hp0]; abel
          rw [e, altD_triple, hD] at this
          simp [paperStairAltA] at this; omega)
      linarith [g1.2, g2.2]
    · have g2 := gH _ (hhead (m + 1) (by omega)).2 _ (hmemH (m + 1) (by omega) _ hq0)
        (hnoexc false _ (hhead (m + 1) (by omega)).2 hi1 _) (hnoexc true _ (hhead (m + 1) (by omega)).2 hi1 _)
      linarith [g1.2, g2.2]
  obtain ⟨K', hK'⟩ : ∃ K' : ℕ → ℤ, ∀ m, K' m =
      MH (hIdx (tP j) k m) + 2 * (κp (k + 1 + 1 + hIdx (tP j) k m) - κm (k + 1 + 1 + hIdx (tP j) k m)) := ⟨_, fun m => rfl⟩
  have hchain : ∀ n, n ≤ 2 * k + 1 → K' (2 * k + 1 - n) = K' (2 * k + 1) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [hK', step (2 * k + 1 - (n + 1)) (by omega), ← hK', show 2 * k + 1 - (n + 1) + 1 = 2 * k + 1 - n by omega]
      exact ih (by omega)
  have hall : ∀ m ≤ 2 * k + 1, K' m = K' (2 * k + 1) := by
    intro m hm
    have := hchain (2 * k + 1 - m) (by omega)
    rwa [show 2 * k + 1 - (2 * k + 1 - m) = m by omega] at this
  -- the first head and the last stem
  have hi0 : hIdx (tP j) k (2 * k + 1) = 0 := by rw [hIdxE]; omega
  have hp0 : oHeadPos (wk2 (tP j) k) false 0 = qPos (tP j) (2 * k + 1) := by
    rw [← hi0]; exact (hhead (2 * k + 1) le_rfl).1
  have hK0S : K' (2 * k + 1) = MS + 2 * (κp k - κm k) := by
    have g1 := gH _ (hhead (2 * k + 1) le_rfl).2 _ (hmemH (2 * k + 1) le_rfl _ hq11)
      (fun hx => by
        rw [hi0] at hx
        have := (hEHp false 0 (by omega) _ hx).2.1
        rw [hp0, add_sub_cancel_right, hD] at this
        simp [paperStairAltA] at this)
      (fun hx => by
        rw [hi0] at hx
        have := (hEHp true 0 (by omega) _ hx).2.1
        have e : cOdd ((parentsAt (wk2 (tP j) k)).current .odd) - (((1 : ℤ), (1 : ℤ)) + qPos (tP j) (2 * k + 1)) -
            oHeadPos (wk2 (tP j) k) true 0 = altD (tU j) false - ((1 : ℤ), (1 : ℤ)) := by
          rw [TileHalfTurnAlt.flip_off hrelH, hp0]; abel
        rw [e, altD_triple, hD] at this
        simp [paperStairAltA] at this; omega)
    have hx0 : ((1 : ℤ), (1 : ℤ)) + qPos (tP j) (2 * k + 1) ∈ (stdPiece (f (tU j)).tEven (oStemPos (wk2 (tP j) k) false k)
        (oAffAt (wk2 (tP j) k) false (oStemC (wk2 (tP j) k) false k))).placed :=
      Finset.mem_image.2 ⟨0, h00, by simp only [stdPiece, hstemP, zero_add]⟩
    have g2 := gS _ hx0
    rw [hK']
    linarith [g1.2, g2.2]
  -- the last stem and the bridge
  have hSB : MS + 2 * (κp k - κm k) = MB + 2 * (κp (k + 1) - κm (k + 1)) := by
    have hxb : ((0 : ℤ), (2 : ℤ)) + (oBridgePos (wk2 (tP j) k) false + LCorrections.oddBridgeShift true false false) ∈
        (stdPiece paperS.zeroO (oBridgePos (wk2 (tP j) k) false + LCorrections.oddBridgeShift true false false)
          (oAffAt (wk2 (tP j) k) false (oBridgeC (wk2 (tP j) k) false))).placed :=
      Finset.mem_image.2 ⟨_, hz02, rfl⟩
    have hxs : ((0 : ℤ), (2 : ℤ)) + (oBridgePos (wk2 (tP j) k) false + LCorrections.oddBridgeShift true false false) ∈
        (stdPiece (f (tU j)).tEven (oStemPos (wk2 (tP j) k) false k)
          (oAffAt (wk2 (tP j) k) false (oStemC (wk2 (tP j) k) false k))).placed := by
      rw [hbrS]; exact Finset.mem_image.2 ⟨_, hUd, rfl⟩
    have g1 := gS _ hxs
    have g2 := gB _ hxb
    linarith [g1.2, g2.2]
  refine ⟨MS + 2 * (κp k - κm k), fun z hz => ?_⟩
  rcases hcov z hz with ⟨m, hm, hzm⟩ | hzb
  · by_cases hzs : z ∈ (stdPiece (f (tU j)).tEven (oStemPos (wk2 (tP j) k) false k)
        (oAffAt (wk2 (tP j) k) false (oStemC (wk2 (tP j) k) false k))).placed
    · exact gS z hzs
    · have hzh := hmemH m hm _ hzm
      rw [sub_add_cancel] at hzh
      have g := gH' _ (hhead m hm).2 z hzh hzs
      have e := hK' m
      rw [hall m hm, hK0S] at e
      exact ⟨g.1, by linarith [g.2]⟩
  · have hzB : z ∈ (stdPiece paperS.zeroO (oBridgePos (wk2 (tP j) k) false + LCorrections.oddBridgeShift true false false)
        (oAffAt (wk2 (tP j) k) false (oBridgeC (wk2 (tP j) k) false))).placed :=
      Finset.mem_image.2 ⟨z - tripleBr j k, hzb, sub_add_cancel _ _⟩
    have g := gB z hzB
    exact ⟨g.1, by linarith [g.2, hSB]⟩

/-- The tile odometer of the odd child of `3^{j+1} 2^k` is normalised with slope `0`. -/
theorem tod_slope_triple (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (j k : ℕ)
    (hgood : GoodBelow D f (wk2 (tP j) k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk2 (tP j) k)) (wk2 (tP j) k) wo we wao wae tod tev aod aev)
    (hb0 : k = 0 → ∃ E, SurgicalWeak.PaperBaseCond (tP j) tod E) : JointRot.SlopeZero tod := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨hn, -, -⟩ := LSidesOddHT.nestedHT D hS hlS f j 0 tod hgood hb0 (fun h => absurd h (lt_irrefl 0))
    obtain ⟨b, hb⟩ := hn 0 (by omega)
    have hlU : (tU j).length < (wk2 (tP j) 0).length := by simp [wk2]
    obtain ⟨β, hβ⟩ := (TileHalfTurnInput.slopes_below D hS hA f _ hgood (tU j) hlU).2.1
    refine ⟨β + b, fun x hx => ?_⟩
    have hxB := AltStdBottom.first_mem _ (hWordOf_head_last (tU j) true).1 x hx
    obtain ⟨hm, hv⟩ := hb x hxB
    rw [qT] at hm hv
    simp only [Nat.cast_zero, zero_smul, add_zero, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul] at hm hv
    obtain ⟨-, hn'⟩ := hβ x hx
    refine ⟨hm, ?_⟩
    simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, sub_zero] at hn' ⊢
    rw [hv]
    linarith
  · exact LSidesOddV.tod_slope_zero D hS hA f _ (notBaseT j k hk) hgood tod (hT.2.1 (notBaseT j k hk)).1

/-- **The top side of the elongated `+` odd L-correction at `3^{j+1} 2^k`**, both parts of `LSidesAgree` for the top string,
from the bottom side of the `-` correction by the half-turn of the child. -/
theorem oddL_hor_plus_T (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (j k : ℕ)
    (hgood : GoodBelow D f (wk2 (tP j) k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk2 (tP j) k)) (wk2 (tP j) k) wo we wao wae tod tev aod aev)
    (hTP : TileProps (wk2 (tP j) k) tod tev aod aev)
    (hb0 : k = 0 → ∃ E, SurgicalWeak.PaperBaseCond (tP j) tod E) (κp κm : ℕ → ℤ)
    (hagp : PiecesAgree (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp)
    (hagm : PiecesAgree (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κm) :
    RespectsTiles (sideOrient .hMinus).1 (sideOrient .hMinus).2
        (sideString (hWordOf (wk2 (tP j) k) false) (vWordOf (wk2 (tP j) k) false) 0 .hMinus)
        (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).val ∧
      ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk2 (tP j) k) false) (vWordOf (wk2 (tP j) k) false) 0 .hMinus),
        x ∈ (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).dom ∧ x ∈ tod.dom ∧
          (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) true true) κp).val x = tod.val x + c := by
  obtain ⟨c0, hc0⟩ := LSidesOddHT.oddL_hor_minus_T D hS hA hAB hAnc hlS f j k hgood wo we wao wae tod tev aod aev hT hb0
    κm hagm
  have hX := oddL_LHT_triple D hS hA hAB hAnc hlS f j k hgood wo we wao wae tod tev aod aev hT hb0 κm κp hagm hagp
  have hsz := tod_slope_triple D hS hA hlS f j k hgood wo we wao wae tod tev aod aev hT hb0
  have hHt := TileHalfTurnStd.raw_of_tileHalfTurn tod _ _ _ hTP.2.2.1 hsz
  obtain ⟨c, hc⟩ := top_of_bottom_on _ _ tod _ _
    {x | x ∈ placedSites (sideString (hWordOf (wk2 (tP j) k) false) (vWordOf (wk2 (tP j) k) false) 0 .hMinus)}
    {x | x ∈ placedSites (sideString (hWordOf (wk2 (tP j) k) false) (vWordOf (wk2 (tP j) k) false) 0 .hPlus)}
    (fun x => LSidesOddH.top_iff_bottom_odd (wk2 (tP j) k) x) ⟨c0, hc0⟩ hX hHt
  obtain ⟨-, -, -, -, hRA, -⟩ := hT
  exact ⟨LSidesEven.respectsTiles_add_const _ _ _ _ _ c hRA.2.2.1 (fun x hx => (hc x hx).2.2), c, hc⟩

end FLatticePaper.Tiles.LSidesOddHTP
