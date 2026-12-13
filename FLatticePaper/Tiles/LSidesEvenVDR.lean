import FLatticePaper.Tiles.LSidesEvenVD

/-! # The right side of the elongated `-` even L-correction in the double case `2^{j+1} 3^k`

The right string of the even child is the half-turn of its left string about `C = v_1 + v_2 + 1 - i`. On the pieces of the `+`
L-correction that carry the left string, the half-turn of the child sends each piece onto one piece of the `-` correction: a head
onto the head of the same index (`TileHalfTurnL.eHead_rel`; its exceptional points never meet the image of the left string, since
the stair `A` of the first head is symmetric about the centre `altD` of the alternate tile of `2^j`), the last stem onto the last
stem (`eStem_rel`), and the bridge `T_{1/1}` onto the copy `(1, 1) - T_{1/1}` inside the enlarged piece `T^d_{1/1}` of the `-`
correction (`eBridge_rel`, with the centre `(2, 2)` of the even register `1/1`), where the enlarged odometer is `o_{1/1}`. The
heads, the last stem and the bridge are joined as on the left side, so the glued `-` correction is the half-turn of the glued `+`
correction on the left string, up to one constant; with the left side and the half-turn of the tile odometer this gives the right
side. -/

namespace FLatticePaper.Tiles.LSidesEvenVDR

open FLatticePaper.Farey
open FLatticePaper.Construction (texV1Odd texV1Even texV2 paperNearStairAltA)
open FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (PiecesAgree gluedOdo pieceVal)
open FLatticePaper.Tiles.JointInduction (GoodBelow regsAt_lt)
open FLatticePaper.Tiles.WeakStepPaper (paperS)
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.LSidesOddV (PlacedEqA side_mem_dom)
open FLatticePaper.Tiles.LSidesEvenK (wk wk_trailing)
open FLatticePaper.Tiles.LSidesEvenV (ePos eAffB eB eV)
open FLatticePaper.Tiles.LSidesEvenVD (dP dU dU_base dP_base dP_snoc)
open FLatticePaper.Tiles.TileHalfTurnStd (RawHT cEven cOdd)

/-! ### The pieces of the even L-correction -/

theorem evenL_head_mem (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer) (u : Word) (b elong : Bool)
    (i : ℕ) (hi : i < 2 * (trailingCount Digit.three u + 1) - (if elong then 0 else 1)) :
    (⟨regOdo S aO aE (regsAt (stripTrailing Digit.three u)).1 true, ConnectedAltL.eHeadPos u b i,
      TileHalfTurnL.eAffAt u b (TileHalfTurnL.eHeadC u b i),
      if (!(stripTrailing Digit.three u).isEmpty && (stripTrailing Digit.three u).all (fun d => decide (d = Digit.two))) &&
          i == 0 then
        {x | x - ConnectedAltL.eHeadPos u b 0 + ((0 : ℤ), (1 : ℤ)) ∈
            paperNearStairAltA (2 * ((stripTrailing Digit.three u).length : ℤ) + 1) ∧
          x ∈ (regOdo S pO pE (regsAt (stripTrailing Digit.three u)).1 true).dom.image
            (· + ConnectedAltL.eStemPos u b (trailingCount Digit.three u))} else ∅⟩ : Piece) ∈
      evenLPieces S pO pE aO aE u b elong := by
  unfold evenLPieces
  exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

theorem evenL_stem_mem (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer) (u : Word) (b elong : Bool)
    (m : ℕ) (hm : m ≤ trailingCount Digit.three u) :
    stdPiece (regOdo S pO pE (regsAt (stripTrailing Digit.three u)).1 true) (ConnectedAltL.eStemPos u b m)
      (TileHalfTurnL.eAffAt u b (TileHalfTurnL.eStemC u b m)) ∈ evenLPieces S pO pE aO aE u b elong := by
  unfold evenLPieces
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.2 ⟨m, List.mem_range.2 (by omega), rfl⟩)))

theorem evenL_bridge_memD (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer) (u : Word) (elong : Bool) :
    stdPiece (regOdo S pO pE (regsAt (stripTrailing Digit.three u)).2 false) (TileHalfTurnL.eBridgePos u true)
      (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eBridgeC u true)) ∈ evenLPieces S pO pE aO aE u true elong := by
  simp only [evenLPieces, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))

theorem evenL_enl_memD (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer) (u : Word) (elong : Bool)
    (hd : (!(stripTrailing Digit.three u).isEmpty &&
      (stripTrailing Digit.three u).all (fun d => decide (d = Digit.two))) = true) :
    stdPiece enlOdo (TileHalfTurnL.eBridgePos u false + ((1 : ℤ), (1 : ℤ)))
      (TileHalfTurnL.eAffAt u false (TileHalfTurnL.eBridgeC u false)) ∈ evenLPieces S pO pE aO aE u false elong := by
  simp only [evenLPieces, hd, ↓reduceIte]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

/-! ### `T_{1/1}` inside the enlarged tile -/

theorem one_sub_enl (t : Site) (ht : t ∈ paperS.oneO.dom) : t ∈ enlOdo.dom ∧ enlOdo.val t = paperS.oneO.val t := by
  change t ∈ Standard.oneTile at ht
  simp only [Standard.oneTile, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> decide

theorem raw_one : RawHT paperS.oneO ((1 : ℤ), (1 : ℤ)) ((1 : ℤ), (-1 : ℤ)) := by
  intro z hz
  change z ∈ Standard.oneTile at hz
  simp only [Standard.oneTile, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> decide

/-! ### The stair of the first head is symmetric about the alternate centre -/

theorem altD_twos (j : ℕ) : altD (dU j) true = ((2 * (j : ℤ) + 3), (6 * (j : ℤ) + 5)) := by
  have hW := AltStdLeft.w1Odd_base (dU j) (dU_base j)
  simp only [altD, hW, vP1, vP2, vQ1, vQ2, parentsAt_replicate_two]
  ext <;> simp [texV1Odd, texV1Even, texV2] <;> ring

theorem nearStair_symm (d : ℤ) (x : Site) (h : (d, 3 * d - 4) - x + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA d) :
    x + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA d := by
  simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub] at h ⊢
  omega

/-! ### Pairs of pieces under the half-turn -/

theorem pair_val (ps qs : List Piece) (κp κm : ℕ → ℤ) (hagp : PiecesAgree ps κp) (hagm : PiecesAgree qs κm) (ip iq : ℕ)
    (P Q : Piece) (hP : ps[ip]? = some P) (hQ : qs[iq]? = some Q) (D E : Site) (M : ℤ) (y : Site) (hy : y ∈ P.placed)
    (hye : y ∉ P.exc) (hq : D - y ∈ Q.placed) (hqe : D - y ∉ Q.exc)
    (hrel : 2 * (pieceVal Q (D - y) - pieceVal P y) = dotS (-(2 : ℤ) • E) y + M) :
    D - y ∈ (gluedOdo qs κm).dom ∧
      2 * ((gluedOdo qs κm).val (D - y) - (gluedOdo ps κp).val y) = dotS (-(2 : ℤ) • E) y + (M + 2 * (κm iq - κp ip)) := by
  refine ⟨LSidesEven.mem_pieceUnion_of hQ hq, ?_⟩
  rw [LSidesEven.glued_val _ κp hagp _ _ hP _ hy hye, LSidesEven.glued_val _ κm hagm _ _ hQ _ hq hqe]
  linarith

/-- `LSidesEvenK.top_of_bottom` with the half-turn of the L-corrections needed on the bottom set only. -/
theorem top_of_bottom_on (Lp Lm T : PartialOdometer) (D a : Site) (Top Bot : Set Site) (hTB : ∀ x, x ∈ Top ↔ D - x ∈ Bot)
    (hbot : ∃ c : ℤ, ∀ z ∈ Bot, z ∈ Lp.dom ∧ z ∈ T.dom ∧ Lp.val z = T.val z + c)
    (hX : ∃ K : ℤ, ∀ z ∈ Bot, D - z ∈ Lm.dom ∧ 2 * (Lm.val (D - z) - Lp.val z) = dotS (-(2 : ℤ) • a) z + K)
    (hT : ∀ y ∈ T.dom, D - y ∈ T.dom ∧ 2 * (T.val (D - y) - T.val y) = dotS a D - 2 * dotS a y) :
    ∃ c : ℤ, ∀ x ∈ Top, x ∈ Lm.dom ∧ x ∈ T.dom ∧ Lm.val x = T.val x + c := by
  obtain ⟨c0, hc0⟩ := hbot
  obtain ⟨K, hK⟩ := hX
  have key : ∀ x ∈ Top, x ∈ Lm.dom ∧ x ∈ T.dom ∧ 2 * (Lm.val x - T.val x) = 2 * c0 + K - dotS a D := by
    intro x hx
    have hz := (hTB x).1 hx
    obtain ⟨-, hzT, hv⟩ := hc0 _ hz
    obtain ⟨m1, e1⟩ := hK _ hz
    obtain ⟨m2, e2⟩ := hT _ hzT
    rw [sub_sub_cancel] at m1 m2 e1 e2
    refine ⟨m1, m2, ?_⟩
    simp only [dotS, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub] at e1 e2 ⊢
    linarith
  by_cases hne : ∃ x0, x0 ∈ Top
  · obtain ⟨x0, hx0⟩ := hne
    refine ⟨Lm.val x0 - T.val x0, fun x hx => ?_⟩
    obtain ⟨m1, m2, e⟩ := key x hx
    obtain ⟨-, -, e0⟩ := key x0 hx0
    exact ⟨m1, m2, by linarith⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩

/-! ### The positions of the last stem and the bridge of the `+` correction -/

theorem stemK_pos (j k : ℕ) :
    ConnectedAltL.eStemPos (wk (dP j) k) true k = ((1 : ℤ), (1 : ℤ)) ∧
      TileHalfTurnL.eAffAt (wk (dP j) k) true (TileHalfTurnL.eStemC (wk (dP j) k) true k) = 0 ∧
      TileHalfTurnL.eBridgePos (wk (dP j) k) true = 0 ∧
      TileHalfTurnL.eAffAt (wk (dP j) k) true (TileHalfTurnL.eBridgeC (wk (dP j) k) true) = 0 := by
  have h0 := LSidesEvenK.twos_trailing j
  have hb : W1Odd (dP j) = false := (LSidesEvenK.twos_facts j).2.1
  obtain ⟨ht, hs⟩ := wk_trailing (dP j) h0 k
  have hW : W1Odd (wk (dP j) k) = false := by rw [(LSidesEvenK.wk_regs (dP j) k).2.1, hb]
  have e1 := LSidesEvenV.lv_p1DPlus (dP j) h0 k
  have e2 := LSidesEvenV.lv_aDPlus (dP j) h0 k
  simp only [hb, Bool.false_eq_true, if_false] at e1
  simp only [ConnectedAltL.eStemPos, TileHalfTurnL.eAffAt, TileHalfTurnL.eStemC, TileHalfTurnL.eBridgePos,
    TileHalfTurnL.eBridgeC, evenLInitOff, evenLInitAff, if_true, e1, e2, hs, ht, hW, evenKCoeff, altOff, altAff,
    LSidesEvenV.eU, LSidesEvenV.eA, vP1, vP2, vQ1, vQ2, parentsAt_replicate_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [SurgicalAlt.coeffOff, SurgicalAlt.coeffAffine, texV1Odd, texV1Even, texV2]

/-! ### The half-turn of the glued corrections on the left string -/

/-- **The glued `-` correction is the half-turn of the glued `+` correction on the left string**, up to one constant, in the
double case. -/
theorem evenL_LHT_double (hBL : LSidesBaseFacts.BaseAltLeftInput) (hDL : LSidesBaseFacts.DoubleLeftBaseInput)
    (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (j k : ℕ)
    (hgood : GoodBelow D f (wk (dP j) k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hW : WeakPart D (below f (wk (dP j) k)) (wk (dP j) k) wo we)
    (hT : TilePart D (below f (wk (dP j) k)) (wk (dP j) k) wo we wao wae tod tev aod aev) (κp κm : ℕ → ℤ)
    (hagp : PiecesAgree (LStepAssembly.evenPs D f (wk (dP j) k) true true) κp)
    (hagm : PiecesAgree (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm) :
    ∃ K : ℤ, ∀ z ∈ placedSites (sideString (hWordOf (wk (dP j) k) true) (vWordOf (wk (dP j) k) true) 0 .vMinus),
      cEven ((parentsAt (wk (dP j) k)).current .even) - z ∈
          (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm).dom ∧
        2 * ((gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm).val
              (cEven ((parentsAt (wk (dP j) k)).current .even) - z) -
            (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κp).val z) =
          dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (wk (dP j) k)).current .even)) z + K := by
  obtain ⟨hregP, hb, hvq⟩ := LSidesEvenK.twos_facts j
  have h0 := LSidesEvenK.twos_trailing j
  obtain ⟨ht, hs⟩ := wk_trailing (dP j) h0 k
  have hdd : (!(dP j).isEmpty && (dP j).all (fun d => decide (d = Digit.two))) = true := by simp
  have hd : (!(stripTrailing Digit.three (wk (dP j) k)).isEmpty &&
      (stripTrailing Digit.three (wk (dP j) k)).all (fun d => decide (d = Digit.two))) = true := by rw [hs, hdd]
  have hpreS : stripTrailing Digit.three (wk (dP j) k) = dU j ++ [Digit.two] := by rw [hs, dP_snoc]
  -- the nested copies on the left string
  have hb0 : k = 0 → ∃ O, SurgicalWeak.PaperBaseCond (dP j) O tev := by
    rintro rfl
    have hw0 : wk (dP j) 0 = dP j := by simp [wk]
    have hbase : IsBase (wk (dP j) 0) := by rw [hw0]; exact dP_base j
    obtain ⟨-, -, hWb, -⟩ := hW
    have hBC : SurgicalWeak.PaperBaseCond (dP j) wo we := by
      have := hWb hbase; rw [hS, hw0] at this; exact this
    obtain ⟨-, htev, -, -⟩ := hT.1 hbase
    exact ⟨wo, by rw [htev]; exact hBC⟩
  have hR : 0 < k → RespectsPieces tev (tileEvenPieces D.S (fun u => (below f (wk (dP j) k) u).tOdd)
      (fun u => (below f (wk (dP j) k) u).tEven) (fun u => (below f (wk (dP j) k) u).lOdd) (wk (dP j) k)) :=
    fun hk => (hT.2.1 (LSidesEvenVD.notBaseD j k hk)).2.1
  obtain ⟨-, -, hcov, -, -, -⟩ := LSidesEvenVD.nestedVD D hS hlS hDL f j k tev hgood hb0 hR
  have hl1 : (dU j).length < (wk (dP j) k).length := by simp [wk]; omega
  have hb1 : below f (wk (dP j) k) (dU j) = f (dU j) := by simp only [below, if_pos hl1]
  obtain ⟨dA, hdA⟩ := LSidesEvenVAll.alt_std_left_all hBL D hS hA hAB hAnc hlS f _ hgood (dU j) hl1
  have hWU := AltStdLeft.w1Odd_base (dU j) (dU_base j)
  have hS0 : SurgicalAlt.altOffsetS (dU j) = 0 := by
    simp [SurgicalAlt.altOffsetS, show (phase (dU j) == 1) = false from hWU]
  simp only [hS0, add_zero] at hdA
  have hns := (hDL (j + 1) (by omega)).1
  simp only [Nat.add_sub_cancel] at hns
  -- the half-turns of the registers
  have hr1 : (regsAt (stripTrailing Digit.three (wk (dP j) k))).1 = some (dU j) := by rw [hs, hregP]
  have hHd : RawHT (f (dU j)).aOdd (altD (dU j) true) (altE (dU j)) :=
    (TileHalfTurnInput.raw_below D hS hA f _ hgood (dU j) hl1).2.2.1
  have hSt : RawHT (f (dU j)).tOdd (cOdd (parentsAt (stripTrailing Digit.three (wk (dP j) k))).odd)
      (TileHalfTurnStd.aF (parentsAt (stripTrailing Digit.three (wk (dP j) k))).odd) :=
    TileHalfTurnInput.raw_reg_odd D hS hA f _ hgood _ (dU j) hr1 hl1
  obtain ⟨pS, aS, pB, aB⟩ := stemK_pos j k
  -- the heads, as pairs
  have hpos : ∀ m ≤ 2 * k + 1, ConnectedAltL.eHeadPos (wk (dP j) k) true m = ePos (dP j) m := by
    intro m hm
    have e1 := (LSidesEvenV.ehead_at (dP j) (dU j) Digit.two (by decide) (dP_snoc j) h0 k m hm).1
    simpa [LSidesEvenV.eIdx, hb, hS0] using e1
  have hHP : ∀ m ≤ 2 * k + 1, ∃ i : ℕ, (LStepAssembly.evenPs D f (wk (dP j) k) true true)[i]? =
      some (⟨(f (dU j)).aOdd, ConnectedAltL.eHeadPos (wk (dP j) k) true m,
        TileHalfTurnL.eAffAt (wk (dP j) k) true (TileHalfTurnL.eHeadC (wk (dP j) k) true m),
        if m == 0 then {x | x - ConnectedAltL.eHeadPos (wk (dP j) k) true 0 + ((0 : ℤ), (1 : ℤ)) ∈
            paperNearStairAltA (2 * ((dP j).length : ℤ) + 1) ∧
          x ∈ (f (dU j)).tOdd.dom.image (· + ConnectedAltL.eStemPos (wk (dP j) k) true k)} else ∅⟩ : Piece) := by
    intro m hm
    have hmem := evenL_head_mem D.S (fun u => (below f (wk (dP j) k) u).tOdd)
      (fun u => (below f (wk (dP j) k) u).tEven) (fun u => (below f (wk (dP j) k) u).aOdd)
      (fun u => (below f (wk (dP j) k) u).aEven) (wk (dP j) k) true true m (by rw [ht]; simp; omega)
    simp only [hs, ht, hregP, hdd, Bool.true_and, regOdo, hb1] at hmem
    exact List.mem_iff_getElem?.1 hmem
  have hHQ : ∀ m ≤ 2 * k + 1, ∃ i : ℕ, (LStepAssembly.evenPs D f (wk (dP j) k) false true)[i]? =
      some (⟨(f (dU j)).aOdd, ConnectedAltL.eHeadPos (wk (dP j) k) false m,
        TileHalfTurnL.eAffAt (wk (dP j) k) false (TileHalfTurnL.eHeadC (wk (dP j) k) false m),
        if m == 0 then {x | x - ConnectedAltL.eHeadPos (wk (dP j) k) false 0 + ((0 : ℤ), (1 : ℤ)) ∈
            paperNearStairAltA (2 * ((dP j).length : ℤ) + 1) ∧
          x ∈ (f (dU j)).tOdd.dom.image (· + ConnectedAltL.eStemPos (wk (dP j) k) false k)} else ∅⟩ : Piece) := by
    intro m hm
    have hmem := evenL_head_mem D.S (fun u => (below f (wk (dP j) k) u).tOdd)
      (fun u => (below f (wk (dP j) k) u).tEven) (fun u => (below f (wk (dP j) k) u).aOdd)
      (fun u => (below f (wk (dP j) k) u).aEven) (wk (dP j) k) false true m (by rw [ht]; simp; omega)
    simp only [hs, ht, hregP, hdd, Bool.true_and, regOdo, hb1] at hmem
    exact List.mem_iff_getElem?.1 hmem
  choose! ipH hipH using hHP
  choose! iqH hiqH using hHQ
  have hMH : ∀ m, ∃ M : ℤ, ∀ y ∈ (stdPiece (f (dU j)).aOdd (ConnectedAltL.eHeadPos (wk (dP j) k) true m)
      (TileHalfTurnL.eAffAt (wk (dP j) k) true (TileHalfTurnL.eHeadC (wk (dP j) k) true m))).placed,
      y ∉ (stdPiece (f (dU j)).aOdd (ConnectedAltL.eHeadPos (wk (dP j) k) true m)
        (TileHalfTurnL.eAffAt (wk (dP j) k) true (TileHalfTurnL.eHeadC (wk (dP j) k) true m))).exc →
      cEven ((parentsAt (wk (dP j) k)).current .even) - y ∈ (stdPiece (f (dU j)).aOdd
        (ConnectedAltL.eHeadPos (wk (dP j) k) false m)
        (TileHalfTurnL.eAffAt (wk (dP j) k) false (TileHalfTurnL.eHeadC (wk (dP j) k) false m))).placed ∧
      cEven ((parentsAt (wk (dP j) k)).current .even) - y ∉ (stdPiece (f (dU j)).aOdd
        (ConnectedAltL.eHeadPos (wk (dP j) k) false m)
        (TileHalfTurnL.eAffAt (wk (dP j) k) false (TileHalfTurnL.eHeadC (wk (dP j) k) false m))).exc ∧
      2 * (pieceVal (stdPiece (f (dU j)).aOdd (ConnectedAltL.eHeadPos (wk (dP j) k) false m)
          (TileHalfTurnL.eAffAt (wk (dP j) k) false (TileHalfTurnL.eHeadC (wk (dP j) k) false m)))
          (cEven ((parentsAt (wk (dP j) k)).current .even) - y) -
        pieceVal (stdPiece (f (dU j)).aOdd (ConnectedAltL.eHeadPos (wk (dP j) k) true m)
          (TileHalfTurnL.eAffAt (wk (dP j) k) true (TileHalfTurnL.eHeadC (wk (dP j) k) true m))) y) =
        dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (wk (dP j) k)).current .even)) y + M := fun m =>
    TileHalfTurnGlue.std_pair _ _ _ hHd _ _ _ _ _ _ (TileHalfTurnL.eHead_rel _ (dU j) Digit.two (by decide) hpreS m)
      (TileHalfTurnL.eHeadAff_rel _ (dU j) Digit.two (by decide) hpreS m)
  choose MH hMH using hMH
  have gh : ∀ m ≤ 2 * k + 1, ∀ y ∈ placedSites (vRevStringAt (vWordOf (dU j) false).reverse 0),
      cEven ((parentsAt (wk (dP j) k)).current .even) - (y + ePos (dP j) m) ∈
          (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm).dom ∧
        2 * ((gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm).val
              (cEven ((parentsAt (wk (dP j) k)).current .even) - (y + ePos (dP j) m)) -
            (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κp).val (y + ePos (dP j) m)) =
          dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (wk (dP j) k)).current .even)) (y + ePos (dP j) m) +
            (MH m + 2 * (κm (iqH m) - κp (ipH m))) := by
    intro m hm y hy
    obtain ⟨hya, -, -⟩ := hdA y hy
    have hy' : y + ePos (dP j) m ∈ (stdPiece (f (dU j)).aOdd (ConnectedAltL.eHeadPos (wk (dP j) k) true m)
        (TileHalfTurnL.eAffAt (wk (dP j) k) true (TileHalfTurnL.eHeadC (wk (dP j) k) true m))).placed :=
      Finset.mem_image.2 ⟨y, hya, by simp only [stdPiece, hpos m hm]⟩
    obtain ⟨hq, -, hrel⟩ := hMH m _ hy' (by simp [stdPiece])
    refine pair_val _ _ κp κm hagp hagm _ _ _ _ (hipH m hm) (hiqH m hm) _ _ _ _ hy' ?_ hq ?_ hrel
    · intro hx
      rcases m with _ | m
      · simp only [beq_self_eq_true, if_true, Set.mem_setOf_eq, hpos 0 (by omega), add_sub_cancel_right] at hx
        exact hns y hy (by simpa using hx.1)
      · simp at hx
    · intro hx
      rcases m with _ | m
      · simp only [beq_self_eq_true, if_true, Set.mem_setOf_eq] at hx
        have e := TileHalfTurnL.eHead_rel (wk (dP j) k) (dU j) Digit.two (by decide) hpreS 0
        rw [e, hpos 0 (by omega)] at hx
        have hx1 := hx.1
        have ex : cEven ((parentsAt (wk (dP j) k)).current .even) - (y + ePos (dP j) 0) -
            (cEven ((parentsAt (wk (dP j) k)).current .even) - altD (dU j) true - ePos (dP j) 0) =
            altD (dU j) true - y := by abel
        rw [ex, altD_twos] at hx1
        refine hns y hy ?_
        have hlen : ((dP j).length : ℤ) = ((j + 1 : ℕ) : ℤ) := by simp [dP]
        rw [hlen] at hx1
        have e : ((2 * ((j + 1 : ℕ) : ℤ) + 1), 3 * (2 * ((j + 1 : ℕ) : ℤ) + 1) - 4) =
            ((2 * (j : ℤ) + 3), (6 * (j : ℤ) + 5)) := Prod.ext (by push_cast; ring) (by push_cast; ring)
        exact nearStair_symm _ y (by rw [e]; exact hx1)
      · simp at hx
  -- the last stem, as a pair
  have hz1 : D.S.oneO = paperS.oneO := by rw [hS]
  obtain ⟨ipS, hipS⟩ : ∃ i, (LStepAssembly.evenPs D f (wk (dP j) k) true true)[i]? =
      some (stdPiece (f (dU j)).tOdd (ConnectedAltL.eStemPos (wk (dP j) k) true k)
        (TileHalfTurnL.eAffAt (wk (dP j) k) true (TileHalfTurnL.eStemC (wk (dP j) k) true k))) := by
    have hmem := evenL_stem_mem D.S (fun u => (below f (wk (dP j) k) u).tOdd)
      (fun u => (below f (wk (dP j) k) u).tEven) (fun u => (below f (wk (dP j) k) u).aOdd)
      (fun u => (below f (wk (dP j) k) u).aEven) (wk (dP j) k) true true k (by rw [ht])
    simp only [hs, hregP, regOdo, hb1] at hmem
    exact List.mem_iff_getElem?.1 hmem
  obtain ⟨iqS, hiqS⟩ : ∃ i, (LStepAssembly.evenPs D f (wk (dP j) k) false true)[i]? =
      some (stdPiece (f (dU j)).tOdd (ConnectedAltL.eStemPos (wk (dP j) k) false k)
        (TileHalfTurnL.eAffAt (wk (dP j) k) false (TileHalfTurnL.eStemC (wk (dP j) k) false k))) := by
    have hmem := evenL_stem_mem D.S (fun u => (below f (wk (dP j) k) u).tOdd)
      (fun u => (below f (wk (dP j) k) u).tEven) (fun u => (below f (wk (dP j) k) u).aOdd)
      (fun u => (below f (wk (dP j) k) u).aEven) (wk (dP j) k) false true k (by rw [ht])
    simp only [hs, hregP, regOdo, hb1] at hmem
    exact List.mem_iff_getElem?.1 hmem
  obtain ⟨MS, hMS⟩ := TileHalfTurnGlue.std_pair _ _ _ hSt _ _ _ _ _ _ (TileHalfTurnL.eStem_rel (wk (dP j) k) k)
    (TileHalfTurnL.eStemAff_rel (wk (dP j) k) k)
  have gs : ∀ y ∈ (f (dU j)).tOdd.dom,
      cEven ((parentsAt (wk (dP j) k)).current .even) - (y + ((1 : ℤ), (1 : ℤ))) ∈
          (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm).dom ∧
        2 * ((gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm).val
              (cEven ((parentsAt (wk (dP j) k)).current .even) - (y + ((1 : ℤ), (1 : ℤ)))) -
            (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κp).val (y + ((1 : ℤ), (1 : ℤ)))) =
          dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (wk (dP j) k)).current .even)) (y + ((1 : ℤ), (1 : ℤ))) +
            (MS + 2 * (κm iqS - κp ipS)) := by
    intro y hy
    have hy' : y + ((1 : ℤ), (1 : ℤ)) ∈ (stdPiece (f (dU j)).tOdd (ConnectedAltL.eStemPos (wk (dP j) k) true k)
        (TileHalfTurnL.eAffAt (wk (dP j) k) true (TileHalfTurnL.eStemC (wk (dP j) k) true k))).placed :=
      Finset.mem_image.2 ⟨y, hy, by simp only [stdPiece, pS]⟩
    obtain ⟨hq, hqe, hrel⟩ := hMS _ hy' (by simp [stdPiece])
    exact pair_val _ _ κp κm hagp hagm _ _ _ _ hipS hiqS _ _ _ _ hy' (by simp [stdPiece]) hq hqe hrel
  -- the bridge, as a pair with the enlarged piece of the `-` correction
  obtain ⟨ipB, hipB⟩ : ∃ i, (LStepAssembly.evenPs D f (wk (dP j) k) true true)[i]? =
      some (stdPiece paperS.oneO (TileHalfTurnL.eBridgePos (wk (dP j) k) true)
        (TileHalfTurnL.eAffAt (wk (dP j) k) true (TileHalfTurnL.eBridgeC (wk (dP j) k) true))) := by
    have hmem := evenL_bridge_memD D.S (fun u => (below f (wk (dP j) k) u).tOdd)
      (fun u => (below f (wk (dP j) k) u).tEven) (fun u => (below f (wk (dP j) k) u).aOdd)
      (fun u => (below f (wk (dP j) k) u).aEven) (wk (dP j) k) true
    simp only [hs, hregP, regOdo] at hmem
    rw [hz1] at hmem
    exact List.mem_iff_getElem?.1 hmem
  obtain ⟨iqB, hiqB⟩ := List.mem_iff_getElem?.1 (evenL_enl_memD D.S (fun u => (below f (wk (dP j) k) u).tOdd)
      (fun u => (below f (wk (dP j) k) u).tEven) (fun u => (below f (wk (dP j) k) u).aOdd)
      (fun u => (below f (wk (dP j) k) u).aEven) (wk (dP j) k) true hd)
  have hoffB : TileHalfTurnL.eBridgePos (wk (dP j) k) false + ((1 : ℤ), (1 : ℤ)) =
      cEven ((parentsAt (wk (dP j) k)).current .even) - ((1 : ℤ), (1 : ℤ)) - TileHalfTurnL.eBridgePos (wk (dP j) k) true := by
    rw [TileHalfTurnL.eBridge_rel (wk (dP j) k), hs, parentsAt_replicate_two]
    ext <;> (simp [texV1Even, texV2]; try ring)
  have haffB : TileHalfTurnL.eAffAt (wk (dP j) k) true (TileHalfTurnL.eBridgeC (wk (dP j) k) true) +
      TileHalfTurnL.eAffAt (wk (dP j) k) false (TileHalfTurnL.eBridgeC (wk (dP j) k) false) =
      TileHalfTurnStd.aF ((parentsAt (wk (dP j) k)).current .even) - ((1 : ℤ), (-1 : ℤ)) := by
    rw [TileHalfTurnL.eBridgeAff_rel (wk (dP j) k), hs, parentsAt_replicate_two]
    rfl
  obtain ⟨MB, hMB⟩ := TileHalfTurnGlue.std_pair paperS.oneO _ _ raw_one _ _ _ _ _ _ hoffB haffB
  have gb : ∀ y ∈ paperS.oneO.dom,
      cEven ((parentsAt (wk (dP j) k)).current .even) - y ∈
          (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm).dom ∧
        2 * ((gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm).val
              (cEven ((parentsAt (wk (dP j) k)).current .even) - y) -
            (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κp).val y) =
          dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (wk (dP j) k)).current .even)) y +
            (MB + 2 * (κm iqB - κp ipB)) := by
    intro y hy
    have hy' : y ∈ (stdPiece paperS.oneO (TileHalfTurnL.eBridgePos (wk (dP j) k) true)
        (TileHalfTurnL.eAffAt (wk (dP j) k) true (TileHalfTurnL.eBridgeC (wk (dP j) k) true))).placed :=
      Finset.mem_image.2 ⟨y, hy, by simp only [stdPiece, pB, add_zero]⟩
    obtain ⟨hq, -, hrel⟩ := hMB _ hy' (by simp [stdPiece])
    obtain ⟨t, ht', hteq⟩ := Finset.mem_image.1 hq
    have hteq' : t + (TileHalfTurnL.eBridgePos (wk (dP j) k) false + ((1 : ℤ), (1 : ℤ))) =
        cEven ((parentsAt (wk (dP j) k)).current .even) - y := hteq
    obtain ⟨hte, htv⟩ := one_sub_enl t ht'
    have hq' : cEven ((parentsAt (wk (dP j) k)).current .even) - y ∈ (stdPiece enlOdo
        (TileHalfTurnL.eBridgePos (wk (dP j) k) false + ((1 : ℤ), (1 : ℤ)))
        (TileHalfTurnL.eAffAt (wk (dP j) k) false (TileHalfTurnL.eBridgeC (wk (dP j) k) false))).placed :=
      Finset.mem_image.2 ⟨t, hte, hteq'⟩
    have hval : pieceVal (stdPiece enlOdo (TileHalfTurnL.eBridgePos (wk (dP j) k) false + ((1 : ℤ), (1 : ℤ)))
          (TileHalfTurnL.eAffAt (wk (dP j) k) false (TileHalfTurnL.eBridgeC (wk (dP j) k) false)))
          (cEven ((parentsAt (wk (dP j) k)).current .even) - y) =
        pieceVal (stdPiece paperS.oneO (TileHalfTurnL.eBridgePos (wk (dP j) k) false + ((1 : ℤ), (1 : ℤ)))
          (TileHalfTurnL.eAffAt (wk (dP j) k) false (TileHalfTurnL.eBridgeC (wk (dP j) k) false)))
          (cEven ((parentsAt (wk (dP j) k)).current .even) - y) := by
      simp only [pieceVal, stdPiece]
      rw [← hteq', add_sub_cancel_right, htv]
    rw [← hval] at hrel
    exact pair_val _ _ κp κm hagp hagm _ _ _ _ hipB hiqB _ _ _ _ hy' (by simp [stdPiece]) hq' (by simp [stdPiece]) hrel
  -- the constants of the pairs agree
  have hpo : (parentsAt (dP j)).odd = StandardClause.fracOdd (dU j) :=
    (WeakStepAssembly.regsAt_parents (dP j)).1 (dU j) (by rw [hregP])
  obtain ⟨l0, lB⟩ := LSidesEvenV.left_ends_odd (dU j)
  have lB' : eB (dP j) + ((1 : ℤ), (0 : ℤ)) ∈ placedSites (vRevStringAt (vWordOf (dU j) false).reverse 0) := by
    simp only [eB, hpo]; exact lB
  obtain ⟨hS1, -⟩ := hgood (dU j) hl1
  have hR1 := (WeakStepAssembly.slice_respects D f (dU j) hS1).1
  have o00 : ((0 : ℤ), (0 : ℤ)) ∈ (f (dU j)).tOdd.dom :=
    side_mem_dom hR1 .vMinus (AltStdLeft.left_first (dU j) _ (by decide))
  have o01 : ((0 : ℤ), (1 : ℤ)) ∈ (f (dU j)).tOdd.dom :=
    side_mem_dom hR1 .vMinus (AltStdLeft.left_first (dU j) _ (by decide))
  have hone : ((1 : ℤ), (1 : ℤ)) ∈ (paperS.oneO).dom := by show ((1 : ℤ), (1 : ℤ)) ∈ Standard.oneTile; decide
  have hP0 : ePos (dP j) 0 = ((0 : ℤ), (2 : ℤ)) := by
    simp only [ePos, hb, Bool.false_eq_true, if_false, eV, parentsAt_replicate_two]; ext <;> simp [texV2]
  have step : ∀ m < 2 * k + 1, MH (m + 1) + 2 * (κm (iqH (m + 1)) - κp (ipH (m + 1))) =
      MH m + 2 * (κm (iqH m) - κp (ipH m)) := by
    intro m hm
    have g1 := gh m (by omega) _ lB'
    have g2 := gh (m + 1) (by omega) _ l0
    have ex : eB (dP j) + ((1 : ℤ), (0 : ℤ)) + ePos (dP j) m = ((1 : ℤ), (0 : ℤ)) + ePos (dP j) (m + 1) := by
      simp only [ePos]; push_cast; rw [add_smul, one_smul]; abel
    rw [ex] at g1
    linarith [g1.2, g2.2]
  have hall : ∀ m ≤ 2 * k + 1, MH m + 2 * (κm (iqH m) - κp (ipH m)) = MH 0 + 2 * (κm (iqH 0) - κp (ipH 0)) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih => rw [step m (by omega), ih (by omega)]
  have hKS : MH 0 + 2 * (κm (iqH 0) - κp (ipH 0)) = MS + 2 * (κm iqS - κp ipS) := by
    have g1 := gh 0 (by omega) _ l0
    have g2 := gs _ o01
    have e : ((1 : ℤ), (0 : ℤ)) + ePos (dP j) 0 = ((0 : ℤ), (1 : ℤ)) + ((1 : ℤ), (1 : ℤ)) := by
      rw [hP0]; ext <;> simp
    rw [e] at g1
    linarith [g1.2, g2.2]
  have hSB : MS + 2 * (κm iqS - κp ipS) = MB + 2 * (κm iqB - κp ipB) := by
    have g1 := gs _ o00
    have g2 := gb _ hone
    have e : ((0 : ℤ), (0 : ℤ)) + ((1 : ℤ), (1 : ℤ)) = ((1 : ℤ), (1 : ℤ)) := by ext <;> simp
    rw [e] at g1
    linarith [g1.2, g2.2]
  refine ⟨MH 0 + 2 * (κm (iqH 0) - κp (ipH 0)), fun z hz => ?_⟩
  rcases hcov z hz with ⟨m, hm, hzm⟩ | hzb
  · have g := gh m hm _ hzm
    rw [sub_add_cancel, hall m hm] at g
    exact g
  · have g := gb z hzb
    exact ⟨g.1, by linarith [g.2, hKS, hSB]⟩

/-- The tile odometer of the even child of `2^{j+1} 3^k` is normalised with slope `0`: it contains `o_{1/1}` at the origin. -/
theorem tev_slope_double (hDL : LSidesBaseFacts.DoubleLeftBaseInput) (D : JointData) (hS : D.S = paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (j k : ℕ)
    (hgood : GoodBelow D f (wk (dP j) k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hW : WeakPart D (below f (wk (dP j) k)) (wk (dP j) k) wo we)
    (hT : TilePart D (below f (wk (dP j) k)) (wk (dP j) k) wo we wao wae tod tev aod aev) :
    JointRot.SlopeZero tev := by
  have hb0 : k = 0 → ∃ O, SurgicalWeak.PaperBaseCond (dP j) O tev := by
    rintro rfl
    have hw0 : wk (dP j) 0 = dP j := by simp [wk]
    have hbase : IsBase (wk (dP j) 0) := by rw [hw0]; exact dP_base j
    obtain ⟨-, -, hWb, -⟩ := hW
    have hBC : SurgicalWeak.PaperBaseCond (dP j) wo we := by
      have := hWb hbase; rw [hS, hw0] at this; exact this
    obtain ⟨-, htev, -, -⟩ := hT.1 hbase
    exact ⟨wo, by rw [htev]; exact hBC⟩
  have hR : 0 < k → RespectsPieces tev (tileEvenPieces D.S (fun u => (below f (wk (dP j) k) u).tOdd)
      (fun u => (below f (wk (dP j) k) u).tEven) (fun u => (below f (wk (dP j) k) u).lOdd) (wk (dP j) k)) :=
    fun hk => (hT.2.1 (LSidesEvenVD.notBaseD j k hk)).2.1
  obtain ⟨-, ⟨b, hbB⟩, -, -, -, -⟩ := LSidesEvenVD.nestedVD D hS hlS hDL f j k tev hgood hb0 hR
  have hone := (JointRot.baseSlopes_paper D hS hA).2
  rw [hS] at hone
  obtain ⟨β, hβ⟩ := hone
  exact LSidesEvenK.firstTileNormal_of_placed tev paperS.oneO
    ⟨b, fun y hy => by have := hbB y hy; simpa [dotS] using this⟩ β hβ

/-- **The right side of the elongated `-` even L-correction at `2^{j+1} 3^k`**, both parts of `LSidesAgree` for the right
string, from the left side of the `+` correction by the half-turn of the child. -/
theorem evenL_right_double (hBL : LSidesBaseFacts.BaseAltLeftInput) (hDL : LSidesBaseFacts.DoubleLeftBaseInput)
    (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (j k : ℕ)
    (hgood : GoodBelow D f (wk (dP j) k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hW : WeakPart D (below f (wk (dP j) k)) (wk (dP j) k) wo we)
    (hT : TilePart D (below f (wk (dP j) k)) (wk (dP j) k) wo we wao wae tod tev aod aev)
    (hTP : TileProps (wk (dP j) k) tod tev aod aev) (κp κm : ℕ → ℤ)
    (hagp : PiecesAgree (LStepAssembly.evenPs D f (wk (dP j) k) true true) κp)
    (hagm : PiecesAgree (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm) :
    RespectsTiles (sideOrient .vPlus).1 (sideOrient .vPlus).2
        (sideString (hWordOf (wk (dP j) k) true) (vWordOf (wk (dP j) k) true) 0 .vPlus)
        (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm).val ∧
      ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk (dP j) k) true) (vWordOf (wk (dP j) k) true) 0 .vPlus),
        x ∈ (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm).dom ∧ x ∈ tev.dom ∧
          (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) false true) κm).val x = tev.val x + c := by
  obtain ⟨-, c0, hc0⟩ := LSidesEvenVD.evenL_left_double hBL hDL D hS hA hAB hAnc hlS f j k hgood wo we wao wae tod tev
    aod aev hW hT κp hagp
  have hX := evenL_LHT_double hBL hDL D hS hA hAB hAnc hlS f j k hgood wo we wao wae tod tev aod aev hW hT κp κm hagp hagm
  have hsz := tev_slope_double hDL D hS hA hlS f j k hgood wo we wao wae tod tev aod aev hW hT
  have hHt := TileHalfTurnStd.raw_of_tileHalfTurn tev _ _ _ hTP.2.2.2.1 hsz
  obtain ⟨c, hc⟩ := top_of_bottom_on _ _ tev _ _
    {x | x ∈ placedSites (sideString (hWordOf (wk (dP j) k) true) (vWordOf (wk (dP j) k) true) 0 .vPlus)}
    {x | x ∈ placedSites (sideString (hWordOf (wk (dP j) k) true) (vWordOf (wk (dP j) k) true) 0 .vMinus)}
    (fun x => by
      show _ ↔ _ ∈ placedSites (sideString (hWordOf (wk (dP j) k) true) (vWordOf (wk (dP j) k) true) 0 .vMinus)
      rw [LSidesCorner.left_iff_right_even, sub_sub_cancel]; exact Iff.rfl) ⟨c0, hc0⟩ hX hHt
  obtain ⟨-, -, -, -, -, hRA, -⟩ := hT
  exact ⟨LSidesEven.respectsTiles_add_const _ _ _ _ _ c hRA.2.2.2.2 (fun x hx => (hc x hx).2.2), c, hc⟩

end FLatticePaper.Tiles.LSidesEvenVDR
