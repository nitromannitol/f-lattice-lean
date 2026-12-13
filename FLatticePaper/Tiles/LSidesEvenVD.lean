import FLatticePaper.Tiles.LSidesEvenVAll

/-! # The vertical sides of the elongated even L-correction in the double case `2^{j+1} 3^k`

At `w = 2^{j+1} 3^k` (`W_1` even) the left string of the even child is the left string of `2(k+1)` copies of the odd tile of
`2^j` (at `v_{q,2} + m v_{p,2}`, as in `LSidesEvenV`) and of `T_{1/1}` at `0`: through the trailing `3`s by the decomposition,
and at `2^{j+1}` by the base fact `LSidesBaseFacts.DoubleLeftBaseInput`. The heads of the `+` L-correction lie on the copies of
the odd tile, at the alternate shift `0`, and its bridge is `T_{1/1}` at `0`. Head and bridge do not meet; they are joined
through the last stem, a copy of the odd tile of `2^j` at `(1, 1)`, which meets the first head at `(1, 2)` and the bridge at
`(1, 1)`; the base fact gives the difference of the tile odometer at these two sites. -/

namespace FLatticePaper.Tiles.LSidesEvenVD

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
open FLatticePaper.Tiles.LSidesOddV (PlacedEqA placedEqA_trans placedEqA_of_respects side_mem_dom)
open FLatticePaper.Tiles.LSidesOddH (StrEq strEq_of_placed strEq_trans)
open FLatticePaper.Tiles.LSidesEvenK (wk wk_trailing)
open FLatticePaper.Tiles.LSidesEvenV (ePos eAffB eB eV eBr eBrA)

/-- The prefix `2^{j+1}` and its odd register `2^j`. -/
abbrev dP (j : ℕ) : Word := List.replicate (j + 1) Digit.two
abbrev dU (j : ℕ) : Word := List.replicate j Digit.two

theorem dU_base (j : ℕ) : IsBase (dU j) := Or.inr (Or.inr fun _ hd => List.eq_of_mem_replicate hd)

theorem dP_base (j : ℕ) : IsBase (dP j) := Or.inr (Or.inr fun _ hd => List.eq_of_mem_replicate hd)

theorem dP_snoc (j : ℕ) : dP j = dU j ++ [Digit.two] := List.replicate_succ' ..

/-- The head `i` of the `+` even L-correction in the double case, with its exceptional points. -/
theorem evenL_head_memD (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer) (u : Word) (elong : Bool) (i : ℕ)
    (hi : i < 2 * (trailingCount Digit.three u + 1) - (if elong then 0 else 1)) :
    (⟨regOdo S aO aE (regsAt (stripTrailing Digit.three u)).1 true, ConnectedAltL.eHeadPos u true i,
      TileHalfTurnL.eAffAt u true (TileHalfTurnL.eHeadC u true i),
      if (!(stripTrailing Digit.three u).isEmpty && (stripTrailing Digit.three u).all (fun d => decide (d = Digit.two))) &&
          i == 0 then
        {x | x - ConnectedAltL.eHeadPos u true 0 + ((0 : ℤ), (1 : ℤ)) ∈
            paperNearStairAltA (2 * ((stripTrailing Digit.three u).length : ℤ) + 1) ∧
          x ∈ (regOdo S pO pE (regsAt (stripTrailing Digit.three u)).1 true).dom.image
            (· + ConnectedAltL.eStemPos u true (trailingCount Digit.three u))} else ∅⟩ : Piece) ∈
      evenLPieces S pO pE aO aE u true elong := by
  unfold evenLPieces
  exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

/-! ### The nested copies on the left string -/

theorem notBaseD (j k : ℕ) (hk : 0 < k) : ¬ IsBase (wk (dP j) k) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact LSidesEvenK.twos_wk_notBase j k

/-- **The nested copies on the left string of the even child of `2^{j+1} 3^k`**: an odometer of the even child (the base
odometer at `k = 0`, one respecting the even decomposition at `k ≥ 1`) contains, on the left string of the odd tile of `2^j`, its
odd tile odometer at each `ePos (2^{j+1}) m` (`m ≤ 2k+1`) with the affine factor `eAffB (2^{j+1}) m`, and `o_{1/1}` at `0`; these
copies cover the left string of the child; and its difference at `(1, 2)` and `(1, 1)` is that of the odd tile odometer of
`2^j` at `(0, 1)` and `(0, 0)`. -/
theorem nestedVD (D : JointData) (hS : D.S = paperS) (hlS : D.lSides = paperLSides)
    (hDL : LSidesBaseFacts.DoubleLeftBaseInput) (f : Word → JSlice) (j : ℕ) :
    ∀ (k : ℕ) (o : PartialOdometer), GoodBelow D f (wk (dP j) k).length →
      (k = 0 → ∃ O, SurgicalWeak.PaperBaseCond (dP j) O o) →
      (0 < k → RespectsPieces o (tileEvenPieces D.S (fun u => (below f (wk (dP j) k) u).tOdd)
        (fun u => (below f (wk (dP j) k) u).tEven) (fun u => (below f (wk (dP j) k) u).lOdd) (wk (dP j) k))) →
      (∀ m ≤ 2 * k + 1, StrEq o (f (dU j)).tOdd (vRevStringAt (vWordOf (dU j) false).reverse 0) (ePos (dP j) m)
        (eAffB (dP j) m)) ∧
      PlacedEqA o paperS.oneO 0 0 ∧
      (∀ z ∈ placedSites (vRevStringAt (vWordOf (wk (dP j) k) true).reverse 0),
        (∃ m ≤ 2 * k + 1, z - ePos (dP j) m ∈ placedSites (vRevStringAt (vWordOf (dU j) false).reverse 0)) ∨
          z ∈ paperS.oneO.dom) ∧
      ((1 : ℤ), (2 : ℤ)) ∈ o.dom ∧ ((1 : ℤ), (1 : ℤ)) ∈ o.dom ∧
      o.val ((1 : ℤ), (2 : ℤ)) - o.val ((1 : ℤ), (1 : ℤ)) =
        (f (dU j)).tOdd.val ((0 : ℤ), (1 : ℤ)) - (f (dU j)).tOdd.val ((0 : ℤ), (0 : ℤ)) := by
  have hb : W1Odd (dP j) = false := (LSidesEvenK.twos_facts j).2.1
  have h0 := LSidesEvenK.twos_trailing j
  intro k
  induction k with
  | zero =>
    rintro o hgood hb0 -
    have hw0 : wk (dP j) 0 = dP j := by simp [wk]
    obtain ⟨O, hO⟩ := hb0 rfl
    have hlU : (dU j).length < (wk (dP j) 0).length := by rw [hw0]; simp
    have hE := LSidesEvenK.base_cond_slice D hS f (dU j) (dU_base j) (hgood _ hlU).1
    obtain ⟨a1, a2, a3, a4, b5⟩ := (hDL (j + 1) (by omega)).2 O o (f (dU j)).tOdd (f (dU j)).tEven hO
      (by simpa using hE)
    simp only [Nat.add_sub_cancel] at a1 a2 a4
    have hV : texV2 (parentsAt (dP j)).even = ((0 : ℤ), (2 : ℤ)) := by
      rw [parentsAt_replicate_two]; ext <;> simp [texV2]
    have b3 : ((1 : ℤ), (2 : ℤ)) ∈ o.dom := by
      obtain ⟨b, hb'⟩ := a1
      have := (hb' _ (AltStdLeft.left_first (dU j) ((1 : ℤ), (0 : ℤ)) (by decide))).1
      rw [hV] at this; simpa using this
    have b4 : ((1 : ℤ), (1 : ℤ)) ∈ o.dom := by
      obtain ⟨b, hb'⟩ := a3
      have hone : ((1 : ℤ), (1 : ℤ)) ∈ (paperS.oneO).dom := by show ((1 : ℤ), (1 : ℤ)) ∈ Standard.oneTile; decide
      simpa using (hb' _ hone).1
    have e0 : ePos (dP j) 0 = texV2 (parentsAt (dP j)).even := by simp [ePos, hb, eV]
    have e1 : ePos (dP j) 1 = texV2 (parentsAt (dP j)).even + texV2 (parentsAt (dP j)).odd := by
      simp [ePos, hb, eV, eB]
    have f0 : eAffB (dP j) 0 = aQ2 (dP j) := by simp [eAffB, hb]
    have f1 : eAffB (dP j) 1 = aQ2 (dP j) + aP2 (dP j) := by simp [eAffB, hb]
    refine ⟨fun m hm => ?_, a3, fun z hz => ?_, b3, b4, by linarith [b5]⟩
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · rw [e0, f0]; exact a1
      · rw [e1, f1]; exact a2
    · rw [hw0] at hz
      rcases a4 z hz with h | h | h
      · exact Or.inl ⟨0, by omega, by rw [e0]; exact h⟩
      · exact Or.inl ⟨1, by omega, by rw [e1]; exact h⟩
      · exact Or.inr h
  | succ k ih =>
    rintro o hgood - hR
    have hR := hR (by omega)
    have hnb := notBaseD j (k + 1) (by omega)
    have hws := LSidesEvenK.wk_succ (dP j) k
    have hlt : (wk (dP j) k).length < (wk (dP j) (k + 1)).length := by rw [hws]; simp
    have hr1 : (regsAt (wk (dP j) k)).1 = some (dU j) := by
      rw [(LSidesEvenK.wk_regs (dP j) k).1, (LSidesEvenK.twos_facts j).1]
    have hrs : regsAt (wk (dP j) (k + 1)) = (some (dU j), some (wk (dP j) k)) := by
      rw [hws, LSidesEvenK.regsAt_snoc_three, hr1]
    have hlU' : (dU j).length < (wk (dP j) (k + 1)).length := by simp [wk]; omega
    have hb1 : below f (wk (dP j) (k + 1)) (dU j) = f (dU j) := by simp only [below, if_pos hlU']
    have hbk : below f (wk (dP j) (k + 1)) (wk (dP j) k) = f (wk (dP j) k) := by simp only [below, if_pos hlt]
    obtain ⟨hS1, -⟩ := hgood (dU j) hlU'
    have hR1 := (WeakStepAssembly.slice_respects D f (dU j) hS1).1
    have hin : ∀ y ∈ placedSites (vRevStringAt (vWordOf (dU j) false).reverse 0), y ∈ (f (dU j)).tOdd.dom :=
      fun y hy => side_mem_dom hR1 .vMinus hy
    obtain ⟨-, -, e2, e3, e4, -⟩ := LSidesEvenV.tEP_e D.S (fun u => (below f (wk (dP j) (k + 1)) u).tOdd)
      (fun u => (below f (wk (dP j) (k + 1)) u).tEven) (fun u => (below f (wk (dP j) (k + 1)) u).lOdd)
      (wk (dP j) (k + 1))
    have hgood' : GoodBelow D f (wk (dP j) k).length := fun u hu => hgood u (lt_trans hu hlt)
    have hJk := (hgood (wk (dP j) k) hlt).1
    have hb0' : k = 0 → ∃ O, SurgicalWeak.PaperBaseCond (dP j) O (f (wk (dP j) k)).tEven := by
      rintro rfl
      have hw0 : wk (dP j) 0 = dP j := by simp [wk]
      refine ⟨(f (wk (dP j) 0)).tOdd, ?_⟩
      have := LSidesEvenK.base_cond_slice D hS f (wk (dP j) 0) (by rw [hw0]; exact dP_base j) hJk
      rw [hw0] at this ⊢
      exact this
    have hRk : 0 < k → RespectsPieces (f (wk (dP j) k)).tEven (tileEvenPieces D.S
        (fun u => (below f (wk (dP j) k) u).tOdd) (fun u => (below f (wk (dP j) k) u).tEven)
        (fun u => (below f (wk (dP j) k) u).lOdd) (wk (dP j) k)) :=
      fun hk => ((hJk.2.2.1).2.1 (notBaseD j k hk)).2.1
    obtain ⟨hn, hbr, hcov, l12, l11, hlk⟩ := ih (f (wk (dP j) k)).tEven hgood' hb0' hRk
    have hsp := LSidesEvenV.lsplit (wk (dP j) (k + 1)) (dU j) (wk (dP j) k) hrs
    obtain ⟨a1, a2, a3, a4, a5, a6, -, -⟩ := LSidesEvenV.posVE (dP j) h0 hb (k + 1)
    have hW1 : W1Odd (wk (dP j) (k + 1)) = false := by rw [(LSidesEvenK.wk_regs (dP j) (k + 1)).2.1, hb]
    have hnc : decide ((wk (dP j) (k + 1)).getLast? = some Digit.two) = true → False := by
      intro h; rw [hws] at h; simp at h
    have q2 := LSidesEvenV.entryP_strEq D hlS f (wk (dP j) (k + 1)) (dU j) (wk (dP j) k) hrs hnb hgood o hR 2 true _ _ _
      e2 (fun hc => absurd hc (fun h => hnc h))
    rw [a3, a4] at q2
    rw [hrs, a5, a6] at e3
    simp only [regOdo, hb1] at e3
    have q3 := strEq_of_placed (placedEqA_of_respects hR e3) hin
    rw [hrs, a1, a2] at e4
    simp only [regOdo, hbk] at e4
    have hQ := placedEqA_of_respects hR e4
    have hsp' := hsp.1 hW1
    rw [a5] at hsp'
    rw [a3, a1] at hsp'
    simp only [sub_zero] at hsp'
    obtain ⟨bq, hbq⟩ := hQ
    have g1 := hbq _ l12
    have g2 := hbq _ l11
    simp only [add_zero, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul] at g1 g2
    refine ⟨fun m hm => ?_, by simpa using placedEqA_trans ⟨bq, hbq⟩ hbr, fun z hz => ?_, g1.1, g2.1, ?_⟩
    · by_cases hmk : m ≤ 2 * k + 1
      · simpa using strEq_trans ⟨bq, hbq⟩ (hn m hmk)
      · rcases (show m = 2 * (k + 1) ∨ m = 2 * (k + 1) + 1 by omega) with rfl | rfl
        · exact q2
        · exact q3
    · rcases hsp' z hz with h | h | h
      · rcases hcov _ h with ⟨m, hm, hm'⟩ | hbz
        · exact Or.inl ⟨m, by omega, hm'⟩
        · exact Or.inr hbz
      · exact Or.inl ⟨2 * (k + 1), by omega, h⟩
      · exact Or.inl ⟨2 * (k + 1) + 1, by omega, h⟩
    · rw [g1.2, g2.2]; linarith [hlk]

/-! ### One constant on the left string -/

/-- **The left side of the elongated `+` even L-correction at `2^{j+1} 3^k`**, both parts of `LSidesAgree` for the left string,
from the base facts of the left string at base words. -/
theorem evenL_left_double (hBL : LSidesBaseFacts.BaseAltLeftInput) (hDL : LSidesBaseFacts.DoubleLeftBaseInput)
    (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hAB : PaperAltBdry D)
    (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (j k : ℕ)
    (hgood : GoodBelow D f (wk (dP j) k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hW : WeakPart D (below f (wk (dP j) k)) (wk (dP j) k) wo we)
    (hT : TilePart D (below f (wk (dP j) k)) (wk (dP j) k) wo we wao wae tod tev aod aev) (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.evenPs D f (wk (dP j) k) true true) κ) :
    RespectsTiles (sideOrient .vMinus).1 (sideOrient .vMinus).2
        (sideString (hWordOf (wk (dP j) k) true) (vWordOf (wk (dP j) k) true) 0 .vMinus)
        (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κ).val ∧
      ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk (dP j) k) true) (vWordOf (wk (dP j) k) true) 0 .vMinus),
        x ∈ (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κ).dom ∧ x ∈ tev.dom ∧
          (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κ).val x = tev.val x + c := by
  obtain ⟨hregP, hb, hvq⟩ := LSidesEvenK.twos_facts j
  have h0 := LSidesEvenK.twos_trailing j
  obtain ⟨ht, hs⟩ := wk_trailing (dP j) h0 k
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
    fun hk => (hT.2.1 (notBaseD j k hk)).2.1
  obtain ⟨hn, hbr, hcov, l12, l11, hlk⟩ := nestedVD D hS hlS hDL f j k tev hgood hb0 hR
  have hl1 : (dU j).length < (wk (dP j) k).length := by simp [wk]; omega
  have hb1 : below f (wk (dP j) k) (dU j) = f (dU j) := by simp only [below, if_pos hl1]
  obtain ⟨dA, hdA⟩ := LSidesEvenVAll.alt_std_left_all hBL D hS hA hAB hAnc hlS f _ hgood (dU j) hl1
  have hWU := AltStdLeft.w1Odd_base (dU j) (dU_base j)
  have hS0 : SurgicalAlt.altOffsetS (dU j) = 0 := by
    simp [SurgicalAlt.altOffsetS, show (phase (dU j) == 1) = false from hWU]
  simp only [hS0, add_zero, hWU, Bool.false_eq_true, if_false] at hdA
  -- the stems, the bridge and the heads
  obtain ⟨hLm, hLb, -⟩ := LSidesEvenK.evenL_stems_double D.S (fun u => (below f (wk (dP j) k) u).tOdd)
    (fun u => (below f (wk (dP j) k) u).tEven) (fun u => (below f (wk (dP j) k) u).aOdd)
    (fun u => (below f (wk (dP j) k) u).aEven) j k true
  rw [hregP] at hLm hLb
  simp only [regOdo, hb1] at hLm hLb
  have hz1 : D.S.oneO = paperS.oneO := by rw [hS]
  rw [hz1] at hLb
  have hnk : LSidesEvenK.nest (dP j) k k = ((1 : ℤ), (1 : ℤ)) := by simp [LSidesEvenK.nest, hb, hvq]
  have hLs := hLm k le_rfl
  rw [hnk] at hLs
  have hHm : ∀ m ≤ 2 * k + 1, ∃ i : ℕ, (LStepAssembly.evenPs D f (wk (dP j) k) true true)[i]? =
      some (⟨(f (dU j)).aOdd, ePos (dP j) m, eAffB (dP j) m,
        if m == 0 then {x | x - ePos (dP j) 0 + ((0 : ℤ), (1 : ℤ)) ∈
            paperNearStairAltA (2 * ((dP j).length : ℤ) + 1) ∧
          x ∈ (f (dU j)).tOdd.dom.image (· + ConnectedAltL.eStemPos (wk (dP j) k) true k)} else ∅⟩ : Piece) := by
    intro m hm
    obtain ⟨e1, e2, e3⟩ := LSidesEvenV.ehead_at (dP j) (dU j) Digit.two (by decide) (dP_snoc j) h0 k m hm
    simp only [LSidesEvenV.eIdx, hb, Bool.false_eq_true, if_false, Bool.not_false, hS0, add_zero, hWU] at e1 e2 e3
    have hmem := evenL_head_memD D.S (fun u => (below f (wk (dP j) k) u).tOdd)
      (fun u => (below f (wk (dP j) k) u).tEven) (fun u => (below f (wk (dP j) k) u).aOdd)
      (fun u => (below f (wk (dP j) k) u).aEven) (wk (dP j) k) true m (by rw [ht]; simpa using e3)
    have hd : (!(dP j).isEmpty && (dP j).all (fun d => decide (d = Digit.two))) = true := by simp
    rw [hs, ht, hregP, hd, Bool.true_and] at hmem
    simp only [regOdo, hb1, e1, e2] at hmem
    have e10 := (LSidesEvenV.ehead_at (dP j) (dU j) Digit.two (by decide) (dP_snoc j) h0 k 0 (by omega)).1
    simp only [LSidesEvenV.eIdx, hb, Bool.false_eq_true, if_false, Bool.not_false, hS0, add_zero] at e10
    rw [e10] at hmem
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
    exact ⟨i, hi⟩
  choose! iH hiH using hHm
  choose! bq hbq using hn
  obtain ⟨bB, hbB⟩ := hbr
  -- no site of a head on the left string is exceptional
  have hns := (hDL (j + 1) (by omega)).1
  simp only [Nat.add_sub_cancel] at hns
  have hnexc : ∀ m ≤ 2 * k + 1, ∀ y ∈ placedSites (vRevStringAt (vWordOf (dU j) false).reverse 0),
      y + ePos (dP j) m ∉ (if m == 0 then {x | x - ePos (dP j) 0 + ((0 : ℤ), (1 : ℤ)) ∈
            paperNearStairAltA (2 * ((dP j).length : ℤ) + 1) ∧
          x ∈ (f (dU j)).tOdd.dom.image (· + ConnectedAltL.eStemPos (wk (dP j) k) true k)} else ∅) := by
    intro m hm y hy hx
    rcases m with _ | m
    · simp only [beq_self_eq_true, if_true, Set.mem_setOf_eq, add_sub_cancel_right] at hx
      exact hns y hy (by simpa using hx.1)
    · simp at hx
  -- the values on the heads, the bridge and the last stem
  have gh : ∀ m ≤ 2 * k + 1, ∀ y ∈ placedSites (vRevStringAt (vWordOf (dU j) false).reverse 0),
      y + ePos (dP j) m ∈ (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κ).dom ∧
        y + ePos (dP j) m ∈ tev.dom ∧
        (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κ).val (y + ePos (dP j) m) =
          tev.val (y + ePos (dP j) m) + (κ (iH m) + dA - bq m) := by
    intro m hm y hy
    obtain ⟨hya, -, hyv⟩ := hdA y hy
    have hp : y + ePos (dP j) m ∈ (⟨(f (dU j)).aOdd, ePos (dP j) m, eAffB (dP j) m,
        if m == 0 then {x | x - ePos (dP j) 0 + ((0 : ℤ), (1 : ℤ)) ∈
            paperNearStairAltA (2 * ((dP j).length : ℤ) + 1) ∧
          x ∈ (f (dU j)).tOdd.dom.image (· + ConnectedAltL.eStemPos (wk (dP j) k) true k)} else ∅⟩ : Piece).placed :=
      Finset.mem_image.2 ⟨y, hya, rfl⟩
    obtain ⟨ht', hv⟩ := hbq m hm y hy
    refine ⟨LSidesEven.mem_pieceUnion_of (hiH m hm) hp, ht', ?_⟩
    rw [LSidesEven.glued_val _ κ hag _ _ (hiH m hm) _ hp (hnexc m hm y hy), hv]
    simp only [pieceVal, add_sub_cancel_right, hyv]
    ring
  have gb : ∀ y ∈ paperS.oneO.dom,
      y ∈ (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κ).dom ∧ y ∈ tev.dom ∧
        (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κ).val y = tev.val y + (κ (k + 1) - bB) := by
    intro y hy
    have hp : y ∈ (stdPiece paperS.oneO 0 0).placed := Finset.mem_image.2 ⟨y, hy, add_zero y⟩
    obtain ⟨ht', hv⟩ := hbB y hy
    rw [add_zero] at ht' hv
    refine ⟨LSidesEven.mem_pieceUnion_of hLb hp, ht', ?_⟩
    rw [LSidesEven.glued_val _ κ hag _ _ hLb _ hp (by simp [stdPiece]), hv]
    simp only [pieceVal, stdPiece, sub_zero, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
    ring
  have gs : ∀ y ∈ (f (dU j)).tOdd.dom,
      (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κ).val (y + ((1 : ℤ), (1 : ℤ))) =
        (f (dU j)).tOdd.val y + κ k := by
    intro y hy
    have hp : y + ((1 : ℤ), (1 : ℤ)) ∈ (stdPiece (f (dU j)).tOdd ((1 : ℤ), (1 : ℤ)) 0).placed :=
      Finset.mem_image.2 ⟨y, hy, rfl⟩
    rw [LSidesEven.glued_val _ κ hag _ _ hLs _ hp (by simp [stdPiece])]
    simp only [pieceVal, stdPiece, add_sub_cancel_right, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
  -- the ends of the left string of the odd register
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
  -- the head `0` and the bridge, through the last stem
  have hbk : κ (k + 1) - bB = κ (iH 0) + dA - bq 0 := by
    have j1 := (gh 0 (by omega) _ l0).2.2
    rw [hP0] at j1
    have j2 := gs _ o01
    have j3 := (gb _ hone).2.2
    have j4 := gs _ o00
    have e12 : ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (2 : ℤ)) = ((0 : ℤ), (1 : ℤ)) + ((1 : ℤ), (1 : ℤ)) := by
      ext <;> simp
    have e11 : ((1 : ℤ), (1 : ℤ)) = ((0 : ℤ), (0 : ℤ)) + ((1 : ℤ), (1 : ℤ)) := by ext <;> simp
    have e12' : ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (2 : ℤ)) = ((1 : ℤ), (2 : ℤ)) := by ext <;> simp
    rw [e12, j2, ← e12, e12'] at j1
    rw [e11, j4, ← e11] at j3
    linarith [hlk]
  have step : ∀ m < 2 * k + 1, κ (iH (m + 1)) + dA - bq (m + 1) = κ (iH m) + dA - bq m := by
    intro m hm
    have g1 := gh m (by omega) _ lB'
    have g2 := gh (m + 1) (by omega) _ l0
    have ex : eB (dP j) + ((1 : ℤ), (0 : ℤ)) + ePos (dP j) m = ((1 : ℤ), (0 : ℤ)) + ePos (dP j) (m + 1) := by
      simp only [ePos]; push_cast; rw [add_smul, one_smul]; abel
    rw [ex] at g1
    rw [g1.2.2] at g2
    linarith [g2.2.2]
  have hall : ∀ m ≤ 2 * k + 1, κ (iH m) + dA - bq m = κ (iH 0) + dA - bq 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih => rw [step m (by omega), ih (by omega)]
  have hc : ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk (dP j) k) true) (vWordOf (wk (dP j) k) true) 0 .vMinus),
      x ∈ (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κ).dom ∧ x ∈ tev.dom ∧
        (gluedOdo (LStepAssembly.evenPs D f (wk (dP j) k) true true) κ).val x = tev.val x + c := by
    refine ⟨κ (iH 0) + dA - bq 0, fun x hx => ?_⟩
    rcases hcov x hx with ⟨m, hm, hxm⟩ | hxb
    · have g := gh m hm _ hxm
      rw [sub_add_cancel, hall m hm] at g
      exact g
    · have g := gb _ hxb
      rw [hbk] at g
      exact g
  obtain ⟨c, hc⟩ := hc
  obtain ⟨-, -, -, -, -, hRA, -⟩ := hT
  exact ⟨LSidesEven.respectsTiles_add_const _ _ _ _ _ c hRA.2.2.2.1 (fun x hx => (hc x hx).2.2), c, hc⟩

end FLatticePaper.Tiles.LSidesEvenVD
