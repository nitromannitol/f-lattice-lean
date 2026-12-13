import FLatticePaper.Tiles.LSidesOddUncond
import FLatticePaper.Tiles.TripleBottomBase
import FLatticePaper.Tiles.LSidesCorner

/-! # The bottom side of the elongated `-` odd L-correction at `3^{j+1} 2^k`

At `w = 3^{j+1} 2^k` the bottom string of the odd child of `w` is the bottom string of `2(k+1)` copies of the even tile of `3^j`
(at `m v_{q,1}`, `0 ≤ m ≤ 2k+1`) and of the initial tile `T_{0/1}` at the shifted bridge of the `-` odd L-correction: through the
trailing `2`s as in `LSidesOddH`, and at `3^{j+1}` by the base fact `LSidesBaseFacts.TripleBottomBaseInput`. The heads of the
L-correction are copies of the even alternate tile of `3^j` at the same places, with affine factor `0`, and the alternate and
standard even odometers of `3^j` agree on its bottom string (`LSidesOddUncond.alt_std_bottom_all`).

The bridge meets no head on the bottom string. The constants are joined through the last stem instead: it sits at the head `0`
plus `(1, 1)`, a site of the first tile of the bottom string of the head outside its exceptional stair, and the stems and the
bridge agree with the tile odometer of the child up to one constant (`LSidesOddTriple.oddL_stems_constT`). The points of the
exceptional stair of the head `0` lie in the last stem, where that constant holds too. -/

namespace FLatticePaper.Tiles.LSidesOddHT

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
open FLatticePaper.Tiles.LSidesOddV (PlacedEqA placedEqA_trans placedEqA_of_respects wk2 side_mem_dom)
open FLatticePaper.Tiles.LSidesOddH (StrEq strEq_trans qPos hIdx)
open FLatticePaper.Tiles.LSidesOddTriple (tP tU h0T W1T regsT notBaseT isBaseT regs2_wk2)
open FLatticePaper.Tiles.ConnectedAltL (oStemPos oHeadPos)
open FLatticePaper.Tiles.TileHalfTurnL (oBridgePos oAffAt oHeadC)

/-! ### The heads of the odd L-correction -/

/-- The head `i` of the odd L-correction: a copy of the alternate register at `oHeadPos`, whose exceptional points (only at the
head `0`) lie in its stair and in the last stem. -/
theorem oddL_headT (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer) (u : Word) (b elong : Bool) (i : ℕ)
    (hi : i < 2 * (trailingCount Digit.two u + 1) - (if elong then 0 else 1)) :
    ∃ E : Set Site, (oddLPieces S pO pE aO aE u b elong)[trailingCount Digit.two u + 1 + 1 + i]? =
        some (⟨regOdo S aO aE (regsAt (stripTrailing Digit.two u)).2 false, oHeadPos u b i,
          oAffAt u b (oHeadC u b i), E⟩ : Piece) ∧
      ∀ x ∈ E, i = 0 ∧ x - oHeadPos u b i ∈ paperStairAltA (2 * ((stripTrailing Digit.two u).length : ℤ) + 1) ∧
        x - oStemPos u b (trailingCount Digit.two u) ∈
          (regOdo S pO pE (regsAt (stripTrailing Digit.two u)).2 false).dom := by
  simp only [oddLPieces]
  rw [TileHalfTurnL.get_right _ _ _ (by simp) i, List.getElem?_map, List.getElem?_range hi]
  refine ⟨_, rfl, fun x hx => ?_⟩
  split_ifs at hx with h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h2
    refine ⟨rfl, h1, ?_⟩
    simpa only [oStemPos, add_sub_cancel_right] using hy
  · exact absurd hx (Set.notMem_empty x)

/-! ### The nested copies on the bottom string -/

/-- The shifted bridge of the `-` odd L-correction of `3^{j+1} 2^k`. -/
def tripleBr (j k : ℕ) : Site := oBridgePos (wk2 (tP j) k) false + LCorrections.oddBridgeShift true false false

theorem tripleBr_succ (j k : ℕ) : tripleBr j (k + 1) = tripleBr j k + (2 : ℤ) • LSidesOddV.vU (tP j) := by
  simp only [tripleBr, LSidesOddTriple.bridgePosM_eq (tP j) (h0T j) (W1T j)]
  ext <;> (simp; try ring)

theorem qT (j m : ℕ) : qPos (tP j) m = (m : ℤ) • LSidesOddV.vU (tP j) := by
  simp [qPos, W1T]

/-- **The nested copies on the bottom string of the odd child of `3^{j+1} 2^k`**: an odometer of the odd child (the base
odometer at `k = 0`, one respecting the odd decomposition at `k ≥ 1`) contains, on the bottom string of the even tile of `3^j`,
its even tile odometer at `m v_{q,1}` (`m ≤ 2k+1`) and the initial odometer `o_{0/1}` at the shifted bridge, all with affine
factor `0`; these copies cover the bottom string of the child. -/
theorem nestedHT (D : JointData) (hS : D.S = paperS) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (j : ℕ) :
    ∀ (k : ℕ) (o : PartialOdometer), GoodBelow D f (wk2 (tP j) k).length →
      (k = 0 → ∃ E, SurgicalWeak.PaperBaseCond (tP j) o E) →
      (0 < k → RespectsPieces o (tileOddPieces D.S (fun u => (below f (wk2 (tP j) k) u).tOdd)
        (fun u => (below f (wk2 (tP j) k) u).tEven) (fun u => (below f (wk2 (tP j) k) u).lEven) (wk2 (tP j) k))) →
      (∀ m ≤ 2 * k + 1, StrEq o (f (tU j)).tEven (hStringAt (hWordOf (tU j) true) 0) (qPos (tP j) m) 0) ∧
      PlacedEqA o paperS.zeroO (tripleBr j k) 0 ∧
      ∀ z ∈ placedSites (hStringAt (hWordOf (wk2 (tP j) k) false) 0),
        (∃ m ≤ 2 * k + 1, z - qPos (tP j) m ∈ placedSites (hStringAt (hWordOf (tU j) true) 0)) ∨
          z - tripleBr j k ∈ paperS.zeroO.dom := by
  have hlU : (tU j).length < (tP j).length := by simp
  intro k
  induction k with
  | zero =>
    rintro o hgood hb0 -
    have hw0 : wk2 (tP j) 0 = tP j := by simp [wk2]
    obtain ⟨E, hO⟩ := hb0 rfl
    have hlU' : (tU j).length < (wk2 (tP j) 0).length := by rw [hw0]; exact hlU
    have hE := LSidesEvenK.base_cond_slice D hS f (tU j) (Or.inr (Or.inl fun _ hd => List.eq_of_mem_replicate hd))
      (hgood _ hlU').1
    obtain ⟨h1, h2, h3, h4⟩ := TripleBottomBase.tripleBottomBaseInput (j + 1) (by omega) o E (f (tU j)).tOdd
      (f (tU j)).tEven hO (by simpa using hE)
    simp only [Nat.add_sub_cancel] at h1 h2 h4
    refine ⟨fun m hm => ?_, by rw [tripleBr, hw0]; exact h3, fun z hz => ?_⟩
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · rw [qT]; simpa using h1
      · rw [qT]; simpa using h2
    · rw [hw0] at hz
      rcases h4 z hz with h | h | h
      · exact Or.inl ⟨0, by omega, by rw [qT]; simpa using h⟩
      · exact Or.inl ⟨1, by omega, by rw [qT]; simpa using h⟩
      · right; rw [tripleBr, hw0]; exact h
  | succ k ih =>
    rintro o hgood - hR
    have hR := hR (by omega)
    have hnb := notBaseT j (k + 1) (by omega)
    have hws := LSidesOddV.wk2_succ (tP j) k
    have hlt : (wk2 (tP j) k).length < (wk2 (tP j) (k + 1)).length := by rw [hws]; simp
    have hrs : regsAt (wk2 (tP j) (k + 1)) = (some (wk2 (tP j) k), some (tU j)) := by
      rw [LSidesOddV.regsAt_wk2_succ, regs2_wk2, regsT]
    have hbk : below f (wk2 (tP j) (k + 1)) (wk2 (tP j) k) = f (wk2 (tP j) k) := by simp only [below, if_pos hlt]
    have e0 := LSidesOddH.tOP_entry0 D.S (fun u => (below f (wk2 (tP j) (k + 1)) u).tOdd)
      (fun u => (below f (wk2 (tP j) (k + 1)) u).tEven) (fun u => (below f (wk2 (tP j) (k + 1)) u).lEven)
      (wk2 (tP j) (k + 1))
    rw [hrs, LSidesOddH.p1PlusAff_zero] at e0
    simp only [regOdo, hbk] at e0
    have hP := placedEqA_of_respects hR e0
    have q2 := LSidesOddH.entryQ_strEq D hlS f (wk2 (tP j) (k + 1)) (wk2 (tP j) k) (tU j) hrs hnb hgood o hR 2
      (Or.inl rfl)
    have q3 := LSidesOddH.entryQ_strEq D hlS f (wk2 (tP j) (k + 1)) (wk2 (tP j) k) (tU j) hrs hnb hgood o hR 3
      (Or.inr rfl)
    simp only [if_true, show ¬ (3 = 2) from by decide, if_false] at q2 q3
    have hgood' : GoodBelow D f (wk2 (tP j) k).length := fun u hu => hgood u (lt_trans hu hlt)
    have hJk := (hgood (wk2 (tP j) k) hlt).1
    have hb0 : k = 0 → ∃ E, SurgicalWeak.PaperBaseCond (tP j) (f (wk2 (tP j) k)).tOdd E := by
      rintro rfl
      have hw0 : wk2 (tP j) 0 = tP j := by simp [wk2]
      refine ⟨(f (wk2 (tP j) 0)).tEven, ?_⟩
      have := LSidesEvenK.base_cond_slice D hS f (wk2 (tP j) 0) (by rw [hw0]; exact isBaseT j) hJk
      rw [hw0] at this ⊢
      exact this
    have hRk : 0 < k → RespectsPieces (f (wk2 (tP j) k)).tOdd (tileOddPieces D.S
        (fun u => (below f (wk2 (tP j) k) u).tOdd) (fun u => (below f (wk2 (tP j) k) u).tEven)
        (fun u => (below f (wk2 (tP j) k) u).lEven) (wk2 (tP j) k)) :=
      fun hk => ((hJk.2.2.1).2.1 (notBaseT j k hk)).1
    obtain ⟨hn, hbr, hcov⟩ := ih (f (wk2 (tP j) k)).tOdd hgood' hb0 hRk
    have hsp := LSidesOddH.hsplit (wk2 (tP j) (k + 1)) (wk2 (tP j) k) (tU j) hrs
    obtain ⟨a0, a1, a2, -⟩ := LSidesOddH.posE (tP j) (h0T j) (W1T j) (k + 1)
    rw [a2] at q3 hsp
    rw [a1] at q2 hsp
    rw [a0] at hP hsp
    have qs : ∀ m : ℕ, qPos (tP j) (m + 2) = qPos (tP j) m + (2 : ℤ) • LSidesOddV.vU (tP j) := by
      intro m; rw [qT, qT]; push_cast; rw [add_smul]
    refine ⟨fun m hm => ?_, ?_, fun z hz => ?_⟩
    · rcases m with _ | _ | m
      · exact q2
      · exact q3
      · rw [show m + 1 + 1 = m + 2 from rfl, qs]
        simpa using strEq_trans hP (hn m (by omega))
    · rw [tripleBr_succ]
      simpa using placedEqA_trans hP hbr
    · rcases hsp z hz with h | h | h
      · exact Or.inl ⟨0, by omega, h⟩
      · exact Or.inl ⟨1, by omega, h⟩
      · rcases hcov _ h with ⟨m, hm, hm'⟩ | hbz
        · left
          refine ⟨m + 2, by omega, ?_⟩
          rw [qs]; convert hm' using 1; abel
        · right
          rw [tripleBr_succ]; convert hbz using 1; abel

/-! ### One constant on the bottom string -/

/-- **The bottom side of the elongated `-` odd L-correction at `3^{j+1} 2^k`** (`lemma:l_correc_properties` (2), rotated,
horizontal part): the glued L-corrected odometer and the tile odometer of the odd child differ by one constant on the bottom
string of the child. -/
theorem oddL_hor_minus_T (D : JointData) (hS : D.S = paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides) (f : Word → JSlice) (j k : ℕ)
    (hgood : GoodBelow D f (wk2 (tP j) k).length) (wo we wao wae tod tev aod aev : PartialOdometer)
    (hT : TilePart D (below f (wk2 (tP j) k)) (wk2 (tP j) k) wo we wao wae tod tev aod aev)
    (hb0 : k = 0 → ∃ E, SurgicalWeak.PaperBaseCond (tP j) tod E) (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κ) :
    ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf (wk2 (tP j) k) false) (vWordOf (wk2 (tP j) k) false) 0 .hPlus),
      x ∈ (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κ).dom ∧ x ∈ tod.dom ∧
        (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κ).val x = tod.val x + c := by
  obtain ⟨cs, hst, hbrc⟩ := LSidesOddTriple.oddL_stems_constT D hS TripleBaseProof.triple_base_input_proof f j k false
    hgood wo we wao wae tod tev aod aev hT hb0 true κ hag
  obtain ⟨hn, -, hcov⟩ := nestedHT D hS hlS f j k tod hgood hb0 (fun hk => (hT.2.1 (notBaseT j k hk)).1)
  have hlU : (tU j).length < (wk2 (tP j) k).length := by simp [wk2]; omega
  obtain ⟨d, hd⟩ := LSidesOddUncond.alt_std_bottom_all D hS hA hAB hAnc f _ hgood (tU j) hlU
  have hb2 : below f (wk2 (tP j) k) (tU j) = f (tU j) := by simp only [below, if_pos hlU]
  obtain ⟨ht, hs⟩ := LSidesOddV.wk2_trailing (tP j) (h0T j) k
  have hH : ∀ m ≤ 2 * k + 1, ∃ E : Set Site,
      (LStepAssembly.oddPs D f (wk2 (tP j) k) false true)[k + 1 + 1 + hIdx (tP j) k m]? =
        some (⟨(f (tU j)).aEven, qPos (tP j) m, 0, E⟩ : Piece) ∧
      ∀ x ∈ E, hIdx (tP j) k m = 0 ∧ x - qPos (tP j) m ∈ paperStairAltA (2 * ((tP j).length : ℤ) + 1) ∧
        x - oStemPos (wk2 (tP j) k) false k ∈ (f (tU j)).tEven.dom := by
    intro m hm
    obtain ⟨e1, e2⟩ := LSidesOddH.head_at (tP j) (h0T j) k m hm
    obtain ⟨E, hE, hEp⟩ := oddL_headT D.S (fun u => (below f (wk2 (tP j) k) u).tOdd)
      (fun u => (below f (wk2 (tP j) k) u).tEven) (fun u => (below f (wk2 (tP j) k) u).aOdd)
      (fun u => (below f (wk2 (tP j) k) u).aEven) (wk2 (tP j) k) false true (hIdx (tP j) k m) (by rw [ht]; simpa using e2)
    simp only [ht, hs, regsT, regOdo, hb2, e1, LSidesOddH.headAffM_eq (tP j) (h0T j)] at hE hEp
    exact ⟨E, hE, hEp⟩
  choose! E hE hEp using hH
  choose! bq hbq using hn
  have hpar := SpecialCells.parents_threes (j + 1)
  -- the value on the heads
  have gh1 : ∀ m ≤ 2 * k + 1, ∀ y ∈ placedSites (hStringAt (hWordOf (tU j) true) 0),
      y + qPos (tP j) m ∈ (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κ).dom ∧
        y + qPos (tP j) m ∈ tod.dom := by
    intro m hm y hy
    obtain ⟨hya, -, -⟩ := hd y hy
    have hp : y + qPos (tP j) m ∈
        (⟨(f (tU j)).aEven, qPos (tP j) m, 0, E m⟩ : Piece).placed :=
      Finset.mem_image.2 ⟨y, hya, rfl⟩
    exact ⟨LSidesEven.mem_pieceUnion_of (hE m hm) hp, (hbq m hm y hy).1⟩
  have gh2 : ∀ m ≤ 2 * k + 1, ∀ y ∈ placedSites (hStringAt (hWordOf (tU j) true) 0), y + qPos (tP j) m ∉ E m →
      (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κ).val (y + qPos (tP j) m) =
        tod.val (y + qPos (tP j) m) + (κ (k + 1 + 1 + hIdx (tP j) k m) + d - bq m) := by
    intro m hm y hy hyE
    obtain ⟨hya, -, hyv⟩ := hd y hy
    have hp : y + qPos (tP j) m ∈
        (⟨(f (tU j)).aEven, qPos (tP j) m, 0, E m⟩ : Piece).placed :=
      Finset.mem_image.2 ⟨y, hya, rfl⟩
    obtain ⟨-, hv⟩ := hbq m hm y hy
    rw [LSidesEven.glued_val _ κ hag _ _ (hE m hm) _ hp hyE, hv]
    simp only [pieceVal, add_sub_cancel_right, hyv, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
    ring
  have gE : ∀ m ≤ 2 * k + 1, ∀ y, y + qPos (tP j) m ∈ E m →
      (gluedOdo (LStepAssembly.oddPs D f (wk2 (tP j) k) false true) κ).val (y + qPos (tP j) m) =
        tod.val (y + qPos (tP j) m) + cs := by
    intro m hm y hyE
    have g := hst k le_rfl _ (hEp m hm _ hyE).2.2
    rw [sub_add_cancel] at g
    exact g.2.2
  have hE0 : ∀ m ≤ 2 * k + 1, m < 2 * k + 1 → ∀ x, x ∉ E m := by
    intro m hm hlt x hx
    have h0 := (hEp m hm x hx).1
    simp only [hIdx, W1T, Bool.false_eq_true, if_false] at h0
    omega
  -- the sites shared by the copies
  have hq0 : (0 : GInt) ∈ placedSites (hStringAt (hWordOf (tU j) true) 0) := (LSidesOddH.bot_ends_even (tU j)).1
  have hqU : LSidesOddV.vU (tP j) ∈ placedSites (hStringAt (hWordOf (tU j) true) 0) := by
    have hpu : (parentsAt (tP j)).even = StandardClause.fracEven (tU j) :=
      (WeakStepAssembly.regsAt_parents (tP j)).2 (tU j) (by rw [regsT])
    simp only [LSidesOddV.vU, hpu]; exact (LSidesOddH.bot_ends_even (tU j)).2
  have hq11 : ((1 : ℤ), (1 : ℤ)) ∈ placedSites (hStringAt (hWordOf (tU j) true) 0) := by
    have hne := GlueStringDecomp.hStringAt_ne (hWordOf (tU j) true) 0
      (fun h => by have h1 := (hWordOf_head_last (tU j) true).1; rw [h] at h1; simp at h1)
    have := LSidesCorner.head_mem _ hne _ _ (hStringAt_head_q _ 0 (hWordOf_head_last (tU j) true).1)
      ((1 : ℤ), (1 : ℤ)) (by decide)
    simpa using this
  obtain ⟨hS0, -⟩ := hgood (tU j) hlU
  have h00 : (0 : GInt) ∈ (f (tU j)).tEven.dom :=
    side_mem_dom (WeakStepAssembly.slice_respects D f (tU j) hS0).2 .hPlus hq0
  -- the head `0` (`m = 2k+1`) and the last stem
  have hlast : κ (k + 1 + 1 + hIdx (tP j) k (2 * k + 1)) + d - bq (2 * k + 1) = cs := by
    have e : oStemPos (wk2 (tP j) k) false k = ((1 : ℤ), (1 : ℤ)) + qPos (tP j) (2 * k + 1) := by
      rw [LSidesOddTriple.stemPosM_eq (tP j) (h0T j) (W1T j), qT]
      simp only [LSidesOddV.vA, LSidesOddV.vU, LSidesOddV.vV, LSidesOddTriple.vB, hpar]
      ext <;> (simp [texV1Odd, texV1Even, texV2]; try ring)
    have hx0 : ((1 : ℤ), (1 : ℤ)) + qPos (tP j) (2 * k + 1) ∉ E (2 * k + 1) := by
      intro hx
      have h := (hEp _ le_rfl _ hx).2.1
      rw [add_sub_cancel_right] at h
      simp [paperStairAltA] at h
    have g1 := gh2 _ le_rfl _ hq11 hx0
    have g2 := (hst k le_rfl 0 h00).2.2
    rw [zero_add, e] at g2
    rw [g1] at g2
    linarith
  have hall : ∀ n ≤ 2 * k + 1, κ (k + 1 + 1 + hIdx (tP j) k (2 * k + 1 - n)) + d - bq (2 * k + 1 - n) = cs := by
    intro n
    induction n with
    | zero => intro; simpa using hlast
    | succ n ih =>
      intro hn
      have hm : 2 * k + 1 - n = (2 * k + 1 - (n + 1)) + 1 := by omega
      have ih' := ih (by omega)
      have g1 := gh2 (2 * k + 1 - (n + 1)) (by omega) _ hqU (hE0 _ (by omega) (by omega) _)
      have ex : LSidesOddV.vU (tP j) + qPos (tP j) (2 * k + 1 - (n + 1)) = 0 + qPos (tP j) (2 * k + 1 - n) := by
        rw [hm, qT, qT]; push_cast; rw [add_smul, one_smul]; abel
      rw [ex] at g1
      by_cases hx : 0 + qPos (tP j) (2 * k + 1 - n) ∈ E (2 * k + 1 - n)
      · rw [gE _ (by omega) _ hx] at g1
        linarith
      · rw [gh2 _ (by omega) _ hq0 hx, ih'] at g1
        linarith
  have hc : ∀ m ≤ 2 * k + 1, κ (k + 1 + 1 + hIdx (tP j) k m) + d - bq m = cs := by
    intro m hm
    have := hall (2 * k + 1 - m) (by omega)
    rwa [show 2 * k + 1 - (2 * k + 1 - m) = m by omega] at this
  refine ⟨cs, fun x hx => ?_⟩
  rcases hcov x hx with ⟨m, hm, hxm⟩ | hxb
  · obtain ⟨g1, g2⟩ := gh1 m hm _ hxm
    rw [sub_add_cancel] at g1 g2
    refine ⟨g1, g2, ?_⟩
    by_cases hxE : x - qPos (tP j) m + qPos (tP j) m ∈ E m
    · have g := gE m hm _ hxE
      rw [sub_add_cancel] at g
      exact g
    · have g := gh2 m hm _ hxm hxE
      rw [sub_add_cancel, hc m hm] at g
      exact g
  · unfold tripleBr at hxb
    have g := hbrc _ hxb
    rw [sub_add_cancel] at g
    exact g

end FLatticePaper.Tiles.LSidesOddHT
