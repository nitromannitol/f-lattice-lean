import FLatticePaper.Tiles.LPiecesAgreeAssembly
import FLatticePaper.Tiles.OddBasePrefixPlus
import FLatticePaper.Tiles.LSidesOddHTP

/-! # Half-turn pairing for odd base corrections

The exceptional staircase and the shifted bridge are preserved by the half-turn. Agreement of one family of pieces
transports across a piecewise half-turn that preserves the exceptional sets. -/

namespace FLatticePaper.Tiles.OddBasePrefixMinus

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (PiecesAgree)

/-- The exceptional staircase is invariant under the half-turn of the alternate base tile. -/
theorem stairAltA_halfTurn (d : ℤ) (x : Site) :
    ((4 - d, d) : Site) - x ∈ paperStairAltA d ↔ x ∈ paperStairAltA d := by
  simp only [paperStairAltA, Set.mem_union, Set.mem_setOf_eq, Prod.fst_sub, Prod.snd_sub]
  omega

/-- The shifted zero-tile bridges at an odd base prefix are paired by the half-turn. -/
theorem shifted_bridge_halfTurn (j k : ℕ) :
    let u := LSidesOddV.wk2 (LSidesOddTriple.tP j) k
    TileHalfTurnL.oBridgePos u true + LCorrections.oddBridgeShift true false true =
      TileHalfTurnStd.cOdd ((parentsAt u).current .odd) - ((1 : ℤ), (2 : ℤ)) -
        (TileHalfTurnL.oBridgePos u false + LCorrections.oddBridgeShift true false false) := by
  dsimp only
  obtain ⟨-, hs⟩ := LSidesOddV.wk2_trailing (LSidesOddTriple.tP j) (LSidesOddTriple.h0T j) k
  have hpar := SpecialCells.parents_threes (j + 1)
  have e := TileHalfTurnL.oBridge_rel (LSidesOddV.wk2 (LSidesOddTriple.tP j) k)
  rw [hs, hpar] at e
  rw [e]
  ext <;> (simp [LCorrections.oddBridgeShift, texV1Odd, texV2]; try ring)

/-- The trimmed first heads are paired by the half-turn whenever their last stems are paired. -/
theorem first_head_exception_halfTurn (d : ℤ) (T : PartialOdometer) (B a C hm hp sm sp : Site)
    (hT : TileHalfTurnStd.RawHT T B a)
    (hhead : hp = C - ((4 - d, d) : Site) - hm)
    (hstem : sp = C - B - sm) (y : Site) :
    ((C - y - hp ∈ paperStairAltA d ∧ C - y - sp ∈ T.dom) ↔
      (y - hm ∈ paperStairAltA d ∧ y - sm ∈ T.dom)) := by
  have hh : C - y - hp = ((4 - d, d) : Site) - (y - hm) := by rw [hhead]; abel
  have hs : C - y - sp = B - (y - sm) := by rw [hstem]; abel
  rw [hh, hs, stairAltA_halfTurn]
  have hd : B - (y - sm) ∈ T.dom ↔ y - sm ∈ T.dom := by
    constructor
    · intro h
      have h' := (hT (B - (y - sm)) h).1
      simpa using h'
    · intro h
      exact (hT _ h).1
  rw [hd]

/-- The half-turn relation for the first head, including its exceptional points in the last stem. -/
theorem first_head_pair (d : ℤ) (H T : PartialOdometer) (B a b C E hm hp sm sp am ap : Site)
    (hH : TileHalfTurnStd.RawHT H ((4 - d, d) : Site) b)
    (hT : TileHalfTurnStd.RawHT T B a)
    (hhead : hp = C - ((4 - d, d) : Site) - hm) (hstem : sp = C - B - sm)
    (haff : am + ap = E - b) :
    ∃ M : ℤ, ∀ y ∈ (⟨H, hm, am, {x | x - hm ∈ paperStairAltA d ∧ x - sm ∈ T.dom}⟩ : Piece).placed,
      y ∉ (⟨H, hm, am, {x | x - hm ∈ paperStairAltA d ∧ x - sm ∈ T.dom}⟩ : Piece).exc →
      C - y ∈ (⟨H, hp, ap, {x | x - hp ∈ paperStairAltA d ∧ x - sp ∈ T.dom}⟩ : Piece).placed ∧
      C - y ∉ (⟨H, hp, ap, {x | x - hp ∈ paperStairAltA d ∧ x - sp ∈ T.dom}⟩ : Piece).exc ∧
      2 * (JointGlue.pieceVal (⟨H, hp, ap, {x | x - hp ∈ paperStairAltA d ∧ x - sp ∈ T.dom}⟩ : Piece) (C - y) -
        JointGlue.pieceVal (⟨H, hm, am, {x | x - hm ∈ paperStairAltA d ∧ x - sm ∈ T.dom}⟩ : Piece) y) =
        dotS (-(2 : ℤ) • E) y + M := by
  obtain ⟨M, hM⟩ := TileHalfTurnGlue.std_pair H ((4 - d, d) : Site) b hH C hm hp am ap E hhead haff
  refine ⟨M, fun y hy hye => ?_⟩
  obtain ⟨hy1, -, hy3⟩ := hM y hy (by simp [stdPiece])
  refine ⟨hy1, ?_, hy3⟩
  exact fun he => hye ((first_head_exception_halfTurn d T B a C hm hp sm sp hT hhead hstem y).1 he)

/-- Agreement transports across a half-turn when every untrimmed point of each piece maps to an
untrimmed point of its partner, with a common affine correction. -/
theorem piecesAgree_of_halfTurn (ps qs : List Piece) (σ : ℕ → ℕ) (C E : Site) (κ : ℕ → ℤ)
    (h : PiecesAgree ps κ)
    (hpair : ∀ i q, qs[i]? = some q → ∃ p, ps[σ i]? = some p ∧ ∃ M : ℤ,
      ∀ y ∈ q.placed, y ∉ q.exc →
        C - y ∈ p.placed ∧ C - y ∉ p.exc ∧
          2 * (JointGlue.pieceVal p (C - y) - JointGlue.pieceVal q y) =
            dotS (-(2 : ℤ) • E) y + M) :
    ∃ κ' : ℕ → ℤ, PiecesAgree qs κ' := by
  classical
  have key : ∀ i, ∃ b : ℤ, ∀ q, qs[i]? = some q → ∃ p, ps[σ i]? = some p ∧
      ∀ y ∈ q.placed, y ∉ q.exc → C - y ∈ p.placed ∧ C - y ∉ p.exc ∧
        JointGlue.pieceVal q y = JointGlue.pieceVal p (C - y) + dotS E y + b := by
    intro i
    by_cases hi : i < qs.length
    · let q := qs[i]
      have hq : qs[i]? = some q := by simp [q]
      obtain ⟨p, hp, M, hM⟩ := hpair i q hq
      by_cases he : ∃ y, y ∈ q.placed ∧ y ∉ q.exc
      · obtain ⟨z, hz, hze⟩ := he
        refine ⟨JointGlue.pieceVal q z - JointGlue.pieceVal p (C - z) - dotS E z,
          fun q' hq' => ?_⟩
        have eq : q' = q := by rw [hq] at hq'; exact (Option.some.inj hq').symm
        subst q'
        refine ⟨p, hp, fun y hy hye => ?_⟩
        obtain ⟨hy1, hy2, hy3⟩ := hM y hy hye
        have hz3 := (hM z hz hze).2.2
        refine ⟨hy1, hy2, ?_⟩
        simp only [dotS, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hy3 hz3 ⊢
        linarith
      · refine ⟨0, fun q' hq' => ?_⟩
        have eq : q' = q := by rw [hq] at hq'; exact (Option.some.inj hq').symm
        subst q'
        exact ⟨p, hp, fun y hy hye => (he ⟨y, hy, hye⟩).elim⟩
    · refine ⟨0, fun q hq => ?_⟩
      rw [List.getElem?_eq_none (by omega)] at hq
      cases hq
  choose b hb using key
  refine ⟨fun i => κ (σ i) - b i, ?_⟩
  intro i j q r hq hr y hy hyr hye hyre
  obtain ⟨p, hp, hpy⟩ := hb i q hq
  obtain ⟨p', hp', hp'y⟩ := hb j r hr
  obtain ⟨h1, h2, h3⟩ := hpy y hy hye
  obtain ⟨h1', h2', h3'⟩ := hp'y y hyr hyre
  have hh := h (σ i) (σ j) p p' hp hp' (C - y) h1 h1' h2 h2'
  rw [h3, h3']
  linarith

/-- The exact exceptional set of each head at an odd base prefix. -/
theorem oddL_head_exception (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer)
    (u : Word) (b elong : Bool) (i : ℕ)
    (htr : (!(stripTrailing Digit.two u).isEmpty &&
      (stripTrailing Digit.two u).all (fun d => decide (d = Digit.three))) = true)
    (hi : i < 2 * (trailingCount Digit.two u + 1) - (if elong then 0 else 1)) :
    ∃ E : Set Site, (oddLPieces S pO pE aO aE u b elong)[trailingCount Digit.two u + 1 + 1 + i]? =
      some (⟨SurgicalWeak.regOdo S aO aE (SurgicalWeak.regsAt (stripTrailing Digit.two u)).2 false,
        ConnectedAltL.oHeadPos u b i, TileHalfTurnL.oAffAt u b (TileHalfTurnL.oHeadC u b i), E⟩ : Piece) ∧
      ∀ x, x ∈ E ↔ i = 0 ∧ x - ConnectedAltL.oHeadPos u b 0 ∈
        paperStairAltA (2 * ((stripTrailing Digit.two u).length : ℤ) + 1) ∧
        x - ConnectedAltL.oStemPos u b (trailingCount Digit.two u) ∈
          (SurgicalWeak.regOdo S pO pE (SurgicalWeak.regsAt (stripTrailing Digit.two u)).2 false).dom := by
  simp only [oddLPieces]
  rw [TileHalfTurnL.get_right _ _ _ (by simp) i, List.getElem?_map, List.getElem?_range hi]
  refine ⟨_, rfl, fun x => ?_⟩
  simp only [htr, Bool.true_and, beq_iff_eq]
  by_cases h : i = 0
  · subst i
    simp only [if_true, Set.mem_setOf_eq, true_and]
    constructor
    · rintro ⟨ha, hs⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨ha, by simpa [ConnectedAltL.oStemPos] using hz⟩
    · rintro ⟨ha, hs⟩
      refine ⟨ha, Finset.mem_image.2 ⟨x - ConnectedAltL.oStemPos u b (trailingCount Digit.two u), hs, ?_⟩⟩
      simp [ConnectedAltL.oStemPos]
  · simp [h]

/-- Corresponding heads, including the trimmed first heads, are paired under the half-turn. -/
theorem oddL_head_pair (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer)
    (u : Word) (elong : Bool) (i : ℕ) (B a b C E : Site)
    (htr : (!(stripTrailing Digit.two u).isEmpty &&
      (stripTrailing Digit.two u).all (fun d => decide (d = Digit.three))) = true)
    (hi : i < 2 * (trailingCount Digit.two u + 1) - (if elong then 0 else 1))
    (hT : TileHalfTurnStd.RawHT
      (SurgicalWeak.regOdo S pO pE (SurgicalWeak.regsAt (stripTrailing Digit.two u)).2 false) B a)
    (hH : TileHalfTurnStd.RawHT
      (SurgicalWeak.regOdo S aO aE (SurgicalWeak.regsAt (stripTrailing Digit.two u)).2 false)
      ((4 - (2 * ((stripTrailing Digit.two u).length : ℤ) + 1),
        2 * ((stripTrailing Digit.two u).length : ℤ) + 1) : Site) b)
    (hhead : ConnectedAltL.oHeadPos u true i = C -
      ((4 - (2 * ((stripTrailing Digit.two u).length : ℤ) + 1),
        2 * ((stripTrailing Digit.two u).length : ℤ) + 1) : Site) - ConnectedAltL.oHeadPos u false i)
    (hstem : ConnectedAltL.oStemPos u true (trailingCount Digit.two u) = C - B -
      ConnectedAltL.oStemPos u false (trailingCount Digit.two u))
    (haff : TileHalfTurnL.oAffAt u false (TileHalfTurnL.oHeadC u false i) +
      TileHalfTurnL.oAffAt u true (TileHalfTurnL.oHeadC u true i) = E - b) :
    ∃ p q : Piece,
      (oddLPieces S pO pE aO aE u false elong)[trailingCount Digit.two u + 1 + 1 + i]? = some p ∧
      (oddLPieces S pO pE aO aE u true elong)[trailingCount Digit.two u + 1 + 1 + i]? = some q ∧
      ∃ M : ℤ, ∀ y ∈ p.placed, y ∉ p.exc → C - y ∈ q.placed ∧ C - y ∉ q.exc ∧
        2 * (JointGlue.pieceVal q (C - y) - JointGlue.pieceVal p y) = dotS (-(2 : ℤ) • E) y + M := by
  obtain ⟨Em, hm, hem⟩ := oddL_head_exception S pO pE aO aE u false elong i htr hi
  obtain ⟨Ep, hp, hep⟩ := oddL_head_exception S pO pE aO aE u true elong i htr hi
  by_cases h : i = 0
  · subst i
    have em : Em = {x | x - ConnectedAltL.oHeadPos u false 0 ∈
        paperStairAltA (2 * ((stripTrailing Digit.two u).length : ℤ) + 1) ∧
        x - ConnectedAltL.oStemPos u false (trailingCount Digit.two u) ∈
          (SurgicalWeak.regOdo S pO pE (SurgicalWeak.regsAt (stripTrailing Digit.two u)).2 false).dom} := by
      ext x
      simpa using hem x
    have ep : Ep = {x | x - ConnectedAltL.oHeadPos u true 0 ∈
        paperStairAltA (2 * ((stripTrailing Digit.two u).length : ℤ) + 1) ∧
        x - ConnectedAltL.oStemPos u true (trailingCount Digit.two u) ∈
          (SurgicalWeak.regOdo S pO pE (SurgicalWeak.regsAt (stripTrailing Digit.two u)).2 false).dom} := by
      ext x
      simpa using hep x
    rw [em] at hm
    rw [ep] at hp
    refine ⟨_, _, hm, hp, ?_⟩
    exact first_head_pair _ _ _ B a b C E _ _ _ _ _ _ hH hT hhead hstem haff
  · have em : Em = ∅ := by ext x; simp [hem, h]
    have ep : Ep = ∅ := by ext x; simp [hep, h]
    rw [em] at hm
    rw [ep] at hp
    refine ⟨_, _, hm, hp, ?_⟩
    exact TileHalfTurnGlue.std_pair _ _ _ hH _ _ _ _ _ _ hhead haff

/-- The heads at `3^(j+1) 2^k` are paired by the half-turn of the odd child. -/
theorem odd_base_head_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (j k : ℕ)
    (hg : JointInduction.GoodBelow D f (LSidesOddV.wk2 (LSidesOddTriple.tP j) k).length)
    (elong : Bool) (i : ℕ) (hi : i < 2 * (k + 1) - (if elong then 0 else 1)) :
    ∃ p q : Piece,
      (LStepAssembly.oddPs D f (LSidesOddV.wk2 (LSidesOddTriple.tP j) k) false elong)[k + 1 + 1 + i]? = some p ∧
      (LStepAssembly.oddPs D f (LSidesOddV.wk2 (LSidesOddTriple.tP j) k) true elong)[k + 1 + 1 + i]? = some q ∧
      ∃ M : ℤ, ∀ y ∈ p.placed, y ∉ p.exc →
        TileHalfTurnStd.cOdd ((parentsAt (LSidesOddV.wk2 (LSidesOddTriple.tP j) k)).current .odd) - y ∈ q.placed ∧
        TileHalfTurnStd.cOdd ((parentsAt (LSidesOddV.wk2 (LSidesOddTriple.tP j) k)).current .odd) - y ∉ q.exc ∧
        2 * (JointGlue.pieceVal q
          (TileHalfTurnStd.cOdd ((parentsAt (LSidesOddV.wk2 (LSidesOddTriple.tP j) k)).current .odd) - y) -
          JointGlue.pieceVal p y) =
          dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (LSidesOddV.wk2 (LSidesOddTriple.tP j) k)).current .odd)) y + M := by
  let u := LSidesOddV.wk2 (LSidesOddTriple.tP j) k
  obtain ⟨ht, hs⟩ := LSidesOddV.wk2_trailing (LSidesOddTriple.tP j) (LSidesOddTriple.h0T j) k
  have htr : (!(stripTrailing Digit.two u).isEmpty &&
      (stripTrailing Digit.two u).all (fun d => decide (d = Digit.three))) = true := by
    dsimp only [u]
    rw [hs]
    simp [LSidesOddTriple.tP]
  have hpre : stripTrailing Digit.two u = LSidesOddTriple.tU j ++ [Digit.three] := by
    dsimp only [u]
    rw [hs, LSidesOddTriple.tP_snoc]
  have hlt : (LSidesOddTriple.tU j).length < u.length := by
    simp only [u, LSidesOddV.wk2, LSidesOddTriple.tP, LSidesOddTriple.tU, List.length_append, List.length_replicate]
    omega
  have hb : below f u (LSidesOddTriple.tU j) = f (LSidesOddTriple.tU j) := by
    simp only [below, if_pos hlt]
  have hr : (SurgicalWeak.regsAt (stripTrailing Digit.two u)).2 = some (LSidesOddTriple.tU j) := by
    change (SurgicalWeak.regsAt (stripTrailing Digit.two (LSidesOddV.wk2 (LSidesOddTriple.tP j) k))).2 = _
    rw [hs, LSidesOddTriple.regsT]
  have hT := TileHalfTurnInput.raw_reg_even D hS hA f _ hg _ (LSidesOddTriple.tU j) hr hlt
  have hH := (TileHalfTurnInput.raw_below D hS hA f _ hg (LSidesOddTriple.tU j) hlt).2.2.2
  have hD : altD (LSidesOddTriple.tU j) false =
      ((4 - (2 * ((stripTrailing Digit.two u).length : ℤ) + 1),
        2 * ((stripTrailing Digit.two u).length : ℤ) + 1) : Site) := by
    rw [LSidesOddHTP.altD_triple]
    change ((1 - 2 * (j : ℤ)), (2 * (j : ℤ) + 3)) = _
    change stripTrailing Digit.two (LSidesOddV.wk2 (LSidesOddTriple.tP j) k) = _ at hs
    rw [hs]
    ext <;> simp [LSidesOddTriple.tP] <;> ring
  rw [hD] at hH
  have hSt := TileHalfTurnAlt.flip_off (TileHalfTurnL.oStem_rel u k)
  have hHd := TileHalfTurnAlt.flip_off (TileHalfTurnL.oHead_rel u (LSidesOddTriple.tU j) Digit.three (by decide) hpre i)
  rw [hD] at hHd
  have hAff := (add_comm _ _).trans (TileHalfTurnL.oHeadAff_rel u (LSidesOddTriple.tU j) Digit.three (by decide) hpre i)
  have hti : trailingCount Digit.two u = k := ht
  have res := oddL_head_pair D.S (fun v => (below f u v).tOdd) (fun v => (below f u v).tEven)
    (fun v => (below f u v).aOdd) (fun v => (below f u v).aEven) u elong i
    (TileHalfTurnStd.cEven (parentsAt (stripTrailing Digit.two u)).even)
    (TileHalfTurnStd.aF (parentsAt (stripTrailing Digit.two u)).even)
    (altE (LSidesOddTriple.tU j)) (TileHalfTurnStd.cOdd ((parentsAt u).current .odd))
    (TileHalfTurnStd.aF ((parentsAt u).current .odd)) htr (by rw [hti]; exact hi)
    (by simpa [SurgicalWeak.regOdo, hr, hb] using hT)
    (by simpa [SurgicalWeak.regOdo, hr, hb] using hH) hHd (by simpa [hti] using hSt) hAff
  simpa only [LStepAssembly.oddPs, hti] using res

/-- Each minus piece at an odd base prefix is paired with the plus piece at the same index. -/
theorem odd_base_piece_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (j k : ℕ)
    (hg : JointInduction.GoodBelow D f (LSidesOddV.wk2 (LSidesOddTriple.tP j) k).length) (elong : Bool)
    (i : ℕ) (p : Piece)
    (hp : (LStepAssembly.oddPs D f (LSidesOddV.wk2 (LSidesOddTriple.tP j) k) false elong)[i]? = some p) :
    ∃ q : Piece, (LStepAssembly.oddPs D f (LSidesOddV.wk2 (LSidesOddTriple.tP j) k) true elong)[i]? = some q ∧
      ∃ M : ℤ, ∀ y ∈ p.placed, y ∉ p.exc →
        TileHalfTurnStd.cOdd ((parentsAt (LSidesOddV.wk2 (LSidesOddTriple.tP j) k)).current .odd) - y ∈ q.placed ∧
        TileHalfTurnStd.cOdd ((parentsAt (LSidesOddV.wk2 (LSidesOddTriple.tP j) k)).current .odd) - y ∉ q.exc ∧
        2 * (JointGlue.pieceVal q
          (TileHalfTurnStd.cOdd ((parentsAt (LSidesOddV.wk2 (LSidesOddTriple.tP j) k)).current .odd) - y) -
          JointGlue.pieceVal p y) =
          dotS (-(2 : ℤ) • TileHalfTurnStd.aF ((parentsAt (LSidesOddV.wk2 (LSidesOddTriple.tP j) k)).current .odd)) y + M := by
  let u := LSidesOddV.wk2 (LSidesOddTriple.tP j) k
  obtain ⟨ht, hs⟩ := LSidesOddV.wk2_trailing (LSidesOddTriple.tP j) (LSidesOddTriple.h0T j) k
  have hW : W1Odd u = false := by
    dsimp only [u]
    rw [JointRot.W1Odd_append_replicate (LSidesOddTriple.tP j) k Digit.two (by decide), LSidesOddTriple.W1T]
  have htr : (!(stripTrailing Digit.two u).isEmpty &&
      (stripTrailing Digit.two u).all (fun d => decide (d = Digit.three))) = true := by
    dsimp only [u]
    rw [hs]
    simp [LSidesOddTriple.tP]
  have hlt : (LSidesOddTriple.tU j).length < u.length := by
    simp only [u, LSidesOddV.wk2, LSidesOddTriple.tP, LSidesOddTriple.tU, List.length_append, List.length_replicate]
    omega
  have hb : below f u (LSidesOddTriple.tU j) = f (LSidesOddTriple.tU j) := by
    simp only [below, if_pos hlt]
  have hr : (SurgicalWeak.regsAt (stripTrailing Digit.two u)).2 = some (LSidesOddTriple.tU j) := by
    change (SurgicalWeak.regsAt (stripTrailing Digit.two (LSidesOddV.wk2 (LSidesOddTriple.tP j) k))).2 = _
    rw [hs, LSidesOddTriple.regsT]
  have hr0 : (SurgicalWeak.regsAt (stripTrailing Digit.two u)).1 = none := by
    change (SurgicalWeak.regsAt (stripTrailing Digit.two (LSidesOddV.wk2 (LSidesOddTriple.tP j) k))).1 = _
    rw [hs, LSidesOddTriple.regsT]
  have hT := TileHalfTurnInput.raw_reg_even D hS hA f _ hg _ (LSidesOddTriple.tU j) hr hlt
  have hEntry : ∀ b : Bool, (∀ m ≤ k, (LStepAssembly.oddPs D f u b elong)[m]? =
      some (stdPiece (f (LSidesOddTriple.tU j)).tEven (ConnectedAltL.oStemPos u b m)
        (TileHalfTurnL.oAffAt u b (TileHalfTurnL.oStemC u b m)))) ∧
    (LStepAssembly.oddPs D f u b elong)[k + 1]? =
      some (stdPiece WeakStepPaper.paperS.zeroO
        (TileHalfTurnL.oBridgePos u b + LCorrections.oddBridgeShift true false b)
        (TileHalfTurnL.oAffAt u b (TileHalfTurnL.oBridgeC u b))) := by
    intro b
    obtain ⟨h1, h2⟩ := LSidesOddTriple.oddL_entriesT D.S (fun v => (below f u v).tOdd)
      (fun v => (below f u v).tEven) (fun v => (below f u v).aOdd) (fun v => (below f u v).aEven) u b elong htr
    have htu : trailingCount Digit.two u = k := ht
    rw [htu] at h1 h2
    simp only [hr, hr0, SurgicalWeak.regOdo, hb, hW] at h1 h2
    rw [hS] at h2
    exact ⟨h1, by simpa only [LStepAssembly.oddPs, hS] using h2⟩
  by_cases his : i ≤ k
  · rw [(hEntry false).1 i his, Option.some.injEq] at hp
    subst p
    refine ⟨_, (hEntry true).1 i his, ?_⟩
    exact TileHalfTurnGlue.std_pair _ _ _ hT _ _ _ _ _ _
      (TileHalfTurnAlt.flip_off (TileHalfTurnL.oStem_rel u i))
      ((add_comm _ _).trans (TileHalfTurnL.oStemAff_rel u i))
  · by_cases hib : i = k + 1
    · subst i
      rw [(hEntry false).2, Option.some.injEq] at hp
      subst p
      refine ⟨_, (hEntry true).2, ?_⟩
      have hoff := shifted_bridge_halfTurn j k
      have haff : TileHalfTurnL.oAffAt u false (TileHalfTurnL.oBridgeC u false) +
          TileHalfTurnL.oAffAt u true (TileHalfTurnL.oBridgeC u true) =
            TileHalfTurnStd.aF ((parentsAt u).current .odd) - ((0 : ℤ), (-1 : ℤ)) := by
        rw [add_comm, TileHalfTurnL.oBridgeAff_rel]
        rw [hs, SpecialCells.parents_threes]
        rfl
      exact TileHalfTurnGlue.std_pair _ _ _ LSidesOddHTP.raw_zero _ _ _ _ _ _ hoff haff
    · obtain ⟨r, rfl⟩ : ∃ r, i = k + 1 + 1 + r := ⟨i - (k + 1 + 1), by omega⟩
      by_cases hir : r < 2 * (k + 1) - (if elong then 0 else 1)
      · obtain ⟨p', q, hp', hq, hpair⟩ := odd_base_head_pair D hS hA f j k hg elong r hir
        rw [hp', Option.some.injEq] at hp
        subst p
        exact ⟨q, hq, hpair⟩
      · have hlen : (LStepAssembly.oddPs D f u false elong).length =
            k + 1 + 1 + (2 * (k + 1) - (if elong then 0 else 1)) := by
          simp [LStepAssembly.oddPs, oddLPieces, show trailingCount Digit.two u = k from ht]
          omega
        have hnone : (LStepAssembly.oddPs D f u false elong)[k + 1 + 1 + r]? = none :=
          List.getElem?_eq_none (by rw [hlen]; omega)
        rw [hnone] at hp
        cases hp

/-- Agreement of the plus odd correction at the base prefixes implies agreement of the minus correction. -/
theorem odd_base_prefix_agree_minus_of_plus (D : JointData) (elong : Bool)
    (hplus : LPiecesAgreeAssembly.OddBasePrefixAgree D true elong) :
    LPiecesAgreeAssembly.OddBasePrefixAgree D false elong := by
  intro hS hA hAB f m k hg
  obtain ⟨κ, hκ⟩ := hplus hS hA hAB f m k hg
  have hpair := odd_base_piece_pair D hS hA f m k hg elong
  have hres := piecesAgree_of_halfTurn
    (LStepAssembly.oddPs D f (LSidesOddV.wk2 (LSidesOddTriple.tP m) k) true elong)
    (LStepAssembly.oddPs D f (LSidesOddV.wk2 (LSidesOddTriple.tP m) k) false elong) id
    (TileHalfTurnStd.cOdd ((parentsAt (LSidesOddV.wk2 (LSidesOddTriple.tP m) k)).current .odd))
    (TileHalfTurnStd.aF ((parentsAt (LSidesOddV.wk2 (LSidesOddTriple.tP m) k)).current .odd)) κ
    (by simpa [LSidesOddV.wk2, LSidesOddTriple.tP] using hκ) (by simpa using hpair)
  simpa [LSidesOddV.wk2, LSidesOddTriple.tP] using hres

/-- The minus odd correction pieces agree at every odd base prefix, for either length. -/
theorem odd_base_prefix_agree_minus (D : JointData) (elong : Bool) :
    LPiecesAgreeAssembly.OddBasePrefixAgree D false elong :=
  odd_base_prefix_agree_minus_of_plus D elong (OddBasePrefixPlus.odd_base_prefix_agree_plus D elong)

end FLatticePaper.Tiles.OddBasePrefixMinus
