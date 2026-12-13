import FLatticePaper.Tiles.LAdjacency
import FLatticePaper.Tiles.LTriangle

/-! # The compatibility of the L-corrected decompositions at a prefix that is not a base word

For `w = pre 2^k` (`OddLDefined w`, `pre` not a base word), the pieces of `oddPs D f w plus elong` agree with explicit constants
(`oddPs_agree`), given an odometer respecting the alternate decomposition at `pre` and the adjacency of the pieces
(`LAdjacency.LAdjacencyInput`):
* the stems are the copies of the even tile odometer of the even register of `pre` along `±v_{q,2}`, compatible by
  `TileTranslation` (the second period);
* the heads are the copies of its alternate tile odometer along `∓v_{q,1}`, compatible by `AltLatticeEven` (the first period);
* the last stem, the bridge and the first head are a translate of three pieces of the alternate decomposition at `pre`
  (`LTriangle.odd_triangle`), so they agree with the constants of that decomposition (`LTransport.transport_val`). -/

namespace FLatticePaper.Tiles.LPiecesGeneric

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (pieceVal PiecesAgree)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SurgicalWeak (regOdo regsAt)
open FLatticePaper.Tiles.ConnectedAltL (oStemPos oHeadPos eStemPos eHeadPos)
open FLatticePaper.Tiles.TileHalfTurnL (oBridgePos oAffAt oStemC oBridgeC oHeadC eBridgePos eAffAt eStemC eBridgeC eHeadC)

/-- The compatibility along `-v`. -/
theorem compat_neg (R : PartialOdometer) (v b : Site) (c : ℤ)
    (h : ∀ x, x ∈ R.dom → x + v ∈ R.dom → R.val (x + v) - R.val x - dotS b x = c) :
    ∀ x, x ∈ R.dom → x + -v ∈ R.dom → R.val (x + -v) - R.val x - dotS (-b) x = -c + dotS b v := by
  intro x h1 h2
  have e := h (x + -v) h2 (by rwa [neg_add_cancel_right])
  rw [neg_add_cancel_right] at e
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at e ⊢
  linarith

/-- The second period of a standard tile odometer, with its constant. -/
theorem compat_v2 (o : PartialOdometer) (v1 v2 a2 : Site) (h : TileTranslation o v1 v2 a2) :
    ∃ c : ℤ, ∀ x, x ∈ o.dom → x + v2 ∈ o.dom → o.val (x + v2) - o.val x - dotS a2 x = c := by
  obtain ⟨α, β, -, -, h2⟩ := h
  refine ⟨dotS α v2 - h0 v2, fun x hx hxv => ?_⟩
  have e := h2 x hx hxv
  simp only [normed, dotS, Prod.fst_add, Prod.snd_add] at e ⊢
  linarith

theorem compat_of_lsc (o : PartialOdometer) (v a : Site) (h : LatticeSelfCompatible o v a) :
    ∃ c : ℤ, ∀ x, x ∈ o.dom → x + v ∈ o.dom → o.val (x + v) - o.val x - dotS a x = c := h

/-- The compatibility along `v` or `-v`, by a sign. -/
theorem compat_sign (R : PartialOdometer) (v b : Site) (s : Bool)
    (h : ∃ c : ℤ, ∀ x, x ∈ R.dom → x + v ∈ R.dom → R.val (x + v) - R.val x - dotS b x = c) :
    ∃ c : ℤ, ∀ x, x ∈ R.dom → x + (if s then v else -v) ∈ R.dom →
      R.val (x + (if s then v else -v)) - R.val x - dotS (if s then b else -b) x = c := by
  obtain ⟨c, hc⟩ := h
  cases s
  · exact ⟨_, compat_neg R v b c hc⟩
  · exact ⟨c, hc⟩

theorem tileAltOdd_exc (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer)
    (lO : Word → Bool → Bool → PartialOdometer) (w : Word) : ∀ q ∈ tileAltOddPieces S pO pE aO aE lO w, q.exc = ∅ := by
  intro q hq
  simp only [tileAltOddPieces, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl) | hq
  all_goals try rfl
  split at hq
  · simp at hq
  · simp only [List.mem_singleton] at hq; rw [hq]; rfl

/-- The alternate decomposition at a prefix depends on the register odometers only (the prefix is not corrected). -/
theorem tileAltOdd_congr (S : SurgicalWeak.WeakData) (pO pE aO aE pO' pE' aO' aE' : Word → PartialOdometer)
    (lO lO' : Word → Bool → Bool → PartialOdometer) (v u1 u2 : Word)
    (hc : decide (v.getLast? = some Digit.two) = false) (h1 : (regsAt v).1 = some u1) (h2 : (regsAt v).2 = some u2)
    (e1 : pO u1 = pO' u1) (e2 : pE u2 = pE' u2) (e3 : aE u2 = aE' u2) :
    tileAltOddPieces S pO pE aO aE lO v = tileAltOddPieces S pO' pE' aO' aE' lO' v := by
  simp only [tileAltOddPieces, hc, h1, h2, regOdo, e1, e2, e3, Bool.false_eq_true, if_false]

theorem slot_of_map (L : List Piece) (s : ℕ) (P : Piece) (t da : Site) (h : some P = L[s]?.map (LTriangle.mv t da)) :
    ∃ q, L[s]? = some q ∧ P = LTriangle.mv t da q := by
  rcases e : L[s]? with _ | q
  · rw [e] at h; simp at h
  · rw [e] at h; exact ⟨q, rfl, Option.some.inj h⟩

theorem mem_placed_mv (q : Piece) (t da y : Site) : y ∈ (LTriangle.mv t da q).placed ↔ y - t ∈ q.placed :=
  LTransport.mem_placed_sub q t y

set_option maxHeartbeats 400000 in
/-- **The odd L pieces agree**, at a prefix that is not a base word, given an odometer respecting the alternate decomposition at
the prefix and the adjacency of the pieces. -/
theorem oddPs_agree (D : JointData) (f : Word → JSlice) (w : Word) (hg : GoodBelow D f w.length) (plus elong : Bool)
    (hpre : ¬ IsBase (stripTrailing Digit.two w)) (A : PartialOdometer)
    (hA : RespectsPieces A (tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) (stripTrailing Digit.two w)))
    (hadj : ∀ (i j : ℕ) (p q : Piece), i < j → (LStepAssembly.oddPs D f w plus elong)[i]? = some p →
      (LStepAssembly.oddPs D f w plus elong)[j]? = some q → ∀ x, x ∈ p.placed → x ∈ q.placed →
        LAgree.LEdge (trailingCount Digit.two w) i j) :
    ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.oddPs D f w plus elong) κ := by
  obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := JointRot.regs_some _ hpre
  have l1 := JointInduction.regsAt_lt _ u1 (Or.inl h1)
  have l2 := JointInduction.regsAt_lt _ u2 (Or.inr h2)
  have lp := JointRot.stripTrailing_length_le Digit.two w
  have lw1 : u1.length < w.length := by omega
  have lw2 : u2.length < w.length := by omega
  have hreg := LTriangle.not_all _ hpre Digit.three (Or.inl rfl)
  have hnh : 0 < 2 * (trailingCount Digit.two w + 1) - (if elong then 0 else 1) := by split_ifs <;> omega
  have hq : (parentsAt (stripTrailing Digit.two w)).even = StandardClause.fracEven u2 :=
    (WeakStepAssembly.regsAt_parents _).2 u2 h2
  -- the decomposition as a chain and a triangle
  have hL : LStepAssembly.oddPs D f w plus elong = LAgree.chainTri (f u2).tEven (f u2).aEven
      (stdPiece (f u1).tOdd (oBridgePos w plus) (oAffAt w plus (oBridgeC w plus))) (trailingCount Digit.two w)
      (2 * (trailingCount Digit.two w + 1) - (if elong then 0 else 1)) (oStemPos w plus)
      (fun j => oAffAt w plus (oStemC w plus j)) (oHeadPos w plus) (fun m => oAffAt w plus (oHeadC w plus m)) := by
    show oddLPieces _ _ _ _ _ w plus elong = _
    rw [TileHalfTurnL.oLP_eq _ _ _ _ _ w plus elong hreg]
    simp only [h1, h2, regOdo, JointRot.below_of_lt f w u1 lw1, JointRot.below_of_lt f w u2 lw2]
    rfl
  have hL' : oddLPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) w plus elong = LAgree.chainTri (f u2).tEven (f u2).aEven
      (stdPiece (f u1).tOdd (oBridgePos w plus) (oAffAt w plus (oBridgeC w plus))) (trailingCount Digit.two w)
      (2 * (trailingCount Digit.two w + 1) - (if elong then 0 else 1)) (oStemPos w plus)
      (fun j => oAffAt w plus (oStemC w plus j)) (oHeadPos w plus) (fun m => oAffAt w plus (oHeadC w plus m)) := hL
  -- the triangle
  obtain ⟨t, da, hT1, hT2, hT3⟩ := LTriangle.odd_triangle D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) w plus elong hpre
  rw [hL', LAgree.get_stem _ _ _ _ _ _ _ _ _ _ le_rfl] at hT1
  rw [hL', LAgree.get_bridge] at hT2
  rw [hL', show trailingCount Digit.two w + 2 = trailingCount Digit.two w + 2 + 0 from rfl, LAgree.get_head,
    if_pos hnh] at hT3
  obtain ⟨qS, hqS, eS⟩ := slot_of_map _ _ _ _ _ hT1
  obtain ⟨qB, hqB, eB⟩ := slot_of_map _ _ _ _ _ hT2
  obtain ⟨qH, hqH, eH⟩ := slot_of_map _ _ _ _ _ hT3
  obtain ⟨cS', hcS'⟩ := LTransport.transport_val A _ hA qS (List.mem_of_getElem? hqS)
    (tileAltOdd_exc _ _ _ _ _ _ _ qS (List.mem_of_getElem? hqS)) t da
  obtain ⟨cB', hcB'⟩ := LTransport.transport_val A _ hA qB (List.mem_of_getElem? hqB)
    (tileAltOdd_exc _ _ _ _ _ _ _ qB (List.mem_of_getElem? hqB)) t da
  obtain ⟨cH', hcH'⟩ := LTransport.transport_val A _ hA qH (List.mem_of_getElem? hqH)
    (tileAltOdd_exc _ _ _ _ _ _ _ qH (List.mem_of_getElem? hqH)) t da
  -- the chains
  have htt : TileTranslation (f u2).tEven (vQ1 (stripTrailing Digit.two w)) (vQ2 (stripTrailing Digit.two w))
      (aQ2 (stripTrailing Digit.two w)) := by
    simp only [vQ1, vQ2, aQ2, hq]; exact (hg u2 lw2).2.2.1.2.1
  obtain ⟨cS, hcS⟩ := compat_sign _ _ _ plus (compat_v2 _ _ _ _ htt)
  have hal : LatticeSelfCompatible (f u2).aEven (vQ1 (stripTrailing Digit.two w)) 0 := by
    simp only [vQ1, hq]; exact (hg u2 lw2).2.2.2.2.2.2.1
  obtain ⟨cH, hcH⟩ : ∃ c : ℤ, ∀ x, x ∈ (f u2).aEven.dom →
      x + (if W1Odd w == plus then -vQ1 (stripTrailing Digit.two w) else vQ1 (stripTrailing Digit.two w)) ∈ (f u2).aEven.dom →
      (f u2).aEven.val (x + (if W1Odd w == plus then -vQ1 (stripTrailing Digit.two w) else vQ1 (stripTrailing Digit.two w))) -
        (f u2).aEven.val x - dotS 0 x = c := by
    obtain ⟨c, hc⟩ := hal
    rcases Bool.eq_false_or_eq_true (W1Odd w == plus) with h | h <;> simp only [h, if_true, Bool.false_eq_true, if_false]
    · have := compat_neg _ _ _ c hc
      rw [neg_zero] at this
      exact ⟨_, this⟩
    · exact ⟨c, hc⟩
  rw [hL]
  refine LAgree.chain_tri_agree (f u2).tEven (f u2).aEven _ _ _ hnh _ _ _ _ _ _ _ 0
    (fun j => LTriangle.odd_stem_step w plus j)
    (fun i => ⟨(LTriangle.odd_head_step w plus i).1, by rw [(LTriangle.odd_head_step w plus i).2, add_zero]⟩)
    cS cH hcS hcH cS' cB' cH' ?_ ?_ ?_ (by rw [← hL]; exact hadj)
  · intro y hy1 hy2
    rw [eS] at hy1 ⊢; rw [eB] at hy2 ⊢
    have e1 := hcS' y ((mem_placed_mv _ _ _ _).1 hy1)
    have e2 := hcB' y ((mem_placed_mv _ _ _ _).1 hy2)
    simp only [LTriangle.mv] at e1 e2 ⊢
    linarith
  · intro y hy1 hy2
    rw [eS] at hy1 ⊢; rw [eH] at hy2 ⊢
    have e1 := hcS' y ((mem_placed_mv _ _ _ _).1 hy1)
    have e2 := hcH' y ((mem_placed_mv _ _ _ _).1 hy2)
    simp only [LTriangle.mv] at e1 e2 ⊢
    linarith
  · intro y hy1 hy2
    rw [eB] at hy1 ⊢; rw [eH] at hy2 ⊢
    have e1 := hcB' y ((mem_placed_mv _ _ _ _).1 hy1)
    have e2 := hcH' y ((mem_placed_mv _ _ _ _).1 hy2)
    simp only [LTriangle.mv] at e1 e2 ⊢
    linarith

/-- The first period of a standard tile odometer, with its constant. -/
theorem compat_v1 (o : PartialOdometer) (v1 v2 a2 : Site) (h : TileTranslation o v1 v2 a2) :
    ∃ c : ℤ, ∀ x, x ∈ o.dom → x + v1 ∈ o.dom → o.val (x + v1) - o.val x - dotS 0 x = c := by
  obtain ⟨α, β, -, h1, -⟩ := h
  refine ⟨dotS α v1, fun x hx hxv => ?_⟩
  have e := h1 x hx hxv
  simp only [normed, dotS, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at e ⊢
  linarith

theorem tileAltEven_exc (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer)
    (lE : Word → Bool → Bool → PartialOdometer) (w : Word) : ∀ q ∈ tileAltEvenPieces S pO pE aO aE lE w, q.exc = ∅ := by
  intro q hq
  simp only [tileAltEvenPieces, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl) | hq
  all_goals try rfl
  split at hq
  · simp at hq
  · simp only [List.mem_singleton] at hq; rw [hq]; rfl

theorem tileAltEven_congr (S : SurgicalWeak.WeakData) (pO pE aO aE pO' pE' aO' aE' : Word → PartialOdometer)
    (lE lE' : Word → Bool → Bool → PartialOdometer) (v u1 u2 : Word)
    (hc : decide (v.getLast? = some Digit.three) = false) (h1 : (regsAt v).1 = some u1) (h2 : (regsAt v).2 = some u2)
    (e1 : pO u1 = pO' u1) (e2 : pE u2 = pE' u2) (e3 : aO u1 = aO' u1) :
    tileAltEvenPieces S pO pE aO aE lE v = tileAltEvenPieces S pO' pE' aO' aE' lE' v := by
  simp only [tileAltEvenPieces, hc, h1, h2, regOdo, e1, e2, e3, Bool.false_eq_true, if_false]

set_option maxHeartbeats 400000 in
/-- **The even L pieces agree**, at a prefix that is not a base word, given an odometer respecting the alternate decomposition
at the prefix and the adjacency of the pieces. -/
theorem evenPs_agree (D : JointData) (f : Word → JSlice) (w : Word) (hg : GoodBelow D f w.length) (plus elong : Bool)
    (hpre : ¬ IsBase (stripTrailing Digit.three w)) (A : PartialOdometer)
    (hA : RespectsPieces A (tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) (stripTrailing Digit.three w)))
    (hadj : ∀ (i j : ℕ) (p q : Piece), i < j → (LStepAssembly.evenPs D f w plus elong)[i]? = some p →
      (LStepAssembly.evenPs D f w plus elong)[j]? = some q → ∀ x, x ∈ p.placed → x ∈ q.placed →
        LAgree.LEdge (trailingCount Digit.three w) i j) :
    ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.evenPs D f w plus elong) κ := by
  obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := JointRot.regs_some _ hpre
  have l1 := JointInduction.regsAt_lt _ u1 (Or.inl h1)
  have l2 := JointInduction.regsAt_lt _ u2 (Or.inr h2)
  have lp := JointRot.stripTrailing_length_le Digit.three w
  have lw1 : u1.length < w.length := by omega
  have lw2 : u2.length < w.length := by omega
  have hreg := LTriangle.not_all _ hpre Digit.two (Or.inr rfl)
  have hnh : 0 < 2 * (trailingCount Digit.three w + 1) - (if elong then 0 else 1) := by split_ifs <;> omega
  have hp : (parentsAt (stripTrailing Digit.three w)).odd = StandardClause.fracOdd u1 :=
    (WeakStepAssembly.regsAt_parents _).1 u1 h1
  have hL : LStepAssembly.evenPs D f w plus elong = LAgree.chainTri (f u1).tOdd (f u1).aOdd
      (stdPiece (f u2).tEven (eBridgePos w plus) (eAffAt w plus (eBridgeC w plus))) (trailingCount Digit.three w)
      (2 * (trailingCount Digit.three w + 1) - (if elong then 0 else 1)) (eStemPos w plus)
      (fun j => eAffAt w plus (eStemC w plus j)) (eHeadPos w plus) (fun m => eAffAt w plus (eHeadC w plus m)) := by
    show evenLPieces _ _ _ _ _ w plus elong = _
    rw [TileHalfTurnL.eLP_eq _ _ _ _ _ w plus elong hreg]
    simp only [h1, h2, regOdo, JointRot.below_of_lt f w u1 lw1, JointRot.below_of_lt f w u2 lw2]
    rfl
  have hL' : evenLPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) w plus elong = LAgree.chainTri (f u1).tOdd (f u1).aOdd
      (stdPiece (f u2).tEven (eBridgePos w plus) (eAffAt w plus (eBridgeC w plus))) (trailingCount Digit.three w)
      (2 * (trailingCount Digit.three w + 1) - (if elong then 0 else 1)) (eStemPos w plus)
      (fun j => eAffAt w plus (eStemC w plus j)) (eHeadPos w plus) (fun m => eAffAt w plus (eHeadC w plus m)) := hL
  obtain ⟨t, da, hT1, hT2, hT3⟩ := LTriangle.even_triangle D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w plus elong hpre
  rw [hL', LAgree.get_stem _ _ _ _ _ _ _ _ _ _ le_rfl] at hT1
  rw [hL', LAgree.get_bridge] at hT2
  rw [hL', show trailingCount Digit.three w + 2 = trailingCount Digit.three w + 2 + 0 from rfl, LAgree.get_head,
    if_pos hnh] at hT3
  obtain ⟨qS, hqS, eS⟩ := slot_of_map _ _ _ _ _ hT1
  obtain ⟨qB, hqB, eB⟩ := slot_of_map _ _ _ _ _ hT2
  obtain ⟨qH, hqH, eH⟩ := slot_of_map _ _ _ _ _ hT3
  obtain ⟨cS', hcS'⟩ := LTransport.transport_val A _ hA qS (List.mem_of_getElem? hqS)
    (tileAltEven_exc _ _ _ _ _ _ _ qS (List.mem_of_getElem? hqS)) t da
  obtain ⟨cB', hcB'⟩ := LTransport.transport_val A _ hA qB (List.mem_of_getElem? hqB)
    (tileAltEven_exc _ _ _ _ _ _ _ qB (List.mem_of_getElem? hqB)) t da
  obtain ⟨cH', hcH'⟩ := LTransport.transport_val A _ hA qH (List.mem_of_getElem? hqH)
    (tileAltEven_exc _ _ _ _ _ _ _ qH (List.mem_of_getElem? hqH)) t da
  have htt : TileTranslation (f u1).tOdd (vP1 (stripTrailing Digit.three w)) (vP2 (stripTrailing Digit.three w))
      (aP2 (stripTrailing Digit.three w)) := by
    simp only [vP1, vP2, aP2, hp]; exact (hg u1 lw1).2.2.1.1
  obtain ⟨cS, hcS⟩ : ∃ c : ℤ, ∀ x, x ∈ (f u1).tOdd.dom →
      x + (if W1Odd w == plus then vP1 (stripTrailing Digit.three w) else -vP1 (stripTrailing Digit.three w)) ∈ (f u1).tOdd.dom →
      (f u1).tOdd.val (x + (if W1Odd w == plus then vP1 (stripTrailing Digit.three w) else -vP1 (stripTrailing Digit.three w))) -
        (f u1).tOdd.val x - dotS 0 x = c := by
    obtain ⟨c, hc⟩ := compat_v1 _ _ _ _ htt
    rcases Bool.eq_false_or_eq_true (W1Odd w == plus) with h | h <;> simp only [h, if_true, Bool.false_eq_true, if_false]
    · exact ⟨c, hc⟩
    · have := compat_neg _ _ _ c hc
      rw [neg_zero] at this
      exact ⟨_, this⟩
  have hal : LatticeSelfCompatible (f u1).aOdd (vP2 (stripTrailing Digit.three w)) (aP2 (stripTrailing Digit.three w)) := by
    simp only [vP2, aP2, hp]; exact (hg u1 lw1).2.2.2.2.2.1.2
  obtain ⟨cH, hcH⟩ := compat_sign _ _ _ plus (compat_of_lsc _ _ _ hal)
  rw [hL]
  refine LAgree.chain_tri_agree (f u1).tOdd (f u1).aOdd _ _ _ hnh _ _ _ _ _ 0 _ _
    (fun j => ⟨(LTriangle.even_stem_step w plus j).1, by rw [(LTriangle.even_stem_step w plus j).2, add_zero]⟩)
    (fun i => LTriangle.even_head_step w plus i)
    cS cH hcS hcH cS' cB' cH' ?_ ?_ ?_ (by rw [← hL]; exact hadj)
  · intro y hy1 hy2
    rw [eS] at hy1 ⊢; rw [eB] at hy2 ⊢
    have e1 := hcS' y ((mem_placed_mv _ _ _ _).1 hy1)
    have e2 := hcB' y ((mem_placed_mv _ _ _ _).1 hy2)
    simp only [LTriangle.mv] at e1 e2 ⊢
    linarith
  · intro y hy1 hy2
    rw [eS] at hy1 ⊢; rw [eH] at hy2 ⊢
    have e1 := hcS' y ((mem_placed_mv _ _ _ _).1 hy1)
    have e2 := hcH' y ((mem_placed_mv _ _ _ _).1 hy2)
    simp only [LTriangle.mv] at e1 e2 ⊢
    linarith
  · intro y hy1 hy2
    rw [eB] at hy1 ⊢; rw [eH] at hy2 ⊢
    have e1 := hcB' y ((mem_placed_mv _ _ _ _).1 hy1)
    have e2 := hcH' y ((mem_placed_mv _ _ _ _).1 hy2)
    simp only [LTriangle.mv] at e1 e2 ⊢
    linarith

theorem strip_eq_or_lt (d : Digit) (w : Word) :
    stripTrailing d w = w ∨ (stripTrailing d w).length < w.length := by
  by_cases hk : trailingCount d w = 0
  · left; simp [stripTrailing, hk]
  · right
    have hle : trailingCount d w ≤ w.length := by
      unfold trailingCount
      exact le_trans (List.takeWhile_sublist _).length_le (by simp)
    simp only [stripTrailing, List.length_take]
    omega

set_option maxHeartbeats 400000 in
/-- **The compatibility of the L-corrected decompositions at a prefix that is not a base word** (`LPiecesAgreeInput` away from
the base prefixes), from the adjacency input and the weak alternate part at `w` (used when `w` has no trailing digit to strip). -/
theorem lPiecesAgree_generic (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hAB : PaperAltBdry D) (hadj : LAdjacency.LAdjacencyInput D) (f : Word → JSlice) (w : Word) (hg : GoodBelow D f w.length)
    (wao wae : PartialOdometer) (hWA : WeakAltPart D (below f w) w wao wae) (plus elong : Bool) :
    (OddLDefined w → ¬ IsBase (stripTrailing Digit.two w) →
        ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.oddPs D f w plus elong) κ) ∧
      (EvenLDefined w → ¬ IsBase (stripTrailing Digit.three w) →
        ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.evenPs D f w plus elong) κ) := by
  refine ⟨fun hdef hpre => ?_, fun hdef hpre => ?_⟩
  · obtain ⟨s, hs2, hs⟩ := LTriangle.last_of_not_base Digit.two w hpre
    have hc : decide ((stripTrailing Digit.two w).getLast? = some Digit.two) = false := by rw [hs]; simpa using hs2
    obtain ⟨A, hRA⟩ : ∃ A : PartialOdometer, RespectsPieces A (tileAltOddPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lOdd) (stripTrailing Digit.two w)) := by
      rcases strip_eq_or_lt Digit.two w with he | hl
      · have hw : ¬ IsBase w := by rw [← he]; exact hpre
        have hnc : ¬ CorrectedAfterTwo w := fun h => by
          have := h.2; rw [← he, hs] at this; exact hs2 (Option.some.inj this)
        refine ⟨wao, ?_⟩
        rw [he]
        exact (weakAltPart_full hWA hw).1 hnc
      · obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := JointRot.regs_some _ hpre
        have l1 := JointInduction.regsAt_lt _ u1 (Or.inl h1)
        have l2 := JointInduction.regsAt_lt _ u2 (Or.inr h2)
        have hT := ((hg _ hl).1.2.2.1.2.1 hpre).2.2.1
        have e := tileAltOdd_congr D.S (fun u => (below f (stripTrailing Digit.two w) u).tOdd) (fun u => (below f (stripTrailing Digit.two w) u).tEven) (fun u => (below f (stripTrailing Digit.two w) u).aOdd) (fun u => (below f (stripTrailing Digit.two w) u).aEven) (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f (stripTrailing Digit.two w) u).lOdd) (fun u => (below f w u).lOdd) _ u1 u2 hc h1 h2
          (by show (below f _ u1).tOdd = (below f w u1).tOdd
              rw [JointRot.below_of_lt f _ _ l1, JointRot.below_of_lt f w u1 (by omega)])
          (by show (below f _ u2).tEven = (below f w u2).tEven
              rw [JointRot.below_of_lt f _ _ l2, JointRot.below_of_lt f w u2 (by omega)])
          (by show (below f _ u2).aEven = (below f w u2).aEven
              rw [JointRot.below_of_lt f _ _ l2, JointRot.below_of_lt f w u2 (by omega)])
        exact ⟨_, by rw [← e]; exact hT⟩
    exact oddPs_agree D f w hg plus elong hpre A hRA ((hadj hS hA hAB f w hg plus elong).1 hdef hpre)
  · obtain ⟨s, hs3, hs⟩ := LTriangle.last_of_not_base Digit.three w hpre
    have hc : decide ((stripTrailing Digit.three w).getLast? = some Digit.three) = false := by rw [hs]; simpa using hs3
    obtain ⟨A, hRA⟩ : ∃ A : PartialOdometer, RespectsPieces A (tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) (stripTrailing Digit.three w)) := by
      rcases strip_eq_or_lt Digit.three w with he | hl
      · have hw : ¬ IsBase w := by rw [← he]; exact hpre
        have hnc : ¬ CorrectedAfterThree w := fun h => by
          have := h.2; rw [← he, hs] at this; exact hs3 (Option.some.inj this)
        refine ⟨wae, ?_⟩
        rw [he]
        exact (weakAltPart_full hWA hw).2 hnc
      · obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := JointRot.regs_some _ hpre
        have l1 := JointInduction.regsAt_lt _ u1 (Or.inl h1)
        have l2 := JointInduction.regsAt_lt _ u2 (Or.inr h2)
        have hT := ((hg _ hl).1.2.2.1.2.1 hpre).2.2.2
        have e := tileAltEven_congr D.S (fun u => (below f (stripTrailing Digit.three w) u).tOdd) (fun u => (below f (stripTrailing Digit.three w) u).tEven) (fun u => (below f (stripTrailing Digit.three w) u).aOdd) (fun u => (below f (stripTrailing Digit.three w) u).aEven) (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f (stripTrailing Digit.three w) u).lEven) (fun u => (below f w u).lEven) _ u1 u2 hc h1 h2
          (by show (below f _ u1).tOdd = (below f w u1).tOdd
              rw [JointRot.below_of_lt f _ _ l1, JointRot.below_of_lt f w u1 (by omega)])
          (by show (below f _ u2).tEven = (below f w u2).tEven
              rw [JointRot.below_of_lt f _ _ l2, JointRot.below_of_lt f w u2 (by omega)])
          (by show (below f _ u1).aOdd = (below f w u1).aOdd
              rw [JointRot.below_of_lt f _ _ l1, JointRot.below_of_lt f w u1 (by omega)])
        exact ⟨_, by rw [← e]; exact hT⟩
    exact evenPs_agree D f w hg plus elong hpre A hRA ((hadj hS hA hAB f w hg plus elong).2 hdef hpre)

end FLatticePaper.Tiles.LPiecesGeneric
