import FLatticePaper.Tiles.CorrectedInputs
import FLatticePaper.Tiles.CorrectedTransport
import FLatticePaper.Tiles.CorrectedStdOdd

/-! # Condition (C) at the corrected decompositions: the edge constants

For the two corrected decompositions after a `3` (`tOP`, `aEP`, both orientations): the boundary theorems
(`CorrectedStdOdd.tOP_boundary_of`/`_ef`, `CorrectedAltEven.aEP_boundary_of`/`_ef`) give the constants and every edge of the
boundary and the edge of the two L-corrections; the interior edges of `aEP` come from `CorrectedInputs.CorrectedChordInput`
through the triple points and `CorrectedWalkZero.off_triple`; those of `tOP` are those of `aEP` read through a translate, the
short L-correction lying inside the elongated one with a constant difference (`elong_const`, `CorrectedWalkZero.chord_transfer`,
with the agreement of `aEP` from `TileCompatInputs.CorrectedCompatInput`); the pairs that are not edges do not meet: the same-parent pairs by `SameParentCopies`, the L-corrections against the copies of the odd register not
next to them by `CorrectedInputs.CorrectedLDisjointInput`. With `CorrectedTransport.tileWalkZero_of_edges` this gives
condition (C) at the four corrected decompositions (`tileWalkZero_paper`). -/

namespace FLatticePaper.Tiles.CorrectedEdges

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.StandardClause FLatticePaper.Tiles.ClosedPathAssembly
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.ChildGlue
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.TileStepAssembly
open FLatticePaper.Tiles.JointGlue (pieceVal)
open FLatticePaper.Tiles.CorrectedInputs
open FLatticePaper.Tiles.SurgicalDict (offsetP0)

/-- Two entries whose domains do not meet. -/
theorem disj_of {ps : List Piece} {i j : ℕ} {P Q : PartialOdometer} {a b s t : ℤ × ℤ}
    (hi : ps[i]? = some (stdPiece P a s)) (hj : ps[j]? = some (stdPiece Q b t))
    (h : ∀ x, x - a ∈ P.dom → x - b ∈ Q.dom → False) :
    ∀ p q : Piece, ps[i]? = some p → ps[j]? = some q → ∀ x ∈ p.placed, x ∉ q.placed := by
  intro p q hp hq x hx hx'
  rw [hi, Option.some.injEq] at hp
  rw [hj, Option.some.injEq] at hq
  subst hp hq
  exact h x (StdPairCompatPaper.sub_mem_placed hx) (StdPairCompatPaper.sub_mem_placed hx')

/-- The non-edges of a six-piece decomposition from a list of disjoint pairs covering the pairs that are not edges. -/
theorem nonEdges_of (ps : List Piece) (hlen : ps.length = 6) (E Dj : List (ℕ × ℕ))
    (hcover : ∀ i < 6, ∀ j < 6, i ≠ j → (i, j) ∈ E ∨ (j, i) ∈ E ∨ (i, j) ∈ Dj ∨ (j, i) ∈ Dj)
    (hD : ∀ e ∈ Dj, ∀ p q : Piece, ps[e.1]? = some p → ps[e.2]? = some q → ∀ x ∈ p.placed, x ∉ q.placed) :
    ∀ (i j : ℕ) (p q : Piece), ps[i]? = some p → ps[j]? = some q → i ≠ j → (i, j) ∉ E → (j, i) ∉ E →
      ∀ x ∈ p.placed, x ∈ q.placed → x ∉ p.exc → x ∉ q.exc → False := by
  intro i j p q hp hq hij h1 h2 x hxp hxq _ _
  have hi : i < 6 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hp).1
  have hj : j < 6 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hq).1
  rcases hcover i hi j hj hij with h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact hD _ h p q hp hq x hxp hxq
  · exact hD _ h q p hq hp x hxq hxp

/-- The entries of the even alternate decomposition have no exceptional points. -/
theorem exc_aEP (D : JointData) (f : Word → JSlice) (w : Word) : ∀ (i : ℕ) (p : Piece), (aEP D f w)[i]? = some p → p.exc = ∅ := by
  intro i p hp
  have hm := List.mem_of_getElem? hp
  simp only [aEP, tileAltEvenPieces, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (h | h | h | h | h | h) | h
  all_goals first | (subst h; rfl) | skip
  split at h
  · simp at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rfl

/-- The same-parent full copies `(1, 2)` and `(4, 5)` of the even alternate decomposition after a `3` do not meet
(`SameParentCopies`). -/
theorem aEP_same (D : JointData) (hS : D.S = WeakStepPaper.paperS) (f : Word → JSlice) (w : Word)
    (hG : GoodBelow D f w.length) (hb : ¬ IsBase w) (h3 : w.getLast? = some Digit.three) :
    (∀ p q : Piece, (aEP D f w)[1]? = some p → (aEP D f w)[2]? = some q → ∀ x ∈ p.placed, x ∉ q.placed) ∧
    (∀ p q : Piece, (aEP D f w)[4]? = some p → (aEP D f w)[5]? = some q → ∀ x ∈ p.placed, x ∉ q.placed) := by
  obtain ⟨u1, u2, hr, hl1, hl2, hdO, hdE, hU1, hU2, -, -⟩ := StdPairCompatPaper.regs_data D hS f w hG hb
  obtain ⟨g1, g2, g4, g5, -⟩ := StdPairCompatPaper.aEP_get D f w u1 u2 hr hl1 hl2 h3
  have o1 : altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) + (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2 =
      (ClosedPathAlt.altEvenD w).getD 1 0 := (add_comm _ _).trans rfl
  have o2 : altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) = (ClosedPathAlt.altEvenD w).getD 2 0 := rfl
  have o4 : altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .p1Plus) = (ClosedPathAlt.altEvenR w).getD 0 0 := rfl
  have o5 : altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .p1Minus) = (ClosedPathAlt.altEvenR w).getD 1 0 := rfl
  refine ⟨disj_of g1 g2 (fun x h0 h1 => ?_), disj_of g4 g5 (fun x h0 h1 => ?_)⟩
  · rw [hdE, o1] at h0
    rw [hdE, o2] at h1
    by_cases hph : phase w = 1
    · obtain ⟨hD, -, -, hsh⟩ := ClosedPathAlt.altEven_of w hph
      rw [hD] at h0 h1
      simp only [List.getD_cons_succ, List.getD_cons_zero, hsh] at h0 h1
      exact SameParentCopies.ae12_of w hb h3 hph u2 hU2 (StdPairCompatPaper.mem_of_eq h0 (by abel)) h1
    · obtain ⟨hD, -, -, hsh⟩ := ClosedPathAlt.altEven_ef w hph
      rw [hD] at h0 h1
      simp only [List.getD_cons_succ, List.getD_cons_zero, hsh] at h0 h1
      exact SameParentCopies.ae12_ef w hb h3 hph u2 hU2 (StdPairCompatPaper.mem_of_eq h0 (by abel)) h1
  · rw [hdO, o4] at h0
    rw [hdO, o5] at h1
    by_cases hph : phase w = 1
    · obtain ⟨-, hR, -, -⟩ := ClosedPathAlt.altEven_of w hph
      rw [hR] at h0 h1
      simp only [List.getD_cons_succ, List.getD_cons_zero] at h0 h1
      exact SameParentCopies.ae45_of w hb h3 hph u1 hU1 h0 h1
    · obtain ⟨-, hR, -, -⟩ := ClosedPathAlt.altEven_ef w hph
      rw [hR] at h0 h1
      simp only [List.getD_cons_succ, List.getD_cons_zero] at h0 h1
      exact SameParentCopies.ae45_ef w hb h3 hph u1 hU1 h0 h1

/-- The edges of the corrected even alternate decomposition after a `3`. -/
def aEPEdges : List (ℕ × ℕ) := [(1, 4), (1, 5), (2, 4), (2, 5), (0, 1), (0, 4), (3, 2), (3, 5), (0, 3), (0, 2), (3, 1)]

/-- Its pairs that do not meet. -/
def aEPNonEdges : List (ℕ × ℕ) := [(0, 5), (3, 4), (1, 2), (4, 5)]


/-- The edges of the corrected odd standard decomposition after a `3`, `W_1` odd. -/
def tOPEdgesOf : List (ℕ × ℕ) := [(0, 3), (0, 4), (1, 3), (1, 4), (2, 0), (2, 3), (5, 1), (5, 4), (2, 5), (2, 4), (5, 3)]

/-- Its pairs that do not meet. -/
def tOPNonEdgesOf : List (ℕ × ℕ) := [(2, 1), (5, 0), (0, 1), (3, 4)]

/-- The edges of the corrected odd standard decomposition after a `3`, `W_1` even. -/
def tOPEdgesEf : List (ℕ × ℕ) := [(0, 2), (0, 5), (1, 2), (1, 5), (3, 0), (3, 2), (4, 1), (4, 5), (3, 4), (3, 5), (4, 2)]

/-- Its pairs that do not meet. -/
def tOPNonEdgesEf : List (ℕ × ℕ) := [(3, 1), (4, 0), (0, 1), (2, 5)]

theorem cover_aEP : ∀ i < 6, ∀ j < 6, i ≠ j → (i, j) ∈ aEPEdges ∨ (j, i) ∈ aEPEdges ∨ (i, j) ∈ aEPNonEdges ∨
    (j, i) ∈ aEPNonEdges := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;> simp [aEPEdges, aEPNonEdges] at hij ⊢

theorem cover_tOP_of : ∀ i < 6, ∀ j < 6, i ≠ j → (i, j) ∈ tOPEdgesOf ∨ (j, i) ∈ tOPEdgesOf ∨ (i, j) ∈ tOPNonEdgesOf ∨
    (j, i) ∈ tOPNonEdgesOf := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;> simp [tOPEdgesOf, tOPNonEdgesOf] at hij ⊢

theorem cover_tOP_ef : ∀ i < 6, ∀ j < 6, i ≠ j → (i, j) ∈ tOPEdgesEf ∨ (j, i) ∈ tOPEdgesEf ∨ (i, j) ∈ tOPNonEdgesEf ∨
    (j, i) ∈ tOPNonEdgesEf := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;> simp [tOPEdgesEf, tOPNonEdgesEf] at hij ⊢

set_option maxHeartbeats 400000 in
/-- **The edge constants of the corrected even alternate decomposition after a `3`, `W_1` odd.** -/
theorem aEP_edges_of (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (hB : PaperAltBdry D) (hdis : CorrectedLDisjointInput D) (hch : CorrectedChordInput D)
    (f : Word → JSlice)
    (w : Word) (hg : GoodBelow D f w.length) (h3 : CorrectedAfterThree w) (hph : phase w = 1) :
    ∃ κ : ℕ → ℤ, CorrectedWalkZero.EdgeConst (aEP D f w) κ ∧
      ∃ c0 c3 : ℤ,
        (∀ s ∈ paperLSides false (W1Odd w.dropLast) true true,
          ∀ y ∈ placedSites (sideString (hWordOf w.dropLast true) (vWordOf w.dropLast true) 0 s),
            ((f w.dropLast).lEven true true).val y = (f w.dropLast).tEven.val y + c0) ∧
        (∀ s ∈ paperLSides false (W1Odd w.dropLast) false true,
          ∀ y ∈ placedSites (sideString (hWordOf w.dropLast true) (vWordOf w.dropLast true) 0 s),
            ((f w.dropLast).lEven false true).val y = (f w.dropLast).tEven.val y + c3) ∧
        κ 2 - κ 0 = (-h0 (texV2 (parentsAt w).odd) + ((parentsAt w).odd.den ^ 2 + 2 * (parentsAt w).odd.den * (parentsAt w).odd.num - (parentsAt w).odd.num ^ 2)) + c0 ∧ κ 1 - κ 3 = (-h0 (texV2 (parentsAt w).odd) - (parentsAt w).odd.den ^ 2 - 2 * (parentsAt w).odd.den * (parentsAt w).odd.num + (parentsAt w).odd.num ^ 2 + (parentsAt w).odd.den + (parentsAt w).odd.num) + c3 := by
  obtain ⟨κ, a14, a15, a24, a25, w01, w04, w32, w35, h03, hstrA⟩ :=
    CorrectedAltEven.aEP_boundary_of D hS hA hlS f w hg h3.1 h3.2 hph
  have hlen : (aEP D f w).length = 6 := by
    simp [aEP, tileAltEvenPieces, h3.2, SurgicalAlt.altTypeOf, SurgicalAlt.altP1Coeff]
  have nex : ∀ i (h : i < (aEP D f w).length) x, x ∉ ((aEP D f w).get ⟨i, h⟩).exc := fun i h x => by
    rw [exc_aEP D f w i _ (by simp)]; simp
  have gt : ∀ i (h : i < (aEP D f w).length), (aEP D f w)[i]? = some ((aEP D f w).get ⟨i, h⟩) := fun i h => by simp
  have l0 : 0 < (aEP D f w).length := by rw [hlen]; norm_num
  have l1 : 1 < (aEP D f w).length := by rw [hlen]; norm_num
  have l2 : 2 < (aEP D f w).length := by rw [hlen]; norm_num
  have l3 : 3 < (aEP D f w).length := by rw [hlen]; norm_num
  refine ⟨κ, CorrectedWalkZero.edgeConst_of_list _ κ aEPEdges ?_
    (nonEdges_of _ hlen aEPEdges aEPNonEdges cover_aEP ?_), hstrA⟩
  · intro off hoff e he hi hj hx
    simp only [aEPEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact CorrectedWalkZero.off_of_agreeAll hoff a14 hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff a15 hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff a24 hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff a25 hi hj hx
    · exact CorrectedWalkZero.off_of_witness hoff w01 hi hj
    · exact CorrectedWalkZero.off_of_witness hoff w04 hi hj
    · exact CorrectedWalkZero.off_of_witness hoff w32 hi hj
    · exact CorrectedWalkZero.off_of_witness hoff w35 hi hj
    · exact h03 off hoff hi hj hx
    · -- `(0, 2)`: the triple point of `L^+`, `L^-` and `Q^{-,1}`
      obtain ⟨z, hz0, hz3, hz2⟩ := (hch hS hB hA f w hg h3) 0 3 2 (Or.inl rfl) _ _ _ (gt 0 l0) (gt 3 l3) (gt 2 l2)
      have t := CorrectedWalkZero.off_triple hoff (gt 0 l0) (gt 2 l2) (gt 3 l3) hz0 hz2 hz3
        (nex 0 l0 z) (nex 2 l2 z) (nex 3 l3 z) l0 l2 l3
      have e03 := h03 off hoff l0 l3 ⟨z, hz0, hz3, nex 0 l0 z, nex 3 l3 z⟩
      have e32 := CorrectedWalkZero.off_of_witness hoff w32 l3 l2
      simp only at t ⊢
      rw [t, e03, e32]; ring
    · -- `(3, 1)`: the triple point of `L^-`, `L^+` and `Q^{+,2}`
      obtain ⟨z, hz3, hz0, hz1⟩ := (hch hS hB hA f w hg h3) 3 0 1 (Or.inr rfl) _ _ _ (gt 3 l3) (gt 0 l0) (gt 1 l1)
      have t := CorrectedWalkZero.off_triple hoff (gt 3 l3) (gt 1 l1) (gt 0 l0) hz3 hz1 hz0
        (nex 3 l3 z) (nex 1 l1 z) (nex 0 l0 z) l3 l1 l0
      have e03 := h03 off hoff l0 l3 ⟨z, hz0, hz3, nex 0 l0 z, nex 3 l3 z⟩
      have a := CorrectedWalkZero.off_point hoff (gt 3 l3) (gt 0 l0) hz3 hz0 (nex 3 l3 z) (nex 0 l0 z) l3 l0
      have b := CorrectedWalkZero.off_point hoff (gt 0 l0) (gt 3 l3) hz0 hz3 (nex 0 l0 z) (nex 3 l3 z) l0 l3
      have e01 := CorrectedWalkZero.off_of_witness hoff w01 l0 l1
      simp only at t ⊢
      rw [t, e01]; linarith
  · intro e he p q hp hq
    simp only [aEPNonEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact (hdis hS hB hA f w hg h3).2 (0, 5) (by simp [lNonAdjAltEven]) p q hp hq
    · exact (hdis hS hB hA f w hg h3).2 (3, 4) (by simp [lNonAdjAltEven]) p q hp hq
    · exact (aEP_same D hS f w hg h3.1 h3.2).1 p q hp hq
    · exact (aEP_same D hS f w hg h3.1 h3.2).2 p q hp hq

set_option maxHeartbeats 400000 in
/-- **The edge constants of the corrected even alternate decomposition after a `3`, `W_1` even.** -/
theorem aEP_edges_ef (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (hB : PaperAltBdry D) (hdis : CorrectedLDisjointInput D) (hch : CorrectedChordInput D)
    (f : Word → JSlice)
    (w : Word) (hg : GoodBelow D f w.length) (h3 : CorrectedAfterThree w) (hph : phase w ≠ 1) :
    ∃ κ : ℕ → ℤ, CorrectedWalkZero.EdgeConst (aEP D f w) κ ∧
      ∃ c0 c3 : ℤ,
        (∀ s ∈ paperLSides false (W1Odd w.dropLast) true true,
          ∀ y ∈ placedSites (sideString (hWordOf w.dropLast true) (vWordOf w.dropLast true) 0 s),
            ((f w.dropLast).lEven true true).val y = (f w.dropLast).tEven.val y + c0) ∧
        (∀ s ∈ paperLSides false (W1Odd w.dropLast) false true,
          ∀ y ∈ placedSites (sideString (hWordOf w.dropLast true) (vWordOf w.dropLast true) 0 s),
            ((f w.dropLast).lEven false true).val y = (f w.dropLast).tEven.val y + c3) ∧
        κ 2 - κ 0 = (-h0 (texV2 (parentsAt w).odd) + ((parentsAt w).odd.den ^ 2 + 2 * (parentsAt w).odd.den * (parentsAt w).odd.num + (parentsAt w).odd.den * (parentsAt w).even.num - (parentsAt w).even.den * (parentsAt w).odd.num - (parentsAt w).odd.num ^ 2)) + c0 ∧ κ 1 - κ 3 = (-h0 (texV2 (parentsAt w).odd) - (parentsAt w).odd.den ^ 2 - 2 * (parentsAt w).odd.den * (parentsAt w).odd.num - (parentsAt w).odd.den * (parentsAt w).even.num + (parentsAt w).odd.den + (parentsAt w).even.den * (parentsAt w).odd.num + (parentsAt w).odd.num ^ 2 + (parentsAt w).odd.num) + c3 := by
  obtain ⟨κ, a14, a15, a24, a25, w01, w04, w32, w35, h03, hstrA⟩ :=
    CorrectedAltEven.aEP_boundary_ef D hS hA hlS f w hg h3.1 h3.2 hph
  have hlen : (aEP D f w).length = 6 := by
    simp [aEP, tileAltEvenPieces, h3.2, SurgicalAlt.altTypeOf, SurgicalAlt.altP1Coeff]
  have nex : ∀ i (h : i < (aEP D f w).length) x, x ∉ ((aEP D f w).get ⟨i, h⟩).exc := fun i h x => by
    rw [exc_aEP D f w i _ (by simp)]; simp
  have gt : ∀ i (h : i < (aEP D f w).length), (aEP D f w)[i]? = some ((aEP D f w).get ⟨i, h⟩) := fun i h => by simp
  have l0 : 0 < (aEP D f w).length := by rw [hlen]; norm_num
  have l1 : 1 < (aEP D f w).length := by rw [hlen]; norm_num
  have l2 : 2 < (aEP D f w).length := by rw [hlen]; norm_num
  have l3 : 3 < (aEP D f w).length := by rw [hlen]; norm_num
  refine ⟨κ, CorrectedWalkZero.edgeConst_of_list _ κ aEPEdges ?_
    (nonEdges_of _ hlen aEPEdges aEPNonEdges cover_aEP ?_), hstrA⟩
  · intro off hoff e he hi hj hx
    simp only [aEPEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact CorrectedWalkZero.off_of_agreeAll hoff a14 hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff a15 hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff a24 hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff a25 hi hj hx
    · exact CorrectedWalkZero.off_of_witness hoff w01 hi hj
    · exact CorrectedWalkZero.off_of_witness hoff w04 hi hj
    · exact CorrectedWalkZero.off_of_witness hoff w32 hi hj
    · exact CorrectedWalkZero.off_of_witness hoff w35 hi hj
    · exact h03 off hoff hi hj hx
    · -- `(0, 2)`: the triple point of `L^+`, `L^-` and `Q^{-,1}`
      obtain ⟨z, hz0, hz3, hz2⟩ := (hch hS hB hA f w hg h3) 0 3 2 (Or.inl rfl) _ _ _ (gt 0 l0) (gt 3 l3) (gt 2 l2)
      have t := CorrectedWalkZero.off_triple hoff (gt 0 l0) (gt 2 l2) (gt 3 l3) hz0 hz2 hz3
        (nex 0 l0 z) (nex 2 l2 z) (nex 3 l3 z) l0 l2 l3
      have e03 := h03 off hoff l0 l3 ⟨z, hz0, hz3, nex 0 l0 z, nex 3 l3 z⟩
      have e32 := CorrectedWalkZero.off_of_witness hoff w32 l3 l2
      simp only at t ⊢
      rw [t, e03, e32]; ring
    · -- `(3, 1)`: the triple point of `L^-`, `L^+` and `Q^{+,2}`
      obtain ⟨z, hz3, hz0, hz1⟩ := (hch hS hB hA f w hg h3) 3 0 1 (Or.inr rfl) _ _ _ (gt 3 l3) (gt 0 l0) (gt 1 l1)
      have t := CorrectedWalkZero.off_triple hoff (gt 3 l3) (gt 1 l1) (gt 0 l0) hz3 hz1 hz0
        (nex 3 l3 z) (nex 1 l1 z) (nex 0 l0 z) l3 l1 l0
      have e03 := h03 off hoff l0 l3 ⟨z, hz0, hz3, nex 0 l0 z, nex 3 l3 z⟩
      have a := CorrectedWalkZero.off_point hoff (gt 3 l3) (gt 0 l0) hz3 hz0 (nex 3 l3 z) (nex 0 l0 z) l3 l0
      have b := CorrectedWalkZero.off_point hoff (gt 0 l0) (gt 3 l3) hz0 hz3 (nex 0 l0 z) (nex 3 l3 z) l0 l3
      have e01 := CorrectedWalkZero.off_of_witness hoff w01 l0 l1
      simp only at t ⊢
      rw [t, e01]; linarith
  · intro e he p q hp hq
    simp only [aEPNonEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact (hdis hS hB hA f w hg h3).2 (0, 5) (by simp [lNonAdjAltEven]) p q hp hq
    · exact (hdis hS hB hA f w hg h3).2 (3, 4) (by simp [lNonAdjAltEven]) p q hp hq
    · exact (aEP_same D hS f w hg h3.1 h3.2).1 p q hp hq
    · exact (aEP_same D hS f w hg h3.1 h3.2).2 p q hp hq

/-- The entries of the odd standard decomposition have no exceptional points. -/
theorem exc_tOP (D : JointData) (f : Word → JSlice) (w : Word) : ∀ (i : ℕ) (p : Piece), (tOP D f w)[i]? = some p → p.exc = ∅ := by
  intro i p hp
  have hm := List.mem_of_getElem? hp
  simp only [tOP, tileOddPieces, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h <;> subst h <;> rfl


/-- **The short L-correction inside the elongated one**: on the domain of the short even L-correction of `u`, the elongated one
is defined and differs from it by one constant (`CorrectedWalkZero.const_of_sub`: the pieces of the short correction are pieces
of the elongated one, they cover it and their overlap graph is connected). -/
theorem elong_const (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (f : Word → JSlice) (n : ℕ) (hG : GoodBelow D f n) (u : Word) (hu : u.length < n) (hdef : EvenLDefined u)
    (plus : Bool) :
    ∃ δ : ℤ, ∀ y ∈ ((f u).lEven plus false).dom,
      y ∈ ((f u).lEven plus true).dom ∧ ((f u).lEven plus true).val y = ((f u).lEven plus false).val y + δ := by
  have hJu : IsJointSlice D f u := (hG u hu).1
  have hconn := ConnectedL.connEvenL_of D hS hA f u (fun v hv => (hG v (by omega)).1)
    (fun v hv => (hG v (by omega)).2.2.1) plus false hdef
  exact CorrectedWalkZero.const_of_sub _ _ _ _ (hJu.2.2.2.2 plus false hdef).1 (hJu.2.2.2.2 plus true hdef).1
    (CorrectedWalkZero.evenL_sub _ _ _ _ _ u plus) (JointGlue.evenLPieces_covered _ _ _ _ _ _ _ _) hconn

set_option maxHeartbeats 400000 in
/-- **The edge constants of the corrected odd standard decomposition after a `3`, `W_1` odd.** The two interfaces of an
L-correction with the copy of `T(q_1)` opposite to it are those of the even alternate decomposition, read through a translate
(`CorrectedWalkZero.chord_transfer`), with the short L-correction inside the elongated one (`elong_const`). -/
theorem tOP_edges_of (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (hB : PaperAltBdry D) (hcc : TileCompatInputs.CorrectedCompatInput D)
    (hdis : CorrectedLDisjointInput D) (hch : CorrectedChordInput D) (f : Word → JSlice)
    (w : Word) (hg : GoodBelow D f w.length) (h3 : CorrectedAfterThree w) (hph : phase w = 1) :
    ∃ κ : ℕ → ℤ, CorrectedWalkZero.EdgeConst (tOP D f w) κ := by
  obtain ⟨κ, aA, aB, aC, aD, wA, wB, wC, wD, hH, hstr⟩ :=
    CorrectedStdOdd.tOP_boundary_of D hS hA hlS f w hg h3.1 h3.2 hph
  obtain ⟨u1, u2, hr, hl1, hl2, hdO, hdE, hU1, hU2, -, -⟩ := StdPairCompatPaper.regs_data D hS f w hg h3.1
  obtain ⟨κo, cp, cm, -, -, kp, km, hκ, dP, dM⟩ := hstr u1 u2 hr
  have hlen : (tOP D f w).length = 6 := StdPairCompatPaper.tOP_length D f w
  have hWo : W1Odd w = true := StdPairCompatPaper.w1Odd_of hph
  obtain ⟨g0, g1, gO, gE⟩ := StdPairCompatPaper.tOP_get D f w u1 u2 hr hl1 hl2 h3.2
  -- the even alternate decomposition: its constants and the agreement of its pieces
  obtain ⟨κA, hEA, c0, c3, kA0, kA3, dA02, dA13⟩ := aEP_edges_of D hS hA hlS hB hdis hch f w hg h3 hph
  have hlenA : (aEP D f w).length = 6 := by
    simp [aEP, tileAltEvenPieces, h3.2, SurgicalAlt.altTypeOf, SurgicalAlt.altP1Coeff]
  have hagA : JointGlue.PiecesAgree (aEP D f w) κA := CorrectedWalkZero.piecesAgree_of_edges _ κA
    (CorrectedTransport.compat_all _ hlenA TileCompatInputs.altEvenLIdx ((hcc f w hg h3.1).2.2.2 h3)
      ((StdPairCompatPaper.stdPairCompat_paper D hS hA f w hg h3.1).1 h3).2) hEA
  obtain ⟨gA1, gA2, -, -, -⟩ := StdPairCompatPaper.aEP_get D f w u1 u2 hr hl1 hl2 h3.2
  -- the short and the elongated L-corrections of the register
  have hw : w = w.dropLast ++ [Digit.three] := (List.dropLast_append_getLast? (l := w) (a := Digit.three) h3.2).symm
  have hu2 : u2 = w.dropLast := by
    have e := ConnectedAltL.regs_pre_snd w.dropLast Digit.three (by decide)
    rw [← hw, hr] at e
    exact Option.some.inj e
  subst hu2
  obtain ⟨gA0, gA3⟩ := CorrectedAltEven.aEP_getL D f w hl2 h3.2
  have hdef : EvenLDefined w.dropLast := JointRot.evenLDefined_of_mem _ (by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact h3.1 (Or.inr (Or.inl fun d hd => by
      rw [hw] at hd; simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl; exacts [hc d hd, rfl])))
  obtain ⟨δp, hδp⟩ := elong_const D hS hA f w.length hg w.dropLast hl2 hdef true
  obtain ⟨δm, hδm⟩ := elong_const D hS hA f w.length hg w.dropLast hl2 hdef false
  have hJl := (hg w.dropLast hl2).1.2.2.2
  obtain ⟨-, _cs, hcs⟩ := (hJl.2 true false hdef).2
  obtain ⟨-, _cs', hcs'⟩ := (hJl.2 false false hdef).2
  rw [hlS] at hcs hcs'
  have esc := ConnectedAltL.even_side_corners w.dropLast
  have esm := AltLSides.even_side_more w.dropLast
  have hPp : Side.hPlus ∈ paperLSides false (W1Odd w.dropLast) true true := by
    cases W1Odd w.dropLast <;> simp [paperLSides, printedEvenSides]
  have hMm : Side.hMinus ∈ paperLSides false (W1Odd w.dropLast) false true := by
    cases W1Odd w.dropLast <;> simp [paperLSides, printedEvenSides]
  have hPs : Side.hPlus ∈ paperLSides false (W1Odd w.dropLast) true false := by simp [paperLSides]
  have hMs : Side.hMinus ∈ paperLSides false (W1Odd w.dropLast) false false := by simp [paperLSides]
  have pinP : δp = c0 - cp := by
    have m := (hcs .hPlus hPs _ esc.1).1
    have e1 := (hδp _ m).2
    have e2 := kA0 .hPlus hPp _ esc.1
    have e3 := kp .hPlus hPs _ esc.1
    linarith
  have pinM : δm = c3 - cm := by
    have m := (hcs' .hMinus hMs _ esm.2.2.2.2.2).1
    have e1 := (hδm _ m).2
    have e2 := kA3 .hMinus hMm _ esm.2.2.2.2.2
    have e3 := km .hMinus hMs _ esm.2.2.2.2.2
    linarith
  have hB4 : 4 * h0 (texV2 (parentsAt w).odd) = -2 * (parentsAt w).odd.num ^ 2 +
      4 * (parentsAt w).odd.num * (parentsAt w).odd.den + 2 * (parentsAt w).odd.den ^ 2 + 2 * (parentsAt w).odd.num +
      2 * (parentsAt w).odd.den := by
    rw [AltSixEven.h0_even (texV2 (parentsAt w).odd) (by
      have hpar := (parentsAt_valid w).odd_parity
      simp only [texV2]; omega)]
    simp only [texV2]; ring
  -- the two interior interfaces, from those of the even alternate decomposition
  obtain ⟨gL2, gL5⟩ := (CorrectedStdOdd.tOP_getL D f w hl2 h3.2).1 hWo
  obtain ⟨g3, g4⟩ := gO hWo
  have chP : CorrectedWalkZero.AgreeAll (tOP D f w) κ 2 4 := by
    refine CorrectedWalkZero.chord_transfer (t := 0) (da := 0) (δ := δp) gL2 g4 gA0 gA2 ?_ ?_ ?_ ?_ hδp hagA ?_
    · ext <;> simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, p0Off, offsetP0, hWo]
    · ext <;> simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, p0Off, offsetP0, hWo]
    · ext <;> simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, p0Aff, pairAffine, offsetA, hWo]
    · ext <;> simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, p0Aff, pairAffine, offsetA, hWo]
    · have k2 := hκ 2
      have k4 := hκ 4
      norm_num at k2 k4
      have z1 : dotS (p0Aff w .q1DMinus) 0 = 0 := by simp [dotS]
      have z2 : dotS (p0Aff w .q1DPlus) 0 = 0 := by simp [dotS]
      linarith
  have chM : CorrectedWalkZero.AgreeAll (tOP D f w) κ 5 3 := by
    refine CorrectedWalkZero.chord_transfer (t := vP2 w) (da := aP2 w) (δ := δm) gL5 g3 gA3 gA1 ?_ ?_ ?_ ?_ hδm hagA ?_
    · ext <;> simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, p0Off, offsetP0, hWo, SurgicalDict.altShifts] <;> ring
    · ext <;> simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, p0Off, offsetP0, hWo, SurgicalDict.altShifts] <;> ring
    · ext <;> simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, p0Aff, pairAffine, offsetA, hWo]
    · ext <;> simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, p0Aff, pairAffine, offsetA, hWo]
    · have k5 := hκ 5
      have k3 := hκ 3
      norm_num at k5 k3
      have z1 : dotS (p0Aff w .q1DPlus) (vP2 w) = 0 := by simp [dotS, p0Aff, pairAffine, offsetA, hWo]
      have z2 : dotS (p0Aff w .q1DMinus) (vP2 w) = (parentsAt w).odd.num ^ 2 -
          2 * (parentsAt w).odd.num * (parentsAt w).odd.den - (parentsAt w).odd.den ^ 2 := by
        simp [dotS, p0Aff, pairAffine, offsetA, hWo, vP2, texV2]
        ring
      linarith
  refine ⟨κ, CorrectedWalkZero.edgeConst_of_list _ κ tOPEdgesOf ?_
    (nonEdges_of _ hlen tOPEdgesOf tOPNonEdgesOf cover_tOP_of ?_)⟩
  · intro off hoff e he hi hj hx
    simp only [tOPEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact CorrectedWalkZero.off_of_agreeAll hoff aA hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff aB hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff aC hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff aD hi hj hx
    · exact CorrectedWalkZero.off_of_witness hoff wA hi hj
    · exact CorrectedWalkZero.off_of_witness hoff wB hi hj
    · exact CorrectedWalkZero.off_of_witness hoff wC hi hj
    · exact CorrectedWalkZero.off_of_witness hoff wD hi hj
    · exact hH off hoff hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff chP hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff chM hi hj hx
  · intro e he p q hp hq
    simp only [tOPNonEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact (hdis hS hB hA f w hg h3).1 _ (by simp [lNonAdjOdd, hWo]) p q hp hq
    · exact (hdis hS hB hA f w hg h3).1 _ (by simp [lNonAdjOdd, hWo]) p q hp hq
    · have e0 : p0Off w .p1Plus = 0 := by simp [p0Off, offsetP0, hWo]
      have e1 : p0Off w .p1Minus = texV1Even (parentsAt w).even + texV1Even (parentsAt w).even + texV2 (parentsAt w).even := by
        simp [p0Off, offsetP0, hWo, vQ1, vQ2]
      exact disj_of g0 g1 (fun x h0 h1 => by
        rw [hdO, e0] at h0; rw [hdO, e1] at h1
        exact SameParentCopies.so01_of w h3.1 h3.2 hph u1 hU1 h0 h1) p q hp hq
    · have e3 : p0Off w .q1DPlus + vQ1 w = texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even := by
        simp [p0Off, offsetP0, hWo, vP1, vQ1]
      have e4 : p0Off w .q1DMinus = texV2 (parentsAt w).odd := by simp [p0Off, offsetP0, hWo, vP2]
      exact disj_of g3 g4 (fun x h0 h1 => by
        rw [hdE, e3] at h0; rw [hdE, e4] at h1
        exact SameParentCopies.so34_of w h3.1 h3.2 hph w.dropLast hU2 h0 h1) p q hp hq

set_option maxHeartbeats 400000 in
/-- **The edge constants of the corrected odd standard decomposition after a `3`, `W_1` even.** The two interfaces of an
L-correction with the copy of `T(q_1)` opposite to it are those of the even alternate decomposition, read through a translate
(`CorrectedWalkZero.chord_transfer`), with the short L-correction inside the elongated one (`elong_const`). -/
theorem tOP_edges_ef (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (hB : PaperAltBdry D) (hcc : TileCompatInputs.CorrectedCompatInput D)
    (hdis : CorrectedLDisjointInput D) (hch : CorrectedChordInput D) (f : Word → JSlice)
    (w : Word) (hg : GoodBelow D f w.length) (h3 : CorrectedAfterThree w) (hph : phase w ≠ 1) :
    ∃ κ : ℕ → ℤ, CorrectedWalkZero.EdgeConst (tOP D f w) κ := by
  obtain ⟨κ, aA, aB, aC, aD, wA, wB, wC, wD, hH, hstr⟩ :=
    CorrectedStdOdd.tOP_boundary_ef D hS hA hlS f w hg h3.1 h3.2 hph
  obtain ⟨u1, u2, hr, hl1, hl2, hdO, hdE, hU1, hU2, -, -⟩ := StdPairCompatPaper.regs_data D hS f w hg h3.1
  obtain ⟨κo, cp, cm, -, -, kp, km, hκ, dP, dM⟩ := hstr u1 u2 hr
  have hlen : (tOP D f w).length = 6 := StdPairCompatPaper.tOP_length D f w
  have hWo : W1Odd w = false := StdPairCompatPaper.w1Odd_ef hph
  obtain ⟨g0, g1, gO, gE⟩ := StdPairCompatPaper.tOP_get D f w u1 u2 hr hl1 hl2 h3.2
  -- the even alternate decomposition: its constants and the agreement of its pieces
  obtain ⟨κA, hEA, c0, c3, kA0, kA3, dA02, dA13⟩ := aEP_edges_ef D hS hA hlS hB hdis hch f w hg h3 hph
  have hlenA : (aEP D f w).length = 6 := by
    simp [aEP, tileAltEvenPieces, h3.2, SurgicalAlt.altTypeOf, SurgicalAlt.altP1Coeff]
  have hagA : JointGlue.PiecesAgree (aEP D f w) κA := CorrectedWalkZero.piecesAgree_of_edges _ κA
    (CorrectedTransport.compat_all _ hlenA TileCompatInputs.altEvenLIdx ((hcc f w hg h3.1).2.2.2 h3)
      ((StdPairCompatPaper.stdPairCompat_paper D hS hA f w hg h3.1).1 h3).2) hEA
  obtain ⟨gA1, gA2, -, -, -⟩ := StdPairCompatPaper.aEP_get D f w u1 u2 hr hl1 hl2 h3.2
  -- the short and the elongated L-corrections of the register
  have hw : w = w.dropLast ++ [Digit.three] := (List.dropLast_append_getLast? (l := w) (a := Digit.three) h3.2).symm
  have hu2 : u2 = w.dropLast := by
    have e := ConnectedAltL.regs_pre_snd w.dropLast Digit.three (by decide)
    rw [← hw, hr] at e
    exact Option.some.inj e
  subst hu2
  obtain ⟨gA0, gA3⟩ := CorrectedAltEven.aEP_getL D f w hl2 h3.2
  have hdef : EvenLDefined w.dropLast := JointRot.evenLDefined_of_mem _ (by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact h3.1 (Or.inr (Or.inl fun d hd => by
      rw [hw] at hd; simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl; exacts [hc d hd, rfl])))
  obtain ⟨δp, hδp⟩ := elong_const D hS hA f w.length hg w.dropLast hl2 hdef true
  obtain ⟨δm, hδm⟩ := elong_const D hS hA f w.length hg w.dropLast hl2 hdef false
  have hJl := (hg w.dropLast hl2).1.2.2.2
  obtain ⟨-, _cs, hcs⟩ := (hJl.2 true false hdef).2
  obtain ⟨-, _cs', hcs'⟩ := (hJl.2 false false hdef).2
  rw [hlS] at hcs hcs'
  have esc := ConnectedAltL.even_side_corners w.dropLast
  have esm := AltLSides.even_side_more w.dropLast
  have hPp : Side.hPlus ∈ paperLSides false (W1Odd w.dropLast) true true := by
    cases W1Odd w.dropLast <;> simp [paperLSides, printedEvenSides]
  have hMm : Side.hMinus ∈ paperLSides false (W1Odd w.dropLast) false true := by
    cases W1Odd w.dropLast <;> simp [paperLSides, printedEvenSides]
  have hPs : Side.hPlus ∈ paperLSides false (W1Odd w.dropLast) true false := by simp [paperLSides]
  have hMs : Side.hMinus ∈ paperLSides false (W1Odd w.dropLast) false false := by simp [paperLSides]
  have pinP : δp = c0 - cp := by
    have m := (hcs .hPlus hPs _ esc.1).1
    have e1 := (hδp _ m).2
    have e2 := kA0 .hPlus hPp _ esc.1
    have e3 := kp .hPlus hPs _ esc.1
    linarith
  have pinM : δm = c3 - cm := by
    have m := (hcs' .hMinus hMs _ esm.2.2.2.2.2).1
    have e1 := (hδm _ m).2
    have e2 := kA3 .hMinus hMm _ esm.2.2.2.2.2
    have e3 := km .hMinus hMs _ esm.2.2.2.2.2
    linarith
  have hB4 : 4 * h0 (texV2 (parentsAt w).odd) = -2 * (parentsAt w).odd.num ^ 2 +
      4 * (parentsAt w).odd.num * (parentsAt w).odd.den + 2 * (parentsAt w).odd.den ^ 2 + 2 * (parentsAt w).odd.num +
      2 * (parentsAt w).odd.den := by
    rw [AltSixEven.h0_even (texV2 (parentsAt w).odd) (by
      have hpar := (parentsAt_valid w).odd_parity
      simp only [texV2]; omega)]
    simp only [texV2]; ring
  -- the two interior interfaces, from those of the even alternate decomposition
  obtain ⟨gL3, gL4⟩ := (CorrectedStdOdd.tOP_getL D f w hl2 h3.2).2 hWo
  obtain ⟨g2, g5⟩ := gE hWo
  have chP : CorrectedWalkZero.AgreeAll (tOP D f w) κ 3 5 := by
    refine CorrectedWalkZero.chord_transfer (t := -vQ1 w) (da := 0) (δ := δp) gL3 g5 gA0 gA2 ?_ ?_ ?_ ?_ hδp hagA ?_
    · ext <;> simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, p0Off, offsetP0, hWo]
    · ext <;> simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, p0Off, offsetP0, hWo]
    · ext <;> simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, p0Aff, pairAffine, offsetA, hWo]
    · ext <;> simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, p0Aff, pairAffine, offsetA, hWo]
    · have k3 := hκ 3
      have k5 := hκ 5
      norm_num at k3 k5
      have z1 : dotS (p0Aff w .q1DMinus) (-vQ1 w) = (parentsAt w).odd.den * (parentsAt w).even.num -
          (parentsAt w).odd.num * (parentsAt w).even.den := by
        simp [dotS, p0Aff, pairAffine, offsetA, hWo, vQ1, texV1Even]
        ring
      have z2 : dotS (p0Aff w .q1DPlus) (-vQ1 w) = 0 := by simp [dotS, p0Aff, pairAffine, offsetA, hWo]
      linarith
  have chM : CorrectedWalkZero.AgreeAll (tOP D f w) κ 4 2 := by
    refine CorrectedWalkZero.chord_transfer (t := (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2) (da := aP2 w) (δ := δm) gL4 g2 gA3 gA1 ?_ ?_ ?_ ?_ hδm hagA ?_
    · ext <;> simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, p0Off, offsetP0, hWo]
    · ext <;> simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, p0Off, offsetP0, hWo]
    · ext <;> simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, p0Aff, pairAffine, offsetA, hWo]
    · ext <;> simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, p0Aff, pairAffine, offsetA, hWo]
    · have k4 := hκ 4
      have k2 := hκ 2
      norm_num at k4 k2
      have z1 : dotS (p0Aff w .q1DPlus) (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2 = 0 := by simp [dotS, p0Aff, pairAffine, offsetA, hWo]
      have z2 : dotS (p0Aff w .q1DMinus) (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2 = (parentsAt w).odd.num ^ 2 -
          2 * (parentsAt w).odd.num * (parentsAt w).odd.den - (parentsAt w).odd.den ^ 2 -
          ((parentsAt w).odd.num * (parentsAt w).even.den - (parentsAt w).odd.den * (parentsAt w).even.num) := by
        simp [dotS, p0Aff, pairAffine, offsetA, hWo, SurgicalDict.altShifts, vP2, vQ1, texV2, texV1Even]
        ring
      linarith
  refine ⟨κ, CorrectedWalkZero.edgeConst_of_list _ κ tOPEdgesEf ?_
    (nonEdges_of _ hlen tOPEdgesEf tOPNonEdgesEf cover_tOP_ef ?_)⟩
  · intro off hoff e he hi hj hx
    simp only [tOPEdgesEf, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact CorrectedWalkZero.off_of_agreeAll hoff aA hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff aB hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff aC hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff aD hi hj hx
    · exact CorrectedWalkZero.off_of_witness hoff wA hi hj
    · exact CorrectedWalkZero.off_of_witness hoff wB hi hj
    · exact CorrectedWalkZero.off_of_witness hoff wC hi hj
    · exact CorrectedWalkZero.off_of_witness hoff wD hi hj
    · exact hH off hoff hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff chP hi hj hx
    · exact CorrectedWalkZero.off_of_agreeAll hoff chM hi hj hx
  · intro e he p q hp hq
    simp only [tOPNonEdgesEf, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact (hdis hS hB hA f w hg h3).1 _ (by simp [lNonAdjOdd, hWo]) p q hp hq
    · exact (hdis hS hB hA f w hg h3).1 _ (by simp [lNonAdjOdd, hWo]) p q hp hq
    · have e0 : p0Off w .p1Plus = texV1Even (parentsAt w).even + texV1Even (parentsAt w).even := by
        simp [p0Off, offsetP0, hWo, vQ1]
      have e1 : p0Off w .p1Minus = texV2 (parentsAt w).even := by simp [p0Off, offsetP0, hWo, vQ2]
      exact disj_of g0 g1 (fun x h0 h1 => by
        rw [hdO, e0] at h0; rw [hdO, e1] at h1
        exact SameParentCopies.so01_ef w h3.1 h3.2 hph u1 hU1 h0 h1) p q hp hq
    · have e2 : p0Off w .q1DPlus = 0 := by simp [p0Off, offsetP0, hWo]
      have e5 : p0Off w .q1DMinus + vQ1 w =
          texV1Odd (parentsAt w).odd + texV2 (parentsAt w).odd + texV1Even (parentsAt w).even := by
        simp [p0Off, offsetP0, hWo, vP1, vP2, vQ1]
      exact disj_of g2 g5 (fun x h0 h1 => by
        rw [hdE, e2] at h0; rw [hdE, e5] at h1
        exact SameParentCopies.so25_ef w h3.1 h3.2 hph w.dropLast hU2 h0 h1) p q hp hq

/-- **The edge constants of the corrected decompositions after a `3`** (`CorrectedTransport.CorrectedEdgeInput`) from the local
compatibility of the L-corrections and the two inputs on the L-corrections. -/
theorem correctedEdgeInput_of (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hlS : D.lSides = paperLSides) (hB : PaperAltBdry D)
    (hcc : TileCompatInputs.CorrectedCompatInput D) (hdis : CorrectedLDisjointInput D) (hch : CorrectedChordInput D) :
    CorrectedTransport.CorrectedEdgeInput D := by
  intro f w hg h3
  by_cases hph : phase w = 1
  · exact ⟨tOP_edges_of D hS hA hlS hB hcc hdis hch f w hg h3 hph,
      (aEP_edges_of D hS hA hlS hB hdis hch f w hg h3 hph).elim fun κ h => ⟨κ, h.1⟩⟩
  · exact ⟨tOP_edges_ef D hS hA hlS hB hcc hdis hch f w hg h3 hph,
      (aEP_edges_ef D hS hA hlS hB hdis hch f w hg h3 hph).elim fun κ h => ⟨κ, h.1⟩⟩

/-- **Condition (C) at the four corrected decompositions** (`TileStepAssembly.TileWalkZeroInput`) for the paper data, from the
local compatibility of the L-corrections (`CorrectedCompatInput`) and the two inputs on the L-corrections. -/
theorem tileWalkZero_paper (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hlS : D.lSides = paperLSides) (hB : PaperAltBdry D) (hcc : TileCompatInputs.CorrectedCompatInput D)
    (hdis : CorrectedLDisjointInput D) (hch : CorrectedChordInput D) : TileWalkZeroInput D :=
  CorrectedTransport.tileWalkZero_of_edges D hS hA hcc (StdPairCompatPaper.stdPairCompat_paper D hS hA)
    (correctedEdgeInput_of D hS hA hlS hB hcc hdis hch)

end FLatticePaper.Tiles.CorrectedEdges
