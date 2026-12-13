import FLatticePaper.Tiles.LDisjointBase
import FLatticePaper.Tiles.CorrectedStdOdd
import FLatticePaper.Tiles.CorrectedAltEven
import FLatticePaper.Tiles.CorrectedDomainsFamily

/-! # The L-corrections do not meet the opposite copies (the body of `CorrectedInputs.CorrectedLDisjointInput`)

In the corrected decompositions after a `3` (`tOP`, `aEP`), each L-correction misses the copy of the odd register `T(p₁)`
that is not next to it. Over the joint family of the text, the L-correction is the union of its stems, bridge (and enlarged
tile) and heads (`CorrectedDomainsFamily.evenL_dom`), and each of these is separated from that copy by a strip of its band
(`LDisjointArith` at an ancestor that is not a base word, `LDisjointBase` at the base ancestors). -/

namespace FLatticePaper.Tiles.CorrectedLDisjoint

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard JointFamily
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.TileStepAssembly (tOP aEP)
open FLatticePaper.Tiles.LCorrecProps (altOddT evenLCells domOdo cellData)
open FLatticePaper.Tiles.LDisjointArith
open FLatticePaper.Tiles.ConnectedAltL (eStemPos eHeadPos)
open FLatticePaper.Tiles.TileHalfTurnL (eBridgePos)

/-- The prefix `u s` of a word with a letter other than `3`, before its trailing `3`s (`s = 1, 2`). -/
theorem prefix_split (v : Word) (hv : ∃ e ∈ v, e ≠ Digit.three) :
    ∃ u s, stripTrailing Digit.three v = u ++ [s] ∧ (s = Digit.one ∨ s = Digit.two) := by
  have hne : stripTrailing Digit.three v ≠ [] := by
    intro h
    obtain ⟨e, he, hne⟩ := hv
    have hv' := JointRot.strip_append_replicate Digit.three v
    rw [h, List.nil_append] at hv'
    rw [← hv'] at he
    exact hne (List.eq_of_mem_replicate he)
  obtain ⟨s, hs⟩ : ∃ s, (stripTrailing Digit.three v).getLast? = some s := by
    rcases h : (stripTrailing Digit.three v).getLast? with _ | s
    · rw [List.getLast?_eq_none_iff] at h; exact absurd h hne
    · exact ⟨s, rfl⟩
  refine ⟨(stripTrailing Digit.three v).dropLast, s, (List.dropLast_append_getLast? _ hs).symm, ?_⟩
  have h3 := LTriangle.strip_last Digit.three v s hs
  cases s <;> simp_all

/-- A non-base word ending in `3` has a letter other than `3` before its last letter. -/
theorem other_letter (w : Word) (h3 : CorrectedAfterThree w) : ∃ e ∈ w.dropLast, e ≠ Digit.three := by
  obtain ⟨hb, hl⟩ := h3
  have hw : w = w.dropLast ++ [Digit.three] := (List.dropLast_append_getLast? _ hl).symm
  by_contra hc
  refine hb (Or.inr (Or.inl fun e he => ?_))
  rw [hw] at he
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl
  · by_contra hne
    exact hc ⟨e, he, hne⟩
  · rfl

theorem not_base_snoc (u : Word) (s : Digit) (hu : ¬ IsBase u) :
    ¬ IsBase (u ++ [s]) := by
  rintro (h | h | h)
  · simp at h
  · exact hu (Or.inr (Or.inl fun e he => h e (List.mem_append_left _ he)))
  · exact hu (Or.inr (Or.inr fun e he => h e (List.mem_append_left _ he)))

/-- **The core**: a point of the L-correction of sign `plus` at its entry of `tOP` (`alt = false`) or `aEP` (`alt = true`) is
not a point of the copy of `T(p₁)` opposite to it. -/
theorem core (w : Word) (h3 : CorrectedAfterThree w) (alt plus : Bool) (U : Word)
    (hU : SiteInduction.curO U = (parentsAt w).odd) (x : Site)
    (h1 : x - offL alt w plus ∈ evenLCells w.dropLast plus alt) (h2 : x - offP alt w plus ∈ oddTile U) : False := by
  obtain ⟨u, s, hpre, hs⟩ := prefix_split _ (other_letter w h3)
  have F : Frame w u s := ⟨h3.2, hpre, hs⟩
  unfold evenLCells at h1
  rw [JointGlue.mem_pieceUnion] at h1
  obtain ⟨r, hr, hxr⟩ := h1
  rw [JointRot.mem_placed, sub_sub] at hxr
  by_cases hub : IsBase u
  · exact LDisjointBase.core_base F hub alt plus U hU x r hr hxr h2
  · have hnb : ¬ IsBase (stripTrailing Digit.three w.dropLast) := by rw [hpre]; exact not_base_snoc u s hub
    have hreg := LTriangle.not_all _ hnb Digit.two (Or.inr rfl)
    have hr1 : (SurgicalWeak.regsAt (stripTrailing Digit.three w.dropLast)).1 = some u := by
      rw [hpre, WeakStepPaper.regsAt_snoc]; rcases hs with rfl | rfl <;> rfl
    rw [TileHalfTurnL.eLP_eq _ _ _ _ _ _ plus alt hreg] at hr
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
    rcases hr with (⟨j, -, rfl⟩ | rfl) | ⟨i, -, rfl⟩
    · simp only [stdPiece, hr1, SurgicalWeak.regOdo, domOdo] at hxr
      exact stem_sep alt F hub plus j U hU x hxr h2
    · obtain ⟨V, hV⟩ : ∃ V, (SurgicalWeak.regsAt (stripTrailing Digit.three w.dropLast)).2 = some V := by
        rw [hpre, WeakStepPaper.regsAt_snoc]
        rcases hs with rfl | rfl
        · exact ⟨u, rfl⟩
        · exact (JointRot.regs_some u hub).2
      simp only [stdPiece, hV, SurgicalWeak.regOdo, domOdo] at hxr
      have hcurV : SiteInduction.curE V = ((parentsAt u).step s).even := by
        have h := (WeakStepAssembly.regsAt_parents _).2 V hV
        rw [F.parents_pre] at h
        exact h.symm
      exact bridge_sep alt F hub plus U V hU hcurV x hxr h2
    · simp only [hr1, SurgicalWeak.regOdo, domOdo] at hxr
      exact head_sep alt F hub plus i U hU x hxr h2

/-- **The L-corrections do not meet the copies of `T(p₁)` opposite to them** in the corrected decompositions after a `3`,
over the joint family of the text (the body of `CorrectedInputs.CorrectedLDisjointInput`, with its pair lists `lNonAdjOdd w`
and `lNonAdjAltEven` written out). -/
theorem correctedLDisjoint (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (w : Word) (hg : GoodBelow D f w.length) (h3 : CorrectedAfterThree w) :
    (∀ e ∈ (if W1Odd w then [(2, 1), (5, 0)] else [(3, 1), (4, 0)] : List (ℕ × ℕ)), ∀ p q : Piece,
        (tOP D f w)[e.1]? = some p → (tOP D f w)[e.2]? = some q → ∀ x ∈ p.placed, x ∉ q.placed) ∧
      (∀ e ∈ ([(0, 5), (3, 4)] : List (ℕ × ℕ)), ∀ p q : Piece,
        (aEP D f w)[e.1]? = some p → (aEP D f w)[e.2]? = some q → ∀ x ∈ p.placed, x ∉ q.placed) := by
  have hl : w.dropLast.length < w.length := by
    have := congrArg List.length (List.dropLast_append_getLast? _ h3.2)
    simp only [List.length_append, List.length_singleton] at this; omega
  have hu : EvenLDefined w.dropLast := JointRot.evenLDefined_of_mem _ (other_letter w h3)
  have hL (plus alt : Bool) : ((f w.dropLast).lEven plus alt).dom = evenLCells w.dropLast plus alt := by
    have h := CorrectedDomainsFamily.evenL_dom D hS hB f w hg w.dropLast hl hu plus alt
    rwa [JointRot.below_of_lt f w _ hl] at h
  obtain ⟨⟨U, hU1⟩, -⟩ := JointRot.regs_some w h3.1
  have hUl : U.length < w.length := JointInduction.regsAt_lt w U (Or.inl hU1)
  have hP : (f U).tOdd.dom = oddTile U := by
    have h := CorrectedDomainsFamily.reg_dom D hS f w hg (some U) true (fun v hv => by cases hv; exact hUl)
    simpa only [SurgicalWeak.regOdo, domOdo, JointRot.below_of_lt f w _ hUl] using h
  have hU : SiteInduction.curO U = (parentsAt w).odd := ((WeakStepAssembly.regsAt_parents w).1 U hU1).symm
  have eb : below f w U = f U := JointRot.below_of_lt f w _ hUl
  have ebd : below f w w.dropLast = f w.dropLast := JointRot.below_of_lt f w _ hl
  constructor
  · have hLs := CorrectedStdOdd.tOP_getL D f w hl h3.2
    have hP0 : (tOP D f w)[0]? = some (stdPiece (f U).tOdd (p0Off w .p1Plus) (p0Aff w .p1Plus)) := by
      simp [tOP, tileOddPieces, hU1, SurgicalWeak.regOdo, eb]
    have hP1 : (tOP D f w)[1]? = some (stdPiece (f U).tOdd (p0Off w .p1Minus) (p0Aff w .p1Minus)) := by
      simp [tOP, tileOddPieces, hU1, SurgicalWeak.regOdo, eb]
    intro e he p q hp hq x hxp hxq
    rw [JointRot.mem_placed] at hxp hxq
    cases hW : W1Odd w <;> simp only [hW, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, false_implies,
      true_implies, and_true, true_and, List.mem_cons, List.not_mem_nil, or_false] at he hLs <;>
      rcases he with rfl | rfl <;> simp only at hp hq
    · rw [hLs.1] at hp; rw [hP1] at hq
      obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hq
      simp only [stdPiece] at hxp hxq; rw [hL] at hxp; rw [hP] at hxq
      exact core w h3 false true U hU x (by simpa [offL, offLtOP, hW] using hxp) (by simpa [offP, offPtOP] using hxq)
    · rw [hLs.2] at hp; rw [hP0] at hq
      obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hq
      simp only [stdPiece] at hxp hxq; rw [hL] at hxp; rw [hP] at hxq
      exact core w h3 false false U hU x (by simpa [offL, offLtOP, hW] using hxp) (by simpa [offP, offPtOP] using hxq)
    · rw [hLs.1] at hp; rw [hP1] at hq
      obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hq
      simp only [stdPiece] at hxp hxq; rw [hL] at hxp; rw [hP] at hxq
      exact core w h3 false true U hU x (by simpa [offL, offLtOP, hW] using hxp) (by simpa [offP, offPtOP] using hxq)
    · rw [hLs.2] at hp; rw [hP0] at hq
      obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hq
      simp only [stdPiece] at hxp hxq; rw [hL] at hxp; rw [hP] at hxq
      exact core w h3 false false U hU x (by simpa [offL, offLtOP, hW] using hxp) (by simpa [offP, offPtOP] using hxq)
  · have hLs := CorrectedAltEven.aEP_getL D f w hl h3.2
    have hP4 : (aEP D f w)[4]? = some (stdPiece (f U).tOdd (altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .p1Plus))
        (altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .p1Plus))) := by
      simp [aEP, tileAltEvenPieces, hU1, SurgicalWeak.regOdo, eb]
    have hP5 : (aEP D f w)[5]? = some (stdPiece (f U).tOdd (altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .p1Minus))
        (altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .p1Minus))) := by
      simp [aEP, tileAltEvenPieces, hU1, SurgicalWeak.regOdo, eb]
    intro e he p q hp hq x hxp hxq
    rw [JointRot.mem_placed] at hxp hxq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp only at hp hq
    · rw [hLs.1] at hp; rw [hP5] at hq
      obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hq
      simp only [stdPiece] at hxp hxq; rw [hL] at hxp; rw [hP] at hxq
      exact core w h3 true true U hU x (by simpa [offL, offLaEP] using hxp) (by simpa [offP, offPaEP] using hxq)
    · rw [hLs.2] at hp; rw [hP4] at hq
      obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hq
      simp only [stdPiece] at hxp hxq; rw [hL] at hxp; rw [hP] at hxq
      exact core w h3 true false U hU x (by simpa [offL, offLaEP] using hxp) (by simpa [offP, offPaEP] using hxq)

end FLatticePaper.Tiles.CorrectedLDisjoint
