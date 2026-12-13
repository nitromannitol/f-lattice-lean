import FLatticePaper.Tiles.CorrectedDomains
import FLatticePaper.Tiles.TileStepAssembly

/-! The domains of the corrected tile decompositions of the joint family are the printed tiles: `correctedCells` read over the
family, whose slices below a word have the printed standard and alternate tiles and the cells of the L-corrections as domains. -/

namespace FLatticePaper.Tiles.CorrectedDomainsFamily

open FLatticePaper.Farey FLatticePaper.Tiles Standard JointFamily JointInduction SurgicalWeak LCorrecProps TileStepAssembly
open FLatticePaper.Tiles.JointRot (below_of_lt stripTrailing_length_le dropLast_length_lt evenLDefined_of_mem oddLDefined_of_mem)

/-- The union of a list of pieces depends only on their placed domains. -/
theorem union_of_placed {ps qs : List Piece} (h : ps.map Piece.placed = qs.map Piece.placed) :
    pieceUnion ps = pieceUnion qs := by
  induction ps generalizing qs with
  | nil => cases qs with
    | nil => rfl
    | cons q qs => simp at h
  | cons p ps ih => cases qs with
    | nil => simp at h
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq] at h
      show p.placed ∪ pieceUnion ps = q.placed ∪ pieceUnion qs
      rw [h.1, ih h.2]

section
variable (S S' : WeakData) (pO pE aO aE pO' pE' aO' aE' : Word → PartialOdometer)

/-- The cells of an odd L-correction depend only on the domains of its stem, bridge and head registers. -/
theorem oddL_union (u : Word) (plus elong : Bool)
    (hs : (regOdo S pO pE (regsAt (stripTrailing Digit.two u)).2 false).dom =
      (regOdo S' pO' pE' (regsAt (stripTrailing Digit.two u)).2 false).dom)
    (hb : (regOdo S pO pE (regsAt (stripTrailing Digit.two u)).1 true).dom =
      (regOdo S' pO' pE' (regsAt (stripTrailing Digit.two u)).1 true).dom)
    (hh : (regOdo S aO aE (regsAt (stripTrailing Digit.two u)).2 false).dom =
      (regOdo S' aO' aE' (regsAt (stripTrailing Digit.two u)).2 false).dom) :
    pieceUnion (oddLPieces S pO pE aO aE u plus elong) = pieceUnion (oddLPieces S' pO' pE' aO' aE' u plus elong) := by
  apply union_of_placed
  simp only [oddLPieces, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil, Piece.placed,
    stdPiece, hs, hb, hh]

/-- The cells of an even L-correction depend only on the domains of its stem, bridge and head registers. -/
theorem evenL_union (u : Word) (plus elong : Bool)
    (hs : (regOdo S pO pE (regsAt (stripTrailing Digit.three u)).1 true).dom =
      (regOdo S' pO' pE' (regsAt (stripTrailing Digit.three u)).1 true).dom)
    (hb : (regOdo S pO pE (regsAt (stripTrailing Digit.three u)).2 false).dom =
      (regOdo S' pO' pE' (regsAt (stripTrailing Digit.three u)).2 false).dom)
    (hh : (regOdo S aO aE (regsAt (stripTrailing Digit.three u)).1 true).dom =
      (regOdo S' aO' aE' (regsAt (stripTrailing Digit.three u)).1 true).dom) :
    pieceUnion (evenLPieces S pO pE aO aE u plus elong) = pieceUnion (evenLPieces S' pO' pE' aO' aE' u plus elong) := by
  apply union_of_placed
  simp only [evenLPieces, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil, Piece.placed,
    stdPiece, hs, hb, hh, apply_ite (List.map Piece.placed)]

variable (l l' : Word → Bool → Bool → PartialOdometer) (w : Word)
variable (hP : (regOdo S pO pE (regsAt w).1 true).dom = (regOdo S' pO' pE' (regsAt w).1 true).dom)
variable (hQ : (regOdo S pO pE (regsAt w).2 false).dom = (regOdo S' pO' pE' (regsAt w).2 false).dom)
include hP hQ

/-- The union of the odd standard decomposition depends only on the domains of its registers and L-corrections. -/
theorem odd_union (hL : ∀ plus, (l w.dropLast plus false).dom = (l' w.dropLast plus false).dom) :
    pieceUnion (tileOddPieces S pO pE l w) = pieceUnion (tileOddPieces S' pO' pE' l' w) := by
  apply union_of_placed
  simp only [tileOddPieces, List.map_cons, List.map_nil, Piece.placed, stdPiece, apply_ite PartialOdometer.dom, hP, hQ, hL]

/-- The union of the even standard decomposition depends only on the domains of its registers and L-corrections. -/
theorem even_union (hL : ∀ plus, (l w.dropLast plus false).dom = (l' w.dropLast plus false).dom) :
    pieceUnion (tileEvenPieces S pO pE l w) = pieceUnion (tileEvenPieces S' pO' pE' l' w) := by
  apply union_of_placed
  simp only [tileEvenPieces, List.map_cons, List.map_nil, Piece.placed, stdPiece, apply_ite PartialOdometer.dom, hP, hQ, hL]

/-- The union of the odd alternate decomposition depends only on the domains of its registers and L-corrections. -/
theorem altOdd_union (hA : (regOdo S aO aE (regsAt w).2 false).dom = (regOdo S' aO' aE' (regsAt w).2 false).dom)
    (hL : ∀ plus, (l w.dropLast plus true).dom = (l' w.dropLast plus true).dom) :
    pieceUnion (tileAltOddPieces S pO pE aO aE l w) = pieceUnion (tileAltOddPieces S' pO' pE' aO' aE' l' w) := by
  apply union_of_placed
  simp only [tileAltOddPieces, List.map_append, List.map_cons, List.map_nil, Piece.placed, stdPiece,
    apply_ite PartialOdometer.dom, hP, hQ, hL]
  generalize (SurgicalAlt.altTypeOf w).bind (fun ty => SurgicalAlt.altQ1Coeff (W1Odd w) ty) = m
  cases m <;> simp only [List.map_cons, List.map_nil, Piece.placed, hA]

/-- The union of the even alternate decomposition depends only on the domains of its registers and L-corrections. -/
theorem altEven_union (hA : (regOdo S aO aE (regsAt w).1 true).dom = (regOdo S' aO' aE' (regsAt w).1 true).dom)
    (hL : ∀ plus, (l w.dropLast plus true).dom = (l' w.dropLast plus true).dom) :
    pieceUnion (tileAltEvenPieces S pO pE aO aE l w) = pieceUnion (tileAltEvenPieces S' pO' pE' aO' aE' l' w) := by
  apply union_of_placed
  simp only [tileAltEvenPieces, List.map_append, List.map_cons, List.map_nil, Piece.placed, stdPiece,
    apply_ite PartialOdometer.dom, hP, hQ, hL]
  generalize (SurgicalAlt.altTypeOf w).bind (fun ty => SurgicalAlt.altP1Coeff (W1Odd w) ty) = m
  cases m <;> simp only [List.map_cons, List.map_nil, Piece.placed, hA]

end

/-- The registers of a stripped word are shorter than the word. -/
private theorem strip_lt (d : Digit) (u v : Word)
    (hv : (regsAt (stripTrailing d u)).1 = some v ∨ (regsAt (stripTrailing d u)).2 = some v) : v.length < u.length := by
  have := stripTrailing_length_le d u
  have := regsAt_lt (stripTrailing d u) v hv
  omega

section
variable (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
variable (f : Word → JSlice) (w : Word) (hg : GoodBelow D f w.length)
include hS hg

/-- A register below `w` reads the printed standard tile through the family. -/
theorem reg_dom (r : Option Word) (b : Bool) (hr : ∀ u, r = some u → u.length < w.length) :
    (regOdo D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) r b).dom =
      (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) r b).dom := by
  rcases r with _ | u
  · cases b <;> simp only [regOdo] <;> rw [hS] <;> rfl
  · have lt := hr u rfl
    obtain ⟨-, -, ⟨-, -, -, -, -, -, -, -, ho, he, -, -⟩, -⟩ := (hg u lt).1
    cases b <;> simp only [regOdo, below_of_lt f w u lt]
    · rw [he, hS]; rfl
    · rw [ho, hS]; rfl

include hB in
/-- A register below `w` reads the printed alternate tile through the family. -/
theorem alt_reg_dom (r : Option Word) (b : Bool) (hr : ∀ u, r = some u → u.length < w.length) :
    (regOdo D.S (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) r b).dom =
      (regOdo cellData (fun u => domOdo (altOddT u)) (fun u => domOdo (altEvenT u)) r b).dom := by
  rcases r with _ | u
  · cases b <;> simp only [regOdo] <;> rw [hS] <;> rfl
  · have lt := hr u rfl
    obtain ⟨-, -, ⟨-, -, -, -, -, -, -, -, -, -, ho, he⟩, -⟩ := (hg u lt).1
    cases b <;> simp only [regOdo, below_of_lt f w u lt]
    · rw [he, (hB u).2]; rfl
    · rw [ho, (hB u).1]; rfl

include hB in
/-- Over the family, an odd L-correction below `w` has the printed cells. -/
theorem oddL_dom (u : Word) (lt : u.length < w.length) (hu : OddLDefined u) (plus elong : Bool) :
    ((below f w u).lOdd plus elong).dom = oddLCells u plus elong := by
  have gu : GoodBelow D f u.length := fun v hv => hg v (hv.trans lt)
  rw [below_of_lt f w u lt, ((hg u lt).1.2.2.2.1 plus elong hu).1.1, oddLCells]
  apply oddL_union
  · exact reg_dom D hS f u gu _ false (fun v hv => strip_lt Digit.two u v (Or.inr hv))
  · exact reg_dom D hS f u gu _ true (fun v hv => strip_lt Digit.two u v (Or.inl hv))
  · exact alt_reg_dom D hS hB f u gu _ false (fun v hv => strip_lt Digit.two u v (Or.inr hv))

include hB in
/-- Over the family, an even L-correction below `w` has the printed cells. -/
theorem evenL_dom (u : Word) (lt : u.length < w.length) (hu : EvenLDefined u) (plus elong : Bool) :
    ((below f w u).lEven plus elong).dom = evenLCells u plus elong := by
  have gu : GoodBelow D f u.length := fun v hv => hg v (hv.trans lt)
  rw [below_of_lt f w u lt, ((hg u lt).1.2.2.2.2 plus elong hu).1.1, evenLCells]
  apply evenL_union
  · exact reg_dom D hS f u gu _ true (fun v hv => strip_lt Digit.three u v (Or.inl hv))
  · exact reg_dom D hS f u gu _ false (fun v hv => strip_lt Digit.three u v (Or.inr hv))
  · exact alt_reg_dom D hS hB f u gu _ true (fun v hv => strip_lt Digit.three u v (Or.inl hv))

end

/-- A word that is not a base word and ends in `d` has, before its last letter, a letter other than `d`
(for `d` equal to `2` or `3`). -/
private theorem other_letter {w : Word} {d : Digit} (hb : ¬ IsBase w) (hd : d = Digit.two ∨ d = Digit.three)
    (hl : w.getLast? = some d) : ∃ e ∈ w.dropLast, e ≠ d := by
  have hw : w = w.dropLast ++ [d] := (List.dropLast_append_getLast? _ hl).symm
  by_contra hc
  have all : ∀ e ∈ w, e = d := by
    intro e he
    rw [hw] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · by_contra hne
      exact hc ⟨e, he, hne⟩
    · rfl
  rcases hd with rfl | rfl
  · exact hb (Or.inr (Or.inr all))
  · exact hb (Or.inr (Or.inl all))

/-- **The corrected domains over the joint family of the text**: at every corrected child the union of its corrected
decomposition, from the family below, is the printed standard or alternate tile. -/
theorem correctedDomainInput_paper (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D) :
    CorrectedDomainInput D := by
  intro f w hg
  have hP := reg_dom D hS f w hg (regsAt w).1 true (fun v hv => regsAt_lt w v (Or.inl hv))
  have hQ := reg_dom D hS f w hg (regsAt w).2 false (fun v hv => regsAt_lt w v (Or.inr hv))
  refine ⟨fun h3 => ?_, fun h2 => ?_⟩
  · have cells := CorrectedDomains.correctedCells w h3.1
    have lt := dropLast_length_lt h3.2
    have hu : EvenLDefined w.dropLast := evenLDefined_of_mem _ (other_letter h3.1 (Or.inr rfl) h3.2)
    have hL (elong plus : Bool) : ((below f w w.dropLast).lEven plus elong).dom =
        (domOdo (evenLCells w.dropLast plus elong)).dom := evenL_dom D hS hB f w hg _ lt hu plus elong
    have hA := alt_reg_dom D hS hB f w hg (regsAt w).1 true (fun v hv => regsAt_lt w v (Or.inl hv))
    exact ⟨(odd_union (hP := hP) (hQ := hQ) (hL := hL false)).trans cells.1,
      (altEven_union (hP := hP) (hQ := hQ) (hA := hA) (hL := hL true)).trans cells.2.2.2⟩
  · have cells := CorrectedDomains.correctedCells w h2.1
    have lt := dropLast_length_lt h2.2
    have hu : OddLDefined w.dropLast := oddLDefined_of_mem _ (other_letter h2.1 (Or.inl rfl) h2.2)
    have hL (elong plus : Bool) : ((below f w w.dropLast).lOdd plus elong).dom =
        (domOdo (oddLCells w.dropLast plus elong)).dom := oddL_dom D hS hB f w hg _ lt hu plus elong
    have hA := alt_reg_dom D hS hB f w hg (regsAt w).2 false (fun v hv => regsAt_lt w v (Or.inr hv))
    exact ⟨(even_union (hP := hP) (hQ := hQ) (hL := hL false)).trans cells.2.1,
      (altOdd_union (hP := hP) (hQ := hQ) (hA := hA) (hL := hL true)).trans cells.2.2.1⟩

end FLatticePaper.Tiles.CorrectedDomainsFamily
