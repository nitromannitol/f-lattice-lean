import FLatticePaper.Tiles.CorrectedAdjacentPCompat
import FLatticePaper.Tiles.CorrectedRegularHeads
import FLatticePaper.Tiles.CorrectedLDisjoint
import FLatticePaper.Tiles.TileCompatRotation

/-! # The compatibility of the L-corrections with the other entries of the corrected decompositions

`TileCompatInputs.CorrectedCompatInput` (Case 4 of `lemma:tile-odometer-existence`), assembled from the rows of the odd
standard and the even alternate decompositions after a `3` (`TileCompatRotation.correctedCompatInput_of_after_three`). In
each row the L-correction of sign `±` meets:
* the other L-correction: `CorrectedRegularHeads.L_pair` at a non-base head word, `LPairBaseInput` at a base one;
* the adjacent copy of the odd register: `CorrectedAdjacentPCompat.adjacent_all`;
* the other copy of the odd register: it does not meet it (`CorrectedLDisjoint.correctedLDisjoint`);
* the two copies of the even register: `LQCompatInput`. -/

namespace FLatticePaper.Tiles.CorrectedCompatAssembly

open FLatticePaper.Farey FLatticePaper.Tiles Standard JointFamily
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.TileStepAssembly (tOP aEP)
open FLatticePaper.Tiles.TileCompatInputs (PairCompat CorrectedCompatInput oddLIdx altEvenLIdx)
open FLatticePaper.Tiles.CorrectedPlacementFrames (exit)
open FLatticePaper.Tiles.CorrectedEvenPlacement (stemPrefix)

/-- The corrected decomposition after a `3`: the even alternate one when elongated, the odd standard one otherwise. -/
abbrev cps (D : JointData) (f : Word → JSlice) (w : Word) (long : Bool) : List Piece :=
  if long then aEP D f w else tOP D f w

/-- The entry of the L-correction of sign `+`. -/
abbrev posIdx (w : Word) (long : Bool) : ℕ := if long then 0 else if W1Odd w then 2 else 3

/-- The entry of the L-correction of sign `-`. -/
abbrev negIdx (w : Word) (long : Bool) : ℕ := if long then 3 else if W1Odd w then 5 else 4

/-- **The two L-corrections at a base head word**: the L-corrections of the two signs are compatible in the corrected
decompositions after a `3` when the word before the run of threes is a base word followed by its exit letter. -/
def LPairBaseInput (D : JointData) : Prop :=
  D.S = WeakStepPaper.paperS → PaperAltBdry D → D.altBase = SurgicalAlt.PaperAltBaseCond →
  ∀ (f : Word → JSlice) (v w0 : Word) (one long : Bool), stemPrefix v = w0++[exit one] → IsBase w0 →
    GoodBelow D f (v++[Digit.three]).length →
    PairCompat (cps D f (v++[Digit.three]) long) (posIdx (v++[Digit.three]) long) (negIdx (v++[Digit.three]) long) ∧
    PairCompat (cps D f (v++[Digit.three]) long) (negIdx (v++[Digit.three]) long) (posIdx (v++[Digit.three]) long)

/-- The pairs (L entry, copy of the even register) of the odd standard decomposition after a `3`. -/
def lQOdd (w : Word) : List (ℕ × ℕ) :=
  if W1Odd w then [(2,3),(2,4),(5,3),(5,4)] else [(3,2),(3,5),(4,2),(4,5)]

/-- The pairs (L entry, copy of the even register) of the even alternate decomposition after a `3`. -/
def lQAltEven : List (ℕ × ℕ) := [(0,1),(0,2),(3,1),(3,2)]

/-- **The L-corrections and the copies of the even register**: in the corrected decompositions after a `3`, each
L-correction is compatible with the two copies of `T(q_1)`. -/
def LQCompatInput (D : JointData) : Prop :=
  D.S = WeakStepPaper.paperS → PaperAltBdry D → D.altBase = SurgicalAlt.PaperAltBaseCond →
  ∀ (f : Word → JSlice) (w : Word), GoodBelow D f w.length → CorrectedAfterThree w →
    (∀ e ∈ lQOdd w, PairCompat (tOP D f w) e.1 e.2) ∧ (∀ e ∈ lQAltEven, PairCompat (aEP D f w) e.1 e.2)

/-- Two entries without a common point are compatible. -/
theorem compat_of_disjoint {ps : List Piece} {i j : ℕ}
    (h : ∀ p q : Piece, ps[i]? = some p → ps[j]? = some q → ∀ x ∈ p.placed, x ∉ q.placed) : PairCompat ps i j :=
  fun p q hp hq => ⟨0,fun x hx hx' => absurd hx' (h p q hp hq x hx)⟩

/-- The word before the run of threes of a corrected word after a `3` is a word followed by an exit letter. -/
theorem exit_split (v : Word) (h3 : CorrectedAfterThree (v++[Digit.three])) :
    ∃ w0 one, stemPrefix v = w0++[exit one] := by
  obtain ⟨e,he,hne⟩ := CorrectedLDisjoint.other_letter _ h3
  obtain ⟨u,s,hus,hs⟩ := CorrectedLDisjoint.prefix_split v ⟨e,by simpa using he,hne⟩
  rcases hs with rfl|rfl
  · exact ⟨u,true,hus⟩
  · exact ⟨u,false,hus⟩

/-- **Case 4 of `lemma:tile-odometer-existence`**: the L-corrections of the corrected decompositions are compatible with
the other entries, for the text data, given the adjacency of the L pieces, the agreement of the L pieces after a run of
threes at the words `2^(t+1)`, the two L-corrections at a base head word and the L-corrections against the copies of the
even register. -/
theorem correctedCompatInput_paper (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D) (hadj : LAdjacency.LAdjacencyInput D)
    (hbase : CorrectedAdjacentPCompat.BasePrefixAgreeInput D) (hLb : LPairBaseInput D) (hLQ : LQCompatInput D) :
    CorrectedCompatInput D := by
  refine TileCompatRotation.correctedCompatInput_of_after_three D hS hA fun f w hg h3 => ?_
  obtain ⟨v,rfl⟩ : ∃ v, w=v++[Digit.three] := ⟨w.dropLast,(List.dropLast_append_getLast? _ h3.2).symm⟩
  obtain ⟨w0,one,pre⟩ := exit_split v h3
  have LL (long : Bool) :
      PairCompat (cps D f (v++[Digit.three]) long) (posIdx (v++[Digit.three]) long) (negIdx (v++[Digit.three]) long) ∧
      PairCompat (cps D f (v++[Digit.three]) long) (negIdx (v++[Digit.three]) long)
        (posIdx (v++[Digit.three]) long) := by
    by_cases bw : IsBase w0
    · exact hLb hS hB hA f v w0 one long pre bw hg
    · exact CorrectedRegularHeads.L_pair D hS hB f v w0 one long pre bw hg
  have Q := hLQ hS hB hA f _ hg h3
  have Dj := CorrectedLDisjoint.correctedLDisjoint D hS hB f _ hg h3
  have A (plus long : Bool) := CorrectedAdjacentPCompat.adjacent_all D hS hA hB hadj hbase f v hg h3.1 plus long
  show TileCompatRotation.Rows (tOP D f (v++[Digit.three])) (oddLIdx (v++[Digit.three])) ∧
    TileCompatRotation.Rows (aEP D f (v++[Digit.three])) altEvenLIdx
  refine ⟨?_,?_⟩
  · have LLs := LL false
    have Ap := A true false
    have Am := A false false
    cases ho : W1Odd (v++[Digit.three])
    · have hLL : PairCompat (tOP D f (v++[Digit.three])) 3 4 ∧ PairCompat (tOP D f (v++[Digit.three])) 4 3 := by
        simpa [cps,posIdx,negIdx,ho] using LLs
      have a30 : PairCompat (tOP D f (v++[Digit.three])) 3 0 := by simpa [ho] using Ap
      have a41 : PairCompat (tOP D f (v++[Digit.three])) 4 1 := by simpa [ho] using Am
      have d31 : PairCompat (tOP D f (v++[Digit.three])) 3 1 :=
        compat_of_disjoint fun p q hp hq => Dj.1 (3,1) (by simp [ho]) p q hp hq
      have d40 : PairCompat (tOP D f (v++[Digit.three])) 4 0 :=
        compat_of_disjoint fun p q hp hq => Dj.1 (4,0) (by simp [ho]) p q hp hq
      have q32 : PairCompat (tOP D f (v++[Digit.three])) 3 2 := Q.1 (3,2) (by simp [lQOdd,ho])
      have q35 : PairCompat (tOP D f (v++[Digit.three])) 3 5 := Q.1 (3,5) (by simp [lQOdd,ho])
      have q42 : PairCompat (tOP D f (v++[Digit.three])) 4 2 := Q.1 (4,2) (by simp [lQOdd,ho])
      have q45 : PairCompat (tOP D f (v++[Digit.three])) 4 5 := Q.1 (4,5) (by simp [lQOdd,ho])
      have l34 := hLL.1
      have l43 := hLL.2
      intro i hi j hj hne
      rcases (by simpa [oddLIdx,ho] using hi : i=3 ∨ i=4) with rfl|rfl <;> interval_cases j <;>
        first | exact (hne rfl).elim | assumption
    · have hLL : PairCompat (tOP D f (v++[Digit.three])) 2 5 ∧ PairCompat (tOP D f (v++[Digit.three])) 5 2 := by
        simpa [cps,posIdx,negIdx,ho] using LLs
      have a20 : PairCompat (tOP D f (v++[Digit.three])) 2 0 := by simpa [ho] using Ap
      have a51 : PairCompat (tOP D f (v++[Digit.three])) 5 1 := by simpa [ho] using Am
      have d21 : PairCompat (tOP D f (v++[Digit.three])) 2 1 :=
        compat_of_disjoint fun p q hp hq => Dj.1 (2,1) (by simp [ho]) p q hp hq
      have d50 : PairCompat (tOP D f (v++[Digit.three])) 5 0 :=
        compat_of_disjoint fun p q hp hq => Dj.1 (5,0) (by simp [ho]) p q hp hq
      have q23 : PairCompat (tOP D f (v++[Digit.three])) 2 3 := Q.1 (2,3) (by simp [lQOdd,ho])
      have q24 : PairCompat (tOP D f (v++[Digit.three])) 2 4 := Q.1 (2,4) (by simp [lQOdd,ho])
      have q53 : PairCompat (tOP D f (v++[Digit.three])) 5 3 := Q.1 (5,3) (by simp [lQOdd,ho])
      have q54 : PairCompat (tOP D f (v++[Digit.three])) 5 4 := Q.1 (5,4) (by simp [lQOdd,ho])
      have l25 := hLL.1
      have l52 := hLL.2
      intro i hi j hj hne
      rcases (by simpa [oddLIdx,ho] using hi : i=2 ∨ i=5) with rfl|rfl <;> interval_cases j <;>
        first | exact (hne rfl).elim | assumption
  · have hLL : PairCompat (aEP D f (v++[Digit.three])) 0 3 ∧ PairCompat (aEP D f (v++[Digit.three])) 3 0 := by
      simpa [cps,posIdx,negIdx] using LL true
    have a04 : PairCompat (aEP D f (v++[Digit.three])) 0 4 := by simpa using A true true
    have a35 : PairCompat (aEP D f (v++[Digit.three])) 3 5 := by simpa using A false true
    have d05 : PairCompat (aEP D f (v++[Digit.three])) 0 5 :=
      compat_of_disjoint fun p q hp hq => Dj.2 (0,5) (by simp) p q hp hq
    have d34 : PairCompat (aEP D f (v++[Digit.three])) 3 4 :=
      compat_of_disjoint fun p q hp hq => Dj.2 (3,4) (by simp) p q hp hq
    have q01 : PairCompat (aEP D f (v++[Digit.three])) 0 1 := Q.2 (0,1) (by simp [lQAltEven])
    have q02 : PairCompat (aEP D f (v++[Digit.three])) 0 2 := Q.2 (0,2) (by simp [lQAltEven])
    have q31 : PairCompat (aEP D f (v++[Digit.three])) 3 1 := Q.2 (3,1) (by simp [lQAltEven])
    have q32 : PairCompat (aEP D f (v++[Digit.three])) 3 2 := Q.2 (3,2) (by simp [lQAltEven])
    have l03 := hLL.1
    have l30 := hLL.2
    intro i hi j hj hne
    rcases (by simpa [altEvenLIdx] using hi : i=0 ∨ i=3) with rfl|rfl <;> interval_cases j <;>
      first | exact (hne rfl).elim | assumption

end FLatticePaper.Tiles.CorrectedCompatAssembly
