import FLatticePaper.Section9.IdentCover
import FLatticePaper.Section9.IdentMeetAlt
import FLatticePaper.Tiles.SiteBase
import FLatticePaper.Tiles.AltRotStep
import FLatticePaper.Tiles.CorrectedHeadColumn

/-! # The omitted sites of the odd L-corrections are supplied (the proof of Proposition 9.2)

The heads of the two odd L-corrections `o^{L,±}` of a word `v` with prefix `3^a 1` or
`3^(a+1)` (before the trailing twos) are copies of the alternate tile `T̂_{1/d}` of `3^a`,
`d = 2a + 3`, which omits the four sites `(3, d), (3, d + 1), (1 - d, 0), (1 - d, -1)`. In the
corrected child the heads of the two corrections form one column of step `±(d, 1)`; each omitted
site of a head is a site of the neighbouring head, and at the two ends of the column a site of
the bridge (prefix `3^a 1`) or of the last stem (prefix `3^(a+1)`).
-/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)

/-! ### Leaves read in the frame of a larger tile -/

/-- A leaf of an L-corrected copy read in the frame of the tile, at the offset `O` of the copy
with its affine factor `A`. -/
def Cover.cmpLeaf (O A : Site) (l : Leaf) : Leaf := ⟨composePiece O A l.piece, l.src⟩

theorem Cover.mem_sites_iff {l : Leaf} {x : Site} :
    x ∈ l.sites ↔
      x - l.piece.off ∈ l.piece.odo.dom ∧ x ∉ l.piece.exc ∧ x - l.piece.off ∉ l.omit := by
  simp only [Leaf.sites, Set.mem_setOf_eq, JointRot.mem_placed]

private theorem mem_image_add {S : Set Site} {O x : Site} : x ∈ (· + O) '' S ↔ x - O ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x - O, h, by simp⟩

theorem Cover.sites_cmpLeaf {O A x : Site} {l : Leaf} :
    x ∈ (Cover.cmpLeaf O A l).sites ↔ x - O ∈ l.sites := by
  rw [Cover.mem_sites_iff, Cover.mem_sites_iff]
  simp only [Cover.cmpLeaf, composePiece, mem_image_add, sub_sub, Leaf.omit]

private theorem placed_cmpLeaf {O A x : Site} {l : Leaf} :
    x ∈ (Cover.cmpLeaf O A l).piece.placed ↔ x - O ∈ l.piece.placed := by
  simp only [Cover.cmpLeaf, composePiece, JointRot.mem_placed, sub_sub]

theorem Cover.omit_cmpLeaf {O A x : Site} {l : Leaf} :
    x - (Cover.cmpLeaf O A l).piece.off ∈ (Cover.cmpLeaf O A l).omit ↔
      x - O - l.piece.off ∈ l.omit := by
  simp only [Cover.cmpLeaf, composePiece, sub_sub, Leaf.omit]

/-! ### The leaves of an odd L-correction -/

theorem Cover.zipWith_mk_range (n : ℕ) (g : ℕ → JointFamily.Piece)
    (s : Option (Word × TileType)) :
    List.zipWith Leaf.mk ((List.range n).map g) (List.replicate n s) =
      (List.range n).map (fun j => Leaf.mk (g j) s) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- The coefficient vector of the head `i` of an odd L-correction. -/
private def oddHeadC (v : Word) (plus : Bool) (i : ℕ) : SurgicalAlt.AltCoeff :=
  (trailingCount Digit.two v : ℤ) • (oddKCoeff (W1Odd v) plus).1 +
    (oddKCoeff (W1Odd v) plus).2.1 + (oddKCoeff (W1Odd v) plus).2.2.1 +
      ((i : ℤ) + 1) • (oddKCoeff (W1Odd v) plus).2.2.2

/-- The number of heads of an odd L-correction. -/
private def oddNH (v : Word) (elong : Bool) : ℕ :=
  2 * (trailingCount Digit.two v + 1) - (if elong then 0 else 1)

/-- The register odometers of the alternate tiles below `v`. -/
abbrev Cover.altReg (f : Word → JSlice) (v : Word) (r : Option Word) (odd : Bool) :
    PartialOdometer :=
  regOdo JointFamilyPaper.paperJointData.S (fun u => (below f v u).aOdd)
    (fun u => (below f v u).aEven) r odd

/-- The register odometers of the standard tiles below `v`. -/
abbrev Cover.stdReg (f : Word → JSlice) (v : Word) (r : Option Word) (odd : Bool) :
    PartialOdometer :=
  regOdo JointFamilyPaper.paperJointData.S (fun u => (below f v u).tOdd)
    (fun u => (below f v u).tEven) r odd

/-- The stem `j` of the odd L-correction of sign `plus` at `v`. -/
private def oddStemLeaf (f : Word → JSlice) (v : Word) (plus : Bool) (j : ℕ) : Leaf :=
  Leaf.mk
    (stdPiece (Cover.stdReg f v (regsAt (stripTrailing Digit.two v)).2 false)
      (oddLInitOff v plus + altOff (stripTrailing Digit.two v)
        ((j : ℤ) • (oddKCoeff (W1Odd v) plus).1))
      (oddLInitAff v plus + altAff (stripTrailing Digit.two v)
        ((j : ℤ) • (oddKCoeff (W1Odd v) plus).1)))
    (regSrc (regsAt (stripTrailing Digit.two v)).2 .Q)

/-- The bridge of the odd L-correction of sign `plus` at `v`. -/
private def oddBridgeLeaf (f : Word → JSlice) (v : Word) (plus : Bool) : Leaf :=
  Leaf.mk (stdPiece (Cover.stdReg f v (regsAt (stripTrailing Digit.two v)).1 true)
      (oddLInitOff v plus + altOff (stripTrailing Digit.two v)
        ((trailingCount Digit.two v : ℤ) • (oddKCoeff (W1Odd v) plus).1 +
          (oddKCoeff (W1Odd v) plus).2.1) +
        LCorrections.oddBridgeShift (!(stripTrailing Digit.two v).isEmpty &&
          (stripTrailing Digit.two v).all (fun d => decide (d = Digit.three)))
          (W1Odd v) plus)
      (oddLInitAff v plus + altAff (stripTrailing Digit.two v)
        ((trailingCount Digit.two v : ℤ) • (oddKCoeff (W1Odd v) plus).1 +
          (oddKCoeff (W1Odd v) plus).2.1)))
    (regSrc (regsAt (stripTrailing Digit.two v)).1 .P)

/-- The head `i` of the odd L-correction of sign `plus` at `v`. -/
private def oddHeadLeaf (f : Word → JSlice) (v : Word) (plus : Bool) (i : ℕ) : Leaf :=
  Leaf.mk
    { odo := Cover.altReg f v (regsAt (stripTrailing Digit.two v)).2 false,
      off := oddLInitOff v plus + altOff (stripTrailing Digit.two v) (oddHeadC v plus i),
      aff := oddLInitAff v plus + altAff (stripTrailing Digit.two v) (oddHeadC v plus i),
      exc := if (!(stripTrailing Digit.two v).isEmpty &&
          (stripTrailing Digit.two v).all (fun d => decide (d = Digit.three))) && i == 0 then
        {x | x - (oddLInitOff v plus + altOff (stripTrailing Digit.two v)
            (oddHeadC v plus 0)) ∈
          Construction.paperStairAltA (2 * ((stripTrailing Digit.two v).length : ℤ) + 1) ∧
          x ∈ (Cover.stdReg f v (regsAt (stripTrailing Digit.two v)).2 false).dom.image
            (· + (oddLInitOff v plus + altOff (stripTrailing Digit.two v)
              ((trailingCount Digit.two v : ℤ) • (oddKCoeff (W1Odd v) plus).1)))}
        else ∅ }
    (regSrc (regsAt (stripTrailing Digit.two v)).2 .H)

private theorem Cover.oddLLeaves_eq (f : Word → JSlice) (v : Word) (plus elong : Bool) :
    oddLLeaves f v plus elong =
      (List.range (trailingCount Digit.two v + 1)).map (oddStemLeaf f v plus) ++
        ([oddBridgeLeaf f v plus] ++
          (List.range (oddNH v elong)).map (oddHeadLeaf f v plus)) := by
  unfold oddLLeaves oddLPieces oddLSrcs
  simp only
  rw [List.append_assoc, List.append_assoc, List.zipWith_append (by simp),
    List.zipWith_append (by simp), Cover.zipWith_mk_range, Cover.zipWith_mk_range]
  rfl

private theorem oddHead_mem (f : Word → JSlice) (v : Word) (plus elong : Bool) {i : ℕ}
    (hi : i < oddNH v elong) : oddHeadLeaf f v plus i ∈ oddLLeaves f v plus elong := by
  rw [Cover.oddLLeaves_eq]
  exact List.mem_append_right _ (List.mem_append_right _
    (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

private theorem oddBridge_mem (f : Word → JSlice) (v : Word) (plus elong : Bool) :
    oddBridgeLeaf f v plus ∈ oddLLeaves f v plus elong := by
  rw [Cover.oddLLeaves_eq]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))

private theorem oddStem_mem (f : Word → JSlice) (v : Word) (plus elong : Bool) :
    oddStemLeaf f v plus (trailingCount Digit.two v) ∈ oddLLeaves f v plus elong := by
  rw [Cover.oddLLeaves_eq]
  exact List.mem_append_left _
    (List.mem_map.2 ⟨_, List.mem_range.2 (Nat.lt_succ_self _), rfl⟩)

/-! ### The column of the heads of the two odd L-corrections -/

open FLatticePaper.Tiles.CorrectedHeadColumn (oddOff two_periods) in
/-- The position of the head `i` of the odd L-correction of sign `plus` in the frame of the
corrected child `v 2`. -/
private def oddHeadPos (v : Word) (plus long : Bool) (i : ℕ) : Site :=
  CorrectedHeadColumn.oddOff v plus long +
    (oddLInitOff v plus + altOff (stripTrailing Digit.two v) (oddHeadC v plus i))

/-- The step of the column of odd heads. -/
private def oddStep (v : Word) : Site :=
  if W1Odd v then -vQ1 (stripTrailing Digit.two v) else vQ1 (stripTrailing Digit.two v)

private theorem odd_stride (v : Word) (plus : Bool) :
    altOff (stripTrailing Digit.two v) (oddKCoeff (W1Odd v) plus).2.2.2 =
      if plus then oddStep v else -oddStep v := by
  cases plus <;> cases h : W1Odd v <;> ext <;>
    simp [oddKCoeff, h, altOff, SurgicalAlt.coeffOff, oddStep]

private theorem oddHeadPos_succ (v : Word) (plus long : Bool) (i : ℕ) :
    oddHeadPos v plus long i =
      oddHeadPos v plus long 0 + (i : ℤ) • (if plus then oddStep v else -oddStep v) := by
  simp only [oddHeadPos, oddHeadC, LCorrecRecursion.altOff_add,
    LCorrecRecursion.altOff_smul, Nat.cast_zero, zero_add, add_smul, one_smul, odd_stride]
  abel

private theorem w1Odd_snoc_two (v : Word) : W1Odd (v ++ [Digit.two]) = W1Odd v :=
  JointRot.phase_snoc_two v

private theorem oddHeadPos_ends (v : Word) (long : Bool) :
    oddHeadPos v false long 0 =
      oddHeadPos v true long 0 + (oddNH v long : ℤ) • oddStep v := by
  have ev : stripTrailing Digit.two v ++ List.replicate (trailingCount Digit.two v) Digit.two =
      v := JointRot.strip_append_replicate _ _
  have ew : stripTrailing Digit.two v ++ List.replicate (trailingCount Digit.two v + 1) Digit.two =
      v ++ [Digit.two] := by
    rw [List.replicate_succ', ← List.append_assoc, ev]
  obtain ⟨a, b, c, -⟩ := ev ▸ CorrectedHeadColumn.two_periods (stripTrailing Digit.two v)
    (trailingCount Digit.two v)
  obtain ⟨a', b', c', d'⟩ := ew ▸ CorrectedHeadColumn.two_periods (stripTrailing Digit.two v)
    (trailingCount Digit.two v + 1)
  have hw := w1Odd_snoc_two v
  have n : (oddNH v long : ℤ) =
      2 * (trailingCount Digit.two v : ℤ) + (if long then 2 else 1) := by
    cases long <;> simp [oddNH] <;> omega
  rw [n]
  cases h : W1Odd v <;> cases long
  all_goals apply Prod.ext
  all_goals simp [oddHeadPos, oddHeadC, CorrectedHeadColumn.oddOff, oddLInitOff,
    oddKCoeff, hw, h, oddStep, SurgicalAlt.altP0Coeff, SurgicalDict.altShifts, q0Off, p0Off,
    SurgicalDict.offsetQ0, SurgicalDict.offsetP0, altOff, SurgicalAlt.coeffOff, a, b, c, a', b',
    c', d']
  all_goals ring

/-! ### The base words `3^a` -/

theorem Cover.parents_threes (a : ℕ) :
    parentsAt (List.replicate a Digit.three) = ⟨⟨0, 1⟩, ⟨1, 2 * (a : ℤ) + 1⟩⟩ :=
  SiteBase.parentsAt_rep_three a

private theorem regsAt_threes_fst (a : ℕ) : (regsAt (List.replicate a Digit.three)).1 = none := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ', LSidesEvenK.regsAt_snoc_three]
    exact ih

theorem Cover.isBase_threes (a : ℕ) : Standard.IsBase (List.replicate a Digit.three) :=
  AltRotStep.isBase_replicate_three a

private theorem Cover.fracEven_threes (a : ℕ) :
    StandardClause.fracEven (List.replicate a Digit.three) = ⟨1, 2 * (a : ℤ) + 3⟩ := by
  simp only [StandardClause.fracEven, Cover.parents_threes, Parents.current, Parents.combine]
  congr 1; ring

private theorem Cover.physCentre_H_threes (a : ℕ) :
    physCentre (List.replicate a Digit.three) .H = (1 - 2 * (a : ℤ), 2 * (a : ℤ) + 3) := by
  simp [physCentre, physD, physV, Cover.parents_threes, wordSign, List.count_replicate,
    Construction.texV1Odd, Construction.texV1Even, Construction.texV2]
  constructor <;> ring

/-- The omitted sites of `H` at `3^a`: `(3, d), (3, d + 1)` and the left pair
`(1 - d, 0), (1 - d, -1)`, with `d = 2a + 3`. -/
theorem Cover.mem_baseOmit_H_threes (a : ℕ) (z : Site) :
    z ∈ baseOmit (List.replicate a Digit.three) .H ↔
      z = (3, 2 * (a : ℤ) + 3) ∨ z = (3, 2 * (a : ℤ) + 4) ∨ z = (-2 - 2 * (a : ℤ), 0) ∨
        z = (-2 - 2 * (a : ℤ), -1) := by
  obtain ⟨z1, z2⟩ := z
  simp only [baseOmit, baseOmitListed, Set.mem_union, Set.mem_setOf_eq, Cover.physCentre_H_threes,
    Cover.fracEven_threes, Cover.isBase_threes, true_and, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  omega

/-- The alternate even tile of `3^a` is `T̂_{1/d}`, `d = 2a + 3`. -/
private theorem aEven_dom_threes {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (a : ℕ) :
    (f (List.replicate a Digit.three)).aEven.dom = PaperAltBase.stairAltF (2 * (a : ℤ) + 3) := by
  rw [Meet.dom_aEven hf, AltRotStep.altEvenTile_of_base _ (Cover.isBase_threes a)]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [PaperAltBase.paperAltBaseTiles]
  · have h := AltRotStep.B_three a ha
    simp only [AltRotStep.B] at h
    rw [h]

theorem Cover.tEven_dom_threes {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (a : ℕ) :
    (f (List.replicate a Digit.three)).tEven.dom = Standard.stairF (2 * (a : ℤ) + 3) := by
  rw [Meet.dom_tEven hf, SiteBase.evenTile_rep_three]

theorem Cover.tOdd_dom_threes {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (a : ℕ) :
    (f (List.replicate a Digit.three)).tOdd.dom = Standard.oddTile (List.replicate a Digit.three) :=
  Meet.dom_tOdd hf _

/-! ### The prefixes `3^a 1` and `3^(a+1)` -/

/-- The prefix `3^a 1` (`one`) or `3^(a+1)`. -/
abbrev Cover.preO (a : ℕ) (one : Bool) : Word :=
  List.replicate a Digit.three ++ [if one then Digit.one else Digit.three]

theorem Cover.parents_preO (a : ℕ) (one : Bool) :
    parentsAt (Cover.preO a one) =
      if one then ⟨⟨1, 2 * (a : ℤ) + 2⟩, ⟨1, 2 * (a : ℤ) + 3⟩⟩
      else ⟨⟨0, 1⟩, ⟨1, 2 * (a : ℤ) + 3⟩⟩ := by
  rw [parentsAt_append_singleton, Cover.parents_threes]
  cases one <;> simp [Parents.step, Parents.current, Parents.combine]
  all_goals omega

theorem Cover.regsAt_preO (a : ℕ) (one : Bool) :
    regsAt (Cover.preO a one) =
      (if one then some (List.replicate a Digit.three) else none,
        some (List.replicate a Digit.three)) := by
  rw [WeakStepPaper.regsAt_snoc]
  cases one
  · simp only [Bool.false_eq_true, ↓reduceIte, SurgicalWeak.regStep, regsAt_threes_fst]
  · rfl

theorem Cover.w1Odd_preO (a : ℕ) (one : Bool) : W1Odd (Cover.preO a one) = one := by
  cases one <;> simp [W1Odd, phase, List.count_append, List.count_replicate]

private theorem length_preO (a : ℕ) (one : Bool) : (Cover.preO a one).length = a + 1 := by simp

private theorem triple_preO (a : ℕ) (one : Bool) :
    (!(Cover.preO a one).isEmpty && (Cover.preO a one).all (fun d => decide (d = Digit.three))) =
      !one := by
  cases one <;> simp [List.all_replicate]

/-! ### The ends of the column of odd heads -/

private theorem Cover.w1Odd_strip_two (w : Word) : W1Odd (stripTrailing Digit.two w) = W1Odd w := by
  conv_rhs => rw [← JointRot.strip_append_replicate Digit.two w]
  unfold W1Odd phase
  simp [List.count_append, List.count_replicate]

/-- The position of the bridge of the odd L-correction of sign `plus` in the frame of `v 2`. -/
private def oddBridgePos (v : Word) (plus long : Bool) : Site :=
  CorrectedHeadColumn.oddOff v plus long +
    (oddLInitOff v plus + altOff (stripTrailing Digit.two v)
      ((trailingCount Digit.two v : ℤ) • (oddKCoeff (W1Odd v) plus).1 +
        (oddKCoeff (W1Odd v) plus).2.1) +
      LCorrections.oddBridgeShift (!(stripTrailing Digit.two v).isEmpty &&
        (stripTrailing Digit.two v).all (fun d => decide (d = Digit.three))) (W1Odd v) plus)

/-- The position of the last stem of the odd L-correction of sign `plus` in the frame of `v 2`. -/
private def oddStemPos (v : Word) (plus long : Bool) : Site :=
  CorrectedHeadColumn.oddOff v plus long +
    (oddLInitOff v plus + altOff (stripTrailing Digit.two v)
      ((trailingCount Digit.two v : ℤ) • (oddKCoeff (W1Odd v) plus).1))

private theorem oddStep_preO (v : Word) (a : ℕ) (one : Bool)
    (hst : stripTrailing Digit.two v = Cover.preO a one) :
    oddStep v = if one then ((-(2 * (a : ℤ) + 3), -1) : Site) else (2 * (a : ℤ) + 3, 1) := by
  have hW : W1Odd v = one := by rw [← Cover.w1Odd_strip_two, hst, Cover.w1Odd_preO]
  unfold oddStep
  rw [hW, hst]
  cases one <;> simp [vQ1, Cover.parents_preO, Construction.texV1Even]

/-- With the prefix `3^a 1` the first head lies at `(-1, -1)` (sign `+`) or `(2d - 2, 2)`
(sign `-`) from the bridge. -/
private theorem oddEnds_one (v : Word) (a : ℕ) (hst : stripTrailing Digit.two v = Cover.preO a true)
    (plus long : Bool) :
    oddHeadPos v plus long 0 = oddBridgePos v plus long +
      (if plus then ((-1 : ℤ), (-1 : ℤ)) else (2 * (2 * (a : ℤ) + 3) - 2, 2)) := by
  have hW : W1Odd v = true := by rw [← Cover.w1Odd_strip_two, hst, Cover.w1Odd_preO]
  simp only [oddHeadPos, oddBridgePos, oddHeadC, hst, hW, triple_preO,
    LCorrecRecursion.altOff_add, LCorrecRecursion.altOff_smul]
  cases plus <;> ext <;>
    simp [altOff, SurgicalAlt.coeffOff, vP1, vP2, vQ1, vQ2, Cover.parents_preO,
      Construction.texV1Odd, Construction.texV1Even, Construction.texV2, oddKCoeff,
      LCorrections.oddBridgeShift] <;> ring

/-- With the prefix `3^(a+1)` the first head lies at `(d - 1, 2)` (sign `+`) or `(-1, -1)`
(sign `-`) from the last stem. -/
private theorem oddEnds_three (v : Word) (a : ℕ)
    (hst : stripTrailing Digit.two v = Cover.preO a false)
    (plus long : Bool) :
    oddHeadPos v plus long 0 = oddStemPos v plus long +
      (if plus then ((2 * (a : ℤ) + 2, 2) : Site) else ((-1 : ℤ), (-1 : ℤ))) := by
  have hW : W1Odd v = false := by rw [← Cover.w1Odd_strip_two, hst, Cover.w1Odd_preO]
  simp only [oddHeadPos, oddStemPos, oddHeadC, hst, hW,
    LCorrecRecursion.altOff_add, LCorrecRecursion.altOff_smul]
  cases plus <;> ext <;>
    simp [altOff, SurgicalAlt.coeffOff, vP1, vP2, vQ1, vQ2, Cover.parents_preO,
      Construction.texV1Odd, Construction.texV1Even, Construction.texV2, oddKCoeff] <;> ring

/-! ### Sites in the base tiles of `3^a` -/

/-- A site of `T̂_{1/d}` off the omissions of `H` at `3^a` and off the exceptional set `A`. -/
private def GoodH (a : ℕ) (y : Site) : Prop :=
  y ∈ PaperAltBase.stairAltF (2 * (a : ℤ) + 3) ∧
    y ∉ baseOmit (List.replicate a Digit.three) .H ∧
      y ∉ Construction.paperStairAltA (2 * ((a + 1 : ℕ) : ℤ) + 1)

/-- The four sites `(1, 1), (1, 0)` (the left pair moved by `X = (d, 1)`) and
`(3 - d, d - 1), (3 - d, d)` (the right pair moved by `-X`) are good sites of `T̂_{1/d}`. -/
private theorem goodH (a : ℕ) (y : Site)
    (hy : y = (1, 1) ∨ y = (1, 0) ∨ y = (-2 * (a : ℤ), 2 * (a : ℤ) + 2) ∨
      y = (-2 * (a : ℤ), 2 * (a : ℤ) + 3)) : GoodH a y := by
  obtain ⟨y1, y2⟩ := y
  simp only [Prod.mk.injEq] at hy
  refine ⟨?_, ?_, ?_⟩
  · simp only [PaperAltBase.stairAltF, PaperAltBase.boxF, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    omega
  · rw [Cover.mem_baseOmit_H_threes]
    simp only [Prod.mk.injEq]
    omega
  · simp only [Construction.paperStairAltA, Set.mem_union, Set.mem_setOf_eq]
    push_cast
    omega

/-- The sites of the odd standard tile of `3^a` met by the bridge. -/
theorem Cover.oddTile_threes (a : ℕ) (y : Site)
    (hy : y = (2, 2 * (a : ℤ) + 2) ∨ y = (2, 2 * (a : ℤ) + 3) ∨ y = (2 * (a : ℤ) + 2, 2) ∨
      y = (2 * (a : ℤ) + 2, 1)) : y ∈ Standard.oddTile (List.replicate a Digit.three) := by
  obtain ⟨y1, y2⟩ := y
  simp only [Prod.mk.injEq] at hy
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h := SiteBase.oddTile_rep_two 0
    simp only [List.replicate_zero] at h ⊢
    rw [h, Standard.nstairN, Standard.mem_shift]
    simp only [Standard.nstairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Prod.fst_sub, Prod.snd_sub]
    push_cast at hy
    omega
  · rw [SiteBase.oddTile_rep_three a ha]
    simp only [Standard.ladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega

/-- The sites of the even standard tile of `3^a` met by the last stem. -/
private theorem Cover.stairF (a : ℕ) (y : Site)
    (hy : y = (0, 2) ∨ y = (0, 1) ∨ y = (2, 2 * (a : ℤ) + 2) ∨ y = (2, 2 * (a : ℤ) + 3)) :
    y ∈ Standard.stairF (2 * (a : ℤ) + 3) := by
  obtain ⟨y1, y2⟩ := y
  simp only [Prod.mk.injEq] at hy
  simp only [Standard.stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-! ### The supplying leaves of the odd L-corrections -/

theorem Cover.threes_lt {v : Word} {a : ℕ} {one : Bool}
    (hst : stripTrailing Digit.two v = Cover.preO a one) :
    (List.replicate a Digit.three).length < v.length := by
  have h := congrArg List.length (JointRot.strip_append_replicate Digit.two v)
  rw [hst, List.length_append, length_preO] at h
  simp only [List.length_replicate] at h ⊢
  omega

section OddSupply

variable {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
  {v : Word} {a : ℕ} {one : Bool} (hst : stripTrailing Digit.two v = Cover.preO a one)
  {long : Bool} {A : Bool → Site} {InT : Leaf → Prop}
  (hIn : ∀ σ : Bool, ∀ l ∈ oddLLeaves f v σ long,
    InT (Cover.cmpLeaf (CorrectedHeadColumn.oddOff v σ long) (A σ) l))
include hf hst hIn

/-- A good site of `T̂_{1/d}` placed by the head `i` of sign `σ` is a site of that head. -/
private theorem oddHeadSupply (σ : Bool) (i : ℕ) (hi : i < oddNH v long) (x : Site)
    (hy : GoodH a (x - oddHeadPos v σ long i)) : ∃ l', InT l' ∧ x ∈ l'.sites := by
  refine ⟨_, hIn σ _ (oddHead_mem f v σ long hi), ?_⟩
  rw [Cover.sites_cmpLeaf, Cover.mem_sites_iff]
  have hreg := Cover.regsAt_preO a one
  have hlt := Cover.threes_lt hst
  have e : x - CorrectedHeadColumn.oddOff v σ long - (oddHeadLeaf f v σ i).piece.off =
      x - oddHeadPos v σ long i := by
    simp only [oddHeadLeaf, oddHeadPos, sub_sub]
  rw [e]
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · simp only [oddHeadLeaf, Cover.altReg, hst, hreg, regOdo]
    rw [JointRot.below_of_lt f v _ hlt, aEven_dom_threes hf]
    exact h1
  · simp only [oddHeadLeaf]
    split_ifs with hc
    · rintro ⟨hA, -⟩
      have hi0 : i = 0 := by simp at hc; exact hc.2
      subst hi0
      apply h3
      have e2 : x - CorrectedHeadColumn.oddOff v σ long -
          (oddLInitOff v σ + altOff (stripTrailing Digit.two v) (oddHeadC v σ 0)) =
          x - oddHeadPos v σ long 0 := by
        simp only [oddHeadPos, sub_sub]
      rw [e2, hst, length_preO] at hA
      exact hA
    · simp
  · simpa [oddHeadLeaf, Leaf.omit, regSrc, hst, hreg] using h2

/-- With the prefix `3^a 1`, a site of the odd tile of `3^a` placed by the bridge is a site of
the bridge. -/
private theorem oddBridgeSupply (hone : one = true) (σ : Bool) (x : Site)
    (hy : x - oddBridgePos v σ long ∈ Standard.oddTile (List.replicate a Digit.three)) :
    ∃ l', InT l' ∧ x ∈ l'.sites := by
  subst hone
  refine ⟨_, hIn σ _ (oddBridge_mem f v σ long), ?_⟩
  rw [Cover.sites_cmpLeaf, Cover.mem_sites_iff]
  have hreg := Cover.regsAt_preO a true
  have hlt := Cover.threes_lt hst
  have e : x - CorrectedHeadColumn.oddOff v σ long - (oddBridgeLeaf f v σ).piece.off =
      x - oddBridgePos v σ long := by
    simp only [oddBridgeLeaf, oddBridgePos, stdPiece, sub_sub]
  rw [e]
  refine ⟨?_, by simp [oddBridgeLeaf, stdPiece], ?_⟩
  · simp only [oddBridgeLeaf, stdPiece, Cover.stdReg, hst, hreg, regOdo, if_true]
    rw [JointRot.below_of_lt f v _ hlt, Cover.tOdd_dom_threes hf]
    exact hy
  · simp [oddBridgeLeaf, Leaf.omit, regSrc, hst, hreg, baseOmit, baseOmitListed]

/-- With the prefix `3^(a+1)`, a site of `T_{1/d}` placed by the last stem is a site of it. -/
private theorem oddStemSupply (hone : one = false) (σ : Bool) (x : Site)
    (hy : x - oddStemPos v σ long ∈ Standard.stairF (2 * (a : ℤ) + 3)) :
    ∃ l', InT l' ∧ x ∈ l'.sites := by
  subst hone
  refine ⟨_, hIn σ _ (oddStem_mem f v σ long), ?_⟩
  rw [Cover.sites_cmpLeaf, Cover.mem_sites_iff]
  have hreg := Cover.regsAt_preO a false
  have hlt := Cover.threes_lt hst
  have e : x - CorrectedHeadColumn.oddOff v σ long -
      (oddStemLeaf f v σ (trailingCount Digit.two v)).piece.off =
      x - oddStemPos v σ long := by
    simp only [oddStemLeaf, oddStemPos, stdPiece, sub_sub]
  rw [e]
  refine ⟨?_, by simp [oddStemLeaf, stdPiece], ?_⟩
  · simp only [oddStemLeaf, stdPiece, Cover.stdReg, hst, hreg, regOdo]
    rw [JointRot.below_of_lt f v _ hlt, Cover.tEven_dom_threes hf]
    exact hy
  · simp [oddStemLeaf, Leaf.omit, regSrc, hst, hreg, baseOmit, baseOmitListed]

/-- **The odd column.** Every omitted site of a leaf of the two odd L-corrections of `v`
(prefix `3^a 1` or `3^(a+1)`), placed in the corrected child, is a site of a leaf of one of
them: of the neighbouring head in the column, or at the two ends of the bridge (prefix
`3^a 1`) or of the last stem (prefix `3^(a+1)`) (the proof of Proposition 9.2). -/
theorem Cover.oddColumn (σ : Bool) (l : Leaf) (hl : l ∈ oddLLeaves f v σ long) (x : Site)
    (hx : x - CorrectedHeadColumn.oddOff v σ long - l.piece.off ∈ l.omit) :
    ∃ l', InT l' ∧ x ∈ l'.sites := by
  have hreg := Cover.regsAt_preO a one
  rw [Cover.oddLLeaves_eq] at hl
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hl
  rcases hl with ⟨j, -, rfl⟩ | rfl | ⟨i, hi, rfl⟩
  · exfalso
    simp [oddStemLeaf, Leaf.omit, regSrc, hst, hreg, baseOmit, baseOmitListed] at hx
  · exfalso
    cases one <;>
      simp [oddBridgeLeaf, Leaf.omit, regSrc, hst, hreg, baseOmit, baseOmitListed] at hx
  have hz : x - oddHeadPos v σ long i ∈ baseOmit (List.replicate a Digit.three) .H := by
    simpa [oddHeadLeaf, oddHeadPos, sub_sub, Leaf.omit, regSrc, hst, hreg] using hx
  rw [Cover.mem_baseOmit_H_threes] at hz
  -- the column
  have hm1 : 1 ≤ oddNH v long := by rw [oddNH]; split_ifs <;> omega
  have hpos : ∀ (τ : Bool) (j : ℕ), oddHeadPos v τ long j =
      oddHeadPos v true long 0 +
        (if τ then (j : ℤ) else (oddNH v long : ℤ) - j) • oddStep v := by
    intro τ j
    cases τ
    · rw [oddHeadPos_succ, oddHeadPos_ends]
      simp only [Bool.false_eq_true, if_false, sub_smul, smul_neg]
      abel
    · rw [oddHeadPos_succ]
      simp
  -- a head at any column of `0, …, oddNH v long` supplies its good sites
  have key : ∀ c : ℤ, 0 ≤ c → c ≤ oddNH v long → ∀ y, GoodH a y →
      x = oddHeadPos v true long 0 + c • oddStep v + y →
      ∃ l', InT l' ∧ x ∈ l'.sites := by
    intro c hc0 hcm y hy hxy
    by_cases hlt : c < oddNH v long
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
      refine oddHeadSupply hf hst hIn true n (by omega) x ?_
      rw [hpos true n, hxy]
      simpa using hy
    · refine oddHeadSupply hf hst hIn false 0 (by omega) x ?_
      rw [hpos false 0, hxy, show c = oddNH v long by omega]
      simpa using hy
  obtain ⟨c0, hc0, hcm, h0, hm', hxc⟩ : ∃ c0 : ℤ, 0 ≤ c0 ∧ c0 ≤ oddNH v long ∧
      (c0 = 0 → σ = true ∧ i = 0) ∧ (c0 = oddNH v long → σ = false ∧ i = 0) ∧
        oddHeadPos v σ long i = oddHeadPos v true long 0 + c0 • oddStep v := by
    refine ⟨if σ then (i : ℤ) else (oddNH v long : ℤ) - i, ?_, ?_, ?_, ?_, hpos σ i⟩ <;>
      cases σ <;>
      simp <;> omega
  have hstep := oddStep_preO v a one hst
  have hx' : x = oddHeadPos v true long 0 + c0 • oddStep v +
      (x - oddHeadPos v σ long i) := by
    rw [hxc]; abel
  -- the four omitted sites
  cases one
  · -- prefix `3^(a+1)`: `oddStep v = X = (d, 1)`
    simp only [Bool.false_eq_true, if_false] at hstep
    rcases hz with hz | hz | hz | hz
    · by_cases hc : c0 + 1 ≤ oddNH v long
      · refine key (c0 + 1) (by omega) hc _ (goodH a _ (Or.inr (Or.inr (Or.inl rfl)))) ?_
        rw [hx', hz, hstep, add_smul, one_smul]
        ext <;> simp <;> ring
      · obtain ⟨rfl, rfl⟩ := hm' (by omega)
        refine oddStemSupply hf hst hIn rfl false x ?_
        have he := oddEnds_three v a hst false long
        simp only [Bool.false_eq_true, if_false] at he
        have : x - oddStemPos v false long = (x - oddHeadPos v false long 0) + (-1, -1) := by
          rw [he]; abel
        rw [this, hz]
        exact Cover.stairF a _ (Or.inr (Or.inr (Or.inl (by ext <;> simp <;> ring))))
    · by_cases hc : c0 + 1 ≤ oddNH v long
      · refine key (c0 + 1) (by omega) hc _ (goodH a _ (Or.inr (Or.inr (Or.inr rfl)))) ?_
        rw [hx', hz, hstep, add_smul, one_smul]
        ext <;> simp <;> ring
      · obtain ⟨rfl, rfl⟩ := hm' (by omega)
        refine oddStemSupply hf hst hIn rfl false x ?_
        have he := oddEnds_three v a hst false long
        simp only [Bool.false_eq_true, if_false] at he
        have : x - oddStemPos v false long = (x - oddHeadPos v false long 0) + (-1, -1) := by
          rw [he]; abel
        rw [this, hz]
        exact Cover.stairF a _ (Or.inr (Or.inr (Or.inr (by ext <;> simp <;> ring))))
    · by_cases hc : 1 ≤ c0
      · refine key (c0 - 1) (by omega) (by omega) _ (goodH a _ (Or.inl rfl)) ?_
        rw [hx', hz, hstep, sub_smul, one_smul]
        ext <;> simp <;> ring
      · obtain ⟨rfl, rfl⟩ := h0 (by omega)
        refine oddStemSupply hf hst hIn rfl true x ?_
        have he := oddEnds_three v a hst true long
        simp only [if_true] at he
        have : x - oddStemPos v true long =
            (x - oddHeadPos v true long 0) + (2 * (a : ℤ) + 2, 2) := by
          rw [he]; abel
        rw [this, hz]
        exact Cover.stairF a _ (Or.inl (by ext <;> simp <;> ring))
    · by_cases hc : 1 ≤ c0
      · refine key (c0 - 1) (by omega) (by omega) _ (goodH a _ (Or.inr (Or.inl rfl))) ?_
        rw [hx', hz, hstep, sub_smul, one_smul]
        ext <;> simp <;> ring
      · obtain ⟨rfl, rfl⟩ := h0 (by omega)
        refine oddStemSupply hf hst hIn rfl true x ?_
        have he := oddEnds_three v a hst true long
        simp only [if_true] at he
        have : x - oddStemPos v true long =
            (x - oddHeadPos v true long 0) + (2 * (a : ℤ) + 2, 2) := by
          rw [he]; abel
        rw [this, hz]
        exact Cover.stairF a _ (Or.inr (Or.inl (by ext <;> simp <;> ring)))
  · -- prefix `3^a 1`: `oddStep v = -X`
    simp only [if_true] at hstep
    rcases hz with hz | hz | hz | hz
    · by_cases hc : 1 ≤ c0
      · refine key (c0 - 1) (by omega) (by omega) _
          (goodH a _ (Or.inr (Or.inr (Or.inl rfl)))) ?_
        rw [hx', hz, hstep, sub_smul, one_smul]
        ext <;> simp <;> ring
      · obtain ⟨rfl, rfl⟩ := h0 (by omega)
        refine oddBridgeSupply hf hst hIn rfl true x ?_
        have he := oddEnds_one v a hst true long
        simp only [if_true] at he
        have : x - oddBridgePos v true long = (x - oddHeadPos v true long 0) + (-1, -1) := by
          rw [he]; abel
        rw [this, hz]
        exact Cover.oddTile_threes a _ (Or.inl (by ext <;> simp <;> ring))
    · by_cases hc : 1 ≤ c0
      · refine key (c0 - 1) (by omega) (by omega) _
          (goodH a _ (Or.inr (Or.inr (Or.inr rfl)))) ?_
        rw [hx', hz, hstep, sub_smul, one_smul]
        ext <;> simp <;> ring
      · obtain ⟨rfl, rfl⟩ := h0 (by omega)
        refine oddBridgeSupply hf hst hIn rfl true x ?_
        have he := oddEnds_one v a hst true long
        simp only [if_true] at he
        have : x - oddBridgePos v true long = (x - oddHeadPos v true long 0) + (-1, -1) := by
          rw [he]; abel
        rw [this, hz]
        exact Cover.oddTile_threes a _ (Or.inr (Or.inl (by ext <;> simp <;> ring)))
    · by_cases hc : c0 + 1 ≤ oddNH v long
      · refine key (c0 + 1) (by omega) hc _ (goodH a _ (Or.inl rfl)) ?_
        rw [hx', hz, hstep, add_smul, one_smul]
        ext <;> simp <;> ring
      · obtain ⟨rfl, rfl⟩ := hm' (by omega)
        refine oddBridgeSupply hf hst hIn rfl false x ?_
        have he := oddEnds_one v a hst false long
        simp only [Bool.false_eq_true, if_false] at he
        have : x - oddBridgePos v false long =
            (x - oddHeadPos v false long 0) + (2 * (2 * (a : ℤ) + 3) - 2, 2) := by
          rw [he]; abel
        rw [this, hz]
        exact Cover.oddTile_threes a _ (Or.inr (Or.inr (Or.inl (by ext <;> simp <;> ring))))
    · by_cases hc : c0 + 1 ≤ oddNH v long
      · refine key (c0 + 1) (by omega) hc _ (goodH a _ (Or.inr (Or.inl rfl))) ?_
        rw [hx', hz, hstep, add_smul, one_smul]
        ext <;> simp <;> ring
      · obtain ⟨rfl, rfl⟩ := hm' (by omega)
        refine oddBridgeSupply hf hst hIn rfl false x ?_
        have he := oddEnds_one v a hst false long
        simp only [Bool.false_eq_true, if_false] at he
        have : x - oddBridgePos v false long =
            (x - oddHeadPos v false long 0) + (2 * (2 * (a : ℤ) + 3) - 2, 2) := by
          rw [he]; abel
        rw [this, hz]
        exact Cover.oddTile_threes a _ (Or.inr (Or.inr (Or.inr (by ext <;> simp <;> ring))))

end OddSupply

end FLatticePaper.Section9.Ident
