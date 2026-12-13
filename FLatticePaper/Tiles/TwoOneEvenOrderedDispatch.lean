import FLatticePaper.Tiles.TwoOneRightReflectedJ0
import FLatticePaper.Tiles.TwoOneEmptyMixedRows

/-! Exact ordered mixed interfaces at the first swapped even two-run exit. -/
namespace FLatticePaper.Tiles.TwoOneEvenOrderedDispatch
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open StandardBoundary StackedPaths BoundaryWalks FourWalks TwoOneOrderedPhysicalJ1

/-- The phase-one source-Q to target-P and source-P to target-Q index tables. -/
theorem source_index_tables :
    (RotationOffsets.oddQToEvenP true 0).val = 2 ∧
    (RotationOffsets.oddQToEvenP true 1).val = 3 ∧
    (RotationOffsets.oddQToEvenP true 2).val = 0 ∧
    (RotationOffsets.oddQToEvenP true 3).val = 1 ∧
    (RotationOffsets.oddPToEvenQ true 0).val = 0 ∧
    (RotationOffsets.oddPToEvenQ true 1).val = 1 := by decide

/-- The target registers are the actual swapped source registers. -/
theorem actual_registers (k : ℕ) :
    regsAt (twoExit k) = (some (swapW (run k)),some (swapW (run k))) := target_registers k

/-- Actual odd P[i] and even Q[j] placed cell copies. -/
def oddCells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (swapW (run k)))) ((evenP (twoExit k)).getD i.val 0)
def evenCells (k : ℕ) (j : Fin 2) : CellTile :=
  shift (cellTileOf (evenTile (swapW (run k)))) ((evenQ (twoExit k)).getD j.val 0)

/-- Complete odd-directed lists for the eight actual target rows. -/
def oddBlock (k : ℕ) (i : Fin 4) (j : Fin 2) : List (GInt × GInt) :=
  match i.val,j.val with
  | 0,0 => TwoOneOrderedPhysicalJ1.targetBlock k
  | 0,1 => []
  | 1,0 => TwoOneRightOrderedJ3.oddBlock k
  | 1,1 => TwoOneVerticalReflectedJ1.oddBlock k
  | 2,0 => TwoOneVerticalOrderedJ0.oddBlock k
  | 2,1 => TwoOneRightReflectedJ0.oddBlock k
  | 3,0 => []
  | 3,1 => TwoOneReflectedPhysicalJ1.targetBlock k
  | _,_ => []

def evenBlock (k : ℕ) (i : Fin 4) (j : Fin 2) : List (GInt × GInt) :=
  ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k i j)

/-- Complete physical membership on the odd placed copy. -/
theorem odd_physical_iff (k : ℕ) (i : Fin 4) (j : Fin 2) (e : GInt × GInt) :
    e ∈ oddBlock k i j ↔ e ∈ (oddCells k i).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells k j).boundaryEdges := by
  fin_cases i <;> fin_cases j
  · exact TwoOneOrderedPhysicalJ1.target_block_iff k e
  · exact (TwoOneEmptyMixedRows.reflected_empty k e).1
  · exact TwoOneRightOrderedJ3.odd_block_iff k e
  · exact TwoOneVerticalReflectedJ1.odd_block_iff k e
  · exact TwoOneVerticalOrderedJ0.odd_block_iff k e
  · exact TwoOneRightReflectedJ0.odd_block_iff k e
  · exact (TwoOneEmptyMixedRows.first_empty k e).1
  · exact TwoOneReflectedPhysicalJ1.target_block_iff k e

/-- Complete physical membership on the oppositely directed even copy. -/
theorem even_physical_iff (k : ℕ) (i : Fin 4) (j : Fin 2) (e : GInt × GInt) :
    e ∈ evenBlock k i j ↔ e ∈ (evenCells k j).boundaryEdges ∧
      (e.2,e.1) ∈ (oddCells k i).boundaryEdges := by
  rw [evenBlock,ThreeOneOddOrderedDispatch.mem_reverseEdges,odd_physical_iff]
  simp only [Prod.mk.eta,and_comm]

/-- The actual anchored odd canonical side path for each nonempty row. -/
def oddPath (k : ℕ) (i : Fin 4) (j : Fin 2) : GInt × F2Word :=
  let p := (evenP (twoExit k)).getD i.val 0
  let b := oddBottom (swapW (run k))
  let r := oddRight (swapW (run k))
  match i.val,j.val with
  | 0,0 => (p + F2Word.sum b,r)
  | 1,0 => (p + F2Word.sum b,r)
  | 1,1 => (p + (F2Word.sum b + F2Word.sum r),b.map Unit4.neg)
  | 2,0 => (p,b)
  | 2,1 => (p + F2Word.sum r,r.map Unit4.neg)
  | 3,1 => (p + F2Word.sum r,r.map Unit4.neg)
  | _,_ => (0,[])

/-- The actual anchored even canonical side path for each nonempty row. -/
def evenPath (k : ℕ) (i : Fin 4) (j : Fin 2) : GInt × F2Word :=
  let q := (evenQ (twoExit k)).getD j.val 0
  let b := evenBottom (swapW (run k))
  let r := evenRight (swapW (run k))
  match i.val,j.val with
  | 0,0 => (q + F2Word.sum r,r.map Unit4.neg)
  | 1,0 => (q + F2Word.sum r,r.map Unit4.neg)
  | 1,1 => (q,b ++ r)
  | 2,0 => (q + F2Word.sum b + F2Word.sum r,b.map Unit4.neg ++ r.map Unit4.neg)
  | 2,1 => (q + F2Word.sum b,r)
  | 3,1 => (q + F2Word.sum b,r)
  | _,_ => (0,[])

private theorem reverse_sublist (c : GInt) (w : F2Word) (xs : List (GInt × GInt))
    (h : xs.Sublist (edgesFrom c w)) :
    (ThreeOneOddOrderedDispatch.reverseEdges xs).Sublist
      (edgesFrom (c + F2Word.sum w) (F2Word.hat w)) := by
  rw [← ThreeOneOddOrderedDispatch.reverseEdges_walk]
  exact h.reverse.map edgeRev

private theorem sum_reverse (w : F2Word) : F2Word.sum w.reverse = F2Word.sum w := by
  simp [F2Word.sum, List.map_reverse]
private theorem invert_reverse (w : F2Word) : F2Word.hat w.reverse = w.map Unit4.neg := by
  simp [F2Word.hat]
private theorem invert_reverse_neg (w : F2Word) : F2Word.hat (w.reverse.map Unit4.neg) = w := by
  simp [F2Word.hat, List.map_reverse, List.map_map, Function.comp_def, Unit4.neg_neg']

/-- Each physical list embeds in its actual anchored canonical parent side path. -/
theorem canonical_sublists (k : ℕ) (i : Fin 4) (j : Fin 2) :
    (oddBlock k i j).Sublist (edgesFrom (oddPath k i j).1 (oddPath k i j).2) ∧
    (evenBlock k i j).Sublist (edgesFrom (evenPath k i j).1 (evenPath k i j).2) := by
  fin_cases i <;> fin_cases j
  · constructor
    · exact (TwoOneCanonicalBoundaryJ1.canonical_side_sublists k).1
    · have h := reverse_sublist _ _ _ (TwoOneCanonicalBoundaryJ1.canonical_side_sublists k).2
      rw [sum_reverse,invert_reverse] at h
      exact h
  · simp [oddBlock,evenBlock,oddPath,evenPath,ThreeOneOddOrderedDispatch.reverseEdges]
  · exact (TwoOneRightOrderedJ3.canonical_sublists k)
  · constructor
    · exact (TwoOneVerticalReflectedJ1.canonical_side_sublists k).1
    · change (ThreeOneOddOrderedDispatch.reverseEdges (TwoOneVerticalReflectedJ1.oddBlock k)).Sublist _
      rw [← TwoOneVerticalReflectedJ1.opposite_block_order]
      exact (TwoOneVerticalReflectedJ1.canonical_side_sublists k).2
  · constructor
    · exact (TwoOneVerticalOrderedJ0.canonical_sublists k).1
    · change (ThreeOneOddOrderedDispatch.reverseEdges
        (ThreeOneOddOrderedDispatch.reverseEdges (TwoOneVerticalOrderedJ0.evenBlock k))).Sublist _
      rw [ThreeOneOddOrderedDispatch.reverseEdges_involutive]
      exact (TwoOneVerticalOrderedJ0.canonical_sublists k).2
  · constructor
    · exact (TwoOneRightReflectedJ0.canonical_sublists k).1
    · change (ThreeOneOddOrderedDispatch.reverseEdges (TwoOneRightReflectedJ0.oddBlock k)).Sublist _
      rw [← TwoOneRightReflectedJ0.opposite_block_order]
      exact (TwoOneRightReflectedJ0.canonical_sublists k).2
  · simp [oddBlock,evenBlock,oddPath,evenPath,ThreeOneOddOrderedDispatch.reverseEdges]
  · constructor
    · exact (TwoOneReflectedPhysicalJ1.canonical_side_sublists k).1
    · have h := reverse_sublist _ _ _ (TwoOneReflectedPhysicalJ1.canonical_side_sublists k).2
      rw [FourWalks.F2Word_sum_map_neg,sum_reverse,invert_reverse_neg] at h
      have hs : (evenQ (twoExit k)).getD 1 0 +
          (F2Word.sum (evenBottom (swapW (run k))) + F2Word.sum (evenRight (swapW (run k)))) +
          -F2Word.sum (evenRight (swapW (run k))) =
            (evenQ (twoExit k)).getD 1 0 + F2Word.sum (evenBottom (swapW (run k))) := by abel
      rw [hs] at h
      exact h

/-- Complete actual eight-row physical, order and anchored canonical interface. -/
theorem ordered_mixed_interface (k : ℕ) (i : Fin 4) (j : Fin 2) :
    (oddBlock k i j).Sublist (edgesFrom (oddPath k i j).1 (oddPath k i j).2) ∧
    (evenBlock k i j).Sublist (edgesFrom (evenPath k i j).1 (evenPath k i j).2) ∧
    evenBlock k i j = ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k i j) ∧
    (∀ e, e ∈ oddBlock k i j ↔ e ∈ (oddCells k i).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells k j).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock k i j ↔ e ∈ (evenCells k j).boundaryEdges ∧
      (e.2,e.1) ∈ (oddCells k i).boundaryEdges) := by
  exact ⟨(canonical_sublists k i j).1,(canonical_sublists k i j).2,rfl,
    odd_physical_iff k i j,even_physical_iff k i j⟩

/-- The two actual empty rows have empty lists in both directions. -/
theorem empty_rows (k : ℕ) : oddBlock k 0 1 = [] ∧ evenBlock k 0 1 = [] ∧
    oddBlock k 3 0 = [] ∧ evenBlock k 3 0 = [] := by
  simp [oddBlock,evenBlock,ThreeOneOddOrderedDispatch.reverseEdges]

/-- Both vertical rows retain their separated components and exact order. -/
theorem vertical_rows (k : ℕ) :
    evenBlock k 2 0 = [(((2 * denominator k + 1,4 * denominator k - 2),
        (2 * denominator k,4 * denominator k - 2)) : GInt × GInt),
      ((denominator k + 2,3 * denominator k),(denominator k + 1,3 * denominator k)),
      ((denominator k + 1,3 * denominator k),(denominator k + 1,3 * denominator k - 1))] ∧
    oddBlock k 1 1 = [(((denominator k - 1,3 * denominator k + 1),
        (denominator k - 1,3 * denominator k)) : GInt × GInt),
      ((denominator k - 1,3 * denominator k),(denominator k - 2,3 * denominator k)),
      ((0,2 * denominator k + 2),(-1,2 * denominator k + 2))] := by
  constructor
  · change ThreeOneOddOrderedDispatch.reverseEdges
      (ThreeOneOddOrderedDispatch.reverseEdges (TwoOneVerticalOrderedJ0.evenBlock k)) = _
    rw [ThreeOneOddOrderedDispatch.reverseEdges_involutive]
    exact TwoOneVerticalOrderedJ0.even_block_literal k
  · exact TwoOneVerticalReflectedJ1.odd_block_literal k

end FLatticePaper.Tiles.TwoOneEvenOrderedDispatch
