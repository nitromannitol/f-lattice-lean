import FLatticePaper.Tiles.ThreeTwoOddEmptyMixedRows
import FLatticePaper.Tiles.ThreeTwoOddVerticalReflectedJ2
import FLatticePaper.Tiles.ThreeTwoOddRightReflectedJ0

/-! Exact ordered mixed-interface dispatcher for the second ordinary odd three-run exit. -/
namespace FLatticePaper.Tiles.ThreeTwoOddOrderedDispatch
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open StandardBoundary StackedPaths BoundaryWalks FourWalks

/-- The actual odd- and even-parent placed cell copies. -/
def oddCells (k : ℕ) (i : Fin 2) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((oddP (exitWord k)).getD i.val 0)
def evenCells (k : ℕ) (j : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile (evenRun k))) ((oddQ (exitWord k)).getD j.val 0)

/-- The exact odd-directed list at each actual P[i]/Q[j] mixed row. -/
def oddBlock (k : ℕ) (i : Fin 2) (j : Fin 4) : List (GInt × GInt) :=
  match i.val,j.val with
  | 0,0 => []
  | 0,1 => ThreeTwoOddVerticalJ1.physicalList k
  | 0,2 => ThreeTwoOddLeftOrderedJ2.oddBlock k
  | 0,3 => ThreeTwoOddRightOrderedJ3.oddBlock k
  | 1,0 => ThreeTwoOddRightReflectedJ0.oddBlock k
  | 1,1 => ThreeTwoOddLeftReflectedJ1.oddBlock k
  | 1,2 => ThreeTwoOddVerticalReflectedJ2.oddBlock k
  | 1,3 => []
  | _,_ => []

/-- The even-directed list reverses both the edge order and the endpoints. -/
def evenBlock (k : ℕ) (i : Fin 2) (j : Fin 4) : List (GInt × GInt) :=
  ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k i j)

private theorem empty_pair (k : ℕ) (i : Fin 2) (j : Fin 4)
    (h : Disjoint (shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD i.val 0))
      (shift (evenTile (evenRun k)) ((oddQ (exitWord k)).getD j.val 0)))
    (e : GInt × GInt) : ¬ (e ∈ (oddCells k i).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells k j).boundaryEdges) := by
  rintro ⟨ho,he⟩
  have hp := (AltItem5.mem_of_boundaryEdge (oddTile (oddRun k)) ((oddP (exitWord k)).getD i.val 0) e ho).1
  have hq := (AltItem5.mem_of_boundaryEdge (evenTile (evenRun k)) ((oddQ (exitWord k)).getD j.val 0) (e.2,e.1) he).2
  exact (Finset.disjoint_left.mp h) hp hq

/-- Each odd-directed list is exactly the complete actual shared physical boundary. -/
theorem odd_physical_iff (k : ℕ) (i : Fin 2) (j : Fin 4) (e : GInt × GInt) :
    e ∈ oddBlock k i j ↔ e ∈ (oddCells k i).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells k j).boundaryEdges := by
  fin_cases i <;> fin_cases j
  · simp only [oddBlock, List.not_mem_nil, false_iff]
    exact empty_pair k 0 0 (ThreeTwoOddEmptyMixedRows.first_disjoint k) e
  · exact ThreeTwoOddVerticalJ1.physical_list_iff k e
  · exact ThreeTwoOddLeftOrderedJ2.odd_block_iff k e
  · exact ThreeTwoOddRightOrderedJ3.odd_block_iff k e
  · exact ThreeTwoOddRightReflectedJ0.odd_block_iff k e
  · exact ThreeTwoOddLeftReflectedJ1.odd_block_iff k e
  · exact ThreeTwoOddVerticalReflectedJ2.odd_block_iff k e
  · simp only [oddBlock, List.not_mem_nil, false_iff]
    exact empty_pair k 1 3 (ThreeTwoOddEmptyMixedRows.reflected_disjoint k) e

/-- Each even-directed list is exactly the oppositely oriented shared physical boundary. -/
theorem even_physical_iff (k : ℕ) (i : Fin 2) (j : Fin 4) (e : GInt × GInt) :
    e ∈ evenBlock k i j ↔ e ∈ (evenCells k j).boundaryEdges ∧
      (e.2,e.1) ∈ (oddCells k i).boundaryEdges := by
  rw [evenBlock, ThreeOneOddOrderedDispatch.mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- The actual canonical odd directed side path and placed anchor for every row. -/
def oddPath (k : ℕ) (i : Fin 2) (j : Fin 4) : GInt × F2Word :=
  let p0 := (oddP (exitWord k)).getD 0 0
  let p1 := (oddP (exitWord k)).getD 1 0
  let b := oddBottom (oddRun k)
  let r := oddRight (oddRun k)
  match i.val,j.val with
  | 0,1 => (p0 + F2Word.sum r, r.map Unit4.neg)
  | 0,2 => (p0 + F2Word.sum b + F2Word.sum r, b.map Unit4.neg)
  | 0,3 => (p0 + F2Word.sum b + F2Word.sum r, b.map Unit4.neg)
  | 1,0 => (p1,b)
  | 1,1 => (p1,b)
  | 1,2 => (p1 + F2Word.sum b,r)
  | _,_ => (0,[])

/-- The actual canonical even directed side path and placed anchor for every row. -/
def evenPath (k : ℕ) (i : Fin 2) (j : Fin 4) : GInt × F2Word :=
  let q0 := (oddQ (exitWord k)).getD 0 0
  let q1 := (oddQ (exitWord k)).getD 1 0
  let q2 := (oddQ (exitWord k)).getD 2 0
  let q3 := (oddQ (exitWord k)).getD 3 0
  let b := evenBottom (evenRun k)
  let r := evenRight (evenRun k)
  match i.val,j.val with
  | 0,1 => (q1 + F2Word.sum b, r ++ b.map Unit4.neg)
  | 0,2 => (q2,b)
  | 0,3 => (q3,b)
  | 1,0 => (q0 + (F2Word.sum b + F2Word.sum r), b.map Unit4.neg)
  | 1,1 => (q1 + (F2Word.sum b + F2Word.sum r), b.map Unit4.neg)
  | 1,2 => (q2 + F2Word.sum r, r.map Unit4.neg ++ b)
  | _,_ => (0,[])

/-- Every actual directed list embeds in the corresponding anchored canonical side path. -/
theorem canonical_sublists (k : ℕ) (i : Fin 2) (j : Fin 4) :
    (oddBlock k i j).Sublist (edgesFrom (oddPath k i j).1 (oddPath k i j).2) ∧
    (evenBlock k i j).Sublist (edgesFrom (evenPath k i j).1 (evenPath k i j).2) := by
  fin_cases i <;> fin_cases j
  · simp [oddBlock, evenBlock, oddPath, evenPath, ThreeOneOddOrderedDispatch.reverseEdges]
  · exact ⟨ThreeTwoOddVerticalJ1.odd_side_sublist k, ThreeTwoOddVerticalJ1.even_side_sublist k⟩
  · constructor
    · exact (ThreeTwoOddLeftOrderedJ2.canonical_sublists k).2
    · change (ThreeOneOddOrderedDispatch.reverseEdges
        (ThreeOneOddOrderedDispatch.reverseEdges (ThreeTwoOddLeftOrderedJ2.evenBlock k))).Sublist _
      rw [ThreeOneOddOrderedDispatch.reverseEdges_involutive]
      exact (ThreeTwoOddLeftOrderedJ2.canonical_sublists k).1
  · constructor
    · exact (ThreeTwoOddRightOrderedJ3.canonical_sublists k).2
    · change (ThreeOneOddOrderedDispatch.reverseEdges
        (ThreeOneOddOrderedDispatch.reverseEdges (ThreeTwoOddRightOrderedJ3.evenBlock k))).Sublist _
      rw [ThreeOneOddOrderedDispatch.reverseEdges_involutive]
      exact (ThreeTwoOddRightOrderedJ3.canonical_sublists k).1
  · constructor
    · exact (ThreeTwoOddRightReflectedJ0.canonical_side_sublists k).2
    · change (ThreeOneOddOrderedDispatch.reverseEdges (ThreeTwoOddRightReflectedJ0.oddBlock k)).Sublist _
      have h := ThreeTwoOddRightReflectedJ0.opposite_block_order k
      change ThreeTwoOddRightReflectedJ0.oddBlock k =
        ThreeOneOddOrderedDispatch.reverseEdges (ThreeTwoOddRightReflectedJ0.evenBlock k) at h
      rw [h, ThreeOneOddOrderedDispatch.reverseEdges_involutive]
      exact (ThreeTwoOddRightReflectedJ0.canonical_side_sublists k).1
  · constructor
    · exact (ThreeTwoOddLeftReflectedJ1.canonical_side_sublists k).2
    · change (ThreeOneOddOrderedDispatch.reverseEdges (ThreeTwoOddLeftReflectedJ1.oddBlock k)).Sublist _
      have h := ThreeTwoOddLeftReflectedJ1.opposite_block_order k
      change ThreeTwoOddLeftReflectedJ1.oddBlock k =
        ThreeOneOddOrderedDispatch.reverseEdges (ThreeTwoOddLeftReflectedJ1.evenBlock k) at h
      rw [h, ThreeOneOddOrderedDispatch.reverseEdges_involutive]
      exact (ThreeTwoOddLeftReflectedJ1.canonical_side_sublists k).1
  · constructor
    · exact (ThreeTwoOddVerticalReflectedJ2.canonical_side_sublists k).1
    · change (ThreeOneOddOrderedDispatch.reverseEdges (ThreeTwoOddVerticalReflectedJ2.oddBlock k)).Sublist _
      rw [← ThreeTwoOddVerticalReflectedJ2.opposite_block_order]
      exact (ThreeTwoOddVerticalReflectedJ2.canonical_side_sublists k).2
  · simp [oddBlock, evenBlock, oddPath, evenPath, ThreeOneOddOrderedDispatch.reverseEdges]

/-- The complete all-eight physical, ordered, anchored mixed-interface dispatcher. -/
theorem ordered_mixed_interface (k : ℕ) (i : Fin 2) (j : Fin 4) :
    (oddBlock k i j).Sublist (edgesFrom (oddPath k i j).1 (oddPath k i j).2) ∧
    (evenBlock k i j).Sublist (edgesFrom (evenPath k i j).1 (evenPath k i j).2) ∧
    evenBlock k i j = ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k i j) ∧
    (∀ e, e ∈ oddBlock k i j ↔ e ∈ (oddCells k i).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells k j).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock k i j ↔ e ∈ (evenCells k j).boundaryEdges ∧
      (e.2,e.1) ∈ (oddCells k i).boundaryEdges) := by
  exact ⟨(canonical_sublists k i j).1, (canonical_sublists k i j).2, rfl,
    odd_physical_iff k i j, even_physical_iff k i j⟩

/-- The two disjoint mixed rows have empty lists in both directions. -/
theorem empty_rows (k : ℕ) : oddBlock k 0 0 = [] ∧ evenBlock k 0 0 = [] ∧
    oddBlock k 1 3 = [] ∧ evenBlock k 1 3 = [] := by
  simp [oddBlock, evenBlock, ThreeOneOddOrderedDispatch.reverseEdges]

/-- The two vertical rows retain the complete ordered three-edge components and their gap. -/
theorem vertical_rows (k : ℕ) :
    oddBlock k 0 1 = ThreeTwoOddVerticalJ1.physicalList k ∧
    oddBlock k 1 2 = [(((den k + 2,den k + 3),(den k + 1,den k + 3)) : GInt × GInt),
      ((den k + 1,den k + 3),(den k + 1,den k + 4)),
      ((4,2 * den k + 1),(4,2 * den k + 2))] := by
  exact ⟨rfl, ThreeTwoOddVerticalReflectedJ2.odd_block_literal k⟩

end FLatticePaper.Tiles.ThreeTwoOddOrderedDispatch
