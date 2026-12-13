import FLatticePaper.Tiles.ThreeOneEmptyMixedRows
import FLatticePaper.Tiles.ThreeOneRightReflectedJ3
import FLatticePaper.Tiles.ThreeOneVerticalOrderedJ0

/-! Exact directed mixed-interface dispatcher for the first odd three-run exit. -/
namespace FLatticePaper.Tiles.ThreeOneOddOrderedDispatch
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open StandardBoundary StackedPaths BoundaryWalks FourWalks

/-- Reverse the order and direction of a boundary-edge list. -/
def reverseEdges (xs : List (GInt × GInt)) : List (GInt × GInt) := xs.reverse.map edgeRev

/-- Membership in the reversed list is membership of the reversed edge. -/
theorem mem_reverseEdges (xs : List (GInt × GInt)) (e : GInt × GInt) :
    e ∈ reverseEdges xs ↔ (e.2, e.1) ∈ xs := by
  simp only [reverseEdges, List.mem_map, List.mem_reverse, edgeRev]
  constructor
  · rintro ⟨⟨a,b⟩, h, he⟩
    obtain ⟨rfl,rfl⟩ := he
    exact h
  · intro h
    exact ⟨(e.2,e.1), h, by cases e; rfl⟩

/-- Reversing twice preserves the exact order, including any gaps. -/
theorem reverseEdges_involutive (xs : List (GInt × GInt)) : reverseEdges (reverseEdges xs) = xs := by
  simp [reverseEdges, List.map_reverse, List.map_map, Function.comp_def, edgeRev, Prod.mk.eta]

/-- Reversing a walk changes its start to its endpoint and its word to its inverse. -/
theorem reverseEdges_walk (c : GInt) (w : F2Word) :
    reverseEdges (edgesFrom c w) = edgesFrom (c + F2Word.sum w) (F2Word.hat w) := by
  have h := F2Word.edges_hat (c + F2Word.sum w) w
  simp only [add_sub_cancel_right, F2Word.edges, zip_walk_eq] at h
  exact h.symm

/-- Actual placed odd and even cell copies for every dispatcher row. -/
def oddCells (k : ℕ) (i : Fin 2) : CellTile :=
  shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD i.val 0)

def evenCells (k : ℕ) (j : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD j.val 0)

/-- The odd-directed physical list in each of the eight actual rows. -/
def oddBlock (k : ℕ) (i : Fin 2) (j : Fin 4) : List (GInt × GInt) :=
  match i.val, j.val with
  | 0, 0 => ThreeOneVerticalPhysicalJ0.orderedPhysical k
  | 0, 1 => []
  | 0, 2 => reverseEdges (ThreeOneOrderedPhysicalJ1.physicalBlock k)
  | 0, 3 => ThreeOneRightBoundaryJ3.oddBlock k
  | 1, 0 => ThreeOneRightReflectedJ3.oddBlock k
  | 1, 1 => reverseEdges (ThreeOneReflectedPhysicalJ1.reflectedBlock k)
  | 1, 2 => []
  | 1, 3 => ThreeOneVerticalReflectedJ0.reflectedBlock k
  | _, _ => []

/-- The even-directed block reverses both order and endpoints. -/
def evenBlock (k : ℕ) (i : Fin 2) (j : Fin 4) : List (GInt × GInt) :=
  reverseEdges (oddBlock k i j)

private theorem empty_pair (k : ℕ) (i : Fin 2) (j : Fin 4)
    (h : Disjoint (ThreeOneEmptyMixedRows.oddSites k i.val) (ThreeOneEmptyMixedRows.evenSites k j.val))
    (e : GInt × GInt) : ¬ (e ∈ (oddCells k i).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells k j).boundaryEdges) := by
  rintro ⟨ho, he⟩
  have hp := (AltItem5.mem_of_boundaryEdge (oddTile (run k)) ((oddP (exitWord k)).getD i.val 0) e ho).1
  have hq := (AltItem5.mem_of_boundaryEdge (evenTile (run k)) ((oddQ (exitWord k)).getD j.val 0) (e.2,e.1) he).2
  exact (Finset.disjoint_left.mp h) hp hq

/-- Every odd-directed list is exactly the full shared physical boundary at its actual placements. -/
theorem odd_physical_iff (k : ℕ) (i : Fin 2) (j : Fin 4) (e : GInt × GInt) :
    e ∈ oddBlock k i j ↔ e ∈ (oddCells k i).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells k j).boundaryEdges := by
  fin_cases i <;> fin_cases j
  · exact ThreeOneVerticalPhysicalJ0.ordered_physical_iff k e |>.trans (ThreeOneVerticalPhysicalJ0.physical_list_iff k e)
  · simp only [oddBlock, List.not_mem_nil, false_iff]
    exact empty_pair k 0 1 (ThreeOneEmptyMixedRows.first_disjoint k) e
  · simpa only [oddBlock, mem_reverseEdges, Prod.mk.eta, and_comm, oddCells, evenCells,
      ThreeOnePhysicalJ1.oddCells, ThreeOnePhysicalJ1.evenCells] using
      (ThreeOneOrderedPhysicalJ1.block_physical_iff k (e.2,e.1))
  · exact ThreeOneRightBoundaryJ3.odd_block_physical_iff k e
  · exact ThreeOneRightReflectedJ3.odd_block_iff k e
  · simpa only [oddBlock, mem_reverseEdges, Prod.mk.eta, and_comm, oddCells, evenCells,
      ThreeOneReflectedPhysicalJ1.oddCells, ThreeOneReflectedPhysicalJ1.evenCells] using
      (ThreeOneReflectedPhysicalJ1.reflected_block_iff k (e.2,e.1))
  · simp only [oddBlock, List.not_mem_nil, false_iff]
    exact empty_pair k 1 2 (ThreeOneEmptyMixedRows.reflected_disjoint k) e
  · exact ThreeOneVerticalReflectedJ0.reflected_block_iff k e

/-- Every even-directed list has exactly the reverse physical interface. -/
theorem even_physical_iff (k : ℕ) (i : Fin 2) (j : Fin 4) (e : GInt × GInt) :
    e ∈ evenBlock k i j ↔ e ∈ (evenCells k j).boundaryEdges ∧
      (e.2,e.1) ∈ (oddCells k i).boundaryEdges := by
  rw [evenBlock, mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- Canonical directed odd side walk, with its actual placed anchor for each row. -/
def oddPath (k : ℕ) (i : Fin 2) (j : Fin 4) : GInt × F2Word :=
  let p0 := (oddP (exitWord k)).getD 0 0
  let p1 := (oddP (exitWord k)).getD 1 0
  let b := oddBottom (run k)
  let r := oddRight (run k)
  match i.val, j.val with
  | 0, 0 => (p0 + F2Word.sum b, r ++ b.map Unit4.neg)
  | 0, 2 => (p0 + F2Word.sum b + F2Word.sum r, b.map Unit4.neg)
  | 0, 3 => (p0 + F2Word.sum b + F2Word.sum r, b.map Unit4.neg)
  | 1, 0 => (p1, b)
  | 1, 1 => (p1, b)
  | 1, 3 => (p1 + F2Word.sum r, r.map Unit4.neg ++ b)
  | _, _ => (0, [])

/-- Canonical directed even side walk, with its actual placed anchor for each row. -/
def evenPath (k : ℕ) (i : Fin 2) (j : Fin 4) : GInt × F2Word :=
  let q0 := (oddQ (exitWord k)).getD 0 0
  let q1 := (oddQ (exitWord k)).getD 1 0
  let q2 := (oddQ (exitWord k)).getD 2 0
  let q3 := (oddQ (exitWord k)).getD 3 0
  let b := evenBottom (run k)
  let r := evenRight (run k)
  match i.val, j.val with
  | 0, 0 => (q0 + F2Word.sum r, r.map Unit4.neg)
  | 0, 2 => (q2, b)
  | 0, 3 => (q3, b)
  | 1, 0 => (q0 + (F2Word.sum b + F2Word.sum r), b.map Unit4.neg)
  | 1, 1 => (q1 + (F2Word.sum b + F2Word.sum r), b.map Unit4.neg)
  | 1, 3 => (q3 + F2Word.sum b, r)
  | _, _ => (0, [])

private theorem reverse_sublist (xs : List (GInt × GInt)) (c : GInt) (w : F2Word)
    (h : xs.Sublist (edgesFrom c w)) :
    (reverseEdges xs).Sublist (edgesFrom (c + F2Word.sum w) (F2Word.hat w)) := by
  rw [← reverseEdges_walk]
  exact h.reverse.map edgeRev

private theorem sum_reverse (w : F2Word) : F2Word.sum w.reverse = F2Word.sum w := by
  simp [F2Word.sum, List.map_reverse]

private theorem invert_reverse (w : F2Word) : F2Word.hat w.reverse = w.map Unit4.neg := by
  simp [F2Word.hat]

private theorem invert_reverse_neg (w : F2Word) : F2Word.hat (w.reverse.map Unit4.neg) = w := by
  simp [F2Word.hat, List.map_reverse, List.map_map, Function.comp_def, Unit4.neg_neg']

/-- Each physical list embeds in its actual anchored canonical side path. -/
theorem canonical_sublists (k : ℕ) (i : Fin 2) (j : Fin 4) :
    (oddBlock k i j).Sublist (edgesFrom (oddPath k i j).1 (oddPath k i j).2) ∧
    (evenBlock k i j).Sublist (edgesFrom (evenPath k i j).1 (evenPath k i j).2) := by
  fin_cases i <;> fin_cases j
  · constructor
    · exact (ThreeOneVerticalOrderedJ0.ordered_side_sublists k).1
    · have h := reverse_sublist _ _ _ (ThreeOneVerticalOrderedJ0.ordered_side_sublists k).2
      rw [sum_reverse, invert_reverse] at h
      exact h
  · simp [oddBlock, evenBlock, oddPath, evenPath, reverseEdges]
  · constructor
    · have h := (ThreeOneOrderedPhysicalJ1.physical_block_sublists k).2
      change (ThreeOneOrderedPhysicalJ1.physicalBlock k).Sublist
        (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k)))
          ((gH (hWordOf (run k) false)).reverse)) at h
      have hb : oddBottom (run k) = gH (hWordOf (run k) false) := RegisterLink.oddBottom_eq_gH (run k)
      rw [← hb] at h
      have hr := reverse_sublist _ _ _ h
      rw [sum_reverse, invert_reverse] at hr
      have hs : (oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k)) +
          F2Word.sum (oddBottom (run k)) = (oddP (exitWord k)).getD 0 0 +
            F2Word.sum (oddBottom (run k)) + F2Word.sum (oddRight (run k)) := by abel
      rw [hs] at hr
      exact hr
    · change (reverseEdges (reverseEdges (ThreeOneOrderedPhysicalJ1.physicalBlock k))).Sublist _
      rw [reverseEdges_involutive]
      have h := (ThreeOneOrderedPhysicalJ1.physical_block_sublists k).1
      change (ThreeOneOrderedPhysicalJ1.physicalBlock k).Sublist
        (edgesFrom ((oddQ (exitWord k)).getD 2 0) (gH (hWordOf (run k) true))) at h
      have hb : evenBottom (run k) = gH (hWordOf (run k) true) := RegisterLink.evenBottom_eq_gH (run k)
      rw [← hb] at h
      exact h
  · constructor
    · exact (ThreeOneRightBoundaryJ3.directed_canonical_interface k).2.1
    · change (reverseEdges (reverseEdges (ThreeOneRightOrderedJ3.physicalBlock k))).Sublist _
      rw [reverseEdges_involutive]
      exact (ThreeOneRightBoundaryJ3.directed_canonical_interface k).1
  · constructor
    · exact (ThreeOneRightReflectedJ3.canonical_side_sublists k).2
    · change (reverseEdges (ThreeOneRightReflectedJ3.oddBlock k)).Sublist _
      have he := ThreeOneRightReflectedJ3.opposite_block_order k
      change ThreeOneRightReflectedJ3.oddBlock k = reverseEdges (ThreeOneRightReflectedJ3.evenBlock k) at he
      rw [he, reverseEdges_involutive]
      exact (ThreeOneRightReflectedJ3.canonical_side_sublists k).1
  · constructor
    · have h := reverse_sublist _ _ _ (ThreeOneReflectedPhysicalJ1.canonical_side_sublists k).2
      rw [FourWalks.F2Word_sum_map_neg, sum_reverse, invert_reverse_neg] at h
      have hs : (oddP (exitWord k)).getD 1 0 + F2Word.sum (oddBottom (run k)) +
          -F2Word.sum (oddBottom (run k)) = (oddP (exitWord k)).getD 1 0 := by abel
      rw [hs] at h
      exact h
    · change (reverseEdges (reverseEdges (ThreeOneReflectedPhysicalJ1.reflectedBlock k))).Sublist _
      rw [reverseEdges_involutive]
      exact (ThreeOneReflectedPhysicalJ1.canonical_side_sublists k).1
  · simp [oddBlock, evenBlock, oddPath, evenPath, reverseEdges]
  · constructor
    · exact (ThreeOneVerticalReflectedJ0.canonical_side_sublists k).1
    · have h := reverse_sublist _ _ _ (ThreeOneVerticalReflectedJ0.canonical_side_sublists k).2
      rw [FourWalks.F2Word_sum_map_neg, sum_reverse, invert_reverse_neg] at h
      have hs : (oddQ (exitWord k)).getD 3 0 +
          (F2Word.sum (evenBottom (run k)) + F2Word.sum (evenRight (run k))) +
          -F2Word.sum (evenRight (run k)) =
            (oddQ (exitWord k)).getD 3 0 + F2Word.sum (evenBottom (run k)) := by abel
      rw [hs] at h
      exact h

/-- The full eight-row ordered and physical interface at the actual placements. -/
theorem ordered_mixed_interface (k : ℕ) (i : Fin 2) (j : Fin 4) :
    (oddBlock k i j).Sublist (edgesFrom (oddPath k i j).1 (oddPath k i j).2) ∧
    (evenBlock k i j).Sublist (edgesFrom (evenPath k i j).1 (evenPath k i j).2) ∧
    evenBlock k i j = reverseEdges (oddBlock k i j) ∧
    (∀ e, e ∈ oddBlock k i j ↔ e ∈ (oddCells k i).boundaryEdges ∧
      (e.2,e.1) ∈ (evenCells k j).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock k i j ↔ e ∈ (evenCells k j).boundaryEdges ∧
      (e.2,e.1) ∈ (oddCells k i).boundaryEdges) := by
  exact ⟨(canonical_sublists k i j).1, (canonical_sublists k i j).2, rfl,
    odd_physical_iff k i j, even_physical_iff k i j⟩

/-- The exact two empty dispatcher rows. -/
theorem empty_rows (k : ℕ) : oddBlock k 0 1 = [] ∧ evenBlock k 0 1 = [] ∧
    oddBlock k 1 2 = [] ∧ evenBlock k 1 2 = [] := by
  simp [oddBlock, evenBlock, reverseEdges]

end FLatticePaper.Tiles.ThreeOneOddOrderedDispatch
