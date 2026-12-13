import FLatticePaper.Tiles.SolThreeTwoEvenVertical
import FLatticePaper.Tiles.SolThreeTwoEvenVerticalMate
import FLatticePaper.Tiles.ThreeTwoReflectedPhysicalJ1
import FLatticePaper.Tiles.ThreeTwoEvenGrade

/-! Exact ordered mixed interfaces at the second ordinary even three-run exit. -/
namespace FLatticePaper.Tiles.SolThreeTwoEvenOrderedDispatch

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause StandardBoundary ChildGlue ThreeTwoEven BoundaryWalks
open ThreeOneOddOrderedDispatch (reverseEdges mem_reverseEdges reverseEdges_walk)

private abbrev p (k i : ℕ) : GInt := (evenP (exitWord k)).getD i 0
private abbrev q (k j : ℕ) : GInt := (evenQ (exitWord k)).getD j 0

def oddCells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) (p k i.val)

def evenCells (k : ℕ) (j : Fin 2) : CellTile :=
  shift (cellTileOf (evenTile (evenRun k))) (q k j.val)

def oddBlock (k : ℕ) (i : Fin 4) (j : Fin 2) : List (GInt × GInt) :=
  match i.val, j.val with
  | 0, 0 => SolThreeTwoEvenVertical.physicalList k
  | 1, 1 => ThreeTwoReflectedPhysicalJ1.reflectedBlock k
  | 2, 0 => ThreeTwoOrderedPhysicalJ1.physicalBlock k
  | 3, 1 => SolThreeTwoEvenVerticalMate.physicalList k
  | _, _ => []

def evenBlock (k : ℕ) (i : Fin 4) (j : Fin 2) : List (GInt × GInt) :=
  reverseEdges (oddBlock k i j)

private theorem no_shared (k i j : ℕ)
    (h : ∀ z, z ∈ shift (oddTile (oddRun k)) (p k i) →
      z ∉ shift (evenTile (evenRun k)) (q k j)) (e : GInt × GInt) :
    ¬ (e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile (oddRun k))) (p k i)) ∧
      (e.2, e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile (evenRun k))) (q k j))) := by
  rintro ⟨ho, he⟩
  exact h e.1 (AltItem5.mem_of_boundaryEdge _ _ _ ho).1
    (AltItem5.mem_of_boundaryEdge _ _ (e.2, e.1) he).2

private theorem reflected_disjoint (k : ℕ) (i : Fin 4)
    (h : ∀ z, z ∈ shift (oddTile (oddRun k)) (p k i.val) →
      z ∉ shift (evenTile (evenRun k)) (q k 0)) :
    ∀ z, z ∈ shift (oddTile (oddRun k)) (p k (3 - i.val)) →
      z ∉ shift (evenTile (evenRun k)) (q k 1) := by
  intro z hp hq
  exact EvenGradeReflection.reflect (oddRun k) (evenRun k) (fun _ _ => False)
    (fun _ _ no => no) (4, 3 * den k + 4) (p k i.val) (q k 0) (p k (3 - i.val)) (q k 1)
    (ThreeTwoEvenGrade.second_exit_p_halfTurn k i)
    (ThreeTwoEvenGrade.second_exit_q_halfTurn k (0 : Fin 2)) h z hp hq

theorem odd_physical_iff (k : ℕ) (i : Fin 4) (j : Fin 2) (e : GInt × GInt) :
    e ∈ oddBlock k i j ↔
      e ∈ (oddCells k i).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k j).boundaryEdges := by
  fin_cases i <;> fin_cases j
  · exact SolThreeTwoEvenVertical.physical_list_iff k e
  · exact iff_of_false (by simp [oddBlock]) (no_shared k 0 1 (reflected_disjoint k 3 (p3_disjoint k)) e)
  · exact iff_of_false (by simp [oddBlock]) (no_shared k 1 0 (p1_disjoint k) e)
  · exact ThreeTwoReflectedPhysicalJ1.reflected_block_iff k e
  · exact ThreeTwoOrderedPhysicalJ1.block_physical_iff k e
  · exact iff_of_false (by simp [oddBlock]) (no_shared k 2 1 (reflected_disjoint k 1 (p1_disjoint k)) e)
  · exact iff_of_false (by simp [oddBlock]) (no_shared k 3 0 (p3_disjoint k) e)
  · exact SolThreeTwoEvenVerticalMate.physical_list_iff k e

theorem even_physical_iff (k : ℕ) (i : Fin 4) (j : Fin 2) (e : GInt × GInt) :
    e ∈ evenBlock k i j ↔
      e ∈ (evenCells k j).boundaryEdges ∧ (e.2, e.1) ∈ (oddCells k i).boundaryEdges := by
  rw [evenBlock, mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- Anchored standard odd paths used by the four nonempty rows. -/
def oddPath (k : ℕ) (i : Fin 4) (j : Fin 2) : GInt × F2Word :=
  let b := oddBottom (oddRun k)
  let r := oddRight (oddRun k)
  match i.val, j.val with
  | 0, 0 => (p k 0 + F2Word.sum r, r.map Unit4.neg)
  | 1, 1 => (p k 1 + (F2Word.sum b + F2Word.sum r), b.map Unit4.neg)
  | 2, 0 => (p k 2, b)
  | 3, 1 => (p k 3 + F2Word.sum b, r)
  | _, _ => (0, [])

/-- Anchored standard even paths in the opposite physical orientation. -/
def evenPath (k : ℕ) (i : Fin 4) (j : Fin 2) : GInt × F2Word :=
  let b := evenBottom (evenRun k)
  let r := evenRight (evenRun k)
  match i.val, j.val with
  | 0, 0 => (q k 0 + F2Word.sum b, r ++ b.map Unit4.neg)
  | 1, 1 => (q k 1, b)
  | 2, 0 => (q k 0 + F2Word.sum r + F2Word.sum b, b.map Unit4.neg)
  | 3, 1 => (q k 1 + F2Word.sum r, r.map Unit4.neg ++ b)
  | _, _ => (0, [])

private theorem reverse_sublist {c : GInt} {w : F2Word} {xs : List (GInt × GInt)}
    (h : xs.Sublist (edgesFrom c w)) :
    (reverseEdges xs).Sublist (edgesFrom (c + F2Word.sum w) (F2Word.hat w)) := by
  rw [← reverseEdges_walk]
  exact h.reverse.map edgeRev

private theorem sum_reverse (w : F2Word) : F2Word.sum w.reverse = F2Word.sum w := by
  simp [F2Word.sum, List.map_reverse]

theorem canonical_sublists (k : ℕ) (i : Fin 4) (j : Fin 2) :
    (oddBlock k i j).Sublist (edgesFrom (oddPath k i j).1 (oddPath k i j).2) ∧
    (evenBlock k i j).Sublist (edgesFrom (evenPath k i j).1 (evenPath k i j).2) := by
  fin_cases i <;> fin_cases j
  · exact ⟨(SolThreeTwoEvenVertical.ordered_physical_interface k).1,
        (SolThreeTwoEvenVertical.ordered_physical_interface k).2.1⟩
  · simp [oddBlock, evenBlock, reverseEdges]
  · simp [oddBlock, evenBlock, reverseEdges]
  · have h := ThreeTwoReflectedPhysicalJ1.canonical_side_sublists k
    refine ⟨h.1, ?_⟩
    have hrev := reverse_sublist h.2
    rw [FourWalks.F2Word_sum_map_neg, sum_reverse] at hrev
    simpa [F2Word.hat, List.map_reverse, List.map_map, Function.comp_def, Unit4.neg_neg',
      evenBlock, evenPath, oddBlock] using hrev
  · have h := ThreeTwoOrderedPhysicalJ1.physical_block_sublists k
    have hp := h.1
    have hq := h.2
    have ho : oddBottom (oddRun k) = gH (SiteStrings.hWordOf (oddRun k) false) :=
      RegisterLink.oddBottom_eq_gH (oddRun k)
    have he : evenBottom (evenRun k) = gH (SiteStrings.hWordOf (evenRun k) true) :=
      RegisterLink.evenBottom_eq_gH (evenRun k)
    rw [StackedPaths.Bp, ← ho] at hp
    rw [StackedPaths.Dp, ← he] at hq
    refine ⟨hp, ?_⟩
    have hrev := reverse_sublist hq
    rw [sum_reverse] at hrev
    simpa [F2Word.hat, evenBlock, evenPath, oddBlock] using hrev
  · simp [oddBlock, evenBlock, reverseEdges]
  · simp [oddBlock, evenBlock, reverseEdges]
  · exact ⟨(SolThreeTwoEvenVerticalMate.ordered_physical_interface k).1,
        (SolThreeTwoEvenVerticalMate.ordered_physical_interface k).2.1⟩

/-- The complete physical and canonical order certificate for every indexed mixed pair. -/
theorem ordered_mixed_interface (k : ℕ) (i : Fin 4) (j : Fin 2) :
    (oddBlock k i j).Sublist (edgesFrom (oddPath k i j).1 (oddPath k i j).2) ∧
    (evenBlock k i j).Sublist (edgesFrom (evenPath k i j).1 (evenPath k i j).2) ∧
    evenBlock k i j = reverseEdges (oddBlock k i j) ∧
    (∀ e, e ∈ oddBlock k i j ↔
      e ∈ (oddCells k i).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k j).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock k i j ↔
      e ∈ (evenCells k j).boundaryEdges ∧ (e.2, e.1) ∈ (oddCells k i).boundaryEdges) :=
  ⟨(canonical_sublists k i j).1, (canonical_sublists k i j).2, rfl,
    odd_physical_iff k i j, even_physical_iff k i j⟩

end FLatticePaper.Tiles.SolThreeTwoEvenOrderedDispatch
