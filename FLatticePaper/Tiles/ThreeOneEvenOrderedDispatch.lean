import FLatticePaper.Tiles.SolThreeOneEvenOuterVertical
import FLatticePaper.Tiles.ThreeOneEvenTerminalInterfaces
import FLatticePaper.Tiles.Terra2E29ThreeRunHorizontalTranslation
import FLatticePaper.Tiles.ThreeOneEvenHorizontalMate

/-! Complete ordered mixed interfaces at the first ordinary even three-run exit. -/
namespace FLatticePaper.Tiles.ThreeOneEvenOrderedDispatch

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary ChildGlue ThreeOneHorizontal

private abbrev p (k i : ℕ) : GInt := (evenP (exitWord k)).getD i 0
private abbrev q (k j : ℕ) : GInt := (evenQ (exitWord k)).getD j 0

def oddCells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (run k))) (p k i.val)
def evenCells (k : ℕ) (j : Fin 2) : CellTile :=
  shift (cellTileOf (evenTile (run k))) (q k j.val)

/-- The odd-directed physical list at each actual indexed pair. -/
def oddBlock (k : ℕ) (i : Fin 4) (j : Fin 2) : List (GInt × GInt) :=
  match i.val, j.val with
  | 0, 0 => ThreeOneOddOrderedDispatch.oddBlock k 0 0
  | 1, 0 => Terra2E29ThreeRunCanonical.oddBlock k
  | 1, 1 => ThreeOneEvenHorizontalMate.targetOddBlock k
  | 2, 0 => Terra2E29ThreeRunHorizontalTranslation.targetOddBlock k
  | 2, 1 => Terra2E29ThreeRunReflected.reflectedBlock k
  | 3, 1 => SolThreeOneEvenOuterVertical.mateBlock k
  | _, _ => []

/-- The even-directed list reverses both the order and the edge directions. -/
def evenBlock (k : ℕ) (i : Fin 4) (j : Fin 2) : List (GInt × GInt) :=
  ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k i j)

/-- The actual odd canonical side walk selected for each nonempty pair. -/
def oddPath (k : ℕ) (i : Fin 4) (j : Fin 2) : GInt × F2Word :=
  let b := oddBottom (run k)
  let r := oddRight (run k)
  match i.val, j.val with
  | 0, 0 => (p k 0 + F2Word.sum b, r ++ b.map Unit4.neg)
  | 1, 0 => (p k 1 + F2Word.sum b, r)
  | 1, 1 => (p k 1 + F2Word.sum b + F2Word.sum r, b.map Unit4.neg)
  | 2, 0 => (p k 2, b)
  | 2, 1 => (p k 2 + F2Word.sum r, r.map Unit4.neg)
  | 3, 1 => (p k 3 + F2Word.sum r, r.map Unit4.neg ++ b)
  | _, _ => (0, [])

/-- The actual even canonical side walk selected for each nonempty pair. -/
def evenPath (k : ℕ) (i : Fin 4) (j : Fin 2) : GInt × F2Word :=
  let b := evenBottom (run k)
  let r := evenRight (run k)
  match i.val, j.val with
  | 0, 0 => (q k 0 + F2Word.sum r, r.map Unit4.neg)
  | 1, 0 => (q k 0 + F2Word.sum r, r.map Unit4.neg)
  | 1, 1 => (q k 1, b)
  | 2, 0 => (q k 0 + (F2Word.sum b + F2Word.sum r), b.map Unit4.neg)
  | 2, 1 => (q k 1 + F2Word.sum b, r)
  | 3, 1 => (q k 1 + F2Word.sum b, r)
  | _, _ => (0, [])

private theorem no_shared (k i j : ℕ)
    (h : ∀ z, z ∈ shift (oddTile (run k)) (p k i) →
      z ∉ shift (evenTile (run k)) (q k j)) (e : GInt × GInt) :
    ¬ (e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile (run k))) (p k i)) ∧
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile (run k))) (q k j))) := by
  rintro ⟨ho, he⟩
  exact h e.1 (AltItem5.mem_of_boundaryEdge _ _ _ ho).1
    (AltItem5.mem_of_boundaryEdge _ _ (e.2,e.1) he).2

/-- The empty `(0,1)` pair transports to `(3,0)` through the actual child and parent centers. -/
private theorem reflected_empty30 (k : ℕ) :
    ∀ z, z ∈ shift (oddTile (run k)) (p k 3) → z ∉ shift (evenTile (run k)) (q k 0) := by
  intro z hp hq
  exact EvenGradeReflection.reflect (run k) (run k) (fun _ _ => False)
    (fun _ _ h => h) (4, 3 * denominator k + 6) (p k 0) (q k 1) (p k 3) (q k 0)
    (ThreeOneEvenGrade.first_exit_p_halfTurn k (0 : Fin 4))
    (ThreeOneEvenGrade.first_exit_q_halfTurn k (1 : Fin 2))
    (fun z' hp' hq' => ThreeOneEvenGrade.first_exit_empty01 k z' hp' hq') z hp hq

/-- Every indexed odd-directed block has exactly the physical shared-edge membership. -/
theorem odd_physical_iff (k : ℕ) (i : Fin 4) (j : Fin 2) (e : GInt × GInt) :
    e ∈ oddBlock k i j ↔
      e ∈ (oddCells k i).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells k j).boundaryEdges := by
  fin_cases i <;> fin_cases j
  · exact (SolThreeOneEvenOuterVertical.first_interface k).2.2 e
  · exact iff_of_false (by simp [oddBlock]) (no_shared k 0 1 (ThreeOneEvenGrade.first_exit_empty01 k) e)
  · exact Terra2E29ThreeRunCanonical.odd_block_physical k e
  · exact ThreeOneEvenHorizontalMate.target_physical_iff k e
  · exact Terra2E29ThreeRunHorizontalTranslation.target_physical_iff k e
  · exact Terra2E29ThreeRunReflected.mem_reflectedBlock k e
  · exact iff_of_false (by simp [oddBlock]) (no_shared k 3 0 (reflected_empty30 k) e)
  · exact (SolThreeOneEvenOuterVertical.mate_interface k).2.2 e

/-- Every even-directed block is exactly the opposite physical interface. -/
theorem even_physical_iff (k : ℕ) (i : Fin 4) (j : Fin 2) (e : GInt × GInt) :
    e ∈ evenBlock k i j ↔
      e ∈ (evenCells k j).boundaryEdges ∧ (e.2,e.1) ∈ (oddCells k i).boundaryEdges := by
  rw [evenBlock, ThreeOneOddOrderedDispatch.mem_reverseEdges, odd_physical_iff]
  simp only [Prod.mk.eta, and_comm]

/-- Both lists embed in the exact actual canonical paths for every indexed pair. -/
theorem canonical_sublists (k : ℕ) (i : Fin 4) (j : Fin 2) :
    (oddBlock k i j).Sublist (edgesFrom (oddPath k i j).1 (oddPath k i j).2) ∧
    (evenBlock k i j).Sublist (edgesFrom (evenPath k i j).1 (evenPath k i j).2) := by
  fin_cases i <;> fin_cases j
  · exact ⟨(SolThreeOneEvenOuterVertical.first_interface k).1,
      (SolThreeOneEvenOuterVertical.first_interface k).2.1⟩
  · simp [oddBlock, evenBlock, ThreeOneOddOrderedDispatch.reverseEdges]
  · exact ⟨Terra2E29ThreeRunCanonical.odd_block_sublist k,
      Terra2E29ThreeRunCanonical.even_block_sublist k⟩
  · exact ⟨ThreeOneEvenHorizontalMate.target_odd_sublist k, ThreeOneEvenHorizontalMate.target_even_sublist k⟩
  · exact ⟨Terra2E29ThreeRunHorizontalTranslation.target_odd_sublist k,
      Terra2E29ThreeRunHorizontalTranslation.target_even_sublist k⟩
  · exact ⟨Terra2E29ThreeRunReflected.reflected_on_odd_left k,
      Terra2E29ThreeRunReflected.reflected_reverse_on_even_right k⟩
  · simp [oddBlock, evenBlock, ThreeOneOddOrderedDispatch.reverseEdges]
  · exact ⟨(SolThreeOneEvenOuterVertical.mate_interface k).1,
      (SolThreeOneEvenOuterVertical.mate_interface k).2.1⟩

/-- The complete indexed physical and canonical-order certificate. -/
theorem ordered_mixed_interface (k : ℕ) (i : Fin 4) (j : Fin 2) :
    (oddBlock k i j).Sublist (edgesFrom (oddPath k i j).1 (oddPath k i j).2) ∧
    (evenBlock k i j).Sublist (edgesFrom (evenPath k i j).1 (evenPath k i j).2) ∧
    evenBlock k i j = ThreeOneOddOrderedDispatch.reverseEdges (oddBlock k i j) ∧
    (∀ e, e ∈ oddBlock k i j ↔
      e ∈ (oddCells k i).boundaryEdges ∧ (e.2,e.1) ∈ (evenCells k j).boundaryEdges) ∧
    (∀ e, e ∈ evenBlock k i j ↔
      e ∈ (evenCells k j).boundaryEdges ∧ (e.2,e.1) ∈ (oddCells k i).boundaryEdges) :=
  ⟨(canonical_sublists k i j).1, (canonical_sublists k i j).2, rfl,
    odd_physical_iff k i j, even_physical_iff k i j⟩

end FLatticePaper.Tiles.ThreeOneEvenOrderedDispatch
