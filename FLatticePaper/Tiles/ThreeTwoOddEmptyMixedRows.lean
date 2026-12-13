import FLatticePaper.Tiles.ThreeTwoOddLeftReflectedJ1
import FLatticePaper.Tiles.ThreeTwoOddRightOrderedJ3

/-! The two empty mixed rows of the second ordinary odd three-run exit. -/
namespace FLatticePaper.Tiles.ThreeTwoOddEmptyMixedRows

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven

private abbrev pOff (k i : ℕ) : Site := (oddP (exitWord k)).getD i 0
private abbrev qOff (k j : ℕ) : Site := (oddQ (exitWord k)).getD j 0

/-- The first actual even copy is at the origin. -/
theorem first_even_offset (k : ℕ) : qOff k 0 = 0 := by
  simp [qOff, oddQ, qOffsetsOdd, ThreeTwoEven.phase_exit]

/-- The first actual odd copy misses the origin even copy. -/
theorem first_disjoint (k : ℕ) :
    Disjoint (shift (oddTile (oddRun k)) (pOff k 0)) (shift (evenTile (evenRun k)) (qOff k 0)) := by
  apply Finset.disjoint_left.mpr
  intro z hp hq
  have hp' := mem_shift.mp hp
  rw [show pOff k 0 = (2 * den k - 2, 2) from (ThreeTwoOddLeftOrderedJ2.actual_offsets k).1] at hp'
  have hq' := mem_shift.mp hq
  rw [first_even_offset, sub_zero] at hq'
  exact ThreeTwoOddGeometry.first_empty k z hp' hq'

/-- The origin and last even copy are paired under the actual child half-turn. -/
theorem even_halfTurn_offsets (k : ℕ) :
    ThreeTwoOddLeftReflectedJ1.childCentre k - qOff k 3 =
      halfTurnCentre (evenTile (evenRun k)) + qOff k 0 := by
  have h := (ThreeTwoOddLeftReflectedJ1.reflected_placements k).2.2.2
  rw [(ThreeTwoOddLeftReflectedJ1.reflected_placements k).2.1,
    (ThreeTwoOddLeftOrderedJ2.actual_offsets k).2] at h
  rw [show qOff k 3 = (2 * den k, den k + 4) from (ThreeTwoOddRightOrderedJ3.actual_offsets k).2,
    first_even_offset, add_zero]
  apply Prod.ext
  · have hfst := congrArg Prod.fst h
    simp [ThreeTwoOddLeftReflectedJ1.childCentre] at hfst ⊢
    omega
  · have hsnd := congrArg Prod.snd h
    simp [ThreeTwoOddLeftReflectedJ1.childCentre] at hsnd ⊢
    omega

/-- The reflected actual P[1]/Q[3] copies also have disjoint full site sets. -/
theorem reflected_disjoint (k : ℕ) :
    Disjoint (shift (oddTile (oddRun k)) (pOff k 1)) (shift (evenTile (evenRun k)) (qOff k 3)) := by
  apply Finset.disjoint_left.mpr
  intro z hp hq
  exact StackedMixedReflection.reflected_pair_of_halfTurn (oddRun k) (evenRun k)
    (ThreeTwoOddLeftReflectedJ1.childCentre k)
    (pOff k 0) (qOff k 0) (pOff k 1) (qOff k 3) (fun _ _ => False)
    (ThreeTwoOddLeftReflectedJ1.reflected_placements k).2.2.1 (even_halfTurn_offsets k)
    (fun _ _ h => h.elim)
    (fun _ hp' hq' => (Finset.disjoint_left.mp (first_disjoint k)) hp' hq') z hp hq

private theorem noSharedEdges (T U : Finset Site) (a b : Site)
    (hd : Disjoint (shift T a) (shift U b)) :
    _root_.FLatticePaper.Tiles.ThreeOneEmptyMixedRows.sharedEdges (shift (cellTileOf T) a) (shift (cellTileOf U) b) = [] := by
  cases h : _root_.FLatticePaper.Tiles.ThreeOneEmptyMixedRows.sharedEdges (shift (cellTileOf T) a) (shift (cellTileOf U) b) with
  | nil => rfl
  | cons e es =>
    have hm : e ∈ _root_.FLatticePaper.Tiles.ThreeOneEmptyMixedRows.sharedEdges (shift (cellTileOf T) a) (shift (cellTileOf U) b) := by rw [h]; simp
    simp only [_root_.FLatticePaper.Tiles.ThreeOneEmptyMixedRows.sharedEdges, List.mem_filter, Finset.mem_toList, decide_eq_true_eq] at hm
    exact (Finset.disjoint_left.mp hd (AltItem5.mem_of_boundaryEdge T a e hm.1).1
      (AltItem5.mem_of_boundaryEdge U b (e.2, e.1) hm.2).2).elim

/-- Both directed physical lists are empty at the first mixed pair. -/
theorem first_shared_edges_empty (k : ℕ) :
    _root_.FLatticePaper.Tiles.ThreeOneEmptyMixedRows.sharedEdges (shift (cellTileOf (oddTile (oddRun k))) (pOff k 0))
      (shift (cellTileOf (evenTile (evenRun k))) (qOff k 0)) = [] ∧
    _root_.FLatticePaper.Tiles.ThreeOneEmptyMixedRows.sharedEdges (shift (cellTileOf (evenTile (evenRun k))) (qOff k 0))
      (shift (cellTileOf (oddTile (oddRun k))) (pOff k 0)) = [] :=
  ⟨noSharedEdges _ _ _ _ (first_disjoint k), noSharedEdges _ _ _ _ (first_disjoint k).symm⟩

/-- Both directed physical lists are empty at the reflected mixed pair. -/
theorem reflected_shared_edges_empty (k : ℕ) :
    _root_.FLatticePaper.Tiles.ThreeOneEmptyMixedRows.sharedEdges (shift (cellTileOf (oddTile (oddRun k))) (pOff k 1))
      (shift (cellTileOf (evenTile (evenRun k))) (qOff k 3)) = [] ∧
    _root_.FLatticePaper.Tiles.ThreeOneEmptyMixedRows.sharedEdges (shift (cellTileOf (evenTile (evenRun k))) (qOff k 3))
      (shift (cellTileOf (oddTile (oddRun k))) (pOff k 1)) = [] :=
  ⟨noSharedEdges _ _ _ _ (reflected_disjoint k), noSharedEdges _ _ _ _ (reflected_disjoint k).symm⟩

end FLatticePaper.Tiles.ThreeTwoOddEmptyMixedRows
