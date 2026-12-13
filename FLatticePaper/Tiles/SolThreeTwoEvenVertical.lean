import FLatticePaper.Tiles.ThreeTwoOddVerticalJ1

/-! The even-child P[0]/Q[0] physical interface at the second three-run exit. -/
namespace FLatticePaper.Tiles.SolThreeTwoEvenVertical

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause StandardBoundary MixedPieces ChildGlue ThreeTwoEven BoundaryWalks
open ThreeOneOddOrderedDispatch

/-- The two actual placed even-child parents. -/
def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0)

def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (evenRun k))) ((evenQ (exitWord k)).getD 0 0)

/-- The checked odd-child list transported back to the even-child positions. -/
def physicalList (k : ℕ) : List (GInt × GInt) :=
  (ThreeTwoOddVerticalJ1.physicalList k).map (transE (-ThreeTwoOddVerticalJ1.translation k))

theorem physical_list_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ physicalList k ↔
      e ∈ (oddCells k).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k).boundaryEdges := by
  let t := ThreeTwoOddVerticalJ1.translation k
  have hodd : ThreeTwoOddVerticalJ1.oddCells k = shift (oddCells k) t := by
    simp only [ThreeTwoOddVerticalJ1.oddCells, oddCells, Standard.shift_shift,
      (ThreeTwoOddVerticalJ1.translated_placements k).2.2.1, t]
  have heven : ThreeTwoOddVerticalJ1.evenCells k = shift (evenCells k) t := by
    simp only [ThreeTwoOddVerticalJ1.evenCells, evenCells, Standard.shift_shift,
      (ThreeTwoOddVerticalJ1.translated_placements k).2.2.2, t]
  have hoddEdge : transE t e ∈ (ThreeTwoOddVerticalJ1.oddCells k).boundaryEdges ↔
      e ∈ (oddCells k).boundaryEdges := by
    rw [hodd, AltItem5.mem_boundaryEdges_shift]
    simp [transE]
  have hevenEdge :
      ((transE t e).2, (transE t e).1) ∈ (ThreeTwoOddVerticalJ1.evenCells k).boundaryEdges ↔
        (e.2, e.1) ∈ (evenCells k).boundaryEdges := by
    rw [heven, AltItem5.mem_boundaryEdges_shift]
    simp [transE]
  have hlist : e ∈ physicalList k ↔ transE t e ∈ ThreeTwoOddVerticalJ1.physicalList k := by
    change e ∈ (ThreeTwoOddVerticalJ1.physicalList k).map (transE (-t)) ↔ _
    constructor
    · intro he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      simpa only [transE_transE_neg] using hf
    · intro he
      refine List.mem_map.mpr ⟨transE t e, he, ?_⟩
      simpa only [neg_neg] using transE_transE_neg (-t) e
  rw [hlist, ThreeTwoOddVerticalJ1.physical_list_iff, hoddEdge, hevenEdge]

private theorem reverse_edges_map (t : GInt) (xs : List (GInt × GInt)) :
    reverseEdges (xs.map (transE t)) = (reverseEdges xs).map (transE t) := by
  simp only [reverseEdges, ← List.map_reverse, List.map_map, Function.comp_def, transE, edgeRev]

/-- Both ordered sublists are on the actual even-child boundary paths. -/
theorem ordered_physical_interface (k : ℕ) :
    (physicalList k).Sublist
      (edgesFrom ((evenP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k)))
        ((oddRight (oddRun k)).map Unit4.neg)) ∧
    (reverseEdges (physicalList k)).Sublist
      (edgesFrom ((evenQ (exitWord k)).getD 0 0 + F2Word.sum (evenBottom (evenRun k)))
        (evenRight (evenRun k) ++ (evenBottom (evenRun k)).map Unit4.neg)) ∧
    (∀ e, e ∈ physicalList k ↔
      e ∈ (oddCells k).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k).boundaryEdges) := by
  let t := ThreeTwoOddVerticalJ1.translation k
  have hp :
      (oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k)) + (-t) =
        (evenP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (oddRun k)) := by
    rw [(ThreeTwoOddVerticalJ1.translated_placements k).2.2.1]
    dsimp only [t]
    abel
  have hq :
      (oddQ (exitWord k)).getD 1 0 + F2Word.sum (evenBottom (evenRun k)) + (-t) =
        (evenQ (exitWord k)).getD 0 0 + F2Word.sum (evenBottom (evenRun k)) := by
    rw [(ThreeTwoOddVerticalJ1.translated_placements k).2.2.2]
    dsimp only [t]
    abel
  obtain ⟨hodd, heven, _⟩ := ThreeTwoOddVerticalJ1.ordered_physical_interface k
  refine ⟨?_, ?_, physical_list_iff k⟩
  · have h := hodd.map (transE (-t))
    rw [← edgesFrom_translate, hp] at h
    exact h
  · rw [physicalList, reverse_edges_map]
    have h := heven.map (transE (-t))
    rw [← edgesFrom_translate, hq] at h
    exact h

#print axioms physical_list_iff
#print axioms ordered_physical_interface

end FLatticePaper.Tiles.SolThreeTwoEvenVertical
