import FLatticePaper.Tiles.ThreeTwoOddVerticalReflectedJ2

/-! The even-child P[3]/Q[1] vertical interface at the second three-run exit. -/
namespace FLatticePaper.Tiles.SolThreeTwoEvenVerticalMate

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause StandardBoundary ChildGlue ThreeTwoEven BoundaryWalks
open ThreeOneOddOrderedDispatch

/-- The common translation from the checked odd-child P[1]/Q[2] pair. -/
def translation (k : ℕ) : Site := (1 - den k, den k + 1)

theorem translated_placements (k : ℕ) :
    (evenP (exitWord k)).getD 3 0 = (oddP (exitWord k)).getD 1 0 + translation k ∧
    (evenQ (exitWord k)).getD 1 0 = (oddQ (exitWord k)).getD 2 0 + translation k := by
  have h := ThreeTwoOddVerticalReflectedJ2.reflected_placements k
  simp only [p3, q1, h.1, h.2.1, translation, Prod.mk_add_mk, Prod.mk.injEq]
  omega

def oddCells (k : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 3 0)

def evenCells (k : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (evenRun k))) ((evenQ (exitWord k)).getD 1 0)

def physicalList (k : ℕ) : List (GInt × GInt) :=
  (ThreeTwoOddVerticalReflectedJ2.oddBlock k).map (transE (translation k))

theorem physical_list_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ physicalList k ↔
      e ∈ (oddCells k).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k).boundaryEdges := by
  let t := translation k
  have hodd : oddCells k = shift (ThreeTwoOddVerticalReflectedJ2.oddCells k) t := by
    simp only [oddCells, ThreeTwoOddVerticalReflectedJ2.oddCells, Standard.shift_shift,
      (translated_placements k).1, t]
  have heven : evenCells k = shift (ThreeTwoOddVerticalReflectedJ2.evenCells k) t := by
    simp only [evenCells, ThreeTwoOddVerticalReflectedJ2.evenCells, Standard.shift_shift,
      (translated_placements k).2, t]
  have hlist : e ∈ physicalList k ↔
      transE (-t) e ∈ ThreeTwoOddVerticalReflectedJ2.oddBlock k := by
    change e ∈ (ThreeTwoOddVerticalReflectedJ2.oddBlock k).map (transE t) ↔ _
    constructor
    · intro he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      have h := transE_transE_neg (-t) f
      rw [neg_neg] at h
      simpa only [h] using hf
    · intro he
      exact List.mem_map.mpr ⟨transE (-t) e, he, transE_transE_neg t e⟩
  rw [hlist, hodd, heven, AltItem5.mem_boundaryEdges_shift, AltItem5.mem_boundaryEdges_shift]
  simpa only [transE, sub_eq_add_neg] using
    ThreeTwoOddVerticalReflectedJ2.odd_block_iff k (transE (-t) e)

private theorem reverse_edges_map (t : GInt) (xs : List (GInt × GInt)) :
    reverseEdges (xs.map (transE t)) = (reverseEdges xs).map (transE t) := by
  simp only [reverseEdges, ← List.map_reverse, List.map_map, Function.comp_def, transE, edgeRev]

theorem ordered_physical_interface (k : ℕ) :
    (physicalList k).Sublist
      (edgesFrom ((evenP (exitWord k)).getD 3 0 + F2Word.sum (oddBottom (oddRun k)))
        (oddRight (oddRun k))) ∧
    (reverseEdges (physicalList k)).Sublist
      (edgesFrom ((evenQ (exitWord k)).getD 1 0 + F2Word.sum (evenRight (evenRun k)))
        ((evenRight (evenRun k)).map Unit4.neg ++ evenBottom (evenRun k))) ∧
    (∀ e, e ∈ physicalList k ↔
      e ∈ (oddCells k).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k).boundaryEdges) := by
  have hp :
      (oddP (exitWord k)).getD 1 0 + F2Word.sum (oddBottom (oddRun k)) + translation k =
        (evenP (exitWord k)).getD 3 0 + F2Word.sum (oddBottom (oddRun k)) := by
    rw [(translated_placements k).1]
    abel
  have hq :
      (oddQ (exitWord k)).getD 2 0 + F2Word.sum (evenRight (evenRun k)) + translation k =
        (evenQ (exitWord k)).getD 1 0 + F2Word.sum (evenRight (evenRun k)) := by
    rw [(translated_placements k).2]
    abel
  obtain ⟨hodd, heven, hreverse, _, _⟩ := ThreeTwoOddVerticalReflectedJ2.ordered_physical_interface k
  refine ⟨?_, ?_, physical_list_iff k⟩
  · have h := hodd.map (transE (translation k))
    rw [← edgesFrom_translate, hp] at h
    exact h
  · rw [physicalList, reverse_edges_map, ← hreverse]
    have h := heven.map (transE (translation k))
    rw [← edgesFrom_translate, hq] at h
    exact h

#print axioms translated_placements
#print axioms physical_list_iff
#print axioms ordered_physical_interface

end FLatticePaper.Tiles.SolThreeTwoEvenVerticalMate
