import FLatticePaper.Tiles.ThreeOneEmptyMixedRows
import FLatticePaper.Tiles.TwoOneVerticalReflectedJ1

/-! The two empty mixed rows in the first swapped even child. -/
namespace FLatticePaper.Tiles.TwoOneEmptyMixedRows
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open TwoOneOrderedPhysicalJ1

def oddSites (k i : ℕ) : Finset Site :=
  shift (oddTile (swapW (run k))) ((evenP (twoExit k)).getD i 0)
def evenSites (k j : ℕ) : Finset Site :=
  shift (evenTile (swapW (run k))) ((evenQ (twoExit k)).getD j 0)

def oddCells (k i : ℕ) : CellTile :=
  shift (cellTileOf (oddTile (swapW (run k)))) ((evenP (twoExit k)).getD i 0)
def evenCells (k j : ℕ) : CellTile :=
  shift (cellTileOf (evenTile (swapW (run k)))) ((evenQ (twoExit k)).getD j 0)

private theorem phase_exit (k : ℕ) : phase (exitWord k) = 1 := by
  simp [exitWord,run,phase,List.count_replicate]

/-- The two empty source pairs map to the actual P[3]/Q[0] and P[0]/Q[1]. -/
theorem rotated_offsets (k : ℕ) :
    (evenP (twoExit k)).getD 3 0 =
      mulI ((oddQ (exitWord k)).getD 1 0) + tF (parentsAt (exitWord k)).even - tF ((parentsAt (exitWord k)).current .odd) ∧
    (evenQ (twoExit k)).getD 0 0 =
      mulI ((oddP (exitWord k)).getD 0 0) + tF (parentsAt (exitWord k)).odd - tF ((parentsAt (exitWord k)).current .odd) ∧
    (evenP (twoExit k)).getD 0 0 =
      mulI ((oddQ (exitWord k)).getD 2 0) + tF (parentsAt (exitWord k)).even - tF ((parentsAt (exitWord k)).current .odd) ∧
    (evenQ (twoExit k)).getD 1 0 =
      mulI ((oddP (exitWord k)).getD 1 0) + tF (parentsAt (exitWord k)).odd - tF ((parentsAt (exitWord k)).current .odd) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [swapped_exit,phase_exit,RotationOffsets.oddQToEvenP] using
      RotationOffsets.oddQ_to_evenP (exitWord k) ⟨1,by decide⟩
  · simpa [swapped_exit,phase_exit,RotationOffsets.oddPToEvenQ] using
      RotationOffsets.oddP_to_evenQ (exitWord k) ⟨0,by decide⟩
  · simpa [swapped_exit,phase_exit,RotationOffsets.oddQToEvenP] using
      RotationOffsets.oddQ_to_evenP (exitWord k) ⟨2,by decide⟩
  · simpa [swapped_exit,phase_exit,RotationOffsets.oddPToEvenQ] using
      RotationOffsets.oddP_to_evenQ (exitWord k) ⟨1,by decide⟩

/-- The actual target copy offsets, including both empty rows. -/
theorem actual_placements (k : ℕ) :
    (evenP (twoExit k)).getD 3 0 = (denominator k - 2,4 * denominator k) ∧
    (evenQ (twoExit k)).getD 0 0 = (denominator k + 2,denominator k) ∧
    (evenP (twoExit k)).getD 0 0 = 0 ∧
    (evenQ (twoExit k)).getD 1 0 = (-2,2 * denominator k + 2) := by
  exact ⟨(TwoOneReflectedPhysicalJ1.target_placements k).1,
    (TwoOneOrderedPhysicalJ1.target_placements k).2.1,
    (TwoOneOrderedPhysicalJ1.target_placements k).1,
    (TwoOneVerticalReflectedJ1.reflected_placements k).2.1⟩

private theorem transport_disjoint (k i j I J : ℕ)
    (hp : (evenP (twoExit k)).getD I 0 = mulI ((oddQ (exitWord k)).getD j 0) +
      tF (parentsAt (exitWord k)).even - tF ((parentsAt (exitWord k)).current .odd))
    (hq : (evenQ (twoExit k)).getD J 0 = mulI ((oddP (exitWord k)).getD i 0) +
      tF (parentsAt (exitWord k)).odd - tF ((parentsAt (exitWord k)).current .odd))
    (hdis : Disjoint (ThreeOneEmptyMixedRows.oddSites k i) (ThreeOneEmptyMixedRows.evenSites k j)) :
    Disjoint (oddSites k I) (evenSites k J) := by
  have hrp : (parentsAt (exitWord k)).odd = fracOdd (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 (run k) (by rw [registers_exit])
  have hrq : (parentsAt (exitWord k)).even = fracEven (run k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 (run k) (by rw [registers_exit])
  apply Finset.disjoint_left.mpr
  intro z hzP hzQ
  have hsQ := (RotationOffsets.inverse_copy_mem (fracEven (run k)) ((parentsAt (exitWord k)).current .odd)
    (evenTile (run k)) (oddTile (swapW (run k))) ((oddQ (exitWord k)).getD j 0)
    ((evenP (twoExit k)).getD I 0) z (rot_standard_tiles (run k)).2 (by simpa only [hrq] using hp)).mp hzP
  have hsP := (RotationOffsets.inverse_copy_mem (fracOdd (run k)) ((parentsAt (exitWord k)).current .odd)
    (oddTile (run k)) (evenTile (swapW (run k))) ((oddP (exitWord k)).getD i 0)
    ((evenQ (twoExit k)).getD J 0) z (rot_standard_tiles (run k)).1 (by simpa only [hrp] using hq)).mp hzQ
  exact (Finset.disjoint_left.mp hdis) hsP hsQ

theorem first_disjoint (k : ℕ) : Disjoint (oddSites k 3) (evenSites k 0) :=
  transport_disjoint k 0 1 3 0 (rotated_offsets k).1 (rotated_offsets k).2.1
    (ThreeOneEmptyMixedRows.first_disjoint k)
theorem reflected_disjoint (k : ℕ) : Disjoint (oddSites k 0) (evenSites k 1) :=
  transport_disjoint k 1 2 0 1 (rotated_offsets k).2.2.1 (rotated_offsets k).2.2.2
    (ThreeOneEmptyMixedRows.reflected_disjoint k)

private theorem no_shared (T U : Finset Site) (a b : Site)
    (hdis : Disjoint (shift T a) (shift U b)) (e : GInt × GInt) :
    ¬ (e ∈ CellTile.boundaryEdges (shift (cellTileOf T) a) ∧
      edgeRev e ∈ CellTile.boundaryEdges (shift (cellTileOf U) b)) := by
  rintro ⟨hp,hq⟩
  have hp' := (AltItem5.mem_of_boundaryEdge T a e hp).1
  have hq' := (AltItem5.mem_of_boundaryEdge U b (e.2,e.1) hq).2
  exact (Finset.disjoint_left.mp hdis) hp' hq'

/-- Both actual physical shared-edge lists are exactly empty for P[3]/Q[0]. -/
theorem first_empty (k : ℕ) (e : GInt × GInt) :
    (e ∈ ([] : List (GInt × GInt)) ↔ e ∈ (oddCells k 3).boundaryEdges ∧ edgeRev e ∈ (evenCells k 0).boundaryEdges) ∧
    (e ∈ ([] : List (GInt × GInt)) ↔ e ∈ (evenCells k 0).boundaryEdges ∧ edgeRev e ∈ (oddCells k 3).boundaryEdges) := by
  constructor <;> simp only [List.not_mem_nil, false_iff]
  · exact no_shared _ _ _ _ (first_disjoint k) e
  · exact no_shared _ _ _ _ (first_disjoint k).symm e

/-- Both actual physical shared-edge lists are exactly empty for P[0]/Q[1]. -/
theorem reflected_empty (k : ℕ) (e : GInt × GInt) :
    (e ∈ ([] : List (GInt × GInt)) ↔ e ∈ (oddCells k 0).boundaryEdges ∧ edgeRev e ∈ (evenCells k 1).boundaryEdges) ∧
    (e ∈ ([] : List (GInt × GInt)) ↔ e ∈ (evenCells k 1).boundaryEdges ∧ edgeRev e ∈ (oddCells k 0).boundaryEdges) := by
  constructor <;> simp only [List.not_mem_nil, false_iff]
  · exact no_shared _ _ _ _ (reflected_disjoint k) e
  · exact no_shared _ _ _ _ (reflected_disjoint k).symm e

/-- Smallest-run placements and both empty physical boundary interfaces. -/
theorem zero_case :
    (evenP (twoExit 0)).getD 3 0 = (2,16) ∧ (evenQ (twoExit 0)).getD 0 0 = (6,4) ∧
    (evenP (twoExit 0)).getD 0 0 = 0 ∧ (evenQ (twoExit 0)).getD 1 0 = (-2,10) ∧
    Disjoint (oddSites 0 3) (evenSites 0 0) ∧ Disjoint (oddSites 0 0) (evenSites 0 1) := by
  have h := actual_placements 0
  refine ⟨?_,?_,h.2.2.1,?_,first_disjoint 0,reflected_disjoint 0⟩
  · simpa [denominator] using h.1
  · simpa [denominator] using h.2.1
  · simpa [denominator] using h.2.2.2

end FLatticePaper.Tiles.TwoOneEmptyMixedRows
