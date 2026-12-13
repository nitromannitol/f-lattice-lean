import FLatticePaper.Tiles.ThreeOneReflectedPhysicalJ1

/-! The two empty mixed rows of the first ordinary odd three-run exit. -/
namespace FLatticePaper.Tiles.ThreeOneEmptyMixedRows

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal

/-- The actual full-site odd copy P[i]. -/
def oddSites (k i : ℕ) : Finset Site :=
  shift (oddTile (run k)) ((oddP (exitWord k)).getD i 0)

/-- The actual full-site even copy Q[j]. -/
def evenSites (k j : ℕ) : Finset Site :=
  shift (evenTile (run k)) ((oddQ (exitWord k)).getD j 0)

/-- All actual directed boundary edges of X whose reverses lie on Y. -/
noncomputable def sharedEdges (X Y : CellTile) : List (GInt × GInt) :=
  X.boundaryEdges.toList.filter (fun e => decide ((e.2, e.1) ∈ Y.boundaryEdges))

/-- Literal printed offsets and the two equations for the actual child half-turn. -/
theorem actual_placements (k : ℕ) :
    (oddP (exitWord k)).getD 0 0 = 0 ∧
    (oddP (exitWord k)).getD 1 0 = (denominator k + 2, denominator k + 4) ∧
    (oddQ (exitWord k)).getD 1 0 = (3 * denominator k + 1, 3) ∧
    (oddQ (exitWord k)).getD 2 0 = (1 - denominator k, denominator k + 1) ∧
    ThreeOneReflectedPhysicalJ1.childCentre k - (oddP (exitWord k)).getD 1 0 =
      halfTurnCentre (oddTile (run k)) + (oddP (exitWord k)).getD 0 0 ∧
    ThreeOneReflectedPhysicalJ1.childCentre k - (oddQ (exitWord k)).getD 2 0 =
      halfTurnCentre (evenTile (run k)) + (oddQ (exitWord k)).getD 1 0 := by
  have h := ThreeOneReflectedPhysicalJ1.reflected_placements k
  refine ⟨(ThreeOnePhysicalJ1.actual_offsets k).1, h.1, h.2.1,
    (ThreeOnePhysicalJ1.actual_offsets k).2, h.2.2.1, ?_⟩
  have he := h.2.2.2
  have hh := sub_eq_iff_eq_add.mp he
  rw [hh]
  abel

/-- The P[0]/Q[1] full site copies are disjoint, by the checked right-empty geometry. -/
theorem first_disjoint (k : ℕ) : Disjoint (oddSites k 0) (evenSites k 1) := by
  apply Finset.disjoint_left.mpr
  intro z hp hq
  have hp' : z ∈ oddTile (run k) := by
    have h := mem_shift.mp hp
    simpa only [(actual_placements k).1, sub_zero] using h
  have hq' : z - (3 * denominator k + 1, 3) ∈ evenTile (run k) := by
    have h := mem_shift.mp hq
    simpa only [(actual_placements k).2.2.1] using h
  exact ThreeOneOddGeometry.right_empty k z hp' hq'

/-- The P[1]/Q[2] copies are disjoint by the actual simultaneous child half-turn. -/
theorem reflected_disjoint (k : ℕ) : Disjoint (oddSites k 1) (evenSites k 2) := by
  apply Finset.disjoint_left.mpr
  intro z hp hq
  exact StackedMixedReflection.reflected_pair_of_halfTurn (run k) (run k)
    (ThreeOneReflectedPhysicalJ1.childCentre k)
    ((oddP (exitWord k)).getD 0 0) ((oddQ (exitWord k)).getD 1 0)
    ((oddP (exitWord k)).getD 1 0) ((oddQ (exitWord k)).getD 2 0)
    (fun _ _ => False) (actual_placements k).2.2.2.2.1 (actual_placements k).2.2.2.2.2
    (fun _ _ h => h.elim)
    (fun _ hp' hq' => (Finset.disjoint_left.mp (first_disjoint k)) hp' hq') z hp hq

private theorem no_sharedEdges (T U : Finset Site) (a b : Site)
    (hdis : Disjoint (shift T a) (shift U b)) :
    sharedEdges (shift (cellTileOf T) a) (shift (cellTileOf U) b) = [] := by
  cases h : sharedEdges (shift (cellTileOf T) a) (shift (cellTileOf U) b) with
  | nil => rfl
  | cons e es =>
    have hm : e ∈ sharedEdges (shift (cellTileOf T) a) (shift (cellTileOf U) b) := by rw [h]; simp
    simp only [sharedEdges, List.mem_filter, Finset.mem_toList, decide_eq_true_eq] at hm
    have hp := (AltItem5.mem_of_boundaryEdge T a e hm.1).1
    have hq := (AltItem5.mem_of_boundaryEdge U b (e.2, e.1) hm.2).2
    exact (Finset.disjoint_left.mp hdis hp hq).elim

/-- Both directed physical boundary lists of the P[0]/Q[1] pair are exactly empty. -/
theorem first_shared_edges_empty (k : ℕ) :
    sharedEdges (shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD 0 0))
      (shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 1 0)) = [] ∧
    sharedEdges (shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 1 0))
      (shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD 0 0)) = [] := by
  exact ⟨no_sharedEdges _ _ _ _ (first_disjoint k), no_sharedEdges _ _ _ _ (first_disjoint k).symm⟩

/-- Both directed physical boundary lists of the P[1]/Q[2] pair are exactly empty. -/
theorem reflected_shared_edges_empty (k : ℕ) :
    sharedEdges (shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD 1 0))
      (shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 2 0)) = [] ∧
    sharedEdges (shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 2 0))
      (shift (cellTileOf (oddTile (run k))) ((oddP (exitWord k)).getD 1 0)) = [] := by
  exact ⟨no_sharedEdges _ _ _ _ (reflected_disjoint k), no_sharedEdges _ _ _ _ (reflected_disjoint k).symm⟩

/-- The actual smallest-run offsets of all four copies. -/
theorem zero_placements :
    (oddP (exitWord 0)).getD 0 0 = 0 ∧ (oddP (exitWord 0)).getD 1 0 = (6,8) ∧
    (oddQ (exitWord 0)).getD 1 0 = (13,3) ∧ (oddQ (exitWord 0)).getD 2 0 = (-3,5) := by
  have h := actual_placements 0
  exact ⟨h.1, by simpa [denominator] using h.2.1,
    by simpa [denominator] using h.2.2.1, by simpa [denominator] using h.2.2.2.1⟩

end FLatticePaper.Tiles.ThreeOneEmptyMixedRows
