import FLatticePaper.Tiles.ThreeOneRightOrderedJ3
import FLatticePaper.Tiles.TilingWalk

/-! Canonical boundary-direction version of the first-exit P[0]/Q[3] contact. -/
namespace FLatticePaper.Tiles.ThreeOneRightBoundaryJ3
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open StandardBoundary StackedPaths BoundaryWalks ThreeOneRightOrderedJ3

/-- Odd-boundary order: reverse the edge order and reverse each edge. -/
def oddBlock (k : ℕ) : List (GInt × GInt) := ((physicalBlock k).reverse).map edgeRev

/-- Exact physical membership in the odd-boundary direction. -/
theorem odd_block_physical_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (evenCells k).boundaryEdges := by
  simp only [oddBlock, List.mem_map, List.mem_reverse, edgeRev]
  constructor
  · rintro ⟨⟨a,b⟩, h, rfl⟩
    simpa only [Prod.fst, Prod.snd] using (block_physical_iff k (a,b)).1 h
  · intro h
    refine ⟨(e.2,e.1), ?_, by cases e; rfl⟩
    exact (block_physical_iff k (e.2,e.1)).2 (by simpa only [Prod.mk.eta] using h)

/-- The exact canonical top side of the odd P[0] copy, in boundary direction. -/
theorem odd_canonical_sublist (k : ℕ) :
    (oddBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 +
        F2Word.sum (oddBottom (run k)) + F2Word.sum (oddRight (run k)))
        ((oddBottom (run k)).map Unit4.neg)) := by
  let c := (oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k))
  let u := (oddBottom (run k)).reverse
  have hs : F2Word.sum u = F2Word.sum (oddBottom (run k)) := by
    simp [u, F2Word.sum, List.map_reverse]
  have hw : F2Word.hat u = (oddBottom (run k)).map Unit4.neg := by
    simp [u, F2Word.hat]
  have he := F2Word.edges_hat (c + F2Word.sum u) u
  simp only [add_sub_cancel_right, F2Word.edges, zip_walk_eq] at he
  rw [hw, hs] at he
  have hl := ((canonical_side_sublists k).2.reverse).map edgeRev
  change (oddBlock k).Sublist ((edgesFrom c u).reverse.map edgeRev) at hl
  rw [← he] at hl
  simpa only [c, add_assoc, add_comm, add_left_comm] using hl

/-- Both directed canonical side paths, with their complete opposite-oriented interface. -/
theorem directed_canonical_interface (k : ℕ) :
    (physicalBlock k).Sublist (edgesFrom ((oddQ (exitWord k)).getD 3 0) (evenBottom (run k))) ∧
    (oddBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 +
        F2Word.sum (oddBottom (run k)) + F2Word.sum (oddRight (run k)))
        ((oddBottom (run k)).map Unit4.neg)) ∧
    ∀ e : GInt × GInt, e ∈ oddBlock k ↔ e ∈ (oddCells k).boundaryEdges ∧
      (e.2, e.1) ∈ (evenCells k).boundaryEdges := by
  exact ⟨(canonical_side_sublists k).1, odd_canonical_sublist k, odd_block_physical_iff k⟩

/-- The three westward boundary edges at the smallest parameter. -/
theorem zero_case : oddBlock 0 =
    [(((6,6),(5,6)) : GInt × GInt), ((5,6),(4,6)), ((4,6),(3,6))] := by
  rw [oddBlock, ThreeOneRightOrderedJ3.zero_case.2.2]
  rfl

end FLatticePaper.Tiles.ThreeOneRightBoundaryJ3
