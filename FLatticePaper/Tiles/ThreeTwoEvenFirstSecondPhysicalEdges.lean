import FLatticePaper.Tiles.ThreeTwoEvenFirstSecondSharedSites
import FLatticePaper.Tiles.ThreeTwoEvenFirstSecondDisjointCells
import FLatticePaper.Tiles.FixedInterfaceExact
import FLatticePaper.Tiles.WalkCover

/-! Exact directed physical edges of the actual second-even P[0]/P[1] pair. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenFirstSecondPhysicalEdges

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven FixedInterfaceExact

/-- Actual indexed odd-parent cell copies. -/
def cells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD i.val 0)

/-- Lower endpoints of the west-directed shared edges in the two site rows. -/
def edgeRow (k : ℕ) (x y : ℤ) : Prop :=
  (y = den k + 2 ∧ 1 ≤ x ∧ x ≤ den k - 2) ∨
  (y = den k + 3 ∧ den k + 2 ≤ x ∧ x ≤ 2 * den k - 1)

/-- The west-directed unit edge with lower-x endpoint `(x,y)`. -/
def westEdge (x y : ℤ) : Site × Site := ((x + 1, y), (x, y))

/-- Cell membership on the two sides of every candidate edge. -/
theorem local_cells (k : ℕ) (x y : ℤ) (hr : edgeRow k x y) :
    ((x, y - 1) : Site) ∈ cells k 0 ∧ ((x, y) : Site) ∉ cells k 0 ∧
    ((x, y) : Site) ∈ cells k 1 ∧ ((x, y - 1) : Site) ∉ cells k 1 := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  have ht : oddTile (oddRun k) = ladderF (den k) := by
    rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
    congr 1
  change ((x, y - 1) : Site) ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0) ∧
    ((x, y) : Site) ∉ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0) ∧
    ((x, y) : Site) ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 1 0) ∧
    ((x, y - 1) : Site) ∉ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 1 0)
  simp only [Standard.mem_shift, p0, p1, ht,
    BaseCellIdentities.cellTileOf_ladderF _ hd, mem_ladderCells _ hd,
    Prod.mk_sub_mk, sub_zero, ladderInT]
  rcases hr with ⟨hy, hx0, hx1⟩ | ⟨hy, hx0, hx1⟩ <;> omega

/-- Every edge in either candidate row occurs with the opposite physical orientations. -/
theorem west_shared (k : ℕ) (x y : ℤ) (hr : edgeRow k x y) :
    westEdge x y ∈ sharedEdges (cells k 0) (cells k 1) := by
  obtain ⟨h0, h0', h1, h1'⟩ := local_cells k x y hr
  have hw : (((x + 1, y) : Site), ((x + 1, y) : Site) - gOne) ∈ (cells k 0).boundaryEdges :=
    (WalkCover.west_mem_boundaryEdges_iff _ _).2 (by
      simpa [gOne, gI, Prod.mk_sub_mk] using And.intro h0 h0')
  have he : (((x, y) : Site), ((x, y) : Site) + gOne) ∈ (cells k 1).boundaryEdges :=
    (SubCriteria.east_mem_boundaryEdges_iff _ _).2 (by
      simpa [gI, Prod.mk_sub_mk] using And.intro h1 h1')
  change westEdge x y ∈ (cells k 0).boundaryEdges ∧
    ((westEdge x y).2, (westEdge x y).1) ∈ (cells k 1).boundaryEdges
  exact ⟨by simpa [westEdge, gOne, Prod.mk_sub_mk] using hw,
    by simpa [westEdge, gOne, Prod.mk_add_mk] using he⟩

/-- Both endpoints of a physical shared edge lie in the checked common site rows. -/
theorem shared_endpoints (k : ℕ) (e : Site × Site)
    (he : e ∈ sharedEdges (cells k 0) (cells k 1)) :
    ((e.1.2 = den k + 2 ∧ 1 ≤ e.1.1 ∧ e.1.1 ≤ den k - 1) ∨
      (e.1.2 = den k + 3 ∧ den k + 2 ≤ e.1.1 ∧ e.1.1 ≤ 2 * den k)) ∧
    ((e.2.2 = den k + 2 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ den k - 1) ∨
      (e.2.2 = den k + 3 ∧ den k + 2 ≤ e.2.1 ∧ e.2.1 ≤ 2 * den k)) := by
  have h0 := AltItem5.mem_of_boundaryEdge (oddTile (oddRun k))
    ((evenP (exitWord k)).getD 0 0) e he.1
  have h1 := AltItem5.mem_of_boundaryEdge (oddTile (oddRun k))
    ((evenP (exitWord k)).getD 1 0) (e.2, e.1) he.2
  exact ⟨(ThreeTwoEvenFirstSecondSharedSites.first_second_shared_site_iff k e.1.1 e.1.2).1 ⟨h0.1, h1.2⟩,
    (ThreeTwoEvenFirstSecondSharedSites.first_second_shared_site_iff k e.2.1 e.2.2).1 ⟨h0.2, h1.1⟩⟩

/-- Exact odd-directed physical shared-edge membership for every edge. -/
theorem physical_shared_iff (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (cells k 0) (cells k 1) ↔
      ∃ x y : ℤ, edgeRow k x y ∧ e = westEdge x y := by
  constructor
  · intro he
    obtain ⟨⟨x, y⟩, ⟨x', y'⟩⟩ := e
    have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
    have hp := shared_endpoints k ((x, y), (x', y')) he
    change ((y = den k + 2 ∧ 1 ≤ x ∧ x ≤ den k - 1) ∨
        (y = den k + 3 ∧ den k + 2 ≤ x ∧ x ≤ 2 * den k)) ∧
      ((y' = den k + 2 ∧ 1 ≤ x' ∧ x' ≤ den k - 1) ∨
        (y' = den k + 3 ∧ den k + 2 ≤ x' ∧ x' ≤ 2 * den k)) at hp
    have hout := boundary_out (cells k 0) (x, y) (x', y') he.1
    rcases hout with ⟨hdir, hcell, _⟩ | ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩
    · simp only [gOne, Prod.mk_add_mk, Prod.mk.injEq] at hdir
      have hr : edgeRow k x y := by
        dsimp [edgeRow]
        omega
      exact ((local_cells k x y hr).2.1 hcell).elim
    · simp only [gI, Prod.mk_add_mk, Prod.mk.injEq] at hdir
      omega
    · simp only [gOne, Prod.mk_sub_mk, Prod.mk.injEq] at hdir
      refine ⟨x - 1, y, ?_, ?_⟩
      · dsimp [edgeRow]
        omega
      · change (((x, y), (x', y')) : Site × Site) =
            (((x - 1) + 1, y), (x - 1, y))
        apply Prod.ext
        · apply Prod.ext
          · change x = x - 1 + 1
            omega
          · rfl
        · apply Prod.ext
          · change x' = x - 1
            omega
          · change y' = y
            omega
    · simp only [gI, Prod.mk_sub_mk, Prod.mk.injEq] at hdir
      omega
  · rintro ⟨x, y, hr, rfl⟩
    exact west_shared k x y hr

/-- Exact reverse-directed physical shared-edge membership for every edge. -/
theorem reverse_physical_shared_iff (k : ℕ) (e : Site × Site) :
    (e ∈ (cells k 1).boundaryEdges ∧ (e.2, e.1) ∈ (cells k 0).boundaryEdges) ↔
      ∃ x y : ℤ, edgeRow k x y ∧ (e.2, e.1) = westEdge x y := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using
    (physical_shared_iff k (e.2, e.1))

/-- The previously checked disjointness of the same two cell copies. -/
theorem cell_disjoint (k : ℕ) : Disjoint (cells k 0) (cells k 1) :=
  ThreeTwoEvenFirstSecondDisjointCells.first_second_disjoint k

end FLatticePaper.Tiles.ThreeTwoEvenFirstSecondPhysicalEdges
