import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdSharedSites
import FLatticePaper.Tiles.WalkCover
import FLatticePaper.Tiles.FixedInterfaceExact

/-! Two actual vertical physical edges at the second ordinary even exit. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenFirstThirdPhysicalSpurs

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven FixedInterfaceExact

def cells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD i.val 0)

def lowerEdge (k : ℕ) : Site × Site := ((1, den k + 1), (1, den k))
def upperEdge (k : ℕ) : Site × Site :=
  ((den k + 2, den k + 3), (den k + 2, den k + 2))

/-- The two cells on each side of the lower spur at `(1, den k)`. -/
theorem lower_incident_cells (k : ℕ) :
    ((1, den k) : Site) ∈ cells k 0 ∧ ((0, den k) : Site) ∉ cells k 0 ∧
    ((0, den k) : Site) ∈ cells k 2 ∧ ((1, den k) : Site) ∉ cells k 2 := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  have ht : oddTile (oddRun k) = ladderF (den k) := by
    rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
    congr 1
  change ((1, den k) : Site) ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0) ∧
    ((0, den k) : Site) ∉ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0) ∧
    ((0, den k) : Site) ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0) ∧
    ((1, den k) : Site) ∉ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0)
  simp only [Standard.mem_shift, p0, p2, ht,
    BaseCellIdentities.cellTileOf_ladderF _ hd, mem_ladderCells _ hd,
    Prod.mk_sub_mk, ladderInT]
  omega

/-- The corresponding incident cells at the upper spur. -/
theorem upper_incident_cells (k : ℕ) :
    ((den k + 2, den k + 2) : Site) ∈ cells k 0 ∧
    ((den k + 1, den k + 2) : Site) ∉ cells k 0 ∧
    ((den k + 1, den k + 2) : Site) ∈ cells k 2 ∧
    ((den k + 2, den k + 2) : Site) ∉ cells k 2 := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  have ht : oddTile (oddRun k) = ladderF (den k) := by
    rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
    congr 1
  change ((den k + 2, den k + 2) : Site) ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0) ∧
    ((den k + 1, den k + 2) : Site) ∉ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 0 0) ∧
    ((den k + 1, den k + 2) : Site) ∈ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0) ∧
    ((den k + 2, den k + 2) : Site) ∉ shift (cellTileOf (oddTile (oddRun k))) ((evenP (exitWord k)).getD 2 0)
  simp only [Standard.mem_shift, p0, p2, ht,
    BaseCellIdentities.cellTileOf_ladderF _ hd, mem_ladderCells _ hd,
    Prod.mk_sub_mk, ladderInT]
  omega

/-- Opposite incidences give a downward P edge and the upward Q reverse. -/
theorem vertical_shared_of_incident (P Q : CellTile) (x y : ℤ)
    (hP : ((x, y) : Site) ∈ P) (hPw : ((x - 1, y) : Site) ∉ P)
    (hQ : ((x - 1, y) : Site) ∈ Q) (hQe : ((x, y) : Site) ∉ Q) :
    (((x, y + 1) : Site), ((x, y) : Site)) ∈ sharedEdges P Q := by
  have hs := (WalkCover.south_mem_boundaryEdges_iff P (x, y + 1)).2 (by
    simpa [gI, gOne, Prod.mk_sub_mk] using And.intro hP hPw)
  have hn := (SubCriteria.north_mem_boundaryEdges_iff Q (x, y)).2 (by
    simpa [gI, gOne, Prod.mk_sub_mk] using And.intro hQ hQe)
  change (((x, y + 1) : Site), ((x, y) : Site)) ∈ CellTile.boundaryEdges P ∧
    (((x, y) : Site), ((x, y + 1) : Site)) ∈ CellTile.boundaryEdges Q
  exact ⟨by simpa [gI, Prod.mk_sub_mk] using hs,
    by simpa [gI, Prod.mk_add_mk] using hn⟩

/-- The lower spur is a physical shared edge, with P[0] directed downward. -/
theorem lower_shared (k : ℕ) : lowerEdge k ∈ sharedEdges (cells k 0) (cells k 2) := by
  obtain ⟨hp, hpw, hq, hqe⟩ := lower_incident_cells k
  simpa [lowerEdge] using vertical_shared_of_incident (cells k 0) (cells k 2) 1 (den k) hp (by simpa using hpw) (by simpa using hq) hqe

/-- The upper spur is a physical shared edge, with the same direction. -/
theorem upper_shared (k : ℕ) : upperEdge k ∈ sharedEdges (cells k 0) (cells k 2) := by
  obtain ⟨hp, hpw, hq, hqe⟩ := upper_incident_cells k
  have hx : den k + 2 - 1 = den k + 1 := by omega
  have hy : den k + 2 + 1 = den k + 3 := by omega
  simpa only [upperEdge, hy] using vertical_shared_of_incident (cells k 0) (cells k 2)
    (den k + 2) (den k + 2) hp (by simpa only [hx] using hpw) (by simpa only [hx] using hq) hqe

/-- The two literal shared edges are different for every `k`. -/
theorem lower_ne_upper (k : ℕ) : lowerEdge k ≠ upperEdge k := by
  have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
  intro he
  have hx := congrArg (fun e : Site × Site => e.1.1) he
  dsimp [lowerEdge, upperEdge] at hx
  omega

end FLatticePaper.Tiles.ThreeTwoEvenFirstThirdPhysicalSpurs
