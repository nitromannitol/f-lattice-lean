import FLatticePaper.Tiles.ThreeOneEvenMiddleSharedCells
import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdPhysicalComplete

/-! Exact physical edges for the middle odd-parent copies at the first even exit. -/
namespace FLatticePaper.Tiles.ThreeOneEvenMiddlePhysicalComplete

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeOneHorizontal FixedInterfaceExact

/-- The actual indexed odd-parent cell copy. -/
def cells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD i.val 0)

/-- The two exceptional westward anchors. -/
def special (k : ℕ) (x y : ℤ) : Prop :=
  (x = denominator k ∧ y = denominator k + 4) ∨ (x = 3 - denominator k ∧ y = 2 * denominator k + 2)

def firstEdge (k : ℕ) : Site × Site :=
  ((denominator k + 1, denominator k + 4), (denominator k, denominator k + 4))

def secondEdge (k : ℕ) : Site × Site :=
  ((4 - denominator k, 2 * denominator k + 2), (3 - denominator k, 2 * denominator k + 2))

/-- The first-even middle common-site strip. -/
def commonSite (k : ℕ) (z : Site) : Prop :=
  (z.2 = denominator k + 3 ∧ 1 ≤ z.1 ∧ z.1 ≤ denominator k) ∨
  (denominator k + 4 ≤ z.2 ∧ z.2 ≤ 2 * denominator k + 2 ∧
    denominator k + 5 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 2 * denominator k + 5) ∨
  (z.2 = 2 * denominator k + 3 ∧ 4 - denominator k ≤ z.1 ∧ z.1 ≤ 3)

/-- The checked common-cell row intervals. -/
def commonCell (k : ℕ) (z : Site) : Prop :=
  (z.2 = denominator k + 3 ∧ 1 ≤ z.1 ∧ z.1 ≤ denominator k - 1) ∨
  (denominator k + 4 ≤ z.2 ∧ z.2 ≤ 2 * denominator k + 1 ∧
    denominator k + 5 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 2 * denominator k + 3) ∨
  (z.2 = 2 * denominator k + 2 ∧ 4 - denominator k ≤ z.1 ∧ z.1 ≤ 2)

/-- The exact common sites of the actual first-even middle copies. -/
theorem common_site_iff (k : ℕ) (z : Site) :
    (z ∈ shift (oddTile (run k)) ((evenP (exitWord k)).getD 1 0) ∧
      z ∈ shift (oddTile (run k)) ((evenP (exitWord k)).getD 2 0)) ↔ commonSite k z := by
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have h1 : (evenP (exitWord k)).getD 1 0 = (1 - denominator k, denominator k + 1) := by
    simp [ThreeOneEvenGrade.first_exit_p_offsets]
  have h2 : (evenP (exitWord k)).getD 2 0 = (1, denominator k + 3) := by
    simp [ThreeOneEvenGrade.first_exit_p_offsets]
  have ht : oddTile (run k) = ladderF (denominator k) :=
    SiteBase.oddTile_rep_three (k + 1) (by omega)
  rcases z with ⟨x, y⟩
  rw [Standard.mem_shift, Standard.mem_shift, h1, h2, ht]
  simp only [Prod.mk_sub_mk]
  rw [BaseTileProps.mem_ladderF_ab _ hd, BaseTileProps.mem_ladderF_ab _ hd]
  dsimp [commonSite]
  omega

/-- Both endpoints of a physical shared edge are common sites. -/
theorem shared_endpoints (k : ℕ) (e : Site × Site)
    (he : e ∈ sharedEdges (cells k 1) (cells k 2)) :
    commonSite k e.1 ∧ commonSite k e.2 := by
  have h1 := AltItem5.mem_of_boundaryEdge (oddTile (run k))
    ((evenP (exitWord k)).getD 1 0) e he.1
  have h2 := AltItem5.mem_of_boundaryEdge (oddTile (run k))
    ((evenP (exitWord k)).getD 2 0) (e.2, e.1) he.2
  exact ⟨(common_site_iff k e.1).1 ⟨h1.1, h2.2⟩,
    (common_site_iff k e.2).1 ⟨h1.2, h2.1⟩⟩

/-- A point of the checked common-cell region belongs to both copies. -/
theorem common_cell (k : ℕ) (z : Site) (hz : commonCell k z) :
    z ∈ cells k 1 ∧ z ∈ cells k 2 :=
  (ThreeOneEvenMiddleSharedCells.middle_shared_cell_iff k z).2 hz

/-- The two common-site endpoints of a horizontal unit edge have a common incident
cell, except at the two literal anchors. -/
theorem east_cover (k : ℕ) (x y : ℤ)
    (h1 : commonSite k (x, y)) (h2 : commonSite k (x + 1, y)) :
    special k x y ∨ commonCell k (x, y) ∨ commonCell k (x, y - 1) := by
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  dsimp [commonSite, special, commonCell] at h1 h2 ⊢
  omega

/-- Every vertical unit edge with common endpoints has a common incident cell. -/
theorem north_cover (k : ℕ) (x y : ℤ)
    (h1 : commonSite k (x, y)) (h2 : commonSite k (x, y + 1)) :
    commonCell k (x, y) ∨ commonCell k (x - 1, y) := by
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  dsimp [commonSite, commonCell] at h1 h2 ⊢
  omega

/-- The actual incident cells at either exceptional anchor. -/
theorem special_incident (k : ℕ) (x y : ℤ) (h : special k x y) :
    ((x, y - 1) : Site) ∈ cells k 1 ∧ ((x, y) : Site) ∉ cells k 1 ∧
    ((x, y) : Site) ∈ cells k 2 ∧ ((x, y - 1) : Site) ∉ cells k 2 := by
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have h1 : (evenP (exitWord k)).getD 1 0 = (1 - denominator k, denominator k + 1) := by
    simp [ThreeOneEvenGrade.first_exit_p_offsets]
  have h2 : (evenP (exitWord k)).getD 2 0 = (1, denominator k + 3) := by
    simp [ThreeOneEvenGrade.first_exit_p_offsets]
  have ht : oddTile (run k) = ladderF (denominator k) :=
    SiteBase.oddTile_rep_three (k + 1) (by omega)
  change ((x, y - 1) : Site) ∈ shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 1 0) ∧
    ((x, y) : Site) ∉ shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 1 0) ∧
    ((x, y) : Site) ∈ shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 2 0) ∧
    ((x, y - 1) : Site) ∉ shift (cellTileOf (oddTile (run k))) ((evenP (exitWord k)).getD 2 0)
  simp only [Standard.mem_shift, h1, h2, ht,
    BaseCellIdentities.cellTileOf_ladderF _ hd, mem_ladderCells _ hd,
    Prod.mk_sub_mk, ladderInT]
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega

/-- Each exceptional anchor supplies a westward P[1] physical edge. -/
theorem special_shared (k : ℕ) (x y : ℤ) (h : special k x y) :
    (((x + 1, y) : Site), ((x, y) : Site)) ∈ sharedEdges (cells k 1) (cells k 2) := by
  obtain ⟨hp, hpn, hq, hqn⟩ := special_incident k x y h
  have hw := (WalkCover.west_mem_boundaryEdges_iff (cells k 1) (x + 1, y)).2 (by
    simpa [gOne, gI, Prod.mk_sub_mk] using And.intro hp hpn)
  have he := (SubCriteria.east_mem_boundaryEdges_iff (cells k 2) (x, y)).2 (by
    simpa [gI, Prod.mk_sub_mk] using And.intro hq hqn)
  change (((x + 1, y) : Site), ((x, y) : Site)) ∈ CellTile.boundaryEdges (cells k 1) ∧
    (((x, y) : Site), ((x + 1, y) : Site)) ∈ CellTile.boundaryEdges (cells k 2)
  exact ⟨by simpa [gOne, Prod.mk_sub_mk] using hw,
    by simpa [gOne, Prod.mk_add_mk] using he⟩

/-- The exact P[1]-directed middle shared physical edges. -/
theorem physical_shared_iff (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (cells k 1) (cells k 2) ↔ e = firstEdge k ∨ e = secondEdge k := by
  constructor
  · intro he
    obtain ⟨⟨x, y⟩, ⟨x', y'⟩⟩ := e
    have hp := shared_endpoints k ((x, y), (x', y')) he
    have hout := boundary_out (cells k 1) (x, y) (x', y') he.1
    rcases hout with ⟨hdir, hcell, _⟩ | ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩
    · simp only [gOne, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at hdir
      rcases hdir with ⟨hx, hy⟩
      subst x'
      subst y'
      have hf := ThreeTwoEvenFirstThirdPhysicalComplete.east_forbidden (cells k 1) (cells k 2) x y he
      rcases east_cover k x y hp.1 hp.2 with hs | hr | hr
      · exact ((special_incident k x y hs).2.1 hcell).elim
      · exact (hf.1 (common_cell k (x, y) hr)).elim
      · exact (hf.2 (common_cell k (x, y - 1) hr)).elim
    · simp only [gI, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at hdir
      rcases hdir with ⟨hx, hy⟩
      subst x'
      subst y'
      have hf := ThreeTwoEvenFirstThirdPhysicalComplete.north_forbidden (cells k 1) (cells k 2) x y he
      rcases north_cover k x y hp.1 hp.2 with hr | hr
      · exact (hf.1 (common_cell k (x, y) hr)).elim
      · exact (hf.2 (common_cell k (x - 1, y) hr)).elim
    · simp only [gOne, Prod.mk_sub_mk, Prod.mk.injEq, sub_zero] at hdir
      rcases hdir with ⟨hx, hy⟩
      subst x'
      subst y'
      have hrev : (((x - 1, y) : Site), ((x - 1 + 1, y) : Site)) ∈
          sharedEdges (cells k 2) (cells k 1) := by
        simpa only [sub_add_cancel, sharedEdges, Set.mem_setOf_eq, and_comm] using he
      have hf := ThreeTwoEvenFirstThirdPhysicalComplete.east_forbidden (cells k 2) (cells k 1) (x - 1) y hrev
      have hp1 : commonSite k (x - 1 + 1, y) := by simpa using hp.1
      rcases east_cover k (x - 1) y hp.2 hp1 with hs | hr | hr
      · rcases hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · left
          have hx' : x = denominator k + 1 := by omega
          simp [firstEdge, hx', hy]
        · right
          have hx' : x = 4 - denominator k := by omega
          have hstep : 4 - denominator k - 1 = 3 - denominator k := by omega
          simp [secondEdge, hx', hy, hstep]
      · have hc := common_cell k (x - 1, y) hr
        exact (hf.1 ⟨hc.2, hc.1⟩).elim
      · have hc := common_cell k (x - 1, y - 1) hr
        exact (hf.2 ⟨hc.2, hc.1⟩).elim
    · simp only [gI, Prod.mk_sub_mk, Prod.mk.injEq, sub_zero] at hdir
      rcases hdir with ⟨hx, hy⟩
      subst x'
      subst y'
      have hrev : (((x, y - 1) : Site), ((x, y - 1 + 1) : Site)) ∈
          sharedEdges (cells k 2) (cells k 1) := by
        simpa only [sub_add_cancel, sharedEdges, Set.mem_setOf_eq, and_comm] using he
      have hf := ThreeTwoEvenFirstThirdPhysicalComplete.north_forbidden (cells k 2) (cells k 1) x (y - 1) hrev
      have hp1 : commonSite k (x, y - 1 + 1) := by simpa using hp.1
      rcases north_cover k x (y - 1) hp.2 hp1 with hr | hr
      · have hc := common_cell k (x, y - 1) hr
        exact (hf.1 ⟨hc.2, hc.1⟩).elim
      · have hc := common_cell k (x - 1, y - 1) hr
        exact (hf.2 ⟨hc.2, hc.1⟩).elim
  · rintro (rfl | rfl)
    · simpa only [firstEdge] using
        special_shared k (denominator k) (denominator k + 4) (Or.inl ⟨rfl, rfl⟩)
    · have h := special_shared k (3 - denominator k) (2 * denominator k + 2) (Or.inr ⟨rfl, rfl⟩)
      have hx : 3 - denominator k + 1 = 4 - denominator k := by omega
      simpa only [secondEdge, hx] using h

/-- The P[2]-directed reverse physical edges. -/
theorem reverse_physical_shared_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 2) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 1)) ↔
    (e.2, e.1) = firstEdge k ∨ (e.2, e.1) = secondEdge k := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using
    physical_shared_iff k (e.2, e.1)

end FLatticePaper.Tiles.ThreeOneEvenMiddlePhysicalComplete
