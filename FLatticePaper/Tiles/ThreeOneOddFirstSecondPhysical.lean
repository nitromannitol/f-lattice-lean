import FLatticePaper.Tiles.ThreeOneOddFirstFourthCommonGeometry
import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdPhysicalComplete

/-! Exact physical interface of the first-odd Q0/Q1 period pair. -/
namespace FLatticePaper.Tiles.ThreeOneOddFirstSecondPhysical

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue MixedPieces ThreeOneHorizontal FixedInterfaceExact

def cells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD i.val 0)

theorem offsets (k : ℕ) :
    (oddQ (exitWord k)).getD 0 0 = (2 * denominator k, 2) ∧
    (oddQ (exitWord k)).getD 1 0 = (3 * denominator k + 1, 3) := by
  have hph : phase (exitWord k) = 1 := by simp [phase, exitWord, run, List.count_replicate]
  have hp : (parentsAt (exitWord k)).odd = ⟨1, denominator k⟩ := by
    dsimp [exitWord, run, denominator]
    rw [parentsAt_append_singleton]
    exact BaseTileProps.cur_odd_three (k + 1)
  have hq : (parentsAt (exitWord k)).even = ⟨1, denominator k + 1⟩ := by
    dsimp [exitWord, run, denominator]
    rw [parentsAt_append_singleton]
    change (parentsAt (List.replicate (k + 1) Digit.three)).current .even = _
    rw [BaseTileProps.cur_even_three]
    congr 1
  simp [oddQ, qOffsetsOdd, hph, hp, hq, texV1Odd, texV1Even, texV2, Prod.ext_iff]
  all_goals omega

def commonSite (k : ℕ) (z : Site) : Prop :=
  (z.1 + z.2 = 3 * denominator k + 5 ∧ 2 * denominator k + 2 ≤ z.1 ∧ z.1 ≤ 3 * denominator k + 1) ∨
  (z.1 = 2 * denominator k + 2 ∧ z.2 = denominator k + 4) ∨
  (z.1 = 3 * denominator k + 1 ∧ z.2 = 3)

theorem shared_site_iff (k : ℕ) (z : Site) :
    (z ∈ shift (evenTile (run k)) ((oddQ (exitWord k)).getD 0 0) ∧
      z ∈ shift (evenTile (run k)) ((oddQ (exitWord k)).getD 1 0)) ↔ commonSite k z := by
  rcases z with ⟨x, y⟩
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have hstair : 3 ≤ denominator k + 1 := by omega
  obtain ⟨h0, h1⟩ := offsets k
  simp only [Standard.mem_shift, h0, h1, ThreeOneOddFirstFourthCommonGeometry.parent_tile,
    Prod.mk_sub_mk, BaseTileProps.mem_stairF_ab _ hstair]
  dsimp [commonSite]
  omega

def highEdge (k : ℕ) : Site × Site :=
  ((2 * denominator k + 2, denominator k + 3), (2 * denominator k + 2, denominator k + 4))

def lowEdge (k : ℕ) : Site × Site :=
  ((3 * denominator k + 1, 3), (3 * denominator k + 1, 4))

/-- The two opposite incidences, at either of the actual candidate anchors. -/
theorem incident (k : ℕ) (x y : ℤ)
    (h : (x = 2 * denominator k + 2 ∧ y = denominator k + 3) ∨
      (x = 3 * denominator k + 1 ∧ y = 3)) :
    ((x - 1, y) : Site) ∈ cells k 0 ∧ ((x, y) : Site) ∉ cells k 0 ∧
    ((x, y) : Site) ∈ cells k 1 ∧ ((x - 1, y) : Site) ∉ cells k 1 := by
  have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
  have hs : 3 ≤ denominator k + 1 := by omega
  obtain ⟨h0, h1⟩ := offsets k
  change ((x - 1, y) : Site) ∈ shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 0 0) ∧
    ((x, y) : Site) ∉ shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 0 0) ∧
    ((x, y) : Site) ∈ shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 1 0) ∧
    ((x - 1, y) : Site) ∉ shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD 1 0)
  simp only [Standard.mem_shift, h0, h1, ThreeOneOddFirstFourthCommonGeometry.parent_tile,
    BaseCellIdentities.cellTileOf_stairF _ hs, mem_stairCells _ hs, Prod.mk_sub_mk, stairInT]
  omega

theorem north_shared (P Q : CellTile) (x y : ℤ)
    (hp : ((x - 1, y) : Site) ∈ P) (hpn : ((x, y) : Site) ∉ P)
    (hq : ((x, y) : Site) ∈ Q) (hqn : ((x - 1, y) : Site) ∉ Q) :
    (((x, y) : Site), ((x, y + 1) : Site)) ∈ sharedEdges P Q := by
  have hn := (SubCriteria.north_mem_boundaryEdges_iff P (x, y)).2 (by
    simpa [gI, gOne, Prod.mk_sub_mk] using And.intro hp hpn)
  have hs := (WalkCover.south_mem_boundaryEdges_iff Q (x, y + 1)).2 (by
    simpa [gI, gOne, Prod.mk_sub_mk] using And.intro hq hqn)
  change (((x, y) : Site), ((x, y + 1) : Site)) ∈ CellTile.boundaryEdges P ∧
    (((x, y + 1) : Site), ((x, y) : Site)) ∈ CellTile.boundaryEdges Q
  exact ⟨by simpa [gI, Prod.mk_add_mk] using hn, by simpa [gI, Prod.mk_sub_mk] using hs⟩

theorem high_shared (k : ℕ) : highEdge k ∈ sharedEdges (cells k 0) (cells k 1) := by
  obtain ⟨hp, hpn, hq, hqn⟩ := incident k (2 * denominator k + 2) (denominator k + 3) (Or.inl ⟨rfl, rfl⟩)
  have hstep : denominator k + 3 + 1 = denominator k + 4 := by omega
  simpa only [highEdge, hstep] using north_shared (cells k 0) (cells k 1) _ _ hp hpn hq hqn

theorem low_shared (k : ℕ) : lowEdge k ∈ sharedEdges (cells k 0) (cells k 1) := by
  obtain ⟨hp, hpn, hq, hqn⟩ := incident k (3 * denominator k + 1) 3 (Or.inr ⟨rfl, rfl⟩)
  simpa [lowEdge] using north_shared (cells k 0) (cells k 1) _ _ hp hpn hq hqn

theorem shared_endpoints (k : ℕ) (e : Site × Site)
    (he : e ∈ sharedEdges (cells k 0) (cells k 1)) : commonSite k e.1 ∧ commonSite k e.2 := by
  have h0 := AltItem5.mem_of_boundaryEdge (evenTile (run k)) ((oddQ (exitWord k)).getD 0 0) e he.1
  have h1 := AltItem5.mem_of_boundaryEdge (evenTile (run k)) ((oddQ (exitWord k)).getD 1 0) (e.2, e.1) he.2
  exact ⟨(shared_site_iff k e.1).1 ⟨h0.1, h1.2⟩, (shared_site_iff k e.2).1 ⟨h0.2, h1.1⟩⟩

theorem physical_shared_iff (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (cells k 0) (cells k 1) ↔ e = highEdge k ∨ e = lowEdge k := by
  constructor
  · intro he
    obtain ⟨⟨x, y⟩, ⟨x', y'⟩⟩ := e
    have hd : 4 ≤ denominator k := by dsimp [denominator]; omega
    have hp := shared_endpoints k ((x, y), (x', y')) he
    have hout := boundary_out (cells k 0) (x, y) (x', y') he.1
    rcases hout with ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩ | ⟨hdir, hcell, _⟩
    · simp only [gOne, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at hdir
      rcases hdir with ⟨hx, hy⟩
      subst x'
      subst y'
      dsimp [commonSite] at hp
      omega
    · simp only [gI, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at hdir
      rcases hdir with ⟨hx, hy⟩
      subst x'
      subst y'
      have hc : (x = 2 * denominator k + 2 ∧ y = denominator k + 3) ∨
          (x = 3 * denominator k + 1 ∧ y = 3) := by
        dsimp [commonSite] at hp
        omega
      rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left
        have hstep : denominator k + 3 + 1 = denominator k + 4 := by omega
        simp [highEdge, hx, hy, hstep]
      · right
        simp [lowEdge, hx, hy]
    · simp only [gOne, Prod.mk_sub_mk, Prod.mk.injEq, sub_zero] at hdir
      rcases hdir with ⟨hx, hy⟩
      subst x'
      subst y'
      dsimp [commonSite] at hp
      omega
    · simp only [gI, Prod.mk_sub_mk, Prod.mk.injEq, sub_zero] at hdir
      rcases hdir with ⟨hx, hy⟩
      subst x'
      subst y'
      have hc : (x = 2 * denominator k + 2 ∧ y - 1 = denominator k + 3) ∨
          (x = 3 * denominator k + 1 ∧ y - 1 = 3) := by
        dsimp [commonSite] at hp
        omega
      have hn := (incident k x (y - 1) hc).2.1
      apply False.elim
      apply hn
      simpa only [gI, Prod.mk_sub_mk, sub_zero] using hcell
  · rintro (rfl | rfl)
    · exact high_shared k
    · exact low_shared k

theorem reverse_physical_shared_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 1) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 0)) ↔
    (e.2, e.1) = highEdge k ∨ (e.2, e.1) = lowEdge k := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using
    physical_shared_iff k (e.2, e.1)

end FLatticePaper.Tiles.ThreeOneOddFirstSecondPhysical
