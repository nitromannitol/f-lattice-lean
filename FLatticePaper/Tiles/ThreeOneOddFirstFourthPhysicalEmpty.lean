import FLatticePaper.Tiles.ThreeOneOddFirstFourthCommonGeometry
import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdPhysicalComplete

/-! No physical shared edges of the ordinary first-odd Q0/Q3 copies. -/
namespace FLatticePaper.Tiles.ThreeOneOddFirstFourthPhysicalEmpty

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeOneHorizontal FixedInterfaceExact

/-- Actual indexed even-parent cell copy. -/
def cells (k : ℕ) (i : Fin 4) : CellTile :=
  shift (cellTileOf (evenTile (run k))) ((oddQ (exitWord k)).getD i.val 0)

def siteBox (k : ℕ) (z : Site) : Prop :=
  denominator k + 1 ≤ z.1 ∧ z.1 ≤ denominator k + 3 ∧
  denominator k + 2 ≤ z.2 ∧ z.2 ≤ denominator k + 4

def cellBox (k : ℕ) (z : Site) : Prop :=
  denominator k + 1 ≤ z.1 ∧ z.1 ≤ denominator k + 2 ∧
  denominator k + 2 ≤ z.2 ∧ z.2 ≤ denominator k + 3

/-- Both endpoints of a physical shared edge lie in the shared site box. -/
theorem shared_endpoints (k : ℕ) (e : Site × Site)
    (he : e ∈ sharedEdges (cells k 0) (cells k 3)) :
    siteBox k e.1 ∧ siteBox k e.2 := by
  have h0 := AltItem5.mem_of_boundaryEdge (evenTile (run k))
    ((oddQ (exitWord k)).getD 0 0) e he.1
  have h3 := AltItem5.mem_of_boundaryEdge (evenTile (run k))
    ((oddQ (exitWord k)).getD 3 0) (e.2, e.1) he.2
  exact ⟨(ThreeOneOddFirstFourthCommonGeometry.shared_site_iff k e.1).1 ⟨h0.1, h3.2⟩,
    (ThreeOneOddFirstFourthCommonGeometry.shared_site_iff k e.2).1 ⟨h0.2, h3.1⟩⟩

theorem common_cell (k : ℕ) (z : Site) (hz : cellBox k z) :
    z ∈ cells k 0 ∧ z ∈ cells k 3 :=
  (ThreeOneOddFirstFourthCommonGeometry.shared_cell_iff k z).2 hz

theorem east_cover (k : ℕ) (x y : ℤ)
    (h1 : siteBox k (x, y)) (h2 : siteBox k (x + 1, y)) :
    cellBox k (x, y) ∨ cellBox k (x, y - 1) := by
  dsimp [siteBox, cellBox] at h1 h2 ⊢
  omega

theorem north_cover (k : ℕ) (x y : ℤ)
    (h1 : siteBox k (x, y)) (h2 : siteBox k (x, y + 1)) :
    cellBox k (x, y) ∨ cellBox k (x - 1, y) := by
  dsimp [siteBox, cellBox] at h1 h2 ⊢
  omega

/-- Every edge in the first direction has a forbidden common incident cell. -/
theorem forward_empty (k : ℕ) : sharedEdges (cells k 0) (cells k 3) = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  intro he
  obtain ⟨⟨x, y⟩, ⟨x', y'⟩⟩ := e
  have hp := shared_endpoints k ((x, y), (x', y')) he
  have hout := boundary_out (cells k 0) (x, y) (x', y') he.1
  rcases hout with ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩
  · simp only [gOne, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at hdir
    rcases hdir with ⟨hx, hy⟩
    subst x'
    subst y'
    have hf := ThreeTwoEvenFirstThirdPhysicalComplete.east_forbidden (cells k 0) (cells k 3) x y he
    rcases east_cover k x y hp.1 hp.2 with hr | hr
    · exact hf.1 (common_cell k (x, y) hr)
    · exact hf.2 (common_cell k (x, y - 1) hr)
  · simp only [gI, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at hdir
    rcases hdir with ⟨hx, hy⟩
    subst x'
    subst y'
    have hf := ThreeTwoEvenFirstThirdPhysicalComplete.north_forbidden (cells k 0) (cells k 3) x y he
    rcases north_cover k x y hp.1 hp.2 with hr | hr
    · exact hf.1 (common_cell k (x, y) hr)
    · exact hf.2 (common_cell k (x - 1, y) hr)
  · simp only [gOne, Prod.mk_sub_mk, Prod.mk.injEq, sub_zero] at hdir
    rcases hdir with ⟨hx, hy⟩
    subst x'
    subst y'
    have hrev : (((x - 1, y) : Site), ((x - 1 + 1, y) : Site)) ∈
        sharedEdges (cells k 3) (cells k 0) := by
      simpa only [sub_add_cancel, sharedEdges, Set.mem_setOf_eq, and_comm] using he
    have hf := ThreeTwoEvenFirstThirdPhysicalComplete.east_forbidden (cells k 3) (cells k 0) (x - 1) y hrev
    have hp1 : siteBox k (x - 1 + 1, y) := by simpa using hp.1
    rcases east_cover k (x - 1) y hp.2 hp1 with hr | hr
    · have hc := common_cell k (x - 1, y) hr
      exact hf.1 ⟨hc.2, hc.1⟩
    · have hc := common_cell k (x - 1, y - 1) hr
      exact hf.2 ⟨hc.2, hc.1⟩
  · simp only [gI, Prod.mk_sub_mk, Prod.mk.injEq, sub_zero] at hdir
    rcases hdir with ⟨hx, hy⟩
    subst x'
    subst y'
    have hrev : (((x, y - 1) : Site), ((x, y - 1 + 1) : Site)) ∈
        sharedEdges (cells k 3) (cells k 0) := by
      simpa only [sub_add_cancel, sharedEdges, Set.mem_setOf_eq, and_comm] using he
    have hf := ThreeTwoEvenFirstThirdPhysicalComplete.north_forbidden (cells k 3) (cells k 0) x (y - 1) hrev
    have hp1 : siteBox k (x, y - 1 + 1) := by simpa using hp.1
    rcases north_cover k x (y - 1) hp.2 hp1 with hr | hr
    · have hc := common_cell k (x, y - 1) hr
      exact hf.1 ⟨hc.2, hc.1⟩
    · have hc := common_cell k (x - 1, y - 1) hr
      exact hf.2 ⟨hc.2, hc.1⟩

/-- The endpoint-reversed direction is empty as well. -/
theorem reverse_empty (k : ℕ) : sharedEdges (cells k 3) (cells k 0) = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  intro he
  have hr : (e.2, e.1) ∈ sharedEdges (cells k 0) (cells k 3) := by
    simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using he
  rw [forward_empty] at hr
  exact hr

end FLatticePaper.Tiles.ThreeOneOddFirstFourthPhysicalEmpty
