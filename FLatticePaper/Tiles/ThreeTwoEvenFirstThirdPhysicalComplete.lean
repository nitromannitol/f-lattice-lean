import FLatticePaper.Tiles.ThreeTwoEvenFirstThirdPhysicalSpurs

/-! Exact physical shared edges of P[0]/P[2] at the second even exit. -/
namespace FLatticePaper.Tiles.ThreeTwoEvenFirstThirdPhysicalComplete

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeTwoEven FixedInterfaceExact
open ThreeTwoEvenFirstThirdPhysicalSpurs

/-- Common sites have two rows and two terminal sites. -/
def commonSite (k : ℕ) (z : Site) : Prop :=
  (z.2 = den k ∧ z.1 = 1) ∨
  (den k + 1 ≤ z.2 ∧ z.2 ≤ den k + 2 ∧ 1 ≤ z.1 ∧ z.1 ≤ den k + 2) ∨
  (z.2 = den k + 3 ∧ z.1 = den k + 2)

theorem shared_endpoints (k : ℕ) (e : Site × Site)
    (he : e ∈ sharedEdges (cells k 0) (cells k 2)) :
    commonSite k e.1 ∧ commonSite k e.2 := by
  have h0 := AltItem5.mem_of_boundaryEdge (oddTile (oddRun k))
    ((evenP (exitWord k)).getD 0 0) e he.1
  have h2 := AltItem5.mem_of_boundaryEdge (oddTile (oddRun k))
    ((evenP (exitWord k)).getD 2 0) (e.2, e.1) he.2
  exact ⟨(ThreeTwoEvenFirstThirdSharedSites.first_third_shared_site_iff k e.1).1 ⟨h0.1, h2.2⟩,
    (ThreeTwoEvenFirstThirdSharedSites.first_third_shared_site_iff k e.2).1 ⟨h0.2, h2.1⟩⟩

theorem common_cell (k : ℕ) (x : ℤ) (hx : 1 ≤ x ∧ x ≤ den k + 1) :
    ((x, den k + 1) : Site) ∈ cells k 0 ∧ ((x, den k + 1) : Site) ∈ cells k 2 := by
  apply (ThreeTwoEvenFirstThirdSharedCells.first_third_shared_cell_iff k (x, den k + 1)).2
  simpa using hx

/-- An eastward shared edge cannot touch a cell common to both copies. -/
theorem east_forbidden (P Q : CellTile) (x y : ℤ)
    (he : (((x, y) : Site), ((x + 1, y) : Site)) ∈ sharedEdges P Q) :
    (¬ (((x, y) : Site) ∈ P ∧ ((x, y) : Site) ∈ Q)) ∧
    (¬ (((x, y - 1) : Site) ∈ P ∧ ((x, y - 1) : Site) ∈ Q)) := by
  have hp := (SubCriteria.east_mem_boundaryEdges_iff P (x, y)).1 (by
    simpa [gOne, Prod.mk_add_mk] using he.1)
  have hq := (WalkCover.west_mem_boundaryEdges_iff Q (x + 1, y)).1 (by
    simpa [gOne, Prod.mk_sub_mk] using he.2)
  simp [gI, gOne, Prod.mk_sub_mk] at hp hq
  constructor
  · intro h
    exact hq.2 h.2
  · intro h
    exact hp.2 h.1

/-- A northward shared edge cannot touch a cell common to both copies. -/
theorem north_forbidden (P Q : CellTile) (x y : ℤ)
    (he : (((x, y) : Site), ((x, y + 1) : Site)) ∈ sharedEdges P Q) :
    (¬ (((x, y) : Site) ∈ P ∧ ((x, y) : Site) ∈ Q)) ∧
    (¬ (((x - 1, y) : Site) ∈ P ∧ ((x - 1, y) : Site) ∈ Q)) := by
  have hp := (SubCriteria.north_mem_boundaryEdges_iff P (x, y)).1 (by
    simpa [gI, Prod.mk_add_mk] using he.1)
  have hq := (WalkCover.south_mem_boundaryEdges_iff Q (x, y + 1)).1 (by
    simpa [gI, Prod.mk_sub_mk] using he.2)
  simp [gI, gOne, Prod.mk_sub_mk] at hp hq
  constructor
  · intro h
    exact hp.2 h.1
  · intro h
    exact hq.2 h.2

/-- The only P[0]-directed physical shared edges are the two downward spurs. -/
theorem physical_shared_iff (k : ℕ) (e : Site × Site) :
    e ∈ sharedEdges (cells k 0) (cells k 2) ↔ e = lowerEdge k ∨ e = upperEdge k := by
  constructor
  · intro he
    obtain ⟨⟨x, y⟩, ⟨x', y'⟩⟩ := e
    have hd : 4 ≤ den k := by dsimp [den, halfDen]; omega
    have hcoord : den k + 2 - 1 = den k + 1 := by omega
    have hp := shared_endpoints k ((x, y), (x', y')) he
    change ((y = den k ∧ x = 1) ∨
      (den k + 1 ≤ y ∧ y ≤ den k + 2 ∧ 1 ≤ x ∧ x ≤ den k + 2) ∨
      (y = den k + 3 ∧ x = den k + 2)) ∧
      ((y' = den k ∧ x' = 1) ∨
      (den k + 1 ≤ y' ∧ y' ≤ den k + 2 ∧ 1 ≤ x' ∧ x' ≤ den k + 2) ∨
      (y' = den k + 3 ∧ x' = den k + 2)) at hp
    have hout := boundary_out (cells k 0) (x, y) (x', y') he.1
    rcases hout with ⟨hdir, _, _⟩ | ⟨hdir, hcell, _⟩ | ⟨hdir, _, _⟩ | ⟨hdir, _, _⟩
    · simp only [gOne, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at hdir
      rcases hdir with ⟨hxdir, hydir⟩
      subst x'
      subst y'
      have hx : 1 ≤ x ∧ x ≤ den k + 1 := by omega
      have hy : y = den k + 1 ∨ y = den k + 2 := by omega
      have hf := east_forbidden (cells k 0) (cells k 2) x y he
      rcases hy with rfl | rfl
      · exact (hf.1 (common_cell k x hx)).elim
      · apply False.elim
        apply hf.2
        simpa only [hcoord] using common_cell k x hx
    · simp only [gI, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at hdir
      rcases hdir with ⟨hxdir, hydir⟩
      subst x'
      subst y'
      have hf := north_forbidden (cells k 0) (cells k 2) x y he
      by_cases hy : y = den k + 1
      · by_cases hx : x ≤ den k + 1
        · have hb : 1 ≤ x ∧ x ≤ den k + 1 := by omega
          apply False.elim
          apply hf.1
          simpa only [hy] using common_cell k x hb
        · have hb : 1 ≤ x - 1 ∧ x - 1 ≤ den k + 1 := by omega
          apply False.elim
          apply hf.2
          simpa only [hy] using common_cell k (x - 1) hb
      · have hc : (x = 1 ∧ y = den k) ∨ (x = den k + 2 ∧ y = den k + 2) := by omega
        simp only [gOne, Prod.mk_sub_mk, sub_zero] at hcell
        rcases hc with ⟨hx, hy'⟩ | ⟨hx, hy'⟩
        · have hn := (lower_incident_cells k).2.1
          apply False.elim
          apply hn
          simpa [hx, hy'] using hcell
        · have hn := (upper_incident_cells k).2.1
          have hx' : x - 1 = den k + 1 := by omega
          apply False.elim
          apply hn
          simpa only [hx', hy'] using hcell
    · simp only [gOne, Prod.mk_sub_mk, Prod.mk.injEq, sub_zero] at hdir
      rcases hdir with ⟨hxdir, hydir⟩
      subst x'
      subst y'
      have hx : 1 ≤ x - 1 ∧ x - 1 ≤ den k + 1 := by omega
      have hy : y = den k + 1 ∨ y = den k + 2 := by omega
      have hrev : (((x - 1, y) : Site), ((x - 1 + 1, y) : Site)) ∈
          sharedEdges (cells k 2) (cells k 0) := by
        simpa only [sub_add_cancel, sharedEdges, Set.mem_setOf_eq, and_comm] using he
      have hf := east_forbidden (cells k 2) (cells k 0) (x - 1) y hrev
      rcases hy with rfl | rfl
      · have hc := common_cell k (x - 1) hx
        exact (hf.1 ⟨hc.2, hc.1⟩).elim
      · have hc := common_cell k (x - 1) hx
        apply False.elim
        apply hf.2
        simpa only [hcoord] using And.intro hc.2 hc.1
    · simp only [gI, Prod.mk_sub_mk, Prod.mk.injEq, sub_zero] at hdir
      rcases hdir with ⟨hxdir, hydir⟩
      subst x'
      subst y'
      by_cases hy : y = den k + 2
      · have hrev : (((x, y - 1) : Site), ((x, y - 1 + 1) : Site)) ∈
            sharedEdges (cells k 2) (cells k 0) := by
          simpa only [sub_add_cancel, sharedEdges, Set.mem_setOf_eq, and_comm] using he
        have hf := north_forbidden (cells k 2) (cells k 0) x (y - 1) hrev
        by_cases hx : x = 1
        · have hc := common_cell k x (by omega)
          apply False.elim
          apply hf.1
          simpa only [hy, hcoord] using And.intro hc.2 hc.1
        · have hc := common_cell k (x - 1) (by omega)
          apply False.elim
          apply hf.2
          simpa only [hy, hcoord] using And.intro hc.2 hc.1
      · have hc : (x = 1 ∧ y = den k + 1) ∨
            (x = den k + 2 ∧ y = den k + 3) := by omega
        rcases hc with ⟨hx, hy'⟩ | ⟨hx, hy'⟩
        · left
          simp [lowerEdge, hx, hy']
        · right
          have hz : den k + 3 - 1 = den k + 2 := by omega
          simp [upperEdge, hx, hy', hz]
  · rintro (rfl | rfl)
    · exact lower_shared k
    · exact upper_shared k

/-- The reverse-directed interface has exactly the same edges with endpoints exchanged. -/
theorem reverse_physical_shared_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 2) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 0)) ↔
    (e.2, e.1) = lowerEdge k ∨ (e.2, e.1) = upperEdge k := by
  simpa only [sharedEdges, Set.mem_setOf_eq, Prod.mk.eta, and_comm] using
    physical_shared_iff k (e.2, e.1)

end FLatticePaper.Tiles.ThreeTwoEvenFirstThirdPhysicalComplete
