import FLatticePaper.Tiles.LiteralOneOne.Terra1PhaseZeroEvenTop

namespace FLatticePaper.Tiles.Terra1PhaseZeroLiteral

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks SiteStrings SiteInduction SurgicalWeak
open ChildGlue ClosedPathAssembly MixedPieces MixedCompatEdges Terra1PhaseZeroEvenTop

def node : Word := [Digit.one, Digit.one]
def parent : Word := [Digit.one]
def p : Site := (oddP node).getD 1 0
def q : Site := (oddQ node).getD 0 0

theorem literal_guards : phase node = 0 ∧ ¬ IsBase node.dropLast ∧
    regsAt node = (some parent, some parent) := by
  refine ⟨by decide, ?_, by decide⟩
  simp [node, IsBase]

def oddEdges : List (Site × Site) :=
  edgesFrom p (boundaryWordOf (oddBottom parent) (oddRight parent))
def evenEdges : List (Site × Site) :=
  edgesFrom q (boundaryWordOf (evenBottom parent) (evenRight parent))
def sharedEdges : List (Site × Site) :=
  oddEdges.filter (fun e => decide ((e.2,e.1) ∈ evenEdges))
def sharedVertices : List Site :=
  sharedEdges.flatMap (fun e => [e.1,e.2])
def badVertices : List Site :=
  sharedVertices.filter (fun z => decide (z - (oddP node).getD 1 0 ∉ evenTile parent))

/-- Boundary membership is exactly membership in the translated boundary word. -/
theorem placed_edges_iff (T : CellTile) (a : Site) (b r : F2Word)
    (hword : IsBoundaryWordAt T 0 (boundaryWordOf b r)) (e : Site × Site) :
    e ∈ CellTile.boundaryEdges (shift T a) ↔ e ∈ edgesFrom a (boundaryWordOf b r) := by
  have hfrom := ((isBoundaryWordAt_iff T 0 (boundaryWordOf b r)).mp hword).2
  have hplaced : IsBoundaryFrom (shift T a) a (boundaryWordOf b r) := by
    simpa only [shift, zero_add] using isBoundaryFrom_translate T 0 a (boundaryWordOf b r) hfrom
  rw [← hplaced.2.2, List.mem_toFinset]

/-- The executable list has exactly the physically shared vertices. -/
theorem shared_vertices_iff (z : Site) :
    z ∈ sharedVertices ↔ z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile parent)) p) (shift (cellTileOf (evenTile parent)) q) := by
  have ho := placed_edges_iff _ p _ _ (OverlapSides.boundary_odd parent)
  have he := placed_edges_iff _ q _ _ (OverlapSides.boundary_even parent)
  change z ∈ sharedVertices ↔
    ∃ e ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile parent)) p),
      (e.2,e.1) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile parent)) q) ∧ (z=e.1 ∨ z=e.2)
  simp only [sharedVertices, List.mem_flatMap, sharedEdges, List.mem_filter, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  simp only [ho, he, oddEdges, evenEdges]
  constructor
  · rintro ⟨e, ⟨hodd, heven⟩, hpoint⟩
    exact ⟨e, hodd, heven, hpoint⟩
  · rintro ⟨e, hodd, heven, hpoint⟩
    exact ⟨e, ⟨hodd, heven⟩, hpoint⟩

theorem bad_vertices_iff (z : Site) :
    z ∈ badVertices ↔ z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile parent)) p) (shift (cellTileOf (evenTile parent)) q) ∧
      ¬ ExtraEvenSite node parent z := by
  simp only [badVertices, List.mem_filter, decide_eq_true_eq, shared_vertices_iff, ExtraEvenSite]

/-- Every actual shared vertex satisfies the translated-even premise. -/
theorem literal_all_shared :
    ∀ z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile parent)) p) (shift (cellTileOf (evenTile parent)) q),
      ExtraEvenSite node parent z := by
  have hnil : badVertices = [] := by decide +kernel
  intro z hz
  by_contra h
  have hb := (bad_vertices_iff z).2 ⟨hz,h⟩
  simp [hnil] at hb

/-- One literal physical shared endpoint and its translated-even membership. -/
theorem literal_witness :
    ((-3,10) : Site) ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile parent)) p) (shift (cellTileOf (evenTile parent)) q) ∧
      ExtraEvenSite node parent (-3,10) := by
  have hw : ((-3,10) : Site) ∈ sharedVertices := by decide +kernel
  have hz := (shared_vertices_iff ((-3,10) : Site)).1 hw
  exact ⟨hz, literal_all_shared _ hz⟩

/-- The exact P[1] and Q[0] physical placements for this literal. -/
theorem literal_placements : p = (-4,10) ∧ q = (0,0) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- An exact typed use with the original physical copies and their indexed placements. -/
theorem literal_all_exact (z : Site)
    (hz : z ∈ AltItem5.sharedVerts
      (shift (cellTileOf (oddTile [Digit.one])) ((oddP [Digit.one,Digit.one]).getD 1 0))
      (shift (cellTileOf (evenTile [Digit.one])) ((oddQ [Digit.one,Digit.one]).getD 0 0))) :
    z - (oddP [Digit.one,Digit.one]).getD 1 0 ∈ evenTile [Digit.one] :=
  literal_all_shared z hz

#print axioms literal_guards
#print axioms placed_edges_iff
#print axioms shared_vertices_iff
#print axioms bad_vertices_iff
#print axioms literal_all_shared
#print axioms literal_witness
#print axioms literal_placements
#print axioms literal_all_exact

end FLatticePaper.Tiles.Terra1PhaseZeroLiteral
