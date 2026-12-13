import FLatticePaper.Tiles.Even113TightReconstruction

/-! A literal placed-parent vertex witnesses nonemptiness of the tight candidate. -/
namespace FLatticePaper.Tiles.Even113TightNonempty
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalAltTiles SurgicalDict AlternateBoundaryIntersection Even113TightReconstruction

/-- The actual first odd-parent copy in the even [one,one,three] boundary family. -/
def pPlus : Tile := shift (stateAt [Digit.one, Digit.one, Digit.three]).tOdd (17,7)

/-- Its literal placement is the first member of the printed even parent family. -/
theorem pPlus_actual :
    (altEvenPFam [Digit.one, Digit.one, Digit.three]).getD 0 ∅ = pPlus := by
  rfl

/-- The first placed copy contains its lower-left vertex. -/
theorem placed_vertex : ((17 : ℤ), (7 : ℤ)) ∈ pPlus := by
  have hn : IsNormalised (stateAt [Digit.one, Digit.one, Digit.three]).tOdd := by
    apply ((norm_all [Digit.one, Digit.one, Digit.three]).2.1).resolve_left
    simp
  change ((17 : ℤ), (7 : ℤ)) ∈ shift (stateAt [Digit.one, Digit.one, Digit.three]).tOdd (17,7)
  rw [mem_shift]
  simpa using hn.1

/-- Membership in a listed tile implies membership in its finite tile union. -/
theorem in_tileUnion : ∀ (ts : List Tile) (T : Tile), T ∈ ts → T ⊆ tileUnion ts := by
  intro ts
  induction ts with
  | nil => simp
  | cons a ts ih =>
    intro T hT z hz
    simp only [List.mem_cons] at hT
    change z ∈ a ∪ tileUnion ts
    rcases hT with rfl | hT
    · exact Finset.mem_union_left _ hz
    · exact Finset.mem_union_right _ (ih T hT hz)

/-- The actual required even boundary contains this specific vertex. -/
theorem required_vertex : ((17 : ℤ), (7 : ℤ)) ∈ required := by
  have hP : pPlus ∈ altEvenPFam [Digit.one, Digit.one, Digit.three] := by
    change pPlus ∈ [pPlus, _]
    simp
  change ((17 : ℤ), (7 : ℤ)) ∈ tileUnion
    (altEvenPFam [Digit.one, Digit.one, Digit.three] ++ altEvenQFam [Digit.one, Digit.one, Digit.three])
  exact in_tileUnion _ pPlus (List.mem_append.mpr (Or.inl hP)) placed_vertex

/-- A vertex of any cell tile is a corner of a cell of that tile. -/
theorem nonempty_of_vertex (T : CellTile) (z : GInt) (hz : z ∈ T.vertices) : T.Nonempty := by
  change z ∈ T.biUnion cellCorners at hz
  obtain ⟨c,hc,_⟩ := Finset.mem_biUnion.mp hz
  exact ⟨c,hc⟩

/-- The exact tight cell reconstruction is nonempty. -/
theorem tight_nonempty : tight.Nonempty := by
  apply nonempty_of_vertex tight ((17 : ℤ), (7 : ℤ))
  rw [tight_vertices]
  exact required_vertex

end FLatticePaper.Tiles.Even113TightNonempty
