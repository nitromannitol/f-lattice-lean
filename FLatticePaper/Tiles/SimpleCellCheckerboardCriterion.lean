import FLatticePaper.Tiles.BaseCaseAlmostTiling
import FLatticePaper.Tiles.BoundaryWalks
import FLatticePaper.Tiles.CheckerFree
import FLatticePaper.Tiles.TilingGreen

/-! Characterize the local vertex obstruction to simple cell boundaries. -/

namespace FLatticePaper.Tiles.SimpleCellCheckerboardCriterion

open FLatticePaper.Farey
open BoundaryWalks

private theorem edge_eq_of_start
    (es : List (GInt × GInt)) (h : (es.map Prod.fst).Nodup) :
    ∀ e f, e ∈ es → f ∈ es → e.1 = f.1 → e = f := by
  induction es with
  | nil => simp
  | cons edge rest ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro e f he hf hef
    rw [List.mem_cons] at he hf
    rcases he with hEdge | hRest
    · rcases hf with hEdge' | hRest'
      · exact hEdge.trans hEdge'.symm
      · have hm : f.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨f, hRest', rfl⟩
        have hn : edge.1 = f.1 := (congrArg Prod.fst hEdge).symm.trans hef
        rw [← hn] at hm
        exact (h.1 hm).elim
    · rcases hf with hEdge' | hRest'
      · have hm : e.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨e, hRest, rfl⟩
        have hn : e.1 = edge.1 := hef.trans (congrArg Prod.fst hEdge')
        rw [hn] at hm
        exact (h.1 hm).elim
      · exact ih h.2 e f hRest hRest' hef

private theorem unique_outgoing {T : CellTile} (h : IsSimpleTile T)
    {v a b : GInt} (ha : (v, a) ∈ T.boundaryEdges) (hb : (v, b) ∈ T.boundaryEdges) :
    a = b := by
  obtain ⟨⟨c, w, hw, hn⟩, _⟩ := h
  rw [walk_dropLast] at hn
  have hs := ((isBoundaryWordAt_iff T c w).mp hw).2.2.2
  have ha' : (v, a) ∈ edgesFrom c w := List.mem_toFinset.mp (hs.symm ▸ ha)
  have hb' : (v, b) ∈ edgesFrom c w := List.mem_toFinset.mp (hs.symm ▸ hb)
  exact congrArg Prod.snd (edge_eq_of_start _ hn _ _ ha' hb' rfl)

private theorem no_checkerboard {T : CellTile} (h : IsSimpleTile T) (v : GInt) :
    ¬ CheckerboardAt T v := by
  rintro (⟨hne, hsw, hnw, hse⟩ | ⟨hnw, hse, hne, hsw⟩)
  · have he : (v, v + gOne) ∈ T.boundaryEdges :=
      (mem_cellBoundary_iff T _).mpr ⟨v, hne, 0, rfl, hse⟩
    have hw : (v, v - gOne) ∈ T.boundaryEdges := by
      refine (mem_cellBoundary_iff T _).mpr ⟨v - gOne - gI, hsw, 2, ?_, ?_⟩
      · simp only [cellEdge]
        congr 1 <;> abel
      · simpa only [cellOther, sub_add_cancel] using hnw
    have hb := congrArg Prod.fst (unique_outgoing h he hw)
    simp [gOne] at hb
    omega
  · have hn : (v, v + gI) ∈ T.boundaryEdges := by
      refine (mem_cellBoundary_iff T _).mpr ⟨v - gOne, hnw, 1, ?_, ?_⟩
      · simp [cellEdge]
      · simpa only [cellOther, sub_add_cancel] using hne
    have hs : (v, v - gI) ∈ T.boundaryEdges := by
      refine (mem_cellBoundary_iff T _).mpr ⟨v - gI, hse, 3, ?_, ?_⟩
      · simp [cellEdge]
      · simpa only [cellOther, sub_sub, add_comm] using hsw
    have hb := congrArg Prod.snd (unique_outgoing h hn hs)
    simp [gI] at hb
    omega

/-- A connected cell tile with a boundary word is simple exactly when it has no checkerboard vertex. -/
theorem simple_iff_checkerboard_free (T : CellTile) (hconn : EdgeConnected T)
    (hw : ∃ w, IsBoundaryWord T w) :
    IsSimpleTile T ↔ ∀ v, ¬ CheckerboardAt T v := by
  constructor
  · exact no_checkerboard
  · intro hn
    obtain ⟨w, c, hcw⟩ := hw
    exact ⟨⟨c, w, hcw, walk_dropLast_nodup T c w hcw hn⟩, hconn⟩

end FLatticePaper.Tiles.SimpleCellCheckerboardCriterion
