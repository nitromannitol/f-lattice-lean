import FLatticePaper.Tiles.MarksIn
import FLatticePaper.Tiles.StandardAll
import FLatticePaper.Tiles.StandardCornerCells
import FLatticePaper.Tiles.ReflectedCoverConverse
import FLatticePaper.Tiles.SurgicalPartial

/-! # The standard parent as a partial tile -/

namespace FLatticePaper.Tiles.StandardParentPartialGeometry

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SiteStrings FLatticePaper.Tiles.SiteInduction

/-- A standard site set is recovered as the vertices of its cells. -/
theorem vertices_cellTileOf_of_hcc (T : Finset Site) (hT : HasCornerCell T) :
    (cellTileOf T).vertices = T := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hc).2 hx
  · intro hx
    obtain ⟨c, hxc, hc⟩ := hT x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨c, ?_, hxc⟩
    exact Finset.mem_filter.mpr ⟨hc c (by simp [cellCorners]), hc⟩

/-- The literal list minimum of a normalized, nonempty site set is the origin. -/
theorem lowerLeftList_of_normalised (T : Finset Site) (hT : IsNormalised T) :
    lowerLeftList T.toList = some 0 := by
  have hn : T.toList ≠ [] := by
    intro h
    have h0 : (0 : Site) ∈ T.toList := by simpa using hT.1
    rw [h] at h0
    simp at h0
  cases h : lowerLeftList T.toList with
  | none =>
      cases hlist : T.toList with
      | nil => exact False.elim (hn hlist)
      | cons a as => simp [hlist, lowerLeftList] at h
  | some c =>
      have hc := lowerLeftList_isLowerLeft T.toList c h
      have hcT : c ∈ T := by simpa using hc.1
      have hz : (0 : Site) ∈ {x | x ∈ T.toList} := by simpa using hT.1
      have hc0 := hc.2 0 hz
      have h0c := hT.2 c hcT
      have ec : c = 0 := by
        unfold lowerLexLe at hc0
        unfold Standard.lexLE at h0c
        apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero] at * <;> omega
      exact congrArg some ec

/-- The two basic anchored sides of every odd standard tile lie in it. -/
theorem odd_forward_and_reverse_vertical (w : Word) :
    (∀ x ∈ placedSites (sideString (hWordOf w false) (vWordOf w false) 0 .hPlus),
      x ∈ oddTile w) ∧
    (∀ x ∈ placedSites (sideString (hWordOf w false) (vWordOf w false) 0 .vMinus),
      x ∈ oddTile w) := by
  constructor
  · intro x hx
    apply MarksIn.marksOdd_sub w
    apply SiteHullOdd.mem_marksOdd_of_sh w x
    exact (StdPseudoAnchoredSets.placed_hStringAt_iff _ x).1 hx
  · intro x hx
    apply MarksIn.marksOdd_sub w
    apply SiteHullOdd.mem_marksOdd_of_sv w x
    have hm := (StdPseudoAnchoredSets.placed_vRevStringAt_iff (vWordOf w false).reverse x).1 hx
    obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
    have hx1 : z.1 - 1 = x.1 := by simpa using congrArg Prod.fst he
    have hx2 : z.2 - 1 = x.2 := by simpa using congrArg Prod.snd he
    have eq : (x.1 + 1, x.2 + 1) = z := by
      apply Prod.ext <;> omega
    rw [eq]
    exact hz

/-- The two basic anchored sides of every even standard tile lie in it. -/
theorem even_forward_and_reverse_vertical (w : Word) :
    (∀ x ∈ placedSites (sideString (hWordOf w true) (vWordOf w true) 0 .hPlus),
      x ∈ evenTile w) ∧
    (∀ x ∈ placedSites (sideString (hWordOf w true) (vWordOf w true) 0 .vMinus),
      x ∈ evenTile w) := by
  constructor
  · intro x hx
    apply MarksIn.marksEven_sub w
    apply SiteHullEven.mem_marksEven_of_sh w x
    exact (StdPseudoAnchoredSets.placed_hStringAt_iff _ x).1 hx
  · intro x hx
    apply MarksIn.marksEven_sub w
    apply SiteHullEven.mem_marksEven_of_sv w x
    have hm := (StdPseudoAnchoredSets.placed_vRevStringAt_iff (vWordOf w true).reverse x).1 hx
    obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
    have hx1 : z.1 - 1 = x.1 := by simpa using congrArg Prod.fst he
    have hx2 : z.2 - 1 = x.2 := by simpa using congrArg Prod.snd he
    have eq : (x.1 + 1, x.2 + 1) = z := by
      apply Prod.ext <;> omega
    rw [eq]
    exact hz

/-- Every E07 anchored side of an odd standard tile lies in the tile. -/
theorem odd_side_inside (w : Word) (s : Side) :
    ∀ x ∈ placedSites (sideString (hWordOf w false) (vWordOf w false) 0 s), x ∈ oddTile w := by
  intro x hx
  cases s with
  | hPlus => exact (odd_forward_and_reverse_vertical w).1 x hx
  | vMinus => exact (odd_forward_and_reverse_vertical w).2 x hx
  | hMinus =>
      have hy := (ReflectedCoverConverse.hRev_halfTurn_odd w x).1 hx
      have hm := (odd_forward_and_reverse_vertical w).1 _ hy
      have ht := MarksIn.halfTurn_oddTile w _ hm
      simpa [SiteStrings.halfTurn, sub_sub_cancel] using ht
  | vPlus =>
      have hy := (ReflectedCoverConverse.vFwd_halfTurn_odd w x).1 hx
      have hm := (odd_forward_and_reverse_vertical w).2 _ hy
      have ht := MarksIn.halfTurn_oddTile w _ hm
      simpa [SiteStrings.halfTurn, sub_sub_cancel] using ht

/-- Every E07 anchored side of an even standard tile lies in the tile. -/
theorem even_side_inside (w : Word) (s : Side) :
    ∀ x ∈ placedSites (sideString (hWordOf w true) (vWordOf w true) 0 s), x ∈ evenTile w := by
  intro x hx
  cases s with
  | hPlus => exact (even_forward_and_reverse_vertical w).1 x hx
  | vMinus => exact (even_forward_and_reverse_vertical w).2 x hx
  | hMinus =>
      have hy := (ReflectedCoverConverse.hRev_halfTurn_even w x).1 hx
      have hm := (even_forward_and_reverse_vertical w).1 _ hy
      have ht := MarksIn.halfTurn_evenTile w _ hm
      simpa [SiteStrings.halfTurn, sub_sub_cancel] using ht
  | vPlus =>
      have hy := (ReflectedCoverConverse.vFwd_halfTurn_even w x).1 hx
      have hm := (even_forward_and_reverse_vertical w).2 _ hy
      have ht := MarksIn.halfTurn_evenTile w _ hm
      simpa [SiteStrings.halfTurn, sub_sub_cancel] using ht

/-- A normalized simple standard site set is its own partial tile on each side. -/
theorem self_partial_of_sides (T : Finset Site) (wh wv : BinaryWord)
    (hcc : HasCornerCell T) (hn : IsNormalised T) (hsimple : IsSimpleTile (cellTileOf T))
    (hsides : ∀ s : Side, ∀ x ∈ placedSites (sideString wh wv 0 s), x ∈ T) (s : Side) :
    IsPartialTile (cellTileOf T) (cellTileOf T) wh wv s := by
  have hv : (cellTileOf T).vertices = T := vertices_cellTileOf_of_hcc T hcc
  have hl : lowerLeftList (cellTileOf T).vertices.toList = some 0 := by
    rw [hv]
    exact lowerLeftList_of_normalised T hn
  refine ⟨hsimple, ?_⟩
  intro x hx
  have hx' : x ∈ placedSites (sideString wh wv 0 s) := by
    simpa only [sidePlaced, hl] using hx
  have hm : x ∈ (cellTileOf T).vertices := by
    rw [hv]
    exact hsides s x hx'
  exact ⟨hm, hm⟩

/-- The full odd standard parent is a partial tile on every anchored side. -/
theorem odd_standard_parent_partial (w : Word) (s : Side) :
    IsPartialTile (cellTileOf (oddTile w)) (cellTileOf (oddTile w))
      (hWordOf w false) (vWordOf w false) s :=
  self_partial_of_sides (oddTile w) (hWordOf w false) (vWordOf w false)
    (oddTile_hcc w) (standard_tiles_normalised w).1 (StandardAll.simpleOdd_all w)
    (odd_side_inside w) s

/-- The full even standard parent is a partial tile on every anchored side. -/
theorem even_standard_parent_partial (w : Word) (s : Side) :
    IsPartialTile (cellTileOf (evenTile w)) (cellTileOf (evenTile w))
      (hWordOf w true) (vWordOf w true) s :=
  self_partial_of_sides (evenTile w) (hWordOf w true) (vWordOf w true)
    (evenTile_hcc w) (standard_tiles_normalised w).2 (StandardAll.simpleEven_all w)
    (even_side_inside w) s

/-- The full odd standard parent is also its own boundary tile. -/
theorem odd_standard_parent_boundary (w : Word) :
    IsBoundaryTile (cellTileOf (oddTile w)) (cellTileOf (oddTile w))
      (hWordOf w false) (vWordOf w false) := by
  refine ⟨StandardAll.simpleOdd_all w, ?_⟩
  intro s
  exact (odd_standard_parent_partial w s).2

/-- The full even standard parent is also its own boundary tile. -/
theorem even_standard_parent_boundary (w : Word) :
    IsBoundaryTile (cellTileOf (evenTile w)) (cellTileOf (evenTile w))
      (hWordOf w true) (vWordOf w true) := by
  refine ⟨StandardAll.simpleEven_all w, ?_⟩
  intro s
  exact (even_standard_parent_partial w s).2

/-- The odd parent has the actual site set, literal origin anchor, and all four partial sides. -/
theorem odd_standard_parent_geometry (w : Word) :
    (cellTileOf (oddTile w)).vertices = oddTile w ∧
    lowerLeftList (cellTileOf (oddTile w)).vertices.toList = some 0 ∧
    ∀ s : Side, IsPartialTile (cellTileOf (oddTile w)) (cellTileOf (oddTile w))
      (hWordOf w false) (vWordOf w false) s := by
  have hv := vertices_cellTileOf_of_hcc (oddTile w) (oddTile_hcc w)
  refine ⟨hv, ?_, odd_standard_parent_partial w⟩
  rw [hv]
  exact lowerLeftList_of_normalised (oddTile w) (standard_tiles_normalised w).1

/-- The even parent has the actual site set, literal origin anchor, and all four partial sides. -/
theorem even_standard_parent_geometry (w : Word) :
    (cellTileOf (evenTile w)).vertices = evenTile w ∧
    lowerLeftList (cellTileOf (evenTile w)).vertices.toList = some 0 ∧
    ∀ s : Side, IsPartialTile (cellTileOf (evenTile w)) (cellTileOf (evenTile w))
      (hWordOf w true) (vWordOf w true) s := by
  have hv := vertices_cellTileOf_of_hcc (evenTile w) (evenTile_hcc w)
  refine ⟨hv, ?_, even_standard_parent_partial w⟩
  rw [hv]
  exact lowerLeftList_of_normalised (evenTile w) (standard_tiles_normalised w).2

end FLatticePaper.Tiles.StandardParentPartialGeometry
