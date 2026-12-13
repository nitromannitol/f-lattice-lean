import FLatticePaper.Tiles.LiteralOneOne.SolFixedInterfaceSideContainment
import FLatticePaper.Tiles.OverlapSides
import FLatticePaper.Tiles.StandardSimple
import FLatticePaper.Tiles.FourWalks
import FLatticePaper.Tiles.WalkDecomp

namespace FLatticePaper.Tiles.Terra1PlacedCanonicalTop

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks FourWalks

/-- The half-turned forward side contains every physical boundary edge with both endpoints on it. -/
theorem edge_mem_half_side (T : CellTile) (c : GInt) (w : F2Word)
    (hsteps : ∀ s ∈ w, s = .one ∨ s = .i)
    (hboundary : ∀ e ∈ edgesFrom c (w.map Unit4.neg), e ∈ T.boundaryEdges)
    {x y : GInt} (he : (x,y) ∈ T.boundaryEdges)
    (hx : x ∈ F2Word.walk c (w.map Unit4.neg))
    (hy : y ∈ F2Word.walk c (w.map Unit4.neg)) :
    (x,y) ∈ edgesFrom c (w.map Unit4.neg) := by
  rw [WalkDecomp.walk_neg, List.mem_map] at hx hy
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  have lift (p q : GInt) (h : (p,q) ∈ edgesFrom 0 w) :
      (c-p,c-q) ∈ edgesFrom c (w.map Unit4.neg) := by
    have hmap : edgesFrom c (w.map Unit4.neg) = (edgesFrom 0 w).map (halfE c) := by
      simpa only [sub_zero] using (edgesFrom_neg_half c w 0)
    rw [hmap, List.mem_map]
    exact ⟨(p,q), h, rfl⟩
  have hrev := SolFixedInterfaceSideContainment.reverse_not_boundary T _ _ he
  rcases boundary_out T _ _ he with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
  · have hs : p = q + gOne := by
      simp only [gOne, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢
      omega
    exact (hrev (hboundary _ (lift q p
      (MonotoneSharedEdge.of_positive_step 0 w hsteps hq hp (Or.inl hs))))).elim
  · have hs : p = q + gI := by
      simp only [gI, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢
      omega
    exact (hrev (hboundary _ (lift q p
      (MonotoneSharedEdge.of_positive_step 0 w hsteps hq hp (Or.inr hs))))).elim
  · have hs : q = p + gOne := by
      simp only [gOne, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢
      omega
    exact lift p q (MonotoneSharedEdge.of_positive_step 0 w hsteps hp hq (Or.inl hs))
  · have hs : q = p + gI := by
      simp only [gI, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢
      omega
    exact lift p q (MonotoneSharedEdge.of_positive_step 0 w hsteps hp hq (Or.inr hs))

/-- The third boundary block begins at the translated bottom-plus-right sum. -/
theorem placed_top_boundary (T : CellTile) (a : GInt) (b r : F2Word)
    (hword : IsBoundaryWordAt T 0 (boundaryWordOf b r)) :
    ∀ e ∈ edgesFrom (a + F2Word.sum b + F2Word.sum r) (b.map Unit4.neg),
      e ∈ CellTile.boundaryEdges (shift T a) := by
  have hfrom := ((isBoundaryWordAt_iff T 0 (boundaryWordOf b r)).mp hword).2
  have hplaced : IsBoundaryFrom (shift T a) a (boundaryWordOf b r) := by
    simpa only [shift, zero_add] using isBoundaryFrom_translate T 0 a (boundaryWordOf b r) hfrom
  intro e he
  rw [← hplaced.2.2, List.mem_toFinset]
  have hword' : boundaryWordOf b r = b ++ (r ++ (b.map Unit4.neg ++ r.map Unit4.neg)) := by
    simp [boundaryWordOf, WalkDecomp.hat_rev_eq, List.append_assoc]
  rw [hword', edgesFrom_append, List.mem_append, edgesFrom_append, List.mem_append,
    edgesFrom_append, List.mem_append]
  exact Or.inr (Or.inr (Or.inl he))

/-- A placed odd tile's actual top path contains the directed boundary edge. -/
theorem odd_top_edge (u : Word) (a : GInt) {x y : GInt}
    (he : (x,y) ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile u)) a))
    (hx : x ∈ F2Word.walk (a + F2Word.sum (oddBottom u) + F2Word.sum (oddRight u))
      ((oddBottom u).map Unit4.neg))
    (hy : y ∈ F2Word.walk (a + F2Word.sum (oddBottom u) + F2Word.sum (oddRight u))
      ((oddBottom u).map Unit4.neg)) :
    (x,y) ∈ edgesFrom (a + F2Word.sum (oddBottom u) + F2Word.sum (oddRight u))
      ((oddBottom u).map Unit4.neg) :=
  edge_mem_half_side _ _ _ (StandardSimple.oddBottom_letters u)
    (placed_top_boundary _ a _ _ (OverlapSides.boundary_odd u)) he hx hy

/-- A placed even tile's actual top path contains the directed boundary edge. -/
theorem even_top_edge (v : Word) (a : GInt) {x y : GInt}
    (he : (x,y) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile v)) a))
    (hx : x ∈ F2Word.walk (a + F2Word.sum (evenBottom v) + F2Word.sum (evenRight v))
      ((evenBottom v).map Unit4.neg))
    (hy : y ∈ F2Word.walk (a + F2Word.sum (evenBottom v) + F2Word.sum (evenRight v))
      ((evenBottom v).map Unit4.neg)) :
    (x,y) ∈ edgesFrom (a + F2Word.sum (evenBottom v) + F2Word.sum (evenRight v))
      ((evenBottom v).map Unit4.neg) :=
  edge_mem_half_side _ _ _ (StandardSimple.evenBottom_letters v)
    (placed_top_boundary _ a _ _ (OverlapSides.boundary_even v)) he hx hy

#print axioms edge_mem_half_side
#print axioms placed_top_boundary
#print axioms odd_top_edge
#print axioms even_top_edge

end FLatticePaper.Tiles.Terra1PlacedCanonicalTop
