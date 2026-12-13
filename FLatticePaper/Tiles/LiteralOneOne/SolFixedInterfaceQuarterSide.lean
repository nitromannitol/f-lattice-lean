import FLatticePaper.Tiles.LiteralOneOne.SolFixedInterfaceSideContainment
import FLatticePaper.Tiles.VerticalRight
import FLatticePaper.Tiles.BoundaryWalks

namespace FLatticePaper.Tiles.SolFixedInterfaceQuarterSide

open FLatticePaper.Farey
open BoundaryTransport BoundaryWalks

/-- A quarter-turned canonical boundary walk contains every boundary edge with both endpoints on it. -/
theorem edge_mem_quarter_side (T : CellTile) (c : GInt) (w : F2Word)
    (hsteps : ∀ s ∈ w, s = .one ∨ s = .i)
    (hboundary : ∀ e ∈ edgesFrom c (w.map Unit4.mulI), e ∈ T.boundaryEdges)
    {a b : GInt} (he : (a, b) ∈ T.boundaryEdges)
    (ha : a ∈ F2Word.walk c (w.map Unit4.mulI))
    (hb : b ∈ F2Word.walk c (w.map Unit4.mulI)) :
    (a, b) ∈ edgesFrom c (w.map Unit4.mulI) := by
  rw [VerticalRight.walk_map_mulI_shift, List.mem_map] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  have lift (p q : GInt) (h : (p, q) ∈ edgesFrom 0 w) :
      (c + rotI p, c + rotI q) ∈ edgesFrom c (w.map Unit4.mulI) := by
    have hmap : edgesFrom c (w.map Unit4.mulI) =
        ((edgesFrom 0 w).map rotE).map (transE c) := by
      simpa only [rotI_zero, zero_add] using
        (edgesFrom_translate (rotI 0) c (w.map Unit4.mulI)).trans
          (congrArg (List.map (transE c)) (edgesFrom_rotI 0 w))
    rw [hmap, List.mem_map]
    exact ⟨rotE (p, q), List.mem_map_of_mem h, by simp [rotE, transE, add_comm]⟩
  have hrev := SolFixedInterfaceSideContainment.reverse_not_boundary T _ _ he
  rcases boundary_out T _ _ he with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
  · have hs : x = y + gI := by
      simp only [rotI, gOne, gI, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h ⊢
      omega
    exact (hrev (hboundary _ (lift y x
      (MonotoneSharedEdge.of_positive_step 0 w hsteps hy hx (Or.inr hs))))).elim
  · have hs : y = x + gOne := by
      simp only [rotI, gOne, gI, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h ⊢
      omega
    exact lift x y (MonotoneSharedEdge.of_positive_step 0 w hsteps hx hy (Or.inl hs))
  · have hs : y = x + gI := by
      simp only [rotI, gOne, gI, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] at h ⊢
      omega
    exact lift x y (MonotoneSharedEdge.of_positive_step 0 w hsteps hx hy (Or.inr hs))
  · have hs : x = y + gOne := by
      simp only [rotI, gOne, gI, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] at h ⊢
      omega
    exact (hrev (hboundary _ (lift y x
      (MonotoneSharedEdge.of_positive_step 0 w hsteps hy hx (Or.inl hs))))).elim

#print axioms edge_mem_quarter_side

end FLatticePaper.Tiles.SolFixedInterfaceQuarterSide
