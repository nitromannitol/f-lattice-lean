import FLatticePaper.Tiles.BaseCaseAlmostTiling
import FLatticePaper.Tiles.BoundaryWalks
import FLatticePaper.Tiles.TilingGreen
import FLatticePaper.Tiles.StandardTiles

/-! A quarter turn and translation preserve exterior cell realizations. -/

namespace FLatticePaper.Tiles.SimpleCellMotion

open FLatticePaper.Farey
open BoundaryTransport BoundaryWalks

private theorem bottom_edge {T : CellTile} (ht : T.Nonempty) :
    ∃ p, IsLowerLeft T p ∧ (p, p + gOne) ∈ T.boundaryEdges := by
  obtain ⟨b, hb, hmin⟩ := T.exists_min_image Prod.snd ht
  obtain ⟨p, hp, hleft⟩ := (T.filter fun c => c.2 = b.2).exists_min_image Prod.fst
    ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
  obtain ⟨hpT, hrow⟩ := Finset.mem_filter.mp hp
  have hy (c : GInt) (hc : c ∈ T) : p.2 ≤ c.2 := hrow ▸ hmin c hc
  refine ⟨p, ⟨Finset.mem_biUnion.mpr ⟨p, hpT, by simp [cellCorners]⟩, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨q, hq, hqz⟩ := Finset.mem_biUnion.mp hz
    have hqz' : q.1 ≤ z.1 ∧ q.2 ≤ z.2 := by
      simp only [cellCorners, Finset.mem_insert, Finset.mem_singleton] at hqz
      rcases hqz with rfl | rfl | rfl | rfl <;> simp [gOne, gI]
    refine ⟨(hy q hq).trans hqz'.2, fun he => ?_⟩
    have hr : q.2 = b.2 := by have := hy q hq; omega
    exact (hleft q (Finset.mem_filter.mpr ⟨hq, hr⟩)).trans hqz'.1
  · apply (mem_cellBoundary_iff T _).mpr
    refine ⟨p, hpT, 0, rfl, fun hn => ?_⟩
    have hbad := hy (cellOther p 0) hn
    simp [cellOther, gI] at hbad

private theorem split_at_edge {c : GInt} {w : F2Word} {e : GInt × GInt}
    (he : e ∈ edgesFrom c w) : ∃ u v, w = u ++ v ∧ e.1 = c + F2Word.sum u := by
  induction w generalizing c with
  | nil => simp [edgesFrom] at he
  | cons a w ih =>
    rcases List.mem_cons.mp he with he | he
    · exact ⟨[], a :: w, rfl, by simp [he, F2Word.sum]⟩
    · obtain ⟨u, v, rfl, h⟩ := ih he
      exact ⟨a :: u, v, rfl, by rw [h, F2Word.sum_cons, add_assoc]⟩

private theorem recut {T : CellTile} {c : GInt} {w : F2Word} (hT : T.Nonempty)
    (hb : IsBoundaryFrom T c w) (hn : ((edgesFrom c w).map Prod.fst).Nodup)
    (hconn : EdgeConnected T) : IsSimpleTile T := by
  obtain ⟨p, hp, he⟩ := bottom_edge hT
  have he' : (p, p + gOne) ∈ edgesFrom c w := List.mem_toFinset.mp (hb.2.2.symm ▸ he)
  obtain ⟨u, v, rfl, hstart⟩ := split_at_edge he'
  change p = c + F2Word.sum u at hstart
  have hback : p + F2Word.sum v = c := by
    rw [hstart, add_assoc, ← F2Word.sum_append, hb.1, add_zero]
  have hperm : (edgesFrom c (u ++ v)).Perm (edgesFrom p (v ++ u)) := by
    rw [edgesFrom_append, edgesFrom_append, hback, ← hstart]
    exact List.perm_append_comm
  have hs : F2Word.sum (v ++ u) = 0 := by
    rw [F2Word.sum_append, add_comm, ← F2Word.sum_append]
    exact hb.1
  refine ⟨⟨p, v ++ u, (isBoundaryWordAt_iff T p _).mpr ⟨hp, hs, hperm.nodup_iff.mp hb.2.1, ?_⟩,
    ?_⟩, hconn⟩
  · rw [← List.toFinset_eq_of_perm _ _ hperm, hb.2.2]
  · rw [walk_dropLast]
    exact (hperm.map Prod.fst).nodup_iff.mp hn

private theorem connected_image {f : GInt → GInt} {T : CellTile}
    (h : EdgeConnected T) (hf : ∀ a b, CellAdj a b → CellAdj (f a) (f b)) : EdgeConnected (T.image f) := by
  have transport {a b : GInt}
      (hab : Relation.ReflTransGen (fun x y => x ∈ T ∧ y ∈ T ∧ CellAdj x y) a b) :
      Relation.ReflTransGen
        (fun x y => x ∈ T.image f ∧ y ∈ T.image f ∧ CellAdj x y) (f a) (f b) := by
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact ih.tail ⟨Finset.mem_image_of_mem f hstep.1, Finset.mem_image_of_mem f hstep.2.1,
        hf _ _ hstep.2.2⟩
  intro a ha b hb
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
  exact transport (h c hc d hd)

/-- Rotate the cells and translate their lower-left corners. -/
def place (T : CellTile) (v : GInt) : CellTile := (rotCells T).image (· + v)

/-- A rigid quarter turn and translation preserve the simple boundary and connectivity of a cell tile. -/
theorem simple (T : CellTile) (v : GInt) (h : IsSimpleTile T) : IsSimpleTile (place T v) := by
  obtain ⟨⟨c, w, hc, hn⟩, hconn⟩ := h
  obtain ⟨hl, hb⟩ := (isBoundaryWordAt_iff T c w).mp hc
  obtain ⟨d, hd, _⟩ := Finset.mem_biUnion.mp hl.1
  have hne : (place T v).Nonempty :=
    ⟨rotC d + v, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hd)⟩
  have hrot := isBoundaryFrom_rotCells T c w hb
  have hnew := isBoundaryFrom_translate (rotCells T) (rotI c) v _ hrot
  have htr : ∀ a b : GInt, CellAdj a b → CellAdj (a + v) (b + v) := by
    intro a b hab
    rcases hab with rfl | rfl | rfl | rfl
    · exact Or.inl (by abel)
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inr (Or.inr (Or.inl (by abel)))
    · exact Or.inr (Or.inr (Or.inr (by abel)))
  have hrc : ∀ a b : GInt, CellAdj a b → CellAdj (rotC a) (rotC b) := by
    intro a b hab
    rcases hab with rfl | rfl | rfl | rfl
    · apply Or.inr ∘ Or.inr ∘ Or.inl
      ext <;> simp [rotC, gOne, gI]
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      ext <;> simp [rotC, gOne, gI]
    · apply Or.inr ∘ Or.inl
      ext <;> simp [rotC, gOne, gI]
      all_goals omega
    · apply Or.inl
      ext <;> simp [rotC, gOne, gI]
  refine recut hne hnew ?_ (connected_image (connected_image hconn hrc) htr)
  rw [walk_dropLast] at hn
  rw [edgesFrom_translate, edgesFrom_rotI]
  simp only [List.map_map, Function.comp_def, transE, rotE]
  have hinj : Function.Injective (fun z : GInt => rotI z + v) :=
    fun x y hxy => rotI_injective (add_right_cancel hxy)
  simpa only [List.map_map, Function.comp_def] using hn.map hinj

private theorem corners (c v : GInt) :
    cellCorners (rotC c + v) = (cellCorners c).image (fun z => rotI z + v) := by
  have a : rotC c + v = rotI (c + gI) + v := by
    ext <;> simp [rotC, rotI, gI]
    all_goals omega
  have b : rotC c + v + gOne = rotI c + v := by
    ext <;> simp [rotC, rotI, gOne]
    all_goals omega
  have d : rotC c + v + gI = rotI (c + (gOne + gI)) + v := by
    ext <;> simp [rotC, rotI, gOne, gI] <;> omega
  have e : rotC c + v + (gOne + gI) = rotI (c + gOne) + v := by
    ext <;> simp [rotC, rotI, gOne, gI] <;> omega
  ext z
  simp only [cellCorners, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
    Finset.mem_singleton]
  rw [b, d, e, a]
  tauto

/-- The vertices move by the corresponding rigid motion on lattice sites. -/
theorem vertices (T : CellTile) (v : GInt) :
    (place T v).vertices = Standard.shift (Standard.rot T.vertices) v := by
  ext z
  simp only [place, rotCells, CellTile.vertices, Standard.shift, Standard.rot, Finset.image_image,
    Function.comp_def, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hz⟩
    rw [corners, Finset.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact ⟨p, ⟨c, hc, hp⟩, rfl⟩
  · rintro ⟨p, ⟨c, hc, hp⟩, rfl⟩
    exact ⟨rotC c + v, ⟨c, hc, rfl⟩, (corners c v).symm ▸ Finset.mem_image_of_mem _ hp⟩

end FLatticePaper.Tiles.SimpleCellMotion
