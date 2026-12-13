import FLatticePaper.Tiles.StackedFormD

/-! # Fixed strand pairs for nonbase-predecessor mixed contacts -/

namespace FLatticePaper.Tiles.FixedNonbase

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointFamily
open ChildGlue ClosedPathAssembly ClosedPathCycle MixedOverlapStrings MixedCompatEdges MixedCompatWalks
open MixedCompatGeneral MixedStripStrands

/-- One pair of strands covers the full intersection of the placed site tiles. -/
def OnSites (u v : Word) (a b : Site) (k l : Fin 4) : Prop :=
  ∀ z : Site,
    z ∈ shiftS ((oddTile u : Finset Site) : Set Site) a →
    z ∈ shiftS ((evenTile v : Finset Site) : Set Site) b →
      z - a ∈ oddStr u k ∧ z - b ∈ evenStr v l

/-- A single opposite strand pair covers the entire placed site intersection. -/
def FixedSites (u v : Word) (a b : Site) : Prop :=
  OnSites u v a b 0 2 ∨ OnSites u v a b 2 0 ∨
    OnSites u v a b 1 3 ∨ OnSites u v a b 3 1

/-- One pair of strands covers every common boundary-edge vertex. -/
def OnVerts (u v : Word) (a b : Site) (k l : Fin 4) : Prop :=
  ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u)) a)
      (shift (cellTileOf (evenTile v)) b),
    z - a ∈ oddStr u k ∧ z - b ∈ evenStr v l

/-- A single opposite strand pair covers all common boundary-edge vertices. -/
def FixedVerts (u v : Word) (a b : Site) : Prop :=
  OnVerts u v a b 0 2 ∨ OnVerts u v a b 2 0 ∨
    OnVerts u v a b 1 3 ∨ OnVerts u v a b 3 1

private theorem base_dropLast (w : Word) (h : IsBase w) : IsBase w.dropLast := by
  rcases h with h | h | h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (Or.inl fun d hd => h d (List.dropLast_subset w hd))
  · exact Or.inr (Or.inr fun d hd => h d (List.dropLast_subset w hd))

private theorem getD_mem (l : List Site) (i : ℕ) (hi : i < l.length) : l.getD i 0 ∈ l := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem fixed_of_opposite (u v : Word) (a b : Site) (k l : Fin 4)
    (e : opposite (stringSide k) = stringSide l) (h : OnSites u v a b k l) :
    FixedSites u v a b := by
  have pairs : (k = 0 ∧ l = 2) ∨ (k = 2 ∧ l = 0) ∨
      (k = 1 ∧ l = 3) ∨ (k = 3 ∧ l = 1) := by
    revert e
    fin_cases k <;> fin_cases l <;> decide
  rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- For each indexed odd-child mixed pair, one opposite pair covers all common sites. -/
theorem odd_sites (w u v : Word) (hw : ¬ IsBase w.dropLast)
    (hr : regsAt w = (some u, some v)) (i : Fin 2) (j : Fin 4) :
    FixedSites u v ((oddP w).getD i 0) ((oddQ w).getD j 0) := by
  have hp := (WeakStepAssembly.regsAt_parents w).1 u (by rw [hr])
  have hq := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  have hu := (WeakStepPaper.regsAt_tiles w).1 u (by rw [hr])
  have hv := (WeakStepPaper.regsAt_tiles w).2.2.1 v (by rw [hr])
  have hb : ¬ IsBase w := fun h => hw (base_dropLast w h)
  rcases StackedFormD.selected_sides_or_disjoint_odd w u v hp hq i j with e | ex
  · apply fixed_of_opposite u v _ _ (chooseOdd (phase w == 1) i j).1
      (chooseOdd (phase w == 1) i j).2 e
    intro z h₁ h₂
    have m := MixedFromCells.mixedOdd_all w hb u v hu hv _
      (getD_mem _ _ (by rw [oddP_length]; exact i.isLt)) _
      (getD_mem _ _ (by rw [oddQ_length]; exact j.isLt)) z h₁ h₂
    have S := (sides w u v hw hr).1 i j z
      (by simpa only [mOdd, pieceSet, oddP_length, if_pos i.isLt] using m.1)
      (by simpa only [mOdd, pieceSet, oddP_length,
        if_neg (by omega : ¬ j.val + 2 < 2), Nat.add_sub_cancel] using m.2)
    exact ⟨StackedFormD.strand_odd StackedFormD.verticalStrands u _ _ S.1,
      StackedFormD.strand_even StackedFormD.verticalStrands v _ _ (e ▸ S.2)⟩
  · left
    intro z h₁ h₂
    exact (ex z (by simpa only [dOdd, pieceSet, oddP_length, if_pos i.isLt] using h₁)
      (by simpa only [dOdd, pieceSet, oddP_length,
        if_neg (by omega : ¬ j.val + 2 < 2), Nat.add_sub_cancel] using h₂)).elim

/-- For each indexed even-child mixed pair, one opposite pair covers all common sites. -/
theorem even_sites (w u v : Word) (hw : ¬ IsBase w.dropLast)
    (hr : regsAt w = (some u, some v)) (i : Fin 4) (j : Fin 2) :
    FixedSites u v ((evenP w).getD i 0) ((evenQ w).getD j 0) := by
  have hp := (WeakStepAssembly.regsAt_parents w).1 u (by rw [hr])
  have hq := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  have hu := (WeakStepPaper.regsAt_tiles w).1 u (by rw [hr])
  have hv := (WeakStepPaper.regsAt_tiles w).2.2.1 v (by rw [hr])
  have hb : ¬ IsBase w := fun h => hw (base_dropLast w h)
  rcases StackedFormD.selected_sides_or_disjoint_even w u v hp hq i j with e | ex
  · apply fixed_of_opposite u v _ _ (chooseEven (phase w == 1) i j).1
      (chooseEven (phase w == 1) i j).2 e
    intro z h₁ h₂
    have m := MixedFromCells.mixedEven_all w hb u v hu hv _
      (getD_mem _ _ (by rw [evenP_length]; exact i.isLt)) _
      (getD_mem _ _ (by rw [evenQ_length]; exact j.isLt)) z h₁ h₂
    have S := (sides w u v hw hr).2 i j z
      (by simpa only [mEven, pieceSet, evenP_length, if_pos i.isLt] using m.1)
      (by simpa only [mEven, pieceSet, evenP_length,
        if_neg (by omega : ¬ j.val + 4 < 4), Nat.add_sub_cancel] using m.2)
    exact ⟨StackedFormD.strand_odd StackedFormD.verticalStrands u _ _ S.1,
      StackedFormD.strand_even StackedFormD.verticalStrands v _ _ (e ▸ S.2)⟩
  · left
    intro z h₁ h₂
    exact (ex z (by simpa only [dEven, pieceSet, evenP_length, if_pos i.isLt] using h₁)
      (by simpa only [dEven, pieceSet, evenP_length,
        if_neg (by omega : ¬ j.val + 4 < 4), Nat.add_sub_cancel] using h₂)).elim

/-- The fixed-pair result for any two actual odd-child mixed offsets. -/
theorem odd_offsets_sites (w u v : Word) (hw : ¬ IsBase w.dropLast)
    (hr : regsAt w = (some u, some v))
    (a : Site) (ha : a ∈ MixedPieces.pOffsetsOdd (phase w == 1)
      (parentsAt w).odd (parentsAt w).even)
    (b : Site) (hb : b ∈ MixedPieces.qOffsetsOdd (phase w == 1)
      (parentsAt w).odd (parentsAt w).even) : FixedSites u v a b := by
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  change i < (oddP w).length at hi
  change j < (oddQ w).length at hj
  rw [oddP_length] at hi
  rw [oddQ_length] at hj
  exact odd_sites w u v hw hr ⟨i, hi⟩ ⟨j, hj⟩

/-- The fixed-pair result for any two actual even-child mixed offsets. -/
theorem even_offsets_sites (w u v : Word) (hw : ¬ IsBase w.dropLast)
    (hr : regsAt w = (some u, some v))
    (a : Site) (ha : a ∈ MixedPieces.pOffsetsEven (phase w == 1)
      (parentsAt w).odd (parentsAt w).even)
    (b : Site) (hb : b ∈ MixedPieces.qOffsetsEven (phase w == 1)
      (parentsAt w).odd (parentsAt w).even) : FixedSites u v a b := by
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  change i < (evenP w).length at hi
  change j < (evenQ w).length at hj
  rw [evenP_length] at hi
  rw [evenQ_length] at hj
  exact even_sites w u v hw hr ⟨i, hi⟩ ⟨j, hj⟩

private theorem onVerts_of_onSites {u v : Word} {a b : Site} {k l : Fin 4}
    (h : OnSites u v a b k l) : OnVerts u v a b k l := by
  intro z hz
  have hm := AltItem5.sharedVerts_mem _ _ _ _ z hz
  rw [← Finset.mem_coe, ← Finset.mem_coe, coe_shift, coe_shift] at hm
  exact h z hm.1 hm.2

/-- Full site coverage yields the same fixed pair for shared edge vertices. -/
theorem verts_of_sites {u v : Word} {a b : Site}
    (h : FixedSites u v a b) : FixedVerts u v a b := by
  rcases h with h | h | h | h
  · exact Or.inl (onVerts_of_onSites h)
  · exact Or.inr (Or.inl (onVerts_of_onSites h))
  · exact Or.inr (Or.inr (Or.inl (onVerts_of_onSites h)))
  · exact Or.inr (Or.inr (Or.inr (onVerts_of_onSites h)))

/-- One opposite strand pair covers the shared vertices of actual odd-child copies. -/
theorem odd_offsets_verts (w u v : Word) (hw : ¬ IsBase w.dropLast)
    (hr : regsAt w = (some u, some v))
    (a : Site) (ha : a ∈ MixedPieces.pOffsetsOdd (phase w == 1)
      (parentsAt w).odd (parentsAt w).even)
    (b : Site) (hb : b ∈ MixedPieces.qOffsetsOdd (phase w == 1)
      (parentsAt w).odd (parentsAt w).even) : FixedVerts u v a b :=
  verts_of_sites (odd_offsets_sites w u v hw hr a ha b hb)

/-- One opposite strand pair covers the shared vertices of actual even-child copies. -/
theorem even_offsets_verts (w u v : Word) (hw : ¬ IsBase w.dropLast)
    (hr : regsAt w = (some u, some v))
    (a : Site) (ha : a ∈ MixedPieces.pOffsetsEven (phase w == 1)
      (parentsAt w).odd (parentsAt w).even)
    (b : Site) (hb : b ∈ MixedPieces.qOffsetsEven (phase w == 1)
      (parentsAt w).odd (parentsAt w).even) : FixedVerts u v a b :=
  verts_of_sites (even_offsets_sites w u v hw hr a ha b hb)

end FLatticePaper.Tiles.FixedNonbase
