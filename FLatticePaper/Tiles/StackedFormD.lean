import FLatticePaper.Tiles.MixedStripStrands
import FLatticePaper.Tiles.MixedVerticalStrands
import FLatticePaper.Tiles.MixedFromCells
import FLatticePaper.Tiles.AltItem5

/-! # The stacked form of item (d) of `lemma:standard_tile_properties`, mixed pairs, non-base prefixes

In the standard decomposition of either child of `w`, the shared boundary of a copy of `T(p₁)` and a copy of `T(q₁)` lies on
both strands of one stacked string (`AltItem5.OnStackedPair`): the forward horizontal string of one copy and the half-turned one
of the other, or the reversed vertical string of one and the half-turned one of the other. The route:
* a common site of two copies is in the marks of both (`MixedFromCells`), hence in the grade strips on the side
  `stringSide k` of the odd parent and on the opposite side of the even parent (`MixedCompatGeneral.sides`), with `k` from
  `chooseOdd` / `chooseEven`; the pairs with value `(0,0)` do not meet (`ClosedPathDiagonal`);
* a strip on the side `stringSide k` lies in the strand `k` (`MixedStripStrands` for the horizontal sides,
  `MixedVerticalStrands` for the vertical ones, collected in `verticalStrands`);
* a shared vertex of the cell tiles is a common site of the two copies (`AltItem5.sharedVerts_mem`). -/

namespace FLatticePaper.Tiles.StackedFormD

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointFamily
open ChildGlue ClosedPathAssembly ClosedPathCycle MixedOverlapStrings MixedCompatEdges MixedCompatWalks
open MixedCompatGeneral MixedStripStrands

/-- The strips of the two vertical sides lie in the vertical strands (`k = 1`: the side `vMinus`, `k = 3`: `vPlus`). -/
def VerticalStrands : Prop :=
  (∀ u z, OS u .vMinus z → z ∈ oddStr u 1) ∧ (∀ u z, OS u .vPlus z → z ∈ oddStr u 3) ∧
    (∀ v z, ES v .vMinus z → z ∈ evenStr v 1) ∧ (∀ v z, ES v .vPlus z → z ∈ evenStr v 3)

/-- `z - a` and `z - b` lie on both strands of one stacked string of the copies of the odd tile of `u` and the even tile
of `v` (the shape of `AltItem5.OnStackedPair`). -/
def StackedAt (u v : Word) (x y : Site) : Prop :=
  (x ∈ oddStr u 0 ∧ y ∈ evenStr v 2) ∨ (x ∈ oddStr u 2 ∧ y ∈ evenStr v 0) ∨
    (x ∈ oddStr u 1 ∧ y ∈ evenStr v 3) ∨ (x ∈ oddStr u 3 ∧ y ∈ evenStr v 1)

theorem strand_odd (hV : VerticalStrands) (u : Word) (z : Site) (k : Fin 4) (h : OS u (stringSide k) z) :
    z ∈ oddStr u k := by
  fin_cases k
  · exact strand0_odd u z h
  · exact hV.1 u z h
  · exact strand2_odd u z h
  · exact hV.2.1 u z h

theorem strand_even (hV : VerticalStrands) (v : Word) (z : Site) (k : Fin 4) (h : ES v (stringSide k) z) :
    z ∈ evenStr v k := by
  fin_cases k
  · exact strand0_even v z h
  · exact hV.2.2.1 v z h
  · exact strand2_even v z h
  · exact hV.2.2.2 v z h

private theorem pair_of_opposite (k₁ k₂ : Fin 4) (e : opposite (stringSide k₁) = stringSide k₂) :
    (k₁ = 0 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 0) ∨ (k₁ = 1 ∧ k₂ = 3) ∨ (k₁ = 3 ∧ k₂ = 1) := by
  revert e
  fin_cases k₁ <;> fin_cases k₂ <;> decide

private theorem stacked_of_strands (u v : Word) (x y : Site) (k₁ k₂ : Fin 4)
    (e : opposite (stringSide k₁) = stringSide k₂) (h₁ : x ∈ oddStr u k₁) (h₂ : y ∈ evenStr v k₂) :
    StackedAt u v x y := by
  rcases pair_of_opposite k₁ k₂ e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨h₁,h₂⟩
  · exact Or.inr (Or.inl ⟨h₁,h₂⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h₁,h₂⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h₁,h₂⟩))

private theorem table_odd (w u v : Word) (hp : (parentsAt w).odd = fracOdd u) (hq : (parentsAt w).even = fracEven v)
    (i : Fin 2) (j : Fin 4) :
    opposite (stringSide (chooseOdd (phase w == 1) i j).1) = stringSide (chooseOdd (phase w == 1) i j).2 ∨
      ∀ z, z ∈ dOdd w u v i → z ∈ dOdd w u v (j+2 : ℕ) → False := by
  have ex := ClosedPathDiagonal.exclOdd_all w u v hp hq
  by_cases h : phase w = 1
  all_goals simp only [ClosedPathStandard.ExclOdd, h, if_true, if_false] at ex
  all_goals fin_cases i <;> fin_cases j <;> first
    | exact Or.inr ex.1
    | exact Or.inr ex.2
    | (left; simp [chooseOdd, stringSide, opposite, h])

private theorem table_even (w u v : Word) (hp : (parentsAt w).odd = fracOdd u) (hq : (parentsAt w).even = fracEven v)
    (i : Fin 4) (j : Fin 2) :
    opposite (stringSide (chooseEven (phase w == 1) i j).1) = stringSide (chooseEven (phase w == 1) i j).2 ∨
      ∀ z, z ∈ dEven w u v i → z ∈ dEven w u v (j+4 : ℕ) → False := by
  have ex := ClosedPathDiagonal.exclEven_all w u v hp hq
  unfold ClosedPathStandard.ExclEven at ex
  by_cases h : phase w = 1
  all_goals fin_cases i <;> fin_cases j <;> first
    | exact Or.inr ex.1
    | exact Or.inr ex.2
    | (left; simp [chooseEven, stringSide, opposite, h])

private theorem base_dropLast (w : Word) (h : IsBase w) : IsBase w.dropLast := by
  rcases h with h|h|h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (Or.inl fun d hd => h d (List.dropLast_subset w hd))
  · exact Or.inr (Or.inr fun d hd => h d (List.dropLast_subset w hd))

private theorem getD_mem (l : List Site) (i : ℕ) (hi : i < l.length) : l.getD i 0 ∈ l := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The odd-child selected sides are opposite, or the selected copies are disjoint. -/
theorem selected_sides_or_disjoint_odd (w u v : Word)
    (hp : (parentsAt w).odd = fracOdd u) (hq : (parentsAt w).even = fracEven v)
    (i : Fin 2) (j : Fin 4) :
    opposite (stringSide (chooseOdd (phase w == 1) i j).1) =
        stringSide (chooseOdd (phase w == 1) i j).2 ∨
      ∀ z, z ∈ dOdd w u v i → z ∈ dOdd w u v (j+2 : ℕ) → False :=
  table_odd w u v hp hq i j

/-- The even-child selected sides are opposite, or the selected copies are disjoint. -/
theorem selected_sides_or_disjoint_even (w u v : Word)
    (hp : (parentsAt w).odd = fracOdd u) (hq : (parentsAt w).even = fracEven v)
    (i : Fin 4) (j : Fin 2) :
    opposite (stringSide (chooseEven (phase w == 1) i j).1) =
        stringSide (chooseEven (phase w == 1) i j).2 ∨
      ∀ z, z ∈ dEven w u v i → z ∈ dEven w u v (j+4 : ℕ) → False :=
  table_even w u v hp hq i j

/-- **Cell form, odd child.** A common site of the `i`-th copy of the odd register and the `j`-th copy of the even register
lies on both strands of one stacked string of the two copies. -/
theorem overlap_odd (hV : VerticalStrands) (w u v : Word) (hw : ¬ IsBase w.dropLast) (hr : regsAt w = (some u,some v))
    (i : Fin 2) (j : Fin 4) (z : Site)
    (h₁ : z ∈ shiftS ((oddTile u : Finset Site) : Set Site) ((oddP w).getD i 0))
    (h₂ : z ∈ shiftS ((evenTile v : Finset Site) : Set Site) ((oddQ w).getD j 0)) :
    StackedAt u v (z-(oddP w).getD i 0) (z-(oddQ w).getD j 0) := by
  have hp := (WeakStepAssembly.regsAt_parents w).1 u (by rw [hr])
  have hq := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  have hu := (WeakStepPaper.regsAt_tiles w).1 u (by rw [hr])
  have hv := (WeakStepPaper.regsAt_tiles w).2.2.1 v (by rw [hr])
  have hb : ¬ IsBase w := fun h => hw (base_dropLast w h)
  have m := MixedFromCells.mixedOdd_all w hb u v hu hv _ (getD_mem _ _ (by rw [oddP_length]; exact i.isLt)) _
    (getD_mem _ _ (by rw [oddQ_length]; exact j.isLt)) z h₁ h₂
  have S := (sides w u v hw hr).1 i j z
    (by simpa only [mOdd,pieceSet,oddP_length,if_pos i.isLt] using m.1)
    (by simpa only [mOdd,pieceSet,oddP_length,if_neg (by omega : ¬ j.val+2 < 2),Nat.add_sub_cancel] using m.2)
  rcases table_odd w u v hp hq i j with e|ex
  · exact stacked_of_strands u v _ _ _ _ e (strand_odd hV u _ _ S.1) (strand_even hV v _ _ (e ▸ S.2))
  · exact (ex z (by simpa only [dOdd,pieceSet,oddP_length,if_pos i.isLt] using h₁)
      (by simpa only [dOdd,pieceSet,oddP_length,if_neg (by omega : ¬ j.val+2 < 2),Nat.add_sub_cancel] using h₂)).elim

/-- **Cell form, even child.** -/
theorem overlap_even (hV : VerticalStrands) (w u v : Word) (hw : ¬ IsBase w.dropLast) (hr : regsAt w = (some u,some v))
    (i : Fin 4) (j : Fin 2) (z : Site)
    (h₁ : z ∈ shiftS ((oddTile u : Finset Site) : Set Site) ((evenP w).getD i 0))
    (h₂ : z ∈ shiftS ((evenTile v : Finset Site) : Set Site) ((evenQ w).getD j 0)) :
    StackedAt u v (z-(evenP w).getD i 0) (z-(evenQ w).getD j 0) := by
  have hp := (WeakStepAssembly.regsAt_parents w).1 u (by rw [hr])
  have hq := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  have hu := (WeakStepPaper.regsAt_tiles w).1 u (by rw [hr])
  have hv := (WeakStepPaper.regsAt_tiles w).2.2.1 v (by rw [hr])
  have hb : ¬ IsBase w := fun h => hw (base_dropLast w h)
  have m := MixedFromCells.mixedEven_all w hb u v hu hv _ (getD_mem _ _ (by rw [evenP_length]; exact i.isLt)) _
    (getD_mem _ _ (by rw [evenQ_length]; exact j.isLt)) z h₁ h₂
  have S := (sides w u v hw hr).2 i j z
    (by simpa only [mEven,pieceSet,evenP_length,if_pos i.isLt] using m.1)
    (by simpa only [mEven,pieceSet,evenP_length,if_neg (by omega : ¬ j.val+4 < 4),Nat.add_sub_cancel] using m.2)
  rcases table_even w u v hp hq i j with e|ex
  · exact stacked_of_strands u v _ _ _ _ e (strand_odd hV u _ _ S.1) (strand_even hV v _ _ (e ▸ S.2))
  · exact (ex z (by simpa only [dEven,pieceSet,evenP_length,if_pos i.isLt] using h₁)
      (by simpa only [dEven,pieceSet,evenP_length,if_neg (by omega : ¬ j.val+4 < 4),Nat.add_sub_cancel] using h₂)).elim

private theorem onStacked (u v : Word) (a b z : Site) (h : StackedAt u v (z-a) (z-b)) :
    AltItem5.OnStackedPair u v a b z := by
  unfold AltItem5.OnStackedPair
  simp only [AltItem5.mem_shiftS_iff']
  exact h

/-- **The stacked form of item (d), odd child, mixed pairs** (`AltItem5.StackedMixedOdd`, at the registers), at a word whose
prefix is not a base word. -/
theorem stackedMixedOdd (hV : VerticalStrands) (w : Word) (hw : ¬ IsBase w.dropLast) :
    ∀ u1 u2 : Word, regsAt w = (some u1,some u2) → (stateAt w).tOdd = oddTile u1 → (stateAt w).tEven = evenTile u2 →
      ∀ a ∈ MixedPieces.pOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
      ∀ b ∈ MixedPieces.qOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
      ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u1)) a) (shift (cellTileOf (evenTile u2)) b),
        AltItem5.OnStackedPair u1 u2 a b z := by
  intro u1 u2 hr _ _ a ha b hb z hz
  obtain ⟨i,hi,rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j,hj,rfl⟩ := exists_getD_of_mem _ hb
  have hm := AltItem5.sharedVerts_mem _ _ _ _ z hz
  rw [← Finset.mem_coe, ← Finset.mem_coe, coe_shift, coe_shift] at hm
  change i < (oddP w).length at hi
  change j < (oddQ w).length at hj
  rw [oddP_length] at hi
  rw [oddQ_length] at hj
  exact onStacked _ _ _ _ _ (overlap_odd hV w u1 u2 hw hr ⟨i,hi⟩ ⟨j,hj⟩ z hm.1 hm.2)

/-- **The stacked form of item (d), even child, mixed pairs**, at a word whose prefix is not a base word. -/
theorem stackedMixedEven (hV : VerticalStrands) (w : Word) (hw : ¬ IsBase w.dropLast) :
    ∀ u1 u2 : Word, regsAt w = (some u1,some u2) → (stateAt w).tOdd = oddTile u1 → (stateAt w).tEven = evenTile u2 →
      ∀ a ∈ MixedPieces.pOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
      ∀ b ∈ MixedPieces.qOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
      ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u1)) a) (shift (cellTileOf (evenTile u2)) b),
        AltItem5.OnStackedPair u1 u2 a b z := by
  intro u1 u2 hr _ _ a ha b hb z hz
  obtain ⟨i,hi,rfl⟩ := exists_getD_of_mem _ ha
  obtain ⟨j,hj,rfl⟩ := exists_getD_of_mem _ hb
  have hm := AltItem5.sharedVerts_mem _ _ _ _ z hz
  rw [← Finset.mem_coe, ← Finset.mem_coe, coe_shift, coe_shift] at hm
  change i < (evenP w).length at hi
  change j < (evenQ w).length at hj
  rw [evenP_length] at hi
  rw [evenQ_length] at hj
  exact onStacked _ _ _ _ _ (overlap_even hV w u1 u2 hw hr ⟨i,hi⟩ ⟨j,hj⟩ z hm.1 hm.2)

/-- The strips of the two vertical sides lie in the vertical strands. -/
theorem verticalStrands : VerticalStrands :=
  ⟨MixedVerticalStrands.strand1_odd,MixedVerticalStrands.strand3_odd,MixedVerticalStrands.strand1_even,
    MixedVerticalStrands.strand3_even⟩

/-- **The stacked form of item (d), odd child, mixed pairs**, at every word whose prefix is not a base word. -/
theorem stackedMixedOdd_nonbase (w : Word) (hw : ¬ IsBase w.dropLast) :
    ∀ u1 u2 : Word, regsAt w = (some u1,some u2) → (stateAt w).tOdd = oddTile u1 → (stateAt w).tEven = evenTile u2 →
      ∀ a ∈ MixedPieces.pOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
      ∀ b ∈ MixedPieces.qOffsetsOdd (phase w == 1) (parentsAt w).odd (parentsAt w).even,
      ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u1)) a) (shift (cellTileOf (evenTile u2)) b),
        AltItem5.OnStackedPair u1 u2 a b z :=
  stackedMixedOdd verticalStrands w hw

/-- **The stacked form of item (d), even child, mixed pairs**, at every word whose prefix is not a base word. -/
theorem stackedMixedEven_nonbase (w : Word) (hw : ¬ IsBase w.dropLast) :
    ∀ u1 u2 : Word, regsAt w = (some u1,some u2) → (stateAt w).tOdd = oddTile u1 → (stateAt w).tEven = evenTile u2 →
      ∀ a ∈ MixedPieces.pOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
      ∀ b ∈ MixedPieces.qOffsetsEven (phase w == 1) (parentsAt w).odd (parentsAt w).even,
      ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u1)) a) (shift (cellTileOf (evenTile u2)) b),
        AltItem5.OnStackedPair u1 u2 a b z :=
  stackedMixedEven verticalStrands w hw

/-- The named input `AltItem5.StackedMixedOdd` at every word whose prefix is not a base word. -/
theorem stackedMixedOdd_input (w : Word) (hw : ¬ IsBase w.dropLast) : AltItem5.StackedMixedOdd w :=
  stackedMixedOdd_nonbase w hw

/-- **Item (5) of `lemma:alternate_tile_properties`, odd alternate child**, at every word whose prefix is not a base word. -/
theorem item5_odd_nonbase (w : Word) (hw : ¬ IsBase w.dropLast) (u1 u2 : Word) (hr : regsAt w = (some u1,some u2))
    (h1 : (stateAt w).tOdd = oddTile u1) (h2 : (stateAt w).tEven = evenTile u2) :
    ∀ a ∈ AltPieces.oddPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
    ∀ b ∈ AltPieces.oddQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
    ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u1)) a) (shift (cellTileOf (evenTile u2)) b),
      AltItem5.OnStackedPair u1 u2 a b z :=
  AltItem5.item5_odd (fun h => hw (base_dropLast w h)) (stackedMixedOdd_input w hw) u1 u2 hr h1 h2

/-- **Item (5) of `lemma:alternate_tile_properties`, even alternate child**, at every word whose prefix is not a base word. -/
theorem item5_even_nonbase (w : Word) (hw : ¬ IsBase w.dropLast) (u1 u2 : Word) (hr : regsAt w = (some u1,some u2))
    (h1 : (stateAt w).tOdd = oddTile u1) (h2 : (stateAt w).tEven = evenTile u2) :
    ∀ a ∈ AltPieces.evenPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
    ∀ b ∈ AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even,
    ∀ z ∈ AltItem5.sharedVerts (shift (cellTileOf (oddTile u1)) a) (shift (cellTileOf (evenTile u2)) b),
      AltItem5.OnStackedPair u1 u2 a b z :=
  AltItem5.item5_even (fun h => hw (base_dropLast w h)) (stackedMixedOdd_input w hw) u1 u2 hr h1 h2

end FLatticePaper.Tiles.StackedFormD
