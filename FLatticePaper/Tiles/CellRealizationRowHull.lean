import FLatticePaper.Tiles.RowChain
import FLatticePaper.Tiles.RowOverlap
import FLatticePaper.Tiles.SimpleCellConnectedComplement

/-! Exact simple-cell realization by filling rows of an allowed connected cover. -/

namespace FLatticePaper.Tiles.CellRealizationRowHull

/-- Fill the horizontal intervals between cells of the same row. -/
def rowHull (C : CellTile) : CellTile :=
  C.biUnion fun a => C.biUnion fun b =>
    if a.2 = b.2 then (Finset.Icc a.1 b.1).image (fun x => (x, a.2)) else ∅

private theorem mem_rowHull_iff (C : CellTile) (x y : ℤ) :
    (x, y) ∈ rowHull C ↔ ∃ a b : ℤ, (a, y) ∈ C ∧ (b, y) ∈ C ∧ a ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    simp only [rowHull, Finset.mem_biUnion] at h
    obtain ⟨⟨a, ya⟩, ha, ⟨b, yb⟩, hb, h⟩ := h
    split at h
    next hr =>
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      change ya = yb at hr
      subst yb
      exact ⟨a, b, ha, hb, (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩
    next _ => exact (Finset.notMem_empty _ h).elim
  · rintro ⟨a, b, ha, hb, hax, hxb⟩
    simp only [rowHull, Finset.mem_biUnion]
    refine ⟨(a,y), ha, (b,y), hb, ?_⟩
    change (x, y) ∈ (if y = y then (Finset.Icc a b).image (fun z : ℤ => (z, y)) else ∅)
    rw [if_pos rfl]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_Icc.mpr ⟨hax, hxb⟩, rfl⟩

private theorem subset_rowHull (C : CellTile) : C ⊆ rowHull C := by
  rintro ⟨x, y⟩ h
  exact (mem_rowHull_iff C x y).2 ⟨x, x, h, h, le_rfl, le_rfl⟩

private theorem rowHull_convex (C : CellTile) : CellRowConvex (rowHull C) := by
  intro y x₁ x₂ x₃ h₁ h₃ h₁₂ h₂₃
  obtain ⟨a, _, ha, _, hax, _⟩ := (mem_rowHull_iff C x₁ y).1 h₁
  obtain ⟨_, b, _, hb, _, hxb⟩ := (mem_rowHull_iff C x₃ y).1 h₃
  exact (mem_rowHull_iff C x₂ y).2 ⟨a, b, ha, hb, hax.trans h₁₂, h₂₃.trans hxb⟩

private theorem crossing_row {C : CellTile} (hconn : EdgeConnected C) (y : ℤ)
    {a b : GInt} (ha : a ∈ C) (hb : b ∈ C) (hlo : a.2 ≤ y) (hhi : y < b.2) :
    ∃ x : ℤ, (x, y) ∈ C ∧ (x, y + 1) ∈ C := by
  obtain ⟨p, q, hp, hq, hpC, hqC, hstep⟩ :=
    cross_of_chain (R := fun c : GInt => c.2 ≤ y) hlo (hconn a ha b hb) (not_le.mpr hhi)
  rcases hstep with h | h | rfl | h
  · have he : q.2 = p.2 := by rw [h]; simp [gOne]
    exact (hq (he.le.trans hp)).elim
  · have he : q.2 = p.2 := by rw [h]; simp [gOne]
    exact (hq (he.le.trans hp)).elim
  · obtain ⟨x, z⟩ := p
    have hz : z = y := by
      change z ≤ y at hp
      simp [gI] at hq
      omega
    subst z
    exact ⟨x, hpC, by simpa [gI] using hqC⟩
  · have he : q.2 = p.2 - 1 := by rw [h]; simp [gI]
    exact (hq (by omega)).elim

/-- The row fill of any edge-connected cover is a row chain. -/
theorem rowHull_rowChain {C : CellTile} (hconn : EdgeConnected C) : CellRowChain (rowHull C) := by
  refine ⟨rowHull_convex C, ?_, ?_⟩
  · rintro y ⟨x₁, h₁⟩ ⟨x₂, h₂⟩
    obtain ⟨a, _, ha, _, _, _⟩ := (mem_rowHull_iff C x₁ y).1 h₁
    obtain ⟨b, _, hb, _, _, _⟩ := (mem_rowHull_iff C x₂ (y+1)).1 h₂
    obtain ⟨x, hx₁, hx₂⟩ := crossing_row hconn y ha hb (by simp) (by simp)
    exact ⟨x, subset_rowHull C hx₁, subset_rowHull C hx₂⟩
  · rintro y₁ y₂ y ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ hlo hhi
    by_cases he : y = y₂
    · subst y
      exact ⟨x₂, h₂⟩
    · obtain ⟨a, _, ha, _, _, _⟩ := (mem_rowHull_iff C x₁ y₁).1 h₁
      obtain ⟨b, _, hb, _, _, _⟩ := (mem_rowHull_iff C x₂ y₂).1 h₂
      obtain ⟨x, hx, _⟩ := crossing_row hconn y ha hb hlo (lt_of_le_of_ne hhi he)
      exact ⟨x, subset_rowHull C hx⟩

/-- A nonempty connected cell cover becomes a simple tile after filling its rows. -/
theorem rowHull_simple {C : CellTile} (hn : C.Nonempty) (hconn : EdgeConnected C) :
    IsSimpleTile (rowHull C) := by
  have hchain := rowHull_rowChain hconn
  have hrows : RowConvex (rowHull C) := by
    rintro ⟨a, y⟩ ha ⟨b, t⟩ hb hyt x hx
    change y = t at hyt
    subst t
    exact hchain.1 y a x b ha hb (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2
  exact simple_of_holeFree (hn.mono (subset_rowHull C)) (cellRowChain_no_checker hchain)
    (cellRowChain_edgeConnected hchain) (holeFree_of_rows hrows)

/-- Row filling preserves the prescribed intersection if each added cell avoids the excluded sites. -/
theorem simple_realization_of_row_fill {C : CellTile} {A S : Finset GInt}
    (hn : C.Nonempty) (hconn : EdgeConnected C) (hC : C.vertices ∩ A = S)
    (hfill : ∀ c ∈ rowHull C, c ∉ C → Disjoint (cellCorners c) (A \ S)) :
    IsSimpleTile (rowHull C) ∧ (rowHull C).vertices ∩ A = S := by
  refine ⟨rowHull_simple hn hconn, Finset.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨hxT, hxA⟩ := Finset.mem_inter.mp hx
    obtain ⟨c, hc, hcorner⟩ := Finset.mem_biUnion.mp hxT
    by_cases hcC : c ∈ C
    · rw [← hC]
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, hcC, hcorner⟩, hxA⟩
    · by_contra hxS
      exact (Finset.disjoint_left.mp (hfill c hc hcC)) hcorner (Finset.mem_sdiff.mpr ⟨hxA, hxS⟩)
  · intro x hx
    rw [← hC] at hx
    obtain ⟨hxC, hxA⟩ := Finset.mem_inter.mp hx
    obtain ⟨c, hc, hcorner⟩ := Finset.mem_biUnion.mp hxC
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, subset_rowHull C hc, hcorner⟩, hxA⟩

end FLatticePaper.Tiles.CellRealizationRowHull
