import FLatticePaper.Tiles.StackedFormD

/-! # Half-turn transport of paired strands -/

namespace FLatticePaper.Tiles.StackedHalfTurn

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard SiteStrings SiteInduction MixedOverlapStrings

private theorem halfTurn_involution (T : Finset Site) (z : Site) :
    halfTurn T (halfTurn T z) = z := by
  ext <;> simp [halfTurn]

private theorem turn02 (T : Finset Site) (h v : BinaryWord) {z : Site}
    (hz : z ∈ strPart T h v 0) : halfTurn T z ∈ strPart T h v 2 := by
  change halfTurn T z ∈ (strPart T h v 0).map (halfTurn T)
  exact List.mem_map.mpr ⟨z, hz, rfl⟩

private theorem turn20 (T : Finset Site) (h v : BinaryWord) {z : Site}
    (hz : z ∈ strPart T h v 2) : halfTurn T z ∈ strPart T h v 0 := by
  change z ∈ (strPart T h v 0).map (halfTurn T) at hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  simpa only [halfTurn_involution] using hy

private theorem turn13 (T : Finset Site) (h v : BinaryWord) {z : Site}
    (hz : z ∈ strPart T h v 1) : halfTurn T z ∈ strPart T h v 3 := by
  change halfTurn T z ∈ (strPart T h v 1).map (halfTurn T)
  exact List.mem_map.mpr ⟨z, hz, rfl⟩

private theorem turn31 (T : Finset Site) (h v : BinaryWord) {z : Site}
    (hz : z ∈ strPart T h v 3) : halfTurn T z ∈ strPart T h v 1 := by
  change z ∈ (strPart T h v 1).map (halfTurn T) at hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  simpa only [halfTurn_involution] using hy

/-- Simultaneous half-turns in the actual odd and even parent tiles preserve paired strands. -/
theorem stackedAt_halfTurn (u v : Word) (x y : Site) (h : StackedFormD.StackedAt u v x y) :
    StackedFormD.StackedAt u v (halfTurn (oddTile u) x) (halfTurn (evenTile v) y) := by
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact Or.inr (Or.inl ⟨turn02 _ _ _ hp, turn20 _ _ _ hq⟩)
  · exact Or.inl ⟨turn20 _ _ _ hp, turn02 _ _ _ hq⟩
  · exact Or.inr (Or.inr (Or.inr ⟨turn13 _ _ _ hp, turn31 _ _ _ hq⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨turn31 _ _ _ hp, turn13 _ _ _ hq⟩))

/-- Transport local paired strands through a common child half-turn with the exact copy offsets. -/
theorem stackedAt_child_halfTurn (u v : Word) (C a b a' b' z : Site)
    (ha : C - a' = halfTurnCentre (oddTile u) + a)
    (hb : C - b' = halfTurnCentre (evenTile v) + b)
    (h : StackedFormD.StackedAt u v (z - a) (z - b)) :
    StackedFormD.StackedAt u v (C - z - a') (C - z - b') := by
  have ex : C - z - a' = halfTurn (oddTile u) (z - a) := by
    change C - z - a' = halfTurnCentre (oddTile u) - (z - a)
    calc
      C - z - a' = (C - a') - z := by abel
      _ = (halfTurnCentre (oddTile u) + a) - z := by rw [ha]
      _ = halfTurnCentre (oddTile u) - (z - a) := by abel
  have ey : C - z - b' = halfTurn (evenTile v) (z - b) := by
    change C - z - b' = halfTurnCentre (evenTile v) - (z - b)
    calc
      C - z - b' = (C - b') - z := by abel
      _ = (halfTurnCentre (evenTile v) + b) - z := by rw [hb]
      _ = halfTurnCentre (evenTile v) - (z - b) := by abel
  rw [ex, ey]
  exact stackedAt_halfTurn u v _ _ h

end FLatticePaper.Tiles.StackedHalfTurn
