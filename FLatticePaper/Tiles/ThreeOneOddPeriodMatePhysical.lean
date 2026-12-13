import FLatticePaper.Tiles.ThreeOneOddFirstSecondPhysical
import FLatticePaper.Tiles.ThreeOneOddPeriodMateTranslation

/-! Translate the ordinary first-odd Q0/Q1 contacts to Q2/Q3. -/
namespace FLatticePaper.Tiles.ThreeOneOddPeriodMatePhysical

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause ChildGlue ThreeOneHorizontal FixedInterfaceExact

abbrev cells := ThreeOneOddPeriodMateTranslation.cells
abbrev displacement := ThreeOneOddPeriodMateTranslation.displacement

def highEdge (k : ℕ) : Site × Site :=
  ((3 - denominator k, 2 * denominator k + 2), (3 - denominator k, 2 * denominator k + 3))

def lowEdge (k : ℕ) : Site × Site :=
  ((2, denominator k + 2), (2, denominator k + 3))

theorem translated_high (k : ℕ) (e : Site × Site) :
    (e.1 - displacement k, e.2 - displacement k) = ThreeOneOddFirstSecondPhysical.highEdge k ↔ e = highEdge k := by
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [displacement, ThreeOneOddPeriodMateTranslation.displacement, ThreeOneOddFirstSecondPhysical.highEdge,
    highEdge, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

theorem translated_low (k : ℕ) (e : Site × Site) :
    (e.1 - displacement k, e.2 - displacement k) = ThreeOneOddFirstSecondPhysical.lowEdge k ↔ e = lowEdge k := by
  rcases e with ⟨⟨a, b⟩, ⟨c, f⟩⟩
  simp [displacement, ThreeOneOddPeriodMateTranslation.displacement, ThreeOneOddFirstSecondPhysical.lowEdge,
    lowEdge, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

/-- Exact Q2-directed contacts with their Q3 reversals. -/
theorem physical_shared_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 2) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 3)) ↔
    e = highEdge k ∨ e = lowEdge k := by
  rw [ThreeOneOddPeriodMateTranslation.forward_translate]
  change (e.1 - displacement k, e.2 - displacement k) ∈
    sharedEdges (ThreeOneOddFirstSecondPhysical.cells k 0) (ThreeOneOddFirstSecondPhysical.cells k 1) ↔ _
  rw [ThreeOneOddFirstSecondPhysical.physical_shared_iff, translated_high, translated_low]

/-- Exact Q3-directed contacts with their Q2 reversals. -/
theorem reverse_physical_shared_iff (k : ℕ) (e : Site × Site) :
    (e ∈ CellTile.boundaryEdges (cells k 3) ∧ (e.2, e.1) ∈ CellTile.boundaryEdges (cells k 2)) ↔
    (e.2, e.1) = highEdge k ∨ (e.2, e.1) = lowEdge k := by
  rw [ThreeOneOddPeriodMateTranslation.reverse_translate]
  have h := ThreeOneOddFirstSecondPhysical.reverse_physical_shared_iff k
    (e.1 - displacement k, e.2 - displacement k)
  change ((e.1 - displacement k, e.2 - displacement k) ∈ CellTile.boundaryEdges (cells k 1) ∧
    (e.2 - displacement k, e.1 - displacement k) ∈ CellTile.boundaryEdges (cells k 0)) ↔
    (e.2 - displacement k, e.1 - displacement k) = ThreeOneOddFirstSecondPhysical.highEdge k ∨
    (e.2 - displacement k, e.1 - displacement k) = ThreeOneOddFirstSecondPhysical.lowEdge k at h
  rw [h]
  exact or_congr (translated_high k (e.2, e.1)) (translated_low k (e.2, e.1))

end FLatticePaper.Tiles.ThreeOneOddPeriodMatePhysical
