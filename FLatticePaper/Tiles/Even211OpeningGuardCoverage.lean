import FLatticePaper.Tiles.Even211LeftGuardMembership
import FLatticePaper.Tiles.Even211RightGuardMembership

/-! The saved guard columns cover the vertices of the six-cell opening. -/
namespace FLatticePaper.Tiles.Even211OpeningGuardCoverage
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open AlternateEvenTwoOneOneCoverCondition

/-- The union of the two checked six-cell guard columns. -/
def guards : CellTile := Even211LeftGuardMembership.guard ∪ Even211RightGuardMembership.guard

/-- All twelve guard cells lie in the actual aperture candidate. -/
theorem guards_subset_candidate : guards ⊆ candidate := by
  exact Finset.union_subset Even211LeftGuardMembership.guard_subset_candidate
    Even211RightGuardMembership.guard_subset_candidate

/-- Only the six omitted cells and twelve guard cells are used in this finite check. -/
theorem aperture_vertices_covered : CellTile.vertices aperture ⊆ guards.vertices := by
  decide +kernel

end FLatticePaper.Tiles.Even211OpeningGuardCoverage
