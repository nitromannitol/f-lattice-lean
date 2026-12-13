import FLatticePaper.Tiles.FixedNonbase
import FLatticePaper.Tiles.StackedFormDBase

/-! # Fixed strand pairs at the first nonbase word -/

namespace FLatticePaper.Tiles.FixedOne

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open ChildGlue ClosedPathAssembly ClosedPathCycle MixedOverlapStrings FixedNonbase

private def row (a b : Site) (k l : Fin 4) : Prop :=
  ∀ x ∈ oddTile [], x + a - b ∈ evenTile [] →
    x ∈ oddStr [] k ∧ x + a - b ∈ evenStr [] l

private def fixedRow (a b : Site) : Prop :=
  row a b 0 2 ∨ row a b 2 0 ∨ row a b 1 3 ∨ row a b 3 1

private instance (a b : Site) (k l : Fin 4) : Decidable (row a b k l) := by
  change Decidable (∀ x ∈ oddTile [], x + a - b ∈ evenTile [] →
    x ∈ strPart (oddTile []) (hWordOf [] false) (vWordOf [] false) k ∧
      x + a - b ∈ strPart (evenTile []) (hWordOf [] true) (vWordOf [] true) l)
  infer_instance

private instance (a b : Site) : Decidable (fixedRow a b) := by
  unfold fixedRow
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem odd_one_rows (i : Fin 2) (j : Fin 4) :
    fixedRow ((oddP [Digit.one]).getD i 0) ((oddQ [Digit.one]).getD j 0) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem even_one_rows (i : Fin 4) (j : Fin 2) :
    fixedRow ((evenP [Digit.one]).getD i 0) ((evenQ [Digit.one]).getD j 0) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem onSites_of_row (a b : Site) (k l : Fin 4) (h : row a b k l) :
    OnSites [] [] a b k l := by
  intro z hp hq
  rw [AltItem5.mem_shiftS_iff'] at hp hq
  change z - b ∈ evenTile [] at hq
  have hs := h (z - a) hp (by simpa only [sub_add_cancel] using hq)
  simpa only [sub_add_cancel] using hs

private theorem fixedSites_of_row (a b : Site) (h : fixedRow a b) : FixedSites [] [] a b := by
  rcases h with h | h | h | h
  · exact Or.inl (onSites_of_row a b _ _ h)
  · exact Or.inr (Or.inl (onSites_of_row a b _ _ h))
  · exact Or.inr (Or.inr (Or.inl (onSites_of_row a b _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (onSites_of_row a b _ _ h)))

/-- Each indexed odd-child pair has one fixed opposite pair on all common sites. -/
theorem odd_one_sites (i : Fin 2) (j : Fin 4) :
    FixedSites [] [] ((oddP [Digit.one]).getD i 0) ((oddQ [Digit.one]).getD j 0) :=
  fixedSites_of_row _ _ (odd_one_rows i j)

/-- Each indexed even-child pair has one fixed opposite pair on all common sites. -/
theorem even_one_sites (i : Fin 4) (j : Fin 2) :
    FixedSites [] [] ((evenP [Digit.one]).getD i 0) ((evenQ [Digit.one]).getD j 0) :=
  fixedSites_of_row _ _ (even_one_rows i j)

end FLatticePaper.Tiles.FixedOne
