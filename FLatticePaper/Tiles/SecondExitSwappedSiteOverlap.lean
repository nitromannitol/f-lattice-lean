import FLatticePaper.Tiles.SecondExitTwoCopyIntersection

/-! The shared sites of the two copies of the same parent at the second swapped exit. -/

namespace FLatticePaper.Tiles.SecondExitSwappedSiteOverlap

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause SurgicalWeak ChildGlue ThreeTwoEven
open SecondExitTwoCopyIntersection

/-- The site sets of the two actual even-parent copies. -/
def evenSites (k : ℕ) (i : Fin 2) : Tile :=
  shift (evenTile (swapW (oddRun k)))
    ((evenQ (TwoThreeEvenOrderedDispatch.twoExit k)).getD i.val 0)

/-- The ordinary odd-parent site sets turn into the swapped even-parent site sets. -/
theorem swapped_copy (k : ℕ) (i : Fin 2) :
    shift (rot (shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD i.val 0)))
      (TwoThreeEvenOrderedDispatch.turnOffset k) =
    evenSites k (TwoThreeEvenOrderedDispatch.targetQ i) := by
  have hp : (parentsAt (exitWord k)).odd = fracOdd (oddRun k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 (oddRun k) (by rw [registers_exit])
  have hoff := (TwoThreeEvenOrderedDispatch.target_offsets k i 0).2.2
  unfold evenSites TwoThreeEvenOrderedDispatch.turnOffset
  rw [rot_shift, (rot_standard_tiles (oddRun k)).1, shift_shift, shift_shift, hoff, hp]
  congr 1
  simp only [fracOdd]
  abel

/-- The two target copies share exactly the turned three-by-three site rectangle. -/
theorem swapped_sites (k : ℕ) (x y : ℤ) :
    ((x,y) : Site) ∈ evenSites k 0 ∧ ((x,y) : Site) ∈ evenSites k 1 ↔
    den k - 2 ≤ x ∧ x ≤ den k ∧ 3 * den k - 4 ≤ y ∧ y ≤ 3 * den k - 2 := by
  have h0 := swapped_copy k 1
  have h1 := swapped_copy k 0
  change shift (rot (shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD 1 0)))
    (TwoThreeEvenOrderedDispatch.turnOffset k) = evenSites k 0 at h0
  change shift (rot (shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD 0 0)))
    (TwoThreeEvenOrderedDispatch.turnOffset k) = evenSites k 1 at h1
  rw [← h0, ← h1, mem_shift, mem_shift, mem_rot, mem_rot, swapped_offset]
  simp only [Prod.mk_sub_mk]
  rw [and_comm, ordinary_sites]
  omega

end FLatticePaper.Tiles.SecondExitSwappedSiteOverlap
