import FLatticePaper.Tiles.ThreeTwoStackedBlock
import FLatticePaper.Tiles.ThreeTwoPhysicalJ1
import FLatticePaper.Tiles.BoundaryWalks
import FLatticePaper.Tiles.BaseCaseTiling

/-! # Exact ordered physical contact at the second three-run exit

The even-child odd-parent P[2] bottom path and even-parent Q[0] top path
contain the same eastward block, which is precisely the physical common
boundary-edge set in the odd-parent orientation.
-/

namespace FLatticePaper.Tiles.ThreeTwoOrderedPhysicalJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeTwoEven
open StandardBoundary StackedPaths BoundaryWalks ThreeTwoStackedBlock

/-- The common block in the actual coordinate system, read eastwards. -/
def physicalBlock (k : ℕ) : List (GInt × GInt) :=
  edgesFrom (3 - den k, den k) (commonBlock k)

/-- The ordered block contains exactly the physical interval's directed edges. -/
theorem block_interval (k : ℕ) (e : GInt × GInt) :
    e ∈ physicalBlock k ↔
      ∃ x : ℤ, 3 - den k ≤ x ∧ x ≤ 0 ∧
        e = (((x, den k), (x + 1, den k)) : GInt × GInt) := by
  rw [physicalBlock, commonBlock, mem_edgesFrom_one]
  have hlen := common_block_length k
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : (j : ℤ) < (2 * (k + 1) : ℕ) := by exact_mod_cast hj
    refine ⟨3 - den k + (j : ℤ), ?_, ?_, rfl⟩ <;> omega
  · rintro ⟨x, hx, hx', rfl⟩
    let j : ℕ := (x - (3 - den k)).toNat
    have hjcast : (j : ℤ) = x - (3 - den k) := by
      dsimp [j]
      exact Int.toNat_of_nonneg (by omega)
    refine ⟨j, ?_, ?_⟩
    · omega
    · have hxj : 3 - den k + (j : ℤ) = x := by omega
      simp only [hxj]

/-- Exact agreement with both physical cell boundaries in their opposite orientations. -/
theorem block_physical_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ physicalBlock k ↔
      e ∈ (ThreeTwoPhysicalJ1.oddCells k).boundaryEdges ∧
        (e.2, e.1) ∈ (ThreeTwoPhysicalJ1.evenCells k).boundaryEdges := by
  exact (block_interval k e).trans (ThreeTwoPhysicalJ1.shared_edge_iff k e).symm

/-- Translation by the actual P[2] offset carries the normalized block to its physical start. -/
theorem physical_eq_normalized (k : ℕ) :
    physicalBlock k = (edgesFrom gOne (commonBlock k)).map
      (transE ((evenP (exitWord k)).getD 2 0)) := by
  have hs : gOne + (evenP (exitWord k)).getD 2 0 = (3 - den k, den k) := by
    rw [ThreeTwoEven.p2]
    apply Prod.ext
    · change 1 + (2 - den k) = 3 - den k
      omega
    · simp [gOne]
  unfold physicalBlock
  rw [← hs, edgesFrom_translate]

/-- The same ordered physical block is a sublist of both actual oriented parent paths. -/
theorem physical_block_sublists (k : ℕ) :
    (physicalBlock k).Sublist
      (edgesFrom ((evenP (exitWord k)).getD 2 0) (Bp (hWordOf (oddRun k) false))) ∧
    (physicalBlock k).Sublist
      (edgesFrom ((evenQ (exitWord k)).getD 0 0 + F2Word.sum (evenRight (evenRun k)))
        (Dp (hWordOf (evenRun k) true))) := by
  have hs := (actual_normalized_edge_block k)
  have hstart : gOne + (evenP (exitWord k)).getD 2 0 =
      (evenQ (exitWord k)).getD 0 0 + F2Word.sum (evenRight (evenRun k)) := by
    simpa only [add_comm] using (actual_block_start k).1
  constructor
  · rw [physical_eq_normalized]
    have h := hs.1.map (transE ((evenP (exitWord k)).getD 2 0))
    simpa only [← edgesFrom_translate, zero_add] using h
  · rw [physical_eq_normalized]
    have h := hs.2.map (transE ((evenP (exitWord k)).getD 2 0))
    simpa only [← edgesFrom_translate, hstart] using h

/-- Full ordered-interface agreement: both sublists and exact physical edge membership. -/
theorem ordered_physical_interface (k : ℕ) :
    (physicalBlock k).Sublist
      (edgesFrom ((evenP (exitWord k)).getD 2 0) (Bp (hWordOf (oddRun k) false))) ∧
    (physicalBlock k).Sublist
      (edgesFrom ((evenQ (exitWord k)).getD 0 0 + F2Word.sum (evenRight (evenRun k)))
        (Dp (hWordOf (evenRun k) true))) ∧
    ∀ e : GInt × GInt, e ∈ physicalBlock k ↔
      e ∈ (ThreeTwoPhysicalJ1.oddCells k).boundaryEdges ∧
        (e.2, e.1) ∈ (ThreeTwoPhysicalJ1.evenCells k).boundaryEdges := by
  exact ⟨(physical_block_sublists k).1, (physical_block_sublists k).2, block_physical_iff k⟩

end FLatticePaper.Tiles.ThreeTwoOrderedPhysicalJ1
