import FLatticePaper.Tiles.ThreeOneStackedBlock
import FLatticePaper.Tiles.ThreeOnePhysicalJ1
import FLatticePaper.Tiles.ThreeOneOrderedJ1
import FLatticePaper.Tiles.BoundaryWalks
import FLatticePaper.Tiles.BaseCaseTiling

/-! # Exact ordered physical contact at the first three-run exit

The odd-child even-parent Q[2] bottom path and odd-parent P[0] top path
contain the same eastward block. Reversing its edges gives exactly the odd
parent's physical boundary orientation.
-/

namespace FLatticePaper.Tiles.ThreeOneOrderedPhysicalJ1

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open StandardBoundary StackedPaths BoundaryWalks ThreeOneStackedBlock

/-- The physical common block, read eastwards. -/
def physicalBlock (k : ℕ) : List (GInt × GInt) :=
  edgesFrom (2 - denominator k, denominator k + 1) (commonBlock k)

/-- The block's step count is the odd parent's denominator. -/
theorem common_block_length (k : ℕ) : ((2 * (k + 2) : ℕ) : ℤ) = denominator k := by
  simp [denominator, Nat.cast_add, Nat.cast_mul]
  ring

/-- The block contains exactly the literal eastward interval. -/
theorem block_interval (k : ℕ) (e : GInt × GInt) :
    e ∈ physicalBlock k ↔
      ∃ x : ℤ, 2 - denominator k ≤ x ∧ x ≤ 1 ∧
        e = (((x, denominator k + 1), (x + 1, denominator k + 1)) : GInt × GInt) := by
  rw [physicalBlock, commonBlock, mem_edgesFrom_one]
  have hlen := common_block_length k
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : (j : ℤ) < (2 * (k + 2) : ℕ) := by exact_mod_cast hj
    refine ⟨2 - denominator k + (j : ℤ), ?_, ?_, rfl⟩ <;> omega
  · rintro ⟨x, hx, hx', rfl⟩
    let j : ℕ := (x - (2 - denominator k)).toNat
    have hjcast : (j : ℤ) = x - (2 - denominator k) := by
      dsimp [j]
      exact Int.toNat_of_nonneg (by omega)
    refine ⟨j, ?_, ?_⟩
    · omega
    · have hxj : 2 - denominator k + (j : ℤ) = x := by omega
      simp only [hxj]

private theorem swap_eq (e : GInt × GInt) (a b : GInt) :
    (e.2, e.1) = (b, a) ↔ e = (a, b) := by
  rcases e with ⟨x, y⟩
  simp only [Prod.mk.injEq]
  tauto

/-- Exact agreement with the physical boundary edges, in opposite orientations. -/
theorem block_physical_iff (k : ℕ) (e : GInt × GInt) :
    e ∈ physicalBlock k ↔
      (e.2, e.1) ∈ (ThreeOnePhysicalJ1.oddCells k).boundaryEdges ∧
        e ∈ (ThreeOnePhysicalJ1.evenCells k).boundaryEdges := by
  constructor
  · intro hm
    obtain ⟨x, hx, hx', rfl⟩ := (block_interval k e).1 hm
    exact ThreeOnePhysicalJ1.interval_edge k x ⟨hx, hx'⟩
  · rintro ⟨ho, he⟩
    have hw := (ThreeOnePhysicalJ1.shared_edge_iff k (e.2, e.1)).1
      ⟨ho, by simpa only [Prod.mk.eta] using he⟩
    obtain ⟨x, hx, hx', heq⟩ := hw
    apply (block_interval k e).2
    exact ⟨x, hx, hx', (swap_eq e _ _).mp heq⟩

/-- The actual Q[2] offset carries the normalized block to the physical start. -/
theorem physical_eq_normalized (k : ℕ) :
    physicalBlock k = (edgesFrom gOne (commonBlock k)).map
      (transE ((oddQ (exitWord k)).getD 2 0)) := by
  have hs : gOne + (oddQ (exitWord k)).getD 2 0 =
      (2 - denominator k, denominator k + 1) := by
    rw [(ThreeOnePhysicalJ1.actual_offsets k).2]
    apply Prod.ext
    · change 1 + (1 - denominator k) = 2 - denominator k
      omega
    · simp [gOne]
  unfold physicalBlock
  rw [← hs, edgesFrom_translate]

/-- The physical block is a sublist of both actual oriented parent paths. -/
theorem physical_block_sublists (k : ℕ) :
    (physicalBlock k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 2 0) (Bp (hWordOf (run k) true))) ∧
    (physicalBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k)))
        (Dp (hWordOf (run k) false))) := by
  have hw := register_words k
  have hs : (edgesFrom gOne (commonBlock k)).Sublist
        (edgesFrom 0 (Bp (hWordOf (run k) true))) ∧
      (edgesFrom gOne (commonBlock k)).Sublist
        (edgesFrom gOne (Dp (hWordOf (run k) false))) := by
    rw [hw.2, hw.1]
    exact common_edge_block k
  have hstart : gOne + (oddQ (exitWord k)).getD 2 0 =
      (oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k)) := by
    have hn := (ThreeOneOrderedJ1.normalized_starts k).2
    exact ((sub_eq_iff_eq_add).mp hn).symm
  constructor
  · rw [physical_eq_normalized]
    have h := hs.1.map (transE ((oddQ (exitWord k)).getD 2 0))
    simpa only [← edgesFrom_translate, zero_add] using h
  · rw [physical_eq_normalized]
    have h := hs.2.map (transE ((oddQ (exitWord k)).getD 2 0))
    simpa only [← edgesFrom_translate, hstart] using h

/-- Exact physical membership and the two ordered sublist conclusions. -/
theorem ordered_physical_interface (k : ℕ) :
    (physicalBlock k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 2 0) (Bp (hWordOf (run k) true))) ∧
    (physicalBlock k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddRight (run k)))
        (Dp (hWordOf (run k) false))) ∧
    ∀ e : GInt × GInt, e ∈ physicalBlock k ↔
      (e.2, e.1) ∈ (ThreeOnePhysicalJ1.oddCells k).boundaryEdges ∧
        e ∈ (ThreeOnePhysicalJ1.evenCells k).boundaryEdges := by
  exact ⟨(physical_block_sublists k).1, (physical_block_sublists k).2, block_physical_iff k⟩

end FLatticePaper.Tiles.ThreeOneOrderedPhysicalJ1
