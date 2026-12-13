import FLatticePaper.Tiles.Even211CandidateBounds

/-! A bounded gap-reader certificate implies the converse row inclusion. -/
namespace FLatticePaper.Tiles.Even211GapBridge
open FLatticePaper FLatticePaper.Tiles
open ConnectedRowSegments AlternateEvenTwoOneOneCoverCondition
open Even211ArithmeticReader Even211CandidateBounds Even211RowConnectivity Even211RowReaderBridge

/-- Test whether a cell is covered by one of the saved row intervals. -/
def covered (c : GInt) : Bool := segments.any fun s =>
  decide (c.2 = s.row ∧ s.left ≤ c.1 ∧ c.1 ≤ s.right)

theorem covered_iff (c : GInt) : covered c = true ↔ c ∈ rowUnion segments := by
  rcases c with ⟨x,y⟩
  simp only [covered, List.any_eq_true, decide_eq_true_eq, mem_rowUnion_iff, mem_cells]

/-- Check a block of rows, skipping covered cells before reading the candidate. -/
def checkBlock (start count : ℕ) : Bool :=
  (List.range count).all fun y => (List.range 47).all fun x =>
    let c : GInt := ((x : ℤ) - 20, ((start + y : ℕ) : ℤ))
    covered c || !cellRead c

set_option maxRecDepth 8192 in
/-- A passing block covers each candidate cell in its rows. -/
theorem block_covers (start count : ℕ) (hblock : checkBlock start count = true)
    (c : GInt) (hc : c ∈ candidate) (hlo : (start : ℤ) ≤ c.2)
    (hhi : c.2 < ((start + count : ℕ) : ℤ)) : c ∈ rowUnion segments := by
  obtain ⟨u,v⟩ := c
  have hb := candidate_bounds (u,v) hc
  let x : ℕ := (u + 20).toNat
  let y : ℕ := (v - (start : ℤ)).toNat
  have hx : x < 47 := by dsimp [x]; omega
  have hy : y < count := by dsimp [y]; simp only [Nat.cast_add] at hhi; omega
  have heq : ((x : ℤ) - 20, ((start + y : ℕ) : ℤ)) = (u,v) := by
    simp only [Prod.mk.injEq, Nat.cast_add]
    constructor <;> dsimp [x,y] <;> omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp hblock y (List.mem_range.mpr hy))
    x (List.mem_range.mpr hx)
  change (covered ((x : ℤ) - 20, ((start + y : ℕ) : ℤ)) ||
    !cellRead ((x : ℤ) - 20, ((start + y : ℕ) : ℤ))) = true at h
  rw [heq] at h
  have hcell := (candidate_iff (u,v)).mp hc
  simp only [hcell, Bool.not_true, Bool.or_false] at h
  exact (covered_iff (u,v)).mp h

end FLatticePaper.Tiles.Even211GapBridge
