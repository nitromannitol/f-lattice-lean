import FLatticePaper.Tiles.ThreeOneHorizontal
import FLatticePaper.Tiles.ThreeTwoEven

/-! The nonperiod pairs of even-parent copies in the two ordinary odd children. -/

namespace FLatticePaper.Tiles.SameParentOddExits

open FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause ChildGlue MixedPieces

private abbrev w₁ := ThreeOneHorizontal.exitWord
private abbrev r₁ := ThreeOneHorizontal.run
private abbrev d₁ := ThreeOneHorizontal.denominator

private theorem first_offsets (k : ℕ) :
    (oddQ (w₁ k)).getD 0 0 = (2 * d₁ k, 2) ∧
    (oddQ (w₁ k)).getD 1 0 = (3 * d₁ k + 1, 3) ∧
    (oddQ (w₁ k)).getD 2 0 = (1 - d₁ k, d₁ k + 1) ∧
    (oddQ (w₁ k)).getD 3 0 = (2, d₁ k + 2) := by
  have hph : phase (w₁ k) = 1 := by
    simp [phase, w₁, ThreeOneHorizontal.exitWord, ThreeOneHorizontal.run, List.count_replicate]
  have hp : (parentsAt (w₁ k)).odd = ⟨1, d₁ k⟩ := by
    dsimp [w₁, ThreeOneHorizontal.exitWord, ThreeOneHorizontal.run, d₁, ThreeOneHorizontal.denominator]
    rw [parentsAt_append_singleton]
    exact BaseTileProps.cur_odd_three (k + 1)
  have hq : (parentsAt (w₁ k)).even = ⟨1, d₁ k + 1⟩ := by
    dsimp [w₁, ThreeOneHorizontal.exitWord, ThreeOneHorizontal.run, d₁, ThreeOneHorizontal.denominator]
    rw [parentsAt_append_singleton]
    change (parentsAt (List.replicate (k + 1) Digit.three)).current .even = _
    rw [BaseTileProps.cur_even_three]
    congr 1
  simp [oddQ, qOffsetsOdd, hph, hp, hq, texV1Odd, texV1Even, texV2, Prod.ext_iff]
  all_goals omega

private theorem first_tile (k : ℕ) : evenTile (r₁ k) = stairF (d₁ k + 1) := by
  dsimp [r₁, ThreeOneHorizontal.run, d₁, ThreeOneHorizontal.denominator]
  rw [SiteBase.evenTile_rep_three]
  congr 1

private abbrev firstQ (k i : ℕ) : Tile := shift (evenTile (r₁ k)) ((oddQ (w₁ k)).getD i 0)

/-- Three nonperiod cross-pairs at the first odd exit have disjoint full site sets. -/
theorem first_separated (k : ℕ) :
    Disjoint (firstQ k 0) (firstQ k 2) ∧ Disjoint (firstQ k 1) (firstQ k 2) ∧
      Disjoint (firstQ k 1) (firstQ k 3) := by
  have hd : 4 ≤ d₁ k := by dsimp [d₁, ThreeOneHorizontal.denominator]; omega
  have hstair : 3 ≤ d₁ k + 1 := by omega
  obtain ⟨h0, h1, h2, h3⟩ := first_offsets k
  simp only [firstQ, first_tile, h0, h1, h2, h3]
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
  all_goals
    rintro ⟨x, y⟩ ha hb
    simp only [Standard.mem_shift, Prod.mk_sub_mk, BaseTileProps.mem_stairF_ab _ hstair] at ha hb
    omega

/-- The remaining nonperiod cross-pair at the first odd exit shares a full cell. -/
theorem first_common_cell (k : ℕ) :
    (d₁ k + 1, d₁ k + 2) ∈ shift (cellTileOf (evenTile (r₁ k))) ((oddQ (w₁ k)).getD 0 0) ∧
    (d₁ k + 1, d₁ k + 2) ∈ shift (cellTileOf (evenTile (r₁ k))) ((oddQ (w₁ k)).getD 3 0) := by
  have hd : 4 ≤ d₁ k := by dsimp [d₁, ThreeOneHorizontal.denominator]; omega
  have hstair : 3 ≤ d₁ k + 1 := by omega
  obtain ⟨h0, _, _, h3⟩ := first_offsets k
  simp only [Standard.mem_shift, first_tile, h0, h3, Prod.mk_sub_mk, sub_self]
  have hn₁ : d₁ k + 1 - 2 * d₁ k = 1 - d₁ k := by omega
  have hn₂ : d₁ k + 2 - 2 = d₁ k := by omega
  have hn₃ : d₁ k + 1 - 2 = d₁ k - 1 := by omega
  rw [hn₁, hn₂, hn₃]
  constructor
  all_goals
    refine Finset.mem_filter.mpr ⟨(BaseTileProps.mem_stairF_ab _ hstair _ _).mpr (by omega), ?_⟩
    intro z hz
    simp only [cellCorners, gOne, gI, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    all_goals apply (BaseTileProps.mem_stairF_ab _ hstair _ _).mpr; omega

private abbrev w₂ := ThreeTwoEven.exitWord
private abbrev r₂ := ThreeTwoEven.evenRun
private abbrev d₂ := ThreeTwoEven.den

private theorem second_offsets (k : ℕ) :
    (oddQ (w₂ k)).getD 0 0 = 0 ∧
    (oddQ (w₂ k)).getD 1 0 = (d₂ k - 1, 1) ∧
    (oddQ (w₂ k)).getD 2 0 = (d₂ k + 1, d₂ k + 3) ∧
    (oddQ (w₂ k)).getD 3 0 = (2 * d₂ k, d₂ k + 4) := by
  have hp : (parentsAt (w₂ k)).odd = ⟨1, d₂ k⟩ := by
    dsimp [w₂, ThreeTwoEven.exitWord, ThreeTwoEven.oddRun, d₂, ThreeTwoEven.den, ThreeTwoEven.halfDen]
    rw [parentsAt_append_singleton]
    change (parentsAt (List.replicate (k + 1) Digit.three)).current .odd = _
    rw [BaseTileProps.cur_odd_three]
    congr 1
  have hq : (parentsAt (w₂ k)).even = ⟨1, d₂ k - 1⟩ := by
    dsimp [w₂, ThreeTwoEven.exitWord, ThreeTwoEven.oddRun, d₂, ThreeTwoEven.den, ThreeTwoEven.halfDen]
    rw [parentsAt_append_singleton]
    change (parentsAt (List.replicate (k + 1) Digit.three)).even = _
    rw [BaseTileProps.parents_three]
    push_cast
    ring
  simp [oddQ, qOffsetsOdd, ThreeTwoEven.phase_exit, hp, hq, texV1Odd, texV1Even, texV2, Prod.ext_iff]
  all_goals omega

private theorem second_tile (k : ℕ) : evenTile (r₂ k) = stairF (d₂ k - 1) := by
  rw [r₂, ThreeTwoEven.evenRun, SiteBase.evenTile_rep_three]
  congr 1
  simp [d₂, ThreeTwoEven.den, ThreeTwoEven.halfDen]
  ring

private abbrev secondQ (k i : ℕ) : Tile := shift (evenTile (r₂ k)) ((oddQ (w₂ k)).getD i 0)

/-- At the second odd exit the two period pairs lie in disjoint groups of sites. -/
theorem second_separated (k : ℕ) :
    Disjoint (secondQ k 0) (secondQ k 2) ∧ Disjoint (secondQ k 0) (secondQ k 3) ∧
    Disjoint (secondQ k 1) (secondQ k 2) ∧ Disjoint (secondQ k 1) (secondQ k 3) := by
  have hd : 4 ≤ d₂ k := by dsimp [d₂, ThreeTwoEven.den, ThreeTwoEven.halfDen]; omega
  have hstair : 3 ≤ d₂ k - 1 := by omega
  obtain ⟨h0, h1, h2, h3⟩ := second_offsets k
  simp only [secondQ, second_tile, h0, h1, h2, h3]
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
    Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
  all_goals
    rintro ⟨x, y⟩ ha hb
    simp only [Standard.mem_shift, sub_zero, Prod.mk_sub_mk, BaseTileProps.mem_stairF_ab _ hstair] at ha hb
    omega

end FLatticePaper.Tiles.SameParentOddExits
