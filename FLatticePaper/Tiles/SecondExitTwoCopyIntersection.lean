import FLatticePaper.Tiles.TwoThreeEvenOrderedDispatch
import FLatticePaper.Tiles.SubCriteria

/-! The shared cells of the two-copy parent at the second ordinary odd and swapped even exits. -/

namespace FLatticePaper.Tiles.SecondExitTwoCopyIntersection

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction SurgicalWeak
open MixedPieces ChildGlue ThreeTwoEven BoundaryTransport

private theorem den_ge (k : ℕ) : 4 ≤ den k := by dsimp [den, halfDen]; omega

private theorem odd_tile (k : ℕ) : oddTile (oddRun k) = ladderF (den k) := by
  rw [oddRun, SiteBase.oddTile_rep_three (k + 1) (by omega)]
  congr 1

/-- The two actual ordinary odd-child P copies share exactly a three-by-three site square. -/
theorem ordinary_sites (k : ℕ) (x y : ℤ) :
    ((x,y) : Site) ∈ shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD 0 0) ∧
      ((x,y) : Site) ∈ shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD 1 0) ↔
    den k ≤ x ∧ x ≤ den k + 2 ∧ den k + 1 ≤ y ∧ y ≤ den k + 3 := by
  rw [Standard.mem_shift, Standard.mem_shift, odd_tile,
    (ThreeTwoOddVerticalJ1.translated_placements k).1,
    (ThreeTwoOddVerticalReflectedJ2.reflected_placements k).1]
  simp only [Prod.mk_sub_mk]
  rw [BaseTileProps.mem_ladderF_ab _ (den_ge k), BaseTileProps.mem_ladderF_ab _ (den_ge k)]
  have hd := den_ge k
  omega

/-- The shared cell anchors form the corresponding two-by-two square. -/
theorem ordinary_cells (k : ℕ) (x y : ℤ) :
    ((x,y) : Site) ∈ ThreeTwoOddOrderedDispatch.oddCells k 0 ∧
      ((x,y) : Site) ∈ ThreeTwoOddOrderedDispatch.oddCells k 1 ↔
    den k ≤ x ∧ x ≤ den k + 1 ∧ den k + 1 ≤ y ∧ y ≤ den k + 2 := by
  change ((x,y) : Site) ∈ shift (cellTileOf (oddTile (oddRun k))) ((oddP (exitWord k)).getD 0 0) ∧
    ((x,y) : Site) ∈ shift (cellTileOf (oddTile (oddRun k))) ((oddP (exitWord k)).getD 1 0) ↔ _
  have hshift (a : Site) :
      cellTileOf (shift (oddTile (oddRun k)) a) =
        shift (cellTileOf (oddTile (oddRun k))) a :=
    SeamSymm.cellTileOf_shift _ _
  rw [← hshift _, ← hshift _, SubCriteria.mem_cellTileOf_iff, SubCriteria.mem_cellTileOf_iff]
  constructor
  · rintro ⟨ha, hb⟩
    have hc : ((x,y) : Site) ∈ cellCorners (x,y) := by simp [cellCorners]
    have hd : ((x+1,y+1) : Site) ∈ cellCorners (x,y) := by
      simp [cellCorners, gOne, gI, Prod.mk_add_mk]
    have hlo := (ordinary_sites k x y).1 ⟨ha hc, hb hc⟩
    have hhi := (ordinary_sites k (x+1) (y+1)).1 ⟨ha hd, hb hd⟩
    omega
  · intro h
    have allCorners (c : Site) (hc : c ∈ cellCorners (x,y)) :
        c ∈ shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD 0 0) ∧
          c ∈ shift (oddTile (oddRun k)) ((oddP (exitWord k)).getD 1 0) := by
      simp only [cellCorners, Finset.mem_insert, Finset.mem_singleton, gOne, gI, Prod.mk_add_mk,
        add_zero, zero_add] at hc
      rcases hc with rfl | rfl | rfl | rfl
      all_goals apply (ordinary_sites k _ _).2; omega
    exact ⟨fun c hc => (allCorners c hc).1, fun c hc => (allCorners c hc).2⟩

/-- The site motion for the swap uses the odd child fraction of the same exit. -/
theorem swapped_offset (k : ℕ) :
    TwoThreeEvenOrderedDispatch.turnOffset k = (2 * den k + 1, 2 * den k - 4) := by
  have hpo : (parentsAt (exitWord k)).odd = fracOdd (oddRun k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).1 _ (by rw [registers_exit])
  have hpe : (parentsAt (exitWord k)).even = fracEven (evenRun k) :=
    (WeakStepAssembly.regsAt_parents (exitWord k)).2 _ (by rw [registers_exit])
  have hp : fracOdd (oddRun k) = ⟨1, den k⟩ := by
    dsimp [fracOdd, oddRun, den, halfDen]
    rw [BaseTileProps.cur_odd_three]
    congr 1
  have hq : fracEven (evenRun k) = ⟨1, den k - 1⟩ := by
    dsimp [fracEven, evenRun, den, halfDen]
    rw [BaseTileProps.cur_even_three]
    congr 1
    ring
  ext <;> simp [TwoThreeEvenOrderedDispatch.turnOffset, Parents.current, Parents.combine, hpo, hpe,
    hp, hq, tF, tV]
  all_goals ring

/-- The two actual swapped even-child Q copies share exactly the turned four cells. -/
theorem swapped_cells (k : ℕ) (x y : ℤ) :
    ((x,y) : Site) ∈ TwoThreeEvenOrderedDispatch.targetEvenCells k 0 ∧
      ((x,y) : Site) ∈ TwoThreeEvenOrderedDispatch.targetEvenCells k 1 ↔
    den k - 2 ≤ x ∧ x ≤ den k - 1 ∧ 3 * den k - 4 ≤ y ∧ y ≤ 3 * den k - 3 := by
  have h0 := (TwoThreeEvenOrderedDispatch.target_copies k 1 0).2
  have h1 := (TwoThreeEvenOrderedDispatch.target_copies k 0 0).2
  change shift (rotCells (ThreeTwoOddOrderedDispatch.oddCells k 1))
    (TwoThreeEvenOrderedDispatch.turnOffset k) = TwoThreeEvenOrderedDispatch.targetEvenCells k 0 at h0
  change shift (rotCells (ThreeTwoOddOrderedDispatch.oddCells k 0))
    (TwoThreeEvenOrderedDispatch.turnOffset k) = TwoThreeEvenOrderedDispatch.targetEvenCells k 1 at h1
  rw [← h0, ← h1, Standard.mem_shift, Standard.mem_shift, mem_rotCells, mem_rotCells, swapped_offset]
  simp only [Prod.mk_sub_mk, rotCInv]
  rw [and_comm, ordinary_cells]
  omega

end FLatticePaper.Tiles.SecondExitTwoCopyIntersection
