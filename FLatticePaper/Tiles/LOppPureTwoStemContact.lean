import FLatticePaper.Tiles.LOppPureTwoExceptions

/-! # Contact of the first two positive stems

The first stem meets the next stem at their standard corner sites. -/

namespace FLatticePaper.Tiles.LOppPureTwoStemContact

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps SurgicalWeak
open LOppPureTwoGeometry

private abbrev O (w : Word) := domOdo (oddTile w)
private abbrev E (w : Word) := domOdo (evenTile w)

/-- A positive standard stem. -/
def positiveStem (m r j : ℕ) : Piece :=
  JointRot.eStem cellData O E (word m r) true j

private theorem mem_positiveStem (m r j : ℕ) (y : Site) :
    y ∈ (positiveStem m r j).placed ↔
      y - ConnectedAltL.eStemPos (word m r) true j ∈ oddTile (LBaseHeads.twos m) := by
  rw [positiveStem, JointRot.mem_placed]
  change y - ConnectedAltL.eStemPos (word m r) true j ∈
      (regOdo cellData O E (regsAt (stripTrailing Digit.three (word m r))).1 true).dom ↔ _
  rw [word_strip, registers_twos]
  rfl

private theorem zero_mem_odd (m : ℕ) : (0 : Site) ∈ oddTile (LBaseHeads.twos m) := by
  rw [SiteBase.oddTile_rep_two]
  change ((0 : ℤ), (0 : ℤ)) ∈ nstairN (2 * (m : ℤ) + 3)
  rw [BaseTileProps.mem_nstairN_ab, BaseTileProps.mem_nstairF_ab _ (by omega)]
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  left
  omega

private theorem period_mem_odd (m : ℕ) : A m ∈ oddTile (LBaseHeads.twos m) := by
  rw [SiteBase.oddTile_rep_two]
  change (2 * (m : ℤ) + 4, 2 * (m : ℤ) + 2) ∈ nstairN (2 * (m : ℤ) + 3)
  rw [BaseTileProps.mem_nstairN_ab, BaseTileProps.mem_nstairF_ab _ (by omega)]
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  left
  omega

/-- The first two stems meet outside their exceptions at local zero and the
first odd period. -/
theorem first_stem_contact (m k : ℕ) :
    let first := positiveStem m (k + 1) 0
    let second := positiveStem m (k + 1) 1
    ∃ y : Site, y ∈ first.placed ∧ y ∉ first.exc ∧
      y ∈ second.placed ∧ y ∉ second.exc ∧
      y - first.off = 0 ∧ y - second.off = A m := by
  dsimp only
  have hoff : ConnectedAltL.eStemPos (word m (k + 1)) true 1 + A m =
      ConnectedAltL.eStemPos (word m (k + 1)) true 0 := by
    rw [stem_offset m (k + 1) 1 (by omega), stem_offset m (k + 1) 0 (by omega)]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel
  let y := ConnectedAltL.eStemPos (word m (k + 1)) true 0
  refine ⟨y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_positiveStem]
    have hy : y - ConnectedAltL.eStemPos (word m (k + 1)) true 0 = 0 := by dsimp [y]; abel
    rw [hy]
    exact zero_mem_odd m
  · change y ∉ (∅ : Set Site)
    exact Set.notMem_empty _
  · rw [mem_positiveStem]
    have hy : y - ConnectedAltL.eStemPos (word m (k + 1)) true 1 = A m := by dsimp [y]; rw [← hoff]; abel
    rw [hy]
    exact period_mem_odd m
  · change y ∉ (∅ : Set Site)
    exact Set.notMem_empty _
  · change y - ConnectedAltL.eStemPos (word m (k + 1)) true 0 = 0
    dsimp [y]
    abel
  · change y - ConnectedAltL.eStemPos (word m (k + 1)) true 1 = A m
    dsimp [y]
    rw [← hoff]
    abel

end FLatticePaper.Tiles.LOppPureTwoStemContact
