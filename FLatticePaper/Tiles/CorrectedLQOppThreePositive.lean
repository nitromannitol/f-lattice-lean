import FLatticePaper.Tiles.CorrectedLQOppThreeOffsets

/-! # Positive opposite restriction after a first exit from threes

A positive short L-correction over a nonempty pure-three register meets its
opposite even tile only in the selected even-register copy. The statement
includes the first exit, before any trailing three.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppThreePositive

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps SurgicalWeak ConnectedAltL
open CorrectedLQOppThreeRegisters CorrectedLQOppThreeSelect
open CorrectedLQOppStd CorrectedLQOpp

/-- The positive `OppSubStd` restriction for a nonempty pure-three predecessor. -/
theorem opp_sub_positive (m k : ℕ) (hm : 1 ≤ m) (y : Site) :
    let w := word m k
    y ∈ evenLCells w true false → y - oppStd (w ++ [Digit.three]) true ∈ evenTile w →
      y - oppStd (w ++ [Digit.three]) true - q0Off w (oppSub true) ∈
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom := by
  dsimp only
  let v := List.replicate m Digit.three
  let w := word m k
  let d : ℤ := 2 * m + 2
  change y ∈ evenLCells w true false → y - oppStd (w ++ [Digit.three]) true ∈ evenTile w →
    y - oppStd (w ++ [Digit.three]) true - q0Off w (oppSub true) ∈
      (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom
  intro hy hcopy
  have hpre : stripTrailing Digit.three w = v ++ [Digit.one] :=
    JointRot.strip_of_defined _ _ (by decide) v k
  have hcnt : trailingCount Digit.three w = k :=
    CorrectedLQThreesHeadFrame.trailing_count v Digit.one (by decide) k
  have hreg : (!(stripTrailing Digit.three w).isEmpty &&
      (stripTrailing Digit.three w).all (fun x => decide (x = Digit.two))) = false := by
    rw [hpre]
    simp
  have hr1 : (regsAt (stripTrailing Digit.three w)).1 = some v := by
    rw [hpre, WeakStepPaper.regsAt_snoc]
    rfl
  have hr2 : (regsAt (stripTrailing Digit.three w)).2 = some v := by
    rw [hpre, WeakStepPaper.regsAt_snoc]
    rfl
  have hoff := CorrectedLQOppThreeOffsets.offsets m k 0 0
  change eStemPos w true 0 = _ ∧ TileHalfTurnL.eBridgePos w true = _ ∧
    eHeadPos w true 0 = _ ∧ oppStd (w ++ [Digit.three]) true = B d - A d ∧
    q0Off w (oppSub true) = A d at hoff
  obtain ⟨_, hbridge, _, hopp, htarget⟩ := hoff
  rw [hopp, htarget, register_domain m k]
  rw [evenLCells, JointGlue.mem_pieceUnion] at hy
  obtain ⟨p, hp, hy⟩ := hy
  rw [TileHalfTurnL.eLP_eq _ _ _ _ _ _ true false hreg] at hp
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp
  rcases hp with (⟨t, _, rfl⟩ | rfl) | ⟨i, hi, rfl⟩
  · rw [JointRot.mem_placed] at hy
    simp only [stdPiece, hr1, regOdo, domOdo] at hy
    have hstem := (CorrectedLQOppThreeOffsets.offsets m k t 0).1
    change eStemPos w true t = (t : ℤ) • A d at hstem
    have he : (y - eStemPos w true t) + ((t : ℤ) + 1) • A d - B d =
        y - oppStd (w ++ [Digit.three]) true := by
      rw [hstem, hopp]
      simp only [add_smul, one_smul]
      abel
    have h := CorrectedLQOppThreePieces.stem m k t hm (y - eStemPos w true t) hy
    dsimp only at h
    rw [he, hopp] at h
    exact h (by simpa only [hopp] using hcopy)
  · rw [JointRot.mem_placed] at hy
    simp only [stdPiece, hr2, regOdo, domOdo] at hy
    have he : (y - TileHalfTurnL.eBridgePos w true) + ((k : ℤ) + 2) • A d - B d =
        y - oppStd (w ++ [Digit.three]) true := by
      rw [hbridge, hopp]
      have hsum : ((k : ℤ) + 2) • A d = ((k : ℤ) + 1) • A d + A d := by
        rw [show (k : ℤ) + 2 = ((k : ℤ) + 1) + 1 by ring, add_smul, one_smul]
      rw [hsum]
      abel
    have h := CorrectedLQOppThreePieces.bridge m k hm (y - TileHalfTurnL.eBridgePos w true) hy
    dsimp only at h
    rw [he, hopp] at h
    exact h (by simpa only [hopp] using hcopy)
  · rw [JointRot.mem_placed] at hy
    simp only [stdPiece, hr1, regOdo, domOdo] at hy
    rw [hcnt] at hi
    simp only [Bool.false_eq_true, if_false] at hi
    have hhead := (CorrectedLQOppThreeOffsets.offsets m k 0 i).2.2.1
    change eHeadPos w true i = U d k + ((i : ℤ) + 1) • B d at hhead
    have hi' : (i : ℤ) + 1 ≤ 2 * (k : ℤ) + 1 := by omega
    have he : (y - eHeadPos w true i) + U d k + A d + (((i : ℤ) + 1) - 1) • B d =
        y - oppStd (w ++ [Digit.three]) true := by
      rw [hhead, hopp]
      simp only [add_smul, one_smul, add_sub_cancel_right]
      abel
    have h := CorrectedLQOppThreePieces.head m k ((i : ℤ) + 1) hm (by omega) hi'
      (y - eHeadPos w true i) hy
    dsimp only at h
    rw [he, hopp] at h
    exact h (by simpa only [hopp] using hcopy)

end FLatticePaper.Tiles.CorrectedLQOppThreePositive
