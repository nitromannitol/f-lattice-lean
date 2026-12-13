import FLatticePaper.Tiles.CorrectedLQOppStd2ThreeOffsets

/-! # Positive opposite coverage after a two following threes

The positive short correction meets its opposite even tile only in the
unshifted even-register copy or the odd-register copy at `V`.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2ThreePositive

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps SurgicalWeak ConnectedAltL
open CorrectedLQOppStd2ThreeRegisters CorrectedLQOppStd2ThreeSelect
open CorrectedLQOppStd CorrectedLQOpp CorrectedLQOppStd2

/-- Positive `OppSubStd2` coverage for a nonempty pure-three predecessor. -/
theorem opp_sub_positive (m k : ℕ) (hk : 1 ≤ k) (y : Site) :
    let w := word m k
    y ∈ evenLCells w true false → y - oppStd (w ++ [Digit.three]) true ∈ evenTile w →
      y - oppStd (w ++ [Digit.three]) true - q0Off w (oppSub true) ∈
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom ∨
      y - oppStd (w ++ [Digit.three]) true - pSubOff w true ∈
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).1 true).dom := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let w := word m k
  let d : ℤ := 2 * (m + 1 : ℕ) + 2
  change y ∈ evenLCells w true false → y - oppStd (w ++ [Digit.three]) true ∈ evenTile w →
    y - oppStd (w ++ [Digit.three]) true - q0Off w (oppSub true) ∈
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom ∨
      y - oppStd (w ++ [Digit.three]) true - pSubOff w true ∈
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).1 true).dom
  intro hy hcopy
  have hpre : stripTrailing Digit.three w = v ++ [Digit.two] :=
    JointRot.strip_of_defined _ _ (by decide) v k
  have hcnt : trailingCount Digit.three w = k :=
    CorrectedLQThreesHeadFrame.trailing_count v Digit.two (by decide) k
  have hreg : (!(stripTrailing Digit.three w).isEmpty &&
      (stripTrailing Digit.three w).all (fun x => decide (x = Digit.two))) = false := by
    rw [hpre]
    simp [v]
  have hr1 : (regsAt (stripTrailing Digit.three w)).1 = some v := by
    rw [hpre, WeakStepPaper.regsAt_snoc]
    rfl
  have hr2 : (regsAt (stripTrailing Digit.three w)).2 = some (List.replicate m Digit.three) := by
    rw [hpre, WeakStepPaper.regsAt_snoc]
    change (regsAt v).2 = some (List.replicate m Digit.three)
    dsimp only [v]
    rw [List.replicate_succ', WeakStepPaper.regsAt_snoc]
    rfl
  have hoff := CorrectedLQOppStd2ThreeOffsets.offsets m k 0 0
  change eStemPos w true 0 = _ ∧ TileHalfTurnL.eBridgePos w true = 0 ∧
    eHeadPos w true 0 = _ ∧ oppStd (w ++ [Digit.three]) true = A d + B d ∧
    q0Off w (oppSub true) = 0 ∧ pSubOff w true = V d k at hoff
  obtain ⟨_, hbridge, _, hopp, hq, hp⟩ := hoff
  rw [hopp, hq, hp, register_domain m k, odd_register_domain m k]
  simp only [sub_zero]
  rw [evenLCells, JointGlue.mem_pieceUnion] at hy
  obtain ⟨p, hp', hy⟩ := hy
  rw [TileHalfTurnL.eLP_eq _ _ _ _ _ _ true false hreg] at hp'
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp'
  rcases hp' with (⟨t, _, rfl⟩ | rfl) | ⟨i, hi, rfl⟩
  · rw [JointRot.mem_placed] at hy
    simp only [stdPiece, hr1, regOdo, domOdo] at hy
    have hstem := (CorrectedLQOppStd2ThreeOffsets.offsets m k t 0).1
    change eStemPos w true t = U d k - (t : ℤ) • A d at hstem
    have he : (y - eStemPos w true t) + U d k - ((t : ℤ) + 1) • A d - B d =
        y - oppStd (w ++ [Digit.three]) true := by
      rw [hstem, hopp]
      simp only [add_smul, one_smul]
      abel
    have h := CorrectedLQOppStd2ThreePieces.actual_stem m k t (y - eStemPos w true t) hy
    dsimp only at h
    rw [he, hopp] at h
    exact h (by simpa only [hopp] using hcopy)
  · rw [JointRot.mem_placed] at hy
    simp only [stdPiece, hr2, regOdo, domOdo] at hy
    have he : (y - TileHalfTurnL.eBridgePos w true) - A d - B d =
        y - oppStd (w ++ [Digit.three]) true := by
      rw [hbridge, hopp]
      simp only [sub_zero]
      abel
    have h := CorrectedLQOppStd2ThreePieces.actual_bridge m k (y - TileHalfTurnL.eBridgePos w true) hy
    dsimp only at h
    rw [he, hopp] at h
    exact h (by simpa only [hopp] using hcopy)
  · rw [JointRot.mem_placed] at hy
    simp only [stdPiece, hr1, regOdo, domOdo] at hy
    rw [hcnt] at hi
    simp only [Bool.false_eq_true, if_false] at hi
    have hhead := (CorrectedLQOppStd2ThreeOffsets.offsets m k 0 i).2.2.1
    change eHeadPos w true i = ((1, -1) : Site) + ((i : ℤ) + 1) • B d at hhead
    have hi' : (i : ℤ) + 1 ≤ 2 * (k : ℤ) + 1 := by omega
    have he : (y - eHeadPos w true i) + ((1, -1) : Site) - A d + (((i : ℤ) + 1) - 1) • B d =
        y - oppStd (w ++ [Digit.three]) true := by
      rw [hhead, hopp]
      simp only [add_smul, one_smul, add_sub_cancel_right]
      abel
    have h := CorrectedLQOppStd2ThreePieces.head m k hk ((i : ℤ) + 1) (by omega) hi'
      (y - eHeadPos w true i) hy
    dsimp only at h
    rw [he, hopp] at h
    exact h (by simpa only [hopp] using hcopy)

end FLatticePaper.Tiles.CorrectedLQOppStd2ThreePositive
