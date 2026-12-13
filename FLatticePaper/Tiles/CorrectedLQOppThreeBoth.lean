import FLatticePaper.Tiles.CorrectedLQOppThreeReflection

/-! # Both signs of the opposite restriction over threes

The negative overlap reflects to the positive overlap. The centre of the
selected even-register copy carries the offset at the first odd period to the
offset at twice the second odd period.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppThreeBoth

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps SurgicalWeak SurgicalDict
open CorrectedLQOpp CorrectedLQOppStd CorrectedLQOppThreeRegisters
open CorrectedLQOppThreeReflection

private theorem even_register_some (m k : ℕ) : ∃ q : Word, (regsAt (word m k)).2 = some q := by
  cases k with
  | zero =>
    refine ⟨List.replicate m Digit.three, ?_⟩
    simp only [word, List.replicate_zero, List.append_nil, WeakStepPaper.regsAt_snoc]
    rfl
  | succ k =>
    refine ⟨word m k, ?_⟩
    rw [word_succ, WeakStepPaper.regsAt_snoc]
    rfl

/-- The selected even-register domain is invariant under its parent centre. -/
theorem register_reflect (m k : ℕ) (z : Site)
    (hz : z ∈ (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
      (regsAt (word m k)).2 false).dom) :
    TileHalfTurnStd.cEven (parentsAt (word m k)).even - z ∈
      (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
        (regsAt (word m k)).2 false).dom := by
  obtain ⟨q, hq⟩ := even_register_some m k
  have hp : SiteInduction.curE q = (parentsAt (word m k)).even := (JointRot.parents_of_regs _).2 q hq
  rw [hq] at hz ⊢
  simp only [regOdo, domOdo] at hz ⊢
  rw [← hp]
  exact reflect_even q z hz

/-- The two selected offsets differ from the even-child centre by the register centre. -/
theorem selected_centre (w : Word) (hphase : W1Odd w = true) :
    TileHalfTurnStd.cEven (SiteInduction.curE w) - q0Off w (oppSub true) - q0Off w (oppSub false) =
      TileHalfTurnStd.cEven (parentsAt w).even := by
  apply Prod.ext <;>
    simp [oppSub, q0Off, offsetQ0, hphase, TileHalfTurnStd.cEven, SiteInduction.curE,
      vP1, vP2, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2] <;> ring

/-- Opposite offsets of the two signs are negatives of one another. -/
theorem opposite_neg (w : Word) : oppStd w false = -oppStd w true := by
  simp only [oppStd, Bool.false_eq_true, if_false, if_true]
  abel

/-- The negative `OppSubStd` restriction for a nonempty pure-three predecessor. -/
theorem opp_sub_negative (m k : ℕ) (hm : 1 ≤ m) (y : Site) :
    let w := word m k
    y ∈ evenLCells w false false → y - oppStd (w ++ [Digit.three]) false ∈ evenTile w →
      y - oppStd (w ++ [Digit.three]) false - q0Off w (oppSub false) ∈
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom := by
  dsimp only
  let v := List.replicate m Digit.three
  let w := word m k
  let C := TileHalfTurnStd.cEven (SiteInduction.curE w)
  change y ∈ evenLCells w false false → y - oppStd (w ++ [Digit.three]) false ∈ evenTile w →
    y - oppStd (w ++ [Digit.three]) false - q0Off w (oppSub false) ∈
      (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom
  intro hy hcopy
  have hpre : stripTrailing Digit.three w = v ++ [Digit.one] :=
    JointRot.strip_of_defined _ _ (by decide) v k
  have hpositive : C - y ∈ evenLCells w true false := negative_to_positive w v hpre y hy
  have hposcopy : C - y - oppStd (w ++ [Digit.three]) true ∈ evenTile w := by
    have h := reflect_even w (y - oppStd (w ++ [Digit.three]) false) hcopy
    have he : C - y - oppStd (w ++ [Digit.three]) true =
        C - (y - oppStd (w ++ [Digit.three]) false) := by
      rw [opposite_neg]
      abel
    rw [he]
    exact h
  have hpos := CorrectedLQOppThreePositive.opp_sub_positive m k hm (C - y) hpositive hposcopy
  have h := register_reflect m k (C - y - oppStd (w ++ [Digit.three]) true - q0Off w (oppSub true)) hpos
  have he : TileHalfTurnStd.cEven (parentsAt w).even -
        (C - y - oppStd (w ++ [Digit.three]) true - q0Off w (oppSub true)) =
      y - oppStd (w ++ [Digit.three]) false - q0Off w (oppSub false) := by
    have hc := selected_centre w (CorrectedLQOppThreeRegisters.phase m k)
    change C - q0Off w (oppSub true) - q0Off w (oppSub false) = _ at hc
    rw [← hc, opposite_neg]
    abel
  rw [he] at h
  exact h

/-- The two-sign `OppSubStd` restriction for a nonempty pure-three predecessor. -/
theorem opp_sub (m k : ℕ) (hm : 1 ≤ m) (plus : Bool) (y : Site) :
    let w := word m k
    y ∈ evenLCells w plus false → y - oppStd (w ++ [Digit.three]) plus ∈ evenTile w →
      y - oppStd (w ++ [Digit.three]) plus - q0Off w (oppSub plus) ∈
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom := by
  cases plus
  · exact opp_sub_negative m k hm y
  · exact CorrectedLQOppThreePositive.opp_sub_positive m k hm y

end FLatticePaper.Tiles.CorrectedLQOppThreeBoth
