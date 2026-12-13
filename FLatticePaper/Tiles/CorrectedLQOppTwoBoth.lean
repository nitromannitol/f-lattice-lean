import FLatticePaper.Tiles.CorrectedLQOppTwoPositive
import FLatticePaper.Tiles.CorrectedLQOppThreeBoth

/-! # Both signs of the opposite restriction over twos

The negative overlap reflects to the positive overlap. The centre of the
selected even-register copy carries the offset at the first odd period to the
offset at twice the second odd period.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoBoth

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps SurgicalWeak SurgicalDict
open CorrectedLQOpp CorrectedLQOppStd CorrectedLQOppTwoRegisters
open CorrectedLQOppThreeReflection CorrectedLQOppThreeBoth

private theorem even_register_some (m k : ℕ) : ∃ q : Word, (regsAt (word m k)).2 = some q := by
  cases k with
  | zero =>
    refine ⟨List.replicate m Digit.two, ?_⟩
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

/-- The negative `OppSubStd` restriction for a pure-two predecessor. -/
theorem opp_sub_negative (m k : ℕ) (y : Site) :
    let w := word m k
    y ∈ evenLCells w false false → y - oppStd (w ++ [Digit.three]) false ∈ evenTile w →
      y - oppStd (w ++ [Digit.three]) false - q0Off w (oppSub false) ∈
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom := by
  dsimp only
  let v := List.replicate m Digit.two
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
  have hpos := CorrectedLQOppTwoPositive.opp_sub_positive m k (C - y) hpositive hposcopy
  have h := register_reflect m k (C - y - oppStd (w ++ [Digit.three]) true - q0Off w (oppSub true)) hpos
  have he : TileHalfTurnStd.cEven (parentsAt w).even -
        (C - y - oppStd (w ++ [Digit.three]) true - q0Off w (oppSub true)) =
      y - oppStd (w ++ [Digit.three]) false - q0Off w (oppSub false) := by
    have hc := selected_centre w (CorrectedLQOppTwoRegisters.phase m k)
    change C - q0Off w (oppSub true) - q0Off w (oppSub false) = _ at hc
    rw [← hc, opposite_neg]
    abel
  rw [he] at h
  exact h

/-- The two-sign `OppSubStd` restriction for a pure-two predecessor. -/
theorem opp_sub (m k : ℕ) (plus : Bool) (y : Site) :
    let w := word m k
    y ∈ evenLCells w plus false → y - oppStd (w ++ [Digit.three]) plus ∈ evenTile w →
      y - oppStd (w ++ [Digit.three]) plus - q0Off w (oppSub plus) ∈
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom := by
  cases plus
  · exact opp_sub_negative m k y
  · exact CorrectedLQOppTwoPositive.opp_sub_positive m k y

end FLatticePaper.Tiles.CorrectedLQOppTwoBoth
