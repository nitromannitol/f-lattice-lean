import FLatticePaper.Tiles.CorrectedLQOppStd2ThreeReflection
import FLatticePaper.Tiles.CorrectedLQOppThreeBoth

/-! # Both signs of opposite coverage after a two following threes

The two selected copies are transported by the half-turn about their own
register centres. Their common-site property follows after a trailing three.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2ThreeBoth

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps SurgicalWeak SurgicalDict
open CorrectedLQOppStd2ThreeRegisters CorrectedLQOppStd2ThreeReflection
open CorrectedLQOppStd CorrectedLQOpp CorrectedLQOppStd2

private theorem reflect_even_register (w q : Word) (hq : (regsAt w).2 = some q) (z : Site)
    (hz : z ∈ (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
      (regsAt w).2 false).dom) :
    TileHalfTurnStd.cEven (parentsAt w).even - z ∈
      (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
        (regsAt w).2 false).dom := by
  have hp : SiteInduction.curE q = (parentsAt w).even := (JointRot.parents_of_regs w).2 q hq
  rw [hq] at hz ⊢
  simp only [regOdo, domOdo] at hz ⊢
  rw [← hp]
  exact CorrectedLQOppThreeReflection.reflect_even q z hz

private theorem reflect_odd_register (w p : Word) (hp : (regsAt w).1 = some p) (z : Site)
    (hz : z ∈ (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
      (regsAt w).1 true).dom) :
    TileHalfTurnStd.cOdd (parentsAt w).odd - z ∈
      (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u))
        (regsAt w).1 true).dom := by
  have he : SiteInduction.curO p = (parentsAt w).odd := (JointRot.parents_of_regs w).1 p hp
  rw [hp] at hz ⊢
  simp only [regOdo, domOdo] at hz ⊢
  rw [← he]
  exact CorrectedLQOppThreeReflection.reflect_odd p z hz

/-- The two selected even-copy offsets differ from the child centre by the even-register centre. -/
theorem even_selected_centre (w : Word) (hphase : W1Odd w = false) :
    TileHalfTurnStd.cEven (SiteInduction.curE w) - q0Off w (oppSub true) - q0Off w (oppSub false) =
      TileHalfTurnStd.cEven (parentsAt w).even := by
  apply Prod.ext <;>
    simp [oppSub, q0Off, offsetQ0, hphase, TileHalfTurnStd.cEven, SiteInduction.curE,
      vP1, vP2, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2] <;> ring

/-- The selected odd-copy offsets differ from the child centre by the odd-register centre. -/
theorem odd_selected_centre (w : Word) (hphase : W1Odd w = false) :
    TileHalfTurnStd.cEven (SiteInduction.curE w) - pSubOff w true - pSubOff w false =
      TileHalfTurnStd.cOdd (parentsAt w).odd := by
  apply Prod.ext <;>
    simp [pSubOff, q0Off, offsetQ0, hphase, TileHalfTurnStd.cEven, TileHalfTurnStd.cOdd,
      SiteInduction.curE, vP2, vQ1, vQ2, Parents.current, Parents.combine,
      texV1Odd, texV1Even, texV2] <;> ring

/-- The negative overlap lies in the negative selected even or odd copy. -/
theorem opp_sub_negative (m k : ℕ) (hk : 1 ≤ k) (y : Site) :
    let w := word m k
    y ∈ evenLCells w false false → y - oppStd (w ++ [Digit.three]) false ∈ evenTile w →
      y - oppStd (w ++ [Digit.three]) false - q0Off w (oppSub false) ∈
          (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom ∨
        y - oppStd (w ++ [Digit.three]) false - pSubOff w false ∈
          (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).1 true).dom := by
  dsimp only
  let v := List.replicate (m + 1) Digit.three
  let q := List.replicate m Digit.three
  let w := word m k
  let C := TileHalfTurnStd.cEven (SiteInduction.curE w)
  change y ∈ evenLCells w false false → y - oppStd (w ++ [Digit.three]) false ∈ evenTile w →
    y - oppStd (w ++ [Digit.three]) false - q0Off w (oppSub false) ∈
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom ∨
      y - oppStd (w ++ [Digit.three]) false - pSubOff w false ∈
        (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).1 true).dom
  intro hy hcopy
  have hpre : stripTrailing Digit.three w = v ++ [Digit.two] :=
    JointRot.strip_of_defined _ _ (by decide) v k
  have hreg : (!(stripTrailing Digit.three w).isEmpty &&
      (stripTrailing Digit.three w).all (fun x => decide (x = Digit.two))) = false := by
    rw [hpre]
    simp [v]
  have hr2 : (regsAt (stripTrailing Digit.three w)).2 = some q := by
    rw [hpre, WeakStepPaper.regsAt_snoc]
    change (regsAt v).2 = some q
    dsimp only [v, q]
    rw [List.replicate_succ', WeakStepPaper.regsAt_snoc]
    rfl
  have hpositive : C - y ∈ evenLCells w true false := negative_to_positive w v q hpre hreg hr2 y hy
  have hposcopy : C - y - oppStd (w ++ [Digit.three]) true ∈ evenTile w := by
    have h := CorrectedLQOppThreeReflection.reflect_even w (y - oppStd (w ++ [Digit.three]) false) hcopy
    have he : C - y - oppStd (w ++ [Digit.three]) true =
        C - (y - oppStd (w ++ [Digit.three]) false) := by
      rw [CorrectedLQOppThreeBoth.opposite_neg]
      abel
    rw [he]
    exact h
  have hpos := CorrectedLQOppStd2ThreePositive.opp_sub_positive m k hk (C - y) hpositive hposcopy
  obtain ⟨⟨p, hp⟩, ⟨r, hr⟩⟩ := JointRot.regs_some w (nonbase m k)
  rcases hpos with hQ | hP
  · left
    have h := reflect_even_register w r hr _ hQ
    have he : TileHalfTurnStd.cEven (parentsAt w).even -
        (C - y - oppStd (w ++ [Digit.three]) true - q0Off w (oppSub true)) =
      y - oppStd (w ++ [Digit.three]) false - q0Off w (oppSub false) := by
      have hc := even_selected_centre w (phase m k)
      change C - q0Off w (oppSub true) - q0Off w (oppSub false) = _ at hc
      rw [← hc, CorrectedLQOppThreeBoth.opposite_neg]
      abel
    rwa [he] at h
  · right
    have h := reflect_odd_register w p hp _ hP
    have he : TileHalfTurnStd.cOdd (parentsAt w).odd -
        (C - y - oppStd (w ++ [Digit.three]) true - pSubOff w true) =
      y - oppStd (w ++ [Digit.three]) false - pSubOff w false := by
      have hc := odd_selected_centre w (phase m k)
      change C - pSubOff w true - pSubOff w false = _ at hc
      rw [← hc, CorrectedLQOppThreeBoth.opposite_neg]
      abel
    rwa [he] at h

/-- Two-sign opposite coverage for a nonempty pure-three predecessor. -/
theorem coverage (m k : ℕ) (hk : 1 ≤ k) (plus : Bool) (y : Site) :
    let w := word m k
    y ∈ evenLCells w plus false → y - oppStd (w ++ [Digit.three]) plus ∈ evenTile w →
      y - oppStd (w ++ [Digit.three]) plus - q0Off w (oppSub plus) ∈
          (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom ∨
        y - oppStd (w ++ [Digit.three]) plus - pSubOff w plus ∈
          (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).1 true).dom := by
  cases plus
  · exact opp_sub_negative m k hk y
  · exact CorrectedLQOppStd2ThreePositive.opp_sub_positive m k hk y

/-- Both conjuncts of `OppSubStd2` for a nonempty pure-three predecessor. -/
theorem opp_sub_std2_base (m k : ℕ) (hk : 1 ≤ k) (plus : Bool) :
    let w := word m k
    (∀ y ∈ evenLCells w plus false, y - oppStd (w ++ [Digit.three]) plus ∈ evenTile w →
      y - oppStd (w ++ [Digit.three]) plus - q0Off w (oppSub plus) ∈
          (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom ∨
        y - oppStd (w ++ [Digit.three]) plus - pSubOff w plus ∈
          (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).1 true).dom) ∧
      ∃ z : Site, z - q0Off w (oppSub plus) ∈
          (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom ∧
        z - pSubOff w plus ∈
          (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).1 true).dom := by
  dsimp only
  let w := word m k
  change (∀ y ∈ evenLCells w plus false, y - oppStd (w ++ [Digit.three]) plus ∈ evenTile w →
      y - oppStd (w ++ [Digit.three]) plus - q0Off w (oppSub plus) ∈
          (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom ∨
        y - oppStd (w ++ [Digit.three]) plus - pSubOff w plus ∈
          (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).1 true).dom) ∧
      ∃ z : Site, z - q0Off w (oppSub plus) ∈
          (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).2 false).dom ∧
        z - pSubOff w plus ∈
          (regOdo cellData (fun u => domOdo (oddTile u)) (fun u => domOdo (evenTile u)) (regsAt w).1 true).dom
  refine ⟨fun y hy hcopy => coverage m k hk plus y hy hcopy, ?_⟩
  have hlast : w.getLast? = some Digit.three := by
    cases k with
    | zero => omega
    | succ k =>
      change (word m (k + 1)).getLast? = some Digit.three
      rw [word_succ]
      simp
  have hsplit : w.dropLast ++ [Digit.three] = w := List.dropLast_append_getLast? _ hlast
  have hnonbase : ¬ IsBase (w.dropLast ++ [Digit.three]) := by
    rw [hsplit]
    exact nonbase m k
  have h := LOppContact.opposite_subcopies_meet w.dropLast hnonbase plus
  simpa only [hsplit] using h

end FLatticePaper.Tiles.CorrectedLQOppStd2ThreeBoth
