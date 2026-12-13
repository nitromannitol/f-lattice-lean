import FLatticePaper.Tiles.CorrectedLQOppStd2ThreePositive
import FLatticePaper.Tiles.CorrectedLQOppThreeReflection

/-! # Half-turn of the short correction after a first exit

Each negative stem, bridge and head is sent to the positive piece at the same
index. Both standard registers and the alternate head are reflected about their
own centres.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2ThreeReflection

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps SurgicalWeak ConnectedAltL

private abbrev O (w : Word) := domOdo (oddTile w)
private abbrev E (w : Word) := domOdo (evenTile w)
private abbrev AO (w : Word) := domOdo (altOddT w)
private abbrev AE (w : Word) := domOdo (altEvenT w)

/-- The negative short correction reflects into the positive correction at the same indices. -/
theorem negative_to_positive (w v q : Word) (hpre : stripTrailing Digit.three w = v ++ [Digit.two])
    (hreg : (!(stripTrailing Digit.three w).isEmpty &&
      (stripTrailing Digit.three w).all (fun x => decide (x = Digit.two))) = false)
    (hr2 : (regsAt (stripTrailing Digit.three w)).2 = some q)
    (y : Site) (hy : y ∈ evenLCells w false false) :
    TileHalfTurnStd.cEven (SiteInduction.curE w) - y ∈ evenLCells w true false := by
  have hr1 : (regsAt (stripTrailing Digit.three w)).1 = some v := by
    rw [hpre, WeakStepPaper.regsAt_snoc]
    rfl
  have hodd : (parentsAt v).current .odd = (parentsAt (stripTrailing Digit.three w)).odd :=
    (JointRot.parents_of_regs _).1 v hr1
  have heven : (parentsAt q).current .even = (parentsAt (stripTrailing Digit.three w)).even :=
    (JointRot.parents_of_regs _).2 q hr2
  rw [evenLCells, JointGlue.mem_pieceUnion] at hy
  obtain ⟨p, hp, hy⟩ := hy
  rw [TileHalfTurnL.eLP_eq _ _ _ _ _ _ false false hreg] at hp
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp
  rw [evenLCells, JointGlue.mem_pieceUnion]
  rcases hp with (⟨t, ht, rfl⟩ | rfl) | ⟨i, hi, rfl⟩
  · refine ⟨stdPiece (regOdo cellData O E (regsAt (stripTrailing Digit.three w)).1 true)
        (eStemPos w true t) (TileHalfTurnL.eAffAt w true (TileHalfTurnL.eStemC w true t)), ?_, ?_⟩
    · rw [TileHalfTurnL.eLP_eq _ _ _ _ _ _ true false hreg]
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
      exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
    · rw [JointRot.mem_placed] at hy ⊢
      simp only [stdPiece, hr1, regOdo, domOdo] at hy ⊢
      have hrel := TileHalfTurnL.eStem_rel w t
      rw [← hodd] at hrel
      have he : TileHalfTurnStd.cEven (SiteInduction.curE w) - y - eStemPos w true t =
          TileHalfTurnStd.cOdd (SiteInduction.curO v) - (y - eStemPos w false t) := by
        rw [hrel]
        abel
      rw [he]
      exact CorrectedLQOppThreeReflection.reflect_odd v _ hy
  · refine ⟨stdPiece (regOdo cellData O E (regsAt (stripTrailing Digit.three w)).2 false)
        (TileHalfTurnL.eBridgePos w true) (TileHalfTurnL.eAffAt w true (TileHalfTurnL.eBridgeC w true)), ?_, ?_⟩
    · rw [TileHalfTurnL.eLP_eq _ _ _ _ _ _ true false hreg]
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
      exact Or.inl (Or.inr trivial)
    · rw [JointRot.mem_placed] at hy ⊢
      simp only [stdPiece, hr2, regOdo, domOdo] at hy ⊢
      have hrel := TileHalfTurnL.eBridge_rel w
      rw [← heven] at hrel
      have he : TileHalfTurnStd.cEven (SiteInduction.curE w) - y - TileHalfTurnL.eBridgePos w true =
          TileHalfTurnStd.cEven (SiteInduction.curE q) - (y - TileHalfTurnL.eBridgePos w false) := by
        rw [hrel]
        abel
      rw [he]
      exact CorrectedLQOppThreeReflection.reflect_even q _ hy
  · refine ⟨stdPiece (regOdo cellData AO AE (regsAt (stripTrailing Digit.three w)).1 true)
        (eHeadPos w true i) (TileHalfTurnL.eAffAt w true (TileHalfTurnL.eHeadC w true i)), ?_, ?_⟩
    · rw [TileHalfTurnL.eLP_eq _ _ _ _ _ _ true false hreg]
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
      exact Or.inr ⟨i, hi, rfl⟩
    · rw [JointRot.mem_placed] at hy ⊢
      simp only [stdPiece, hr1, regOdo, domOdo] at hy ⊢
      exact CorrectedLQThreesHeadReflect.positive_of_negative w v Digit.two (by decide) hpre i y hy

end FLatticePaper.Tiles.CorrectedLQOppStd2ThreeReflection
