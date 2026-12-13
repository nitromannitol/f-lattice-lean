import FLatticePaper.Tiles.CorrectedLQOppStd2ThreeBoth

/-! # Standard opposite restriction after an exit two

The non-base predecessor result and the remaining pure-three base family give
the complete two-subcopy restriction after an exit two.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStd2Assembly

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps
open CorrectedLQOppStd2

/-- The opposite overlap is covered by the two selected copies, which meet. -/
theorem opp_sub_std2 : CorrectedLQOppStd2.OppSubStd2 := by
  intro u hdef hn hlast hprelast hguard plus
  obtain ⟨v, s, k, hs, rfl⟩ := hdef
  have hpre : stripTrailing Digit.three (v ++ [s] ++ List.replicate k Digit.three) = v ++ [s] :=
    JointRot.strip_of_defined _ _ hs v k
  have hs2 : s = Digit.two := by
    rw [hpre] at hprelast
    simpa only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] using hprelast
  subst s
  have hk : 1 ≤ k := CorrectedLQOppStd2BaseFrame.trailing_nonzero v k hlast
  by_cases hb : IsBase v
  · have hguard' : (v ++ [Digit.two]).all (fun d => decide (d = Digit.two)) = false := by
      rw [← hpre]
      exact hguard
    obtain ⟨m, hm, he⟩ := CorrectedLQOppStd2BaseFrame.base_predecessor v hb hguard'
    cases m with
    | zero => omega
    | succ m =>
      rw [he]
      exact CorrectedLQOppStd2ThreeBoth.opp_sub_std2_base m k hk plus
  · cases v with
    | nil => exact (hb (Or.inl rfl)).elim
    | cons x xs =>
      have hp : CorrectedEvenPlacement.stemPrefix ((x :: xs) ++ [Digit.two] ++ List.replicate k Digit.three) =
          (x :: xs) ++ [CorrectedPlacementFrames.exit false] := by
        simpa only [CorrectedEvenPlacement.stemPrefix, CorrectedPlacementFrames.exit, Bool.false_eq_true, if_false] using hpre
      exact LOppContact.opp_sub_std2_of_nonbase_head x xs _ hb hp hn hlast plus

end FLatticePaper.Tiles.CorrectedLQOppStd2Assembly
