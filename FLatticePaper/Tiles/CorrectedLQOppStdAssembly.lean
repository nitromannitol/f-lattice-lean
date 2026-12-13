import FLatticePaper.Tiles.CorrectedLQOppTwoBoth
import FLatticePaper.Tiles.LOppShort

/-! # Standard opposite restriction after a first exit

The non-base and pure-base predecessor restrictions together prove the standard
opposite-subcopy property for every even correction whose last exit is one.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppStdAssembly

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily LCorrecProps
open CorrectedLQOppStd CorrectedLQOpp

/-- The standard opposite overlap is contained in the selected even-register copy. -/
theorem opp_sub_std : CorrectedLQOppStd.OppSubStd := by
  intro u hdef _ hlast plus y hy hcopy
  obtain ⟨v, s, k, hs, rfl⟩ := hdef
  have hpre : stripTrailing Digit.three (v ++ [s] ++ List.replicate k Digit.three) = v ++ [s] :=
    JointRot.strip_of_defined _ _ hs v k
  have hs1 : s = Digit.one := by
    rw [hpre] at hlast
    simpa only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] using hlast
  subst s
  by_cases hb : IsBase v
  · rcases hb with hempty | hall3 | hall2
    · subst v
      exact CorrectedLQOppTwoBoth.opp_sub 0 k plus y hy hcopy
    · by_cases hempty : v = []
      · subst v
        exact CorrectedLQOppTwoBoth.opp_sub 0 k plus y hy hcopy
      · have hlen : 1 ≤ v.length := by
          cases v with
          | nil => exact (hempty rfl).elim
          | cons a rest => simp
        have he : v = List.replicate v.length Digit.three := List.eq_replicate_iff.2 ⟨rfl, hall3⟩
        rw [he] at hy hcopy ⊢
        exact CorrectedLQOppThreeBoth.opp_sub v.length k hlen plus y hy hcopy
    · have he : v = List.replicate v.length Digit.two := List.eq_replicate_iff.2 ⟨rfl, hall2⟩
      rw [he] at hy hcopy ⊢
      exact CorrectedLQOppTwoBoth.opp_sub v.length k plus y hy hcopy
  · cases v with
    | nil => exact (hb (Or.inl rfl)).elim
    | cons x xs =>
      have hp : CorrectedEvenPlacement.stemPrefix ((x :: xs) ++ [Digit.one] ++ List.replicate k Digit.three) =
          (x :: xs) ++ [CorrectedPlacementFrames.exit true] := by
        simpa only [CorrectedEvenPlacement.stemPrefix, CorrectedPlacementFrames.exit, if_true] using hpre
      have hcopy' : y - (if plus then
            p0Off (((x :: xs) ++ [Digit.one] ++ List.replicate k Digit.three) ++ [Digit.three]) .q1DMinus -
              p0Off (((x :: xs) ++ [Digit.one] ++ List.replicate k Digit.three) ++ [Digit.three]) .q1DPlus
          else p0Off (((x :: xs) ++ [Digit.one] ++ List.replicate k Digit.three) ++ [Digit.three]) .q1DPlus -
              p0Off (((x :: xs) ++ [Digit.one] ++ List.replicate k Digit.three) ++ [Digit.three]) .q1DMinus) ∈
          evenTile ((x :: xs) ++ [Digit.one] ++ List.replicate k Digit.three) := by
        simpa only [oppStd] using hcopy
      have h := LOppShort.opp_sub x xs _ hb hp plus y hy hcopy'
      simpa only [oppStd, oppSub] using h

end FLatticePaper.Tiles.CorrectedLQOppStdAssembly
