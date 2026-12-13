import FLatticePaper.Tiles.CorrectedLQAdjSideStdAssembly
import FLatticePaper.Tiles.CorrectedLQBaseLastHead
import FLatticePaper.Tiles.LAltShort

/-! # The elongated correction against the adjacent alternate copy

The base predecessor cases reduce to the short correction or its last head.
The nonbase cases use the corresponding alternate overlap containment.
-/

namespace FLatticePaper.Tiles.CorrectedLQAdjSideAltAssembly

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps LCorrecRecursion CorrectedLQ
open CorrectedLQAdjSideStdAssembly

/-- The elongated correction after `2^m 1 3^k` is inside the even tile
where it meets the adjacent alternate copy. -/
theorem twos_one_inside (m k : ℕ) (plus : Bool) (y : Site) :
    let u := List.replicate m Digit.two ++ [Digit.one] ++ List.replicate k Digit.three
    y ∈ evenLCells u plus true → y - adjAlt (u ++ [Digit.three]) plus ∈ evenTile u →
      y ∈ evenTile u := by
  dsimp only
  let u := List.replicate m Digit.two ++ [Digit.one] ++ List.replicate k Digit.three
  have hpre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one] :=
    JointRot.strip_of_defined _ _ (by decide) _ _
  intro hy ha
  by_cases hs : y ∈ evenLCells u plus false
  · exact twos_one_subset m k plus hs
  · have hl := CorrectedLQAdjSideAlt.long_last_or_short u plus hy hs
    exact CorrectedLQBaseLastHead.last_head_inside u m hpre plus y hl ha

/-- For either exit after a nonempty pure-three predecessor, the elongated
correction is inside the even tile on its adjacent alternate overlap. -/
theorem threes_exit_inside (m k : ℕ) (hm : 1 ≤ m) (s : Digit) (hs : s ≠ Digit.three)
    (plus : Bool) (y : Site) :
    let u := List.replicate m Digit.three ++ [s] ++ List.replicate k Digit.three
    y ∈ evenLCells u plus true → y - adjAlt (u ++ [Digit.three]) plus ∈ evenTile u →
      y ∈ evenTile u := by
  dsimp only
  let v := List.replicate m Digit.three
  let u := v ++ [s] ++ List.replicate k Digit.three
  have hcount : trailingCount Digit.three u = k :=
    CorrectedLQThreesHeadFrame.trailing_count v s hs k
  have hi : CorrectedLQFam.lastIdx u = 2 * (k + 1) - 1 := by
    rw [CorrectedLQFam.lastIdx, hcount]
    omega
  intro hy ha
  by_cases hshort : y ∈ evenLCells u plus false
  · exact threes_exit_subset m k hm s hs plus hshort
  · have hl := CorrectedLQAdjSideAlt.long_last_or_short u plus hy hshort
    have hp := JointRot.mem_placed.mp hl
    change y - ConnectedAltL.eHeadPos u plus (CorrectedLQFam.lastIdx u) ∈
      headE (stripTrailing Digit.three u) at hp
    rw [hi] at hp
    exact CorrectedLQThreesHeadWord.adjacent_last_head_subset m k s hs hm plus y hp ha

set_option maxHeartbeats 400000 in
/-- Outside pure-two stripped prefixes, the elongated even correction meets
its adjacent alternate copy on the kept vertical side, for both signs. -/
theorem adj_side_alt : CorrectedLQ.AdjSideAlt := by
  intro u hdef _ hfam plus y hy ha
  obtain ⟨v, s, k, hs, rfl⟩ := hdef
  have hpre : stripTrailing Digit.three (v ++ [s] ++ List.replicate k Digit.three) = v ++ [s] :=
    JointRot.strip_of_defined _ _ hs v k
  by_cases hv : IsBase v
  · apply CorrectedLQOverlapSide.adj_side_of_mem_evenTile _ plus y _ ha
    by_cases he : v = []
    · subst v
      cases s with
      | one => simpa using twos_one_inside 0 k plus y hy ha
      | two =>
        exfalso
        apply hfam
        rw [hpre]
        simp
      | three => exact (hs rfl).elim
    · rcases hv with hv | hthree | htwo
      · exact (he hv).elim
      · have hm : 1 ≤ v.length := List.length_pos_iff.mpr he
        have hr : v = List.replicate v.length Digit.three := List.eq_replicate_iff.mpr ⟨rfl, hthree⟩
        rw [hr] at hy ha ⊢
        exact threes_exit_inside v.length k hm s hs plus y hy ha
      · have hr : v = List.replicate v.length Digit.two := List.eq_replicate_iff.mpr ⟨rfl, htwo⟩
        cases s with
        | one =>
          rw [hr] at hy ha ⊢
          exact twos_one_inside v.length k plus y hy ha
        | two =>
          exfalso
          apply hfam
          rw [hpre]
          intro d hd
          simp only [List.mem_append, List.mem_singleton] at hd
          rcases hd with hd | rfl
          · exact htwo d hd
          · rfl
        | three => exact (hs rfl).elim
  · cases v with
    | nil => exact (hv (Or.inl rfl)).elim
    | cons x xs =>
      cases s with
      | one =>
        have hp : CorrectedEvenPlacement.stemPrefix ((x :: xs) ++ [Digit.one] ++ List.replicate k Digit.three) =
            (x :: xs) ++ [CorrectedPlacementFrames.exit true] := by
          simpa [CorrectedEvenPlacement.stemPrefix, CorrectedPlacementFrames.exit] using hpre
        exact LAltShort.adj_side_alt _ x xs true hp hv plus y hy ha
      | two =>
        have hp : CorrectedEvenPlacement.stemPrefix ((x :: xs) ++ [Digit.two] ++ List.replicate k Digit.three) =
            (x :: xs) ++ [CorrectedPlacementFrames.exit false] := by
          simpa [CorrectedEvenPlacement.stemPrefix, CorrectedPlacementFrames.exit] using hpre
        exact LAltShort.adj_side_alt _ x xs false hp hv plus y hy ha
      | three => exact (hs rfl).elim

end FLatticePaper.Tiles.CorrectedLQAdjSideAltAssembly
