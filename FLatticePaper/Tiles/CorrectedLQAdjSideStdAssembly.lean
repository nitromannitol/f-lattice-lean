import FLatticePaper.Tiles.CorrectedLQAdjSideAlt
import FLatticePaper.Tiles.CorrectedLQNonbaseFeet
import FLatticePaper.Tiles.CorrectedLQBaseHeadShort
import FLatticePaper.Tiles.CorrectedLQThreesHeadWord

/-! # The short correction against the adjacent standard copy

The short correction lies in the even tile for each base predecessor. The
nonbase and pure-two cases use their corresponding geometric containments.
-/

namespace FLatticePaper.Tiles.CorrectedLQAdjSideStdAssembly

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps LCorrecRecursion CorrectedLQ
open CorrectedChildColumns

private abbrev eHead := JointRot.eHead cellData (fun v => domOdo (oddTile v))
  (fun v => domOdo (evenTile v)) (fun v => domOdo (altOddT v)) (fun v => domOdo (altEvenT v))

/-- Containment of the feet and every short head gives containment of the
whole short correction. -/
theorem short_subset_of_heads (u : Word) (hn : ¬ IsBase (stripTrailing Digit.three u))
    (plus : Bool)
    (hh : ∀ i < 2 * (trailingCount Digit.three u + 1) - 1,
      ∀ y ∈ (eHead u plus i).placed, y ∈ evenTile u) :
    evenLCells u plus false ⊆ evenTile u := by
  intro y hy
  unfold evenLCells at hy
  rw [JointRot.evenLPieces_split] at hy
  obtain ⟨p, hp, hpy⟩ := JointGlue.mem_pieceUnion.mp hy
  rcases List.mem_append.mp hp with hf | hh'
  · have hfoot : y ∈ evenFoot u plus := by
      exact JointGlue.mem_pieceUnion.mpr ⟨p, hf, hpy⟩
    exact CorrectedLQNonbaseFeet.evenFoot_subset u hn plus hfoot
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hh'
    have hi' := List.mem_range.mp hi
    simp only [Bool.false_eq_true, if_false] at hi'
    exact hh i hi' y hpy

/-- The prefix ending in one is nonbase, including the empty predecessor. -/
theorem one_exit_nonbase (v : Word) : ¬ IsBase (v ++ [Digit.one]) := by
  rintro (h | h | h)
  · simp at h
  · have h' := h Digit.one (by simp)
    cases h'
  · have h' := h Digit.one (by simp)
    cases h'

/-- A nonempty pure-three predecessor followed by two is nonbase. -/
theorem threes_two_nonbase (m : ℕ) (hm : 1 ≤ m) :
    ¬ IsBase (List.replicate m Digit.three ++ [Digit.two]) := by
  rintro (h | h | h)
  · simp at h
  · have h' := h Digit.two (by simp)
    cases h'
  · have hm' : m ≠ 0 := by omega
    have hmem : Digit.three ∈ List.replicate m Digit.three ++ [Digit.two] := by
      simp [hm']
    have h' := h Digit.three hmem
    cases h'

/-- The short correction after `2^m 1 3^k` is contained in its even tile. -/
theorem twos_one_subset (m k : ℕ) (plus : Bool) :
    let u := List.replicate m Digit.two ++ [Digit.one] ++ List.replicate k Digit.three
    evenLCells u plus false ⊆ evenTile u := by
  let u := List.replicate m Digit.two ++ [Digit.one] ++ List.replicate k Digit.three
  have hpre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one] :=
    JointRot.strip_of_defined _ _ (by decide) _ _
  have hcount : trailingCount Digit.three u = k :=
    CorrectedLQThreesHeadFrame.trailing_count (List.replicate m Digit.two) Digit.one (by decide) k
  apply short_subset_of_heads u (by rw [hpre]; exact one_exit_nonbase _) plus
  intro i hi
  apply CorrectedLQBaseHeadShort.short_inside u m hpre i _ plus
  rw [hcount] at hi ⊢
  omega

/-- Both exits after a nonempty pure-three predecessor have all their short
heads and feet inside the even tile. -/
theorem threes_exit_subset (m k : ℕ) (hm : 1 ≤ m) (s : Digit) (hs : s ≠ Digit.three)
    (plus : Bool) :
    let u := List.replicate m Digit.three ++ [s] ++ List.replicate k Digit.three
    evenLCells u plus false ⊆ evenTile u := by
  let v := List.replicate m Digit.three
  let u := v ++ [s] ++ List.replicate k Digit.three
  have hpre : stripTrailing Digit.three u = v ++ [s] := JointRot.strip_of_defined _ _ hs v k
  have hcount : trailingCount Digit.three u = k :=
    CorrectedLQThreesHeadFrame.trailing_count v s hs k
  have hn : ¬ IsBase (stripTrailing Digit.three u) := by
    rw [hpre]
    cases s with
    | one => exact one_exit_nonbase v
    | two => exact threes_two_nonbase m hm
    | three => exact (hs rfl).elim
  apply short_subset_of_heads u hn plus
  intro i hi y hy
  have hi' : i < 2 * (k + 1) - 1 := by rw [hcount] at hi; exact hi
  apply CorrectedLQThreesHeadWord.short_head_subset m k i s hs hm hi' plus y
  have h := JointRot.mem_placed.mp hy
  change y - ConnectedAltL.eHeadPos u plus i ∈ headE (stripTrailing Digit.three u) at h
  exact h

set_option maxHeartbeats 400000 in
/-- The short even correction meets the adjacent standard copy on the kept
vertical side, for both signs. -/
theorem adj_side_std : CorrectedLQ.AdjSideStd := by
  intro u hdef _ plus y hy ha
  by_cases hfam : ∀ d ∈ stripTrailing Digit.three u, d = Digit.two
  · exact CorrectedLQAdjSideAlt.adj_side_std_eq u hdef hfam plus y hy ha
  obtain ⟨v, s, k, hs, rfl⟩ := hdef
  have hpre : stripTrailing Digit.three (v ++ [s] ++ List.replicate k Digit.three) = v ++ [s] :=
    JointRot.strip_of_defined _ _ hs v k
  by_cases hv : IsBase v
  · apply CorrectedLQOverlapSide.adj_std_side_of_mem_evenTile _ plus y _ ha
    by_cases he : v = []
    · subst v
      cases s with
      | one =>
        simpa using twos_one_subset 0 k plus hy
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
        rw [hr] at hy ⊢
        exact threes_exit_subset v.length k hm s hs plus hy
      · have hr : v = List.replicate v.length Digit.two := List.eq_replicate_iff.mpr ⟨rfl, htwo⟩
        cases s with
        | one =>
          rw [hr] at hy ⊢
          exact twos_one_subset v.length k plus hy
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
        exact LSlotShort.adj_side_std _ x xs true hp hv plus y hy ha
      | two =>
        have hp : CorrectedEvenPlacement.stemPrefix ((x :: xs) ++ [Digit.two] ++ List.replicate k Digit.three) =
            (x :: xs) ++ [CorrectedPlacementFrames.exit false] := by
          simpa [CorrectedEvenPlacement.stemPrefix, CorrectedPlacementFrames.exit] using hpre
        exact LSlotShort.adj_side_std _ x xs false hp hv plus y hy ha
      | three => exact (hs rfl).elim

end FLatticePaper.Tiles.CorrectedLQAdjSideStdAssembly
