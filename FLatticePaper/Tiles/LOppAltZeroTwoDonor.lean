import FLatticePaper.Tiles.CorrectedLQAdjSideStdAssembly
import FLatticePaper.Tiles.CorrectedAllRotations

/-! # Containment of a short odd correction

The short even correction lies in its standard tile. Rotation at the same
physical offset gives the corresponding odd containment.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoDonor

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointRot LCorrecProps CorrectedCellRotation
open CorrectedLQAdjSideStdAssembly

set_option maxHeartbeats 400000 in
/-- Every defined short even correction lies in its standard even tile. -/
theorem even_short_subset (u : Word) (hdef : EvenLDefined u) (plus : Bool) :
    evenLCells u plus false ⊆ evenTile u := by
  by_cases hfam : ∀ d ∈ stripTrailing Digit.three u, d = Digit.two
  · obtain ⟨m, k, rfl⟩ := CorrectedLQLastHeadSub.word_of u hdef hfam
    exact CorrectedLQAdjSideAlt.short_subset m k plus
  obtain ⟨v, s, k, hs, rfl⟩ := hdef
  have hpre : stripTrailing Digit.three (v ++ [s] ++ List.replicate k Digit.three) = v ++ [s] :=
    JointRot.strip_of_defined _ _ hs v k
  by_cases hv : IsBase v
  · by_cases he : v = []
    · subst v
      cases s with
      | one => simpa using twos_one_subset 0 k plus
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
        rw [hr]
        exact threes_exit_subset v.length k hm s hs plus
      · have hr : v = List.replicate v.length Digit.two := List.eq_replicate_iff.mpr ⟨rfl, htwo⟩
        cases s with
        | one =>
          rw [hr]
          exact twos_one_subset v.length k plus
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
        exact LSlotShort.short_inside x xs _ hv true hp plus
      | two =>
        have hp : CorrectedEvenPlacement.stemPrefix ((x :: xs) ++ [Digit.two] ++ List.replicate k Digit.three) =
            (x :: xs) ++ [CorrectedPlacementFrames.exit false] := by
          simpa [CorrectedEvenPlacement.stemPrefix, CorrectedPlacementFrames.exit] using hpre
        exact LSlotShort.short_inside x xs _ hv false hp plus
      | three => exact (hs rfl).elim

/-- The negative short odd correction at a nonbase word lies in its
standard odd tile. -/
theorem odd_minus_short_subset (v : Word) (hv : ¬ IsBase v) :
    oddLCells v false false ⊆ oddTile v := by
  let w := swapW v
  have hw : ¬ IsBase w := Standard.nonbase_swap hv
  have hw3 : ¬ IsBase (w ++ [Digit.three]) :=
    CorrectedSixCopyAlternates.nonbase_append w [Digit.three] hw
  obtain ⟨p, one, hpre⟩ := CorrectedAllRotations.exit_of_nonbase w hw3
  have hdef : EvenLDefined w := by
    apply JointRot.evenLDefined_of_mem
    by_contra h
    apply hw
    right; left
    intro d hd
    by_contra hne
    exact h ⟨d, hd, hne⟩
  have hrot := CorrectedAllRotations.columns w p one (W1Odd w) false hpre
  have hstd := CorrectedCellRotation.even w
  intro z hz
  have he : mulI z + (texV1Even ((parentsAt w).current .even) - ((0, 1) : Site)) ∈
      evenLCells w (W1Odd w) false := by
    apply (hrot z).mp
    simpa [w, JointRot.swapW_swapW'] using hz
  have ht := even_short_subset w hdef (W1Odd w) he
  have ho := (hstd z).mpr ht
  simpa [w, JointRot.swapW_swapW'] using ho

/-- The domain of the actual negative short odd donor is contained in the
standard odd tile. -/
theorem donor_domain_subset (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    ((f v).lOdd false false).dom ⊆ oddTile v := by
  have hdef : OddLDefined v := by
    apply JointRot.oddLDefined_of_mem
    by_contra h
    apply hv
    right; right
    intro d hd
    by_contra hne
    exact h ⟨d, hd, hne⟩
  have hgood : GoodBelow D f (v ++ [Digit.two]).length := by
    intro x hx
    exact hg x (lt_trans hx hlen)
  have hdom := CorrectedDomainsFamily.oddL_dom D hS hB f (v ++ [Digit.two]) hgood v
    (by simp) hdef false false
  rw [JointRot.below_of_lt f (v ++ [Digit.two]) v (by simp)] at hdom
  rw [hdom]
  exact odd_minus_short_subset v hv

end FLatticePaper.Tiles.LOppAltZeroTwoDonor
