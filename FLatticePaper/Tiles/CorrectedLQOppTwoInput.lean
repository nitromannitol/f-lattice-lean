import FLatticePaper.Tiles.LOppPureTwoFam
import FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeSigned
import FLatticePaper.Tiles.CorrectedLQOppTwoNonbasePair

/-! # The opposite pair after a final two

The pure-two and pure-three predecessor comparisons and the nonbase
comparison cover every short correction whose predecessor ends in two.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoInput

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.Standard
open JointFamily JointInduction

/-- Every short correction after a final two is compatible with its opposite
standard even copy, for both signs. -/
theorem opp_two_input (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) : CorrectedLQOddAll.OppTwoInput D := by
  intro f u hg hn hlast plus
  obtain ⟨v, rfl⟩ : ∃ v : Word, u = v ++ [Digit.two] :=
    ⟨u.dropLast, (List.dropLast_append_getLast? _ hlast).symm⟩
  by_cases htwo : ∀ d ∈ v, d = Digit.two
  · have hstrip : stripTrailing Digit.three (v ++ [Digit.two]) = v ++ [Digit.two] := by
      simp [JointRot.stripTrailing_snoc]
    have hall : ∀ d ∈ stripTrailing Digit.three (v ++ [Digit.two]), d = Digit.two := by
      rw [hstrip]
      intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact htwo d hd
      · rfl
    exact LOppPureTwoFam.opp_fam D hS hA hB f (v ++ [Digit.two]) hg hn hall plus
  · by_cases hb : IsBase v
    · rcases hb with hempty | hthree | halltwo
      · subst v
        exact (htwo (by simp)).elim
      · have hne : v ≠ [] := by
          intro he
          apply htwo
          simp [he]
        have hlen : 0 < v.length := List.length_pos_iff.mpr hne
        let m := v.length - 1
        have hm : v.length = m + 1 := by dsimp [m]; omega
        have he : v = List.replicate (m + 1) Digit.three := by
          rw [← hm]
          exact List.eq_replicate_iff.mpr ⟨rfl, hthree⟩
        rw [he] at hg ⊢
        exact CorrectedLQOppTwoBaseThreeSigned.signed_pair D hS hA hlS f m hg plus
      · exact (htwo halltwo).elim
    · exact CorrectedLQOppTwoNonbasePair.signed_pair D hS hA hB hlS f v hb hg plus

end FLatticePaper.Tiles.CorrectedLQOppTwoInput
