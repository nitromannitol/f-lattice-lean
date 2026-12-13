import FLatticePaper.Tiles.CorrectedLQOppAlt
import FLatticePaper.Tiles.CorrectedLQOddAll
import FLatticePaper.Tiles.CorrectedLQBase

/-! # The L entries of the even alternate decomposition after a `3` against their opposite Q copies

For `w = u 3` with `u` ending with a `3` this is `CorrectedLQOppAlt.opp_alt`, fed with the short L entry of `tOP`
against its opposite copy (`CorrectedLQOddAll.opp_all`), the two L entries of `aEP` (`hLL`) and the other L entry
against its adjacent copy (`CorrectedLQ.adj_alt`, or `CorrectedLQFam.adj_alt_fam_all` after a power of `2`). When `u`
does not end with a `3` the added head of the elongated L-correction meets the opposite copy away from the other
L-correction and the short part, and the text ties the constant by the edge argument (Case 4 of the proof of
`lemma:tile-odometer-existence`): that case is the input `AltOppZeroInput`. -/

namespace FLatticePaper.Tiles.CorrectedLQAltAll

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.TileCompatInputs (PairCompat)
open FLatticePaper.Tiles.TileStepAssembly (aEP)
open FLatticePaper.Tiles.CorrectedLQOppAlt (OppOutside OppTie opp_alt)

/-- **The elongated L entries of `aEP` of `u 3` against their opposite copies, when `u` does not end with a `3`.** -/
def AltOppZeroInput (D : JointData) : Prop :=
  ∀ (f : Word → JSlice) (u : Word), GoodBelow D f (u ++ [Digit.three]).length → ¬ IsBase (u ++ [Digit.three]) →
    EvenLDefined u → u.getLast? ≠ some Digit.three → ∀ plus : Bool,
      PairCompat (aEP D f (u ++ [Digit.three])) (if plus then 0 else 3) (if plus then 2 else 1)

set_option maxHeartbeats 400000 in
/-- **The L entries of `aEP` after a `3` against their opposite copies of `T(q_1)`.** -/
theorem alt_opp (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides) (hout : OppOutside) (htie : OppTie)
    (h1 : CorrectedLQOppStd.OppSubStd) (h2 : CorrectedLQOppStd2.OppSubStd2) (hT2 : CorrectedLQOddAll.OppTwoInput D)
    (hTf : CorrectedLQOddAll.OppFamInput D) (hgeoA : CorrectedLQ.AdjSideAlt) (hgeoF : CorrectedLQFam.AdjSideAltFam)
    (hsub : CorrectedLQFam.LastHeadSub) (hk0 : AltOppZeroInput D)
    (hLL : ∀ (f : Word → JSlice) (u : Word), GoodBelow D f (u ++ [Digit.three]).length → ¬ IsBase (u ++ [Digit.three]) →
      EvenLDefined u →
      PairCompat (aEP D f (u ++ [Digit.three])) 0 3 ∧ PairCompat (aEP D f (u ++ [Digit.three])) 3 0)
    (f : Word → JSlice) (w : Word) (hg : GoodBelow D f w.length) (hc : CorrectedAfterThree w) :
    PairCompat (aEP D f w) 0 2 ∧ PairCompat (aEP D f w) 3 1 := by
  have hdef := CorrectedLQ.evenLDefined_dropLast w hc
  obtain ⟨hn, hw3⟩ := hc
  obtain ⟨u, rfl⟩ : ∃ u, w = u ++ [Digit.three] := ⟨w.dropLast, CorrectedLQ.w_eq w hw3⟩
  rw [List.dropLast_concat] at hdef
  have key : ∀ plus : Bool,
      PairCompat (aEP D f (u ++ [Digit.three])) (if plus then 0 else 3) (if plus then 2 else 1) := by
    intro plus
    by_cases h3u : u.getLast? = some Digit.three
    · obtain ⟨v, rfl⟩ : ∃ v, u = v ++ [Digit.three] := ⟨u.dropLast, CorrectedLQ.w_eq u h3u⟩
      have hn' : ¬ IsBase (v ++ [Digit.three]) := by
        rintro (h | h | h)
        · simp at h
        · exact hn (Or.inr (Or.inl fun d hd => by
            rcases List.mem_append.1 hd with hd | hd
            · exact h d hd
            · simpa using hd))
        · exact absurd (h Digit.three (by simp)) (by decide)
      have hT := CorrectedLQOddAll.opp_all D hS hA hB h1 h2 hT2 hTf f (v ++ [Digit.three]) hg hn plus
      have hLM : PairCompat (aEP D f (v ++ [Digit.three] ++ [Digit.three])) (if plus then 0 else 3)
          (if plus then 3 else 0) := by
        cases plus
        · exact (hLL f _ hg hn hdef).2
        · exact (hLL f _ hg hn hdef).1
      have hMQ : PairCompat (aEP D f (v ++ [Digit.three] ++ [Digit.three])) (if plus then 3 else 0)
          (if plus then 2 else 1) := by
        have e1 : (if (!plus) then 0 else 3) = (if plus then 3 else 0) := by cases plus <;> rfl
        have e2 : (if (!plus) then 1 else 2) = (if plus then 2 else 1) := by cases plus <;> rfl
        by_cases hfam : ∀ d ∈ stripTrailing Digit.three (v ++ [Digit.three]), d = Digit.two
        · have := CorrectedLQFam.adj_alt_fam_all D hS hA hB hlS hgeoF hsub (CorrectedLQBase.headQBaseInput D) f _ hg hn
            hdef hfam (!plus)
          rwa [e1, e2] at this
        · have := CorrectedLQ.adj_alt D hS hA hB hlS hgeoA f _ hg hn hdef hfam (!plus)
          rwa [e1, e2] at this
      exact opp_alt D hS hA hB hout htie f v hg hn' plus hT hLM hMQ
    · exact hk0 f u hg hn hdef h3u plus
  exact ⟨key true, key false⟩

end FLatticePaper.Tiles.CorrectedLQAltAll
