import FLatticePaper.Tiles.CorrectedLQOddAll
import FLatticePaper.Tiles.CorrectedLQBase

/-! # The L entries of the corrected decompositions after a `3` against the two copies of `T(q_1)`

`CorrectedLQ.CorrectedLQInput` from its parts: the odd standard decomposition (`CorrectedLQOddAll.tOP_LQ`), the adjacent copies
in the even alternate decomposition (`aEP_adj`: `CorrectedLQ.adj_alt` outside the powers of `2`, `CorrectedLQFam.adj_alt_fam_all`
at the powers of `2` with `CorrectedLQBase.headQBaseInput`), and the opposite copies in the even alternate decomposition
(`AltOppInput`, a named input). The statements about sets enter as hypotheses. -/

namespace FLatticePaper.Tiles.CorrectedLQAll

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.TileCompatInputs (PairCompat oddLIdx altEvenLIdx)
open FLatticePaper.Tiles.TileStepAssembly (aEP)

/-- **The elongated L entries of `aEP` against their opposite copies** of `T(q_1)`. -/
def AltOppInput (D : JointData) : Prop :=
  ∀ (f : Word → JSlice) (w : Word), GoodBelow D f w.length → CorrectedAfterThree w →
    PairCompat (aEP D f w) 0 2 ∧ PairCompat (aEP D f w) 3 1

/-- **The elongated L entries of `aEP` against their adjacent copies**, for every word corrected after a `3`. -/
theorem aEP_adj (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides) (h1 : CorrectedLQ.AdjSideAlt)
    (h2 : CorrectedLQFam.AdjSideAltFam) (h3 : CorrectedLQFam.LastHeadSub) (f : Word → JSlice) (w : Word)
    (hg : GoodBelow D f w.length) (hc : CorrectedAfterThree w) (plus : Bool) :
    PairCompat (aEP D f w) (if plus then 0 else 3) (if plus then 1 else 2) := by
  have hw := CorrectedLQ.w_eq w hc.2
  have hdef : EvenLDefined w.dropLast := CorrectedLQ.evenLDefined_dropLast w hc
  have hn : ¬ IsBase (w.dropLast ++ [Digit.three]) := by rw [← hw]; exact hc.1
  rw [hw] at hg ⊢
  by_cases hf : ∀ d ∈ stripTrailing Digit.three w.dropLast, d = Digit.two
  · exact CorrectedLQFam.adj_alt_fam_all D hS hA hB hlS h2 h3 (CorrectedLQBase.headQBaseInput D) f _ hg hn hdef hf plus
  · exact CorrectedLQ.adj_alt D hS hA hB hlS h1 f _ hg hn hdef hf plus

/-- **`CorrectedLQInput`** from the statements about sets, the opposite copies of `aEP` and the two corner inputs of `tOP`. -/
theorem correctedLQInput_of (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides)
    (hstd : CorrectedLQ.AdjSideStd) (halt : CorrectedLQ.AdjSideAlt) (hfam : CorrectedLQFam.AdjSideAltFam)
    (hsub : CorrectedLQFam.LastHeadSub) (ho1 : CorrectedLQOppStd.OppSubStd) (ho2 : CorrectedLQOppStd2.OppSubStd2)
    (hk0 : CorrectedLQOddAll.OppTwoInput D) (hf2 : CorrectedLQOddAll.OppFamInput D) (hopp : AltOppInput D) :
    CorrectedLQ.CorrectedLQInput D := by
  intro f w hg hc
  refine ⟨CorrectedLQOddAll.tOP_LQ D hS hA hB hlS hstd ho1 ho2 hk0 hf2 f w hg hc, ?_⟩
  intro i hi j hj
  simp only [altEvenLIdx, List.mem_cons, List.not_mem_nil, or_false] at hi hj
  obtain ⟨o02, o31⟩ := hopp f w hg hc
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simpa using aEP_adj D hS hA hB hlS halt hfam hsub f w hg hc true
  · exact o02
  · exact o31
  · simpa using aEP_adj D hS hA hB hlS halt hfam hsub f w hg hc false

end FLatticePaper.Tiles.CorrectedLQAll
