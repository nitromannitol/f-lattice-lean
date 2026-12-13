import FLatticePaper.Tiles.CorrectedLQOppStd0
import FLatticePaper.Tiles.CorrectedLQOppStd2

/-! # The L entries of the odd standard decomposition after a `3` against the two copies of `T(q_1)`

The first half of `CorrectedLQ.CorrectedLQInput` (`tOP_LQ`): for each L entry of `tOP` of `w = u 3`, the adjacent copy is
`CorrectedLQ.adj_std` and the opposite copy is `opp_all`, which reads the word `u = w_1 s 3^k`: after a `1`, `opp_std`
(`k ≥ 1`) and `opp_std0` (`k = 0`); after a `2` with `k ≥ 1`, `opp_std2`; the cases `k = 0` after a `2` (`OppTwoInput`) and
the powers of `2` followed by threes (`OppFamInput`) enter as named inputs. -/

namespace FLatticePaper.Tiles.CorrectedLQOddAll

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.TileCompatInputs (PairCompat oddLIdx)
open FLatticePaper.Tiles.TileStepAssembly (tOP)
open FLatticePaper.Tiles.CorrectedLQOppStd (OppSubStd lIdx oIdx opp_std)
open FLatticePaper.Tiles.CorrectedLQOppStd2 (OppSubStd2 opp_std2)

/-- **The short L entry of `tOP` against its opposite copy after `2 3`** (no threes before the last one). -/
def OppTwoInput (D : JointData) : Prop :=
  ∀ (f : Word → JSlice) (u : Word), GoodBelow D f (u ++ [Digit.three]).length → ¬ IsBase (u ++ [Digit.three]) →
    u.getLast? = some Digit.two → ∀ plus : Bool,
      PairCompat (tOP D f (u ++ [Digit.three])) (lIdx (u ++ [Digit.three]) plus) (oIdx (u ++ [Digit.three]) plus)

/-- **The short L entry of `tOP` against its opposite copy after a power of `2` followed by threes.** -/
def OppFamInput (D : JointData) : Prop :=
  ∀ (f : Word → JSlice) (u : Word), GoodBelow D f (u ++ [Digit.three]).length → ¬ IsBase (u ++ [Digit.three]) →
    (∀ d ∈ stripTrailing Digit.three u, d = Digit.two) → ∀ plus : Bool,
      PairCompat (tOP D f (u ++ [Digit.three])) (lIdx (u ++ [Digit.three]) plus) (oIdx (u ++ [Digit.three]) plus)

theorem all_false_of (l : Word) (h : ¬ ∀ d ∈ l, d = Digit.two) : l.all (fun d => decide (d = Digit.two)) = false := by
  rw [Bool.eq_false_iff]
  intro ha
  rw [List.all_eq_true] at ha
  exact h fun d hd => of_decide_eq_true (ha d hd)

theorem not_base_snoc (v : Word) (s : Digit) (hs : s ≠ Digit.three) (hs2 : s ≠ Digit.two) :
    ¬ IsBase (v ++ [s]) := by
  rintro (h | h | h)
  · simp at h
  · exact hs (h s (by simp))
  · exact hs2 (h s (by simp))

set_option maxHeartbeats 400000 in
/-- **The short L entry of `tOP` against its opposite copy**, for every word corrected after a `3`. -/
theorem opp_all (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (h1 : OppSubStd) (h2 : OppSubStd2) (hk0 : OppTwoInput D) (hfam : OppFamInput D)
    (f : Word → JSlice) (u : Word) (hg : GoodBelow D f (u ++ [Digit.three]).length)
    (hn : ¬ IsBase (u ++ [Digit.three])) (plus : Bool) :
    PairCompat (tOP D f (u ++ [Digit.three])) (lIdx (u ++ [Digit.three]) plus) (oIdx (u ++ [Digit.three]) plus) := by
  by_cases hf : ∀ d ∈ stripTrailing Digit.three u, d = Digit.two
  · exact hfam f u hg hn hf plus
  have hdef : EvenLDefined u := by
    have := CorrectedLQ.evenLDefined_dropLast (u ++ [Digit.three]) ⟨hn, by simp⟩
    simpa using this
  obtain ⟨w1, s, k, hs, hu⟩ := hdef
  have hnd := all_false_of _ hf
  rcases k with _ | k
  · simp only [List.replicate_zero, List.append_nil] at hu
    subst hu
    cases s with
    | one =>
      exact CorrectedLQOppStd0.opp_std0 D hS hA hB h1 f _ hg (not_base_snoc w1 _ hs (by decide)) hn
        ⟨w1, Digit.one, 0, hs, by simp⟩ (by simp) plus
    | two => exact hk0 f _ hg hn (by simp) plus
    | three => exact absurd rfl hs
  · have hv : u = w1 ++ [s] ++ List.replicate k Digit.three ++ [Digit.three] := by
      rw [hu, List.replicate_succ', ← List.append_assoc]
    subst hv
    have hst : stripTrailing Digit.three (w1 ++ [s] ++ List.replicate k Digit.three) = w1 ++ [s] :=
      JointRot.strip_of_defined Digit.three s hs w1 k
    have hnu : ¬ IsBase (w1 ++ [s] ++ List.replicate k Digit.three ++ [Digit.three]) := by
      rintro (h | h | h)
      · simp at h
      · exact hs (h s (by simp))
      · exact absurd (h Digit.three (by simp)) (by decide)
    rw [show stripTrailing Digit.three (w1 ++ [s] ++ List.replicate k Digit.three ++ [Digit.three]) =
      stripTrailing Digit.three (w1 ++ [s] ++ List.replicate k Digit.three) by
        rw [JointRot.stripTrailing_snoc]; rfl] at hnd
    cases s with
    | one => exact opp_std D hS hA hB h1 f _ hg hnu (by rw [hst]; simp) plus
    | two => exact opp_std2 D hS hA hB h2 f _ hg hnu (by rw [hst]; simp) hnd plus
    | three => exact absurd rfl hs

set_option maxHeartbeats 400000 in
/-- **The L entries of `tOP` after a `3` against both copies of `T(q_1)`**: the first half of `CorrectedLQInput`. -/
theorem tOP_LQ (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides) (hadj : CorrectedLQ.AdjSideStd) (h1 : OppSubStd)
    (h2 : OppSubStd2) (hk0 : OppTwoInput D) (hfam : OppFamInput D) (f : Word → JSlice) (w : Word)
    (hg : GoodBelow D f w.length) (hc : CorrectedAfterThree w) :
    ∀ i ∈ oddLIdx w, ∀ j ∈ (if W1Odd w then [3, 4] else [2, 5]), PairCompat (tOP D f w) i j := by
  have hw := CorrectedLQ.w_eq w hc.2
  have adj := fun plus => CorrectedLQ.adj_std D hS hB hlS hadj (CorrectedLQ.elongConst_paper D hS hA) f w hg hc plus
  have opp : ∀ plus, PairCompat (tOP D f w) (lIdx w plus) (oIdx w plus) := by
    intro plus
    rw [hw] at hg ⊢
    exact opp_all D hS hA hB h1 h2 hk0 hfam f _ hg (by rw [← hw]; exact hc.1) plus
  intro i hi j hj
  cases ho : W1Odd w
  · simp only [oddLIdx, ho, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simpa [CorrectedLQ.lIdxStd, CorrectedLQ.adjIdxStd, ho] using adj true
    · simpa [lIdx, oIdx, ho] using opp true
    · simpa [lIdx, oIdx, ho] using opp false
    · simpa [CorrectedLQ.lIdxStd, CorrectedLQ.adjIdxStd, ho] using adj false
  · simp only [oddLIdx, ho, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simpa [CorrectedLQ.lIdxStd, CorrectedLQ.adjIdxStd, ho] using adj true
    · simpa [lIdx, oIdx, ho] using opp true
    · simpa [lIdx, oIdx, ho] using opp false
    · simpa [CorrectedLQ.lIdxStd, CorrectedLQ.adjIdxStd, ho] using adj false

end FLatticePaper.Tiles.CorrectedLQOddAll
