import FLatticePaper.Section9.SlopeGrid.ChartAssembly
import FLatticePaper.Section9.SlopeGrid.ChartBase
import FLatticePaper.Section9.SlopeGrid.ChartCoverage
import FLatticePaper.Section9.SlopeGrid.ChartMixed
import FLatticePaper.Section9.SlopeGrid.ChartOverlap
import FLatticePaper.Section9.SlopeGrid.ChartReadings
import FLatticePaper.Section9.SlopeGrid.ChartSlope
import FLatticePaper.Section9.SlopeGrid.ChartWordNums

/-! # The rectangle induction (Section 9.5, the proof of Lemma 9.4)

Strong induction on the length of a physical word `w`, in both charts at once. Base words `3^k`
(and their turns `2^k`) are the base case. At a nonbase word `v δ 3^N` the overlap clause comes
from the claim at the shorter words, the explicit readings, agreement, coverage, slope bounds,
support and axes give the rectangle rule by the assembly, and `C ≥ 3` on the pieces gives
`C ≥ 3` for the child and then for the four tiles. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper FLatticePaper.Farey

private theorem length_swap (w : Word) : (Tiles.Standard.swapW w).length = w.length :=
  List.length_map ..

private theorem swap_swap (w : Word) : Tiles.Standard.swapW (Tiles.Standard.swapW w) = w := by
  simp only [Tiles.Standard.swapW, List.map_map]
  conv_rhs => rw [← List.map_id w]
  congr 1
  funext d
  cases d <;> rfl

private theorem claimBelow_mono {m n : ℕ} (h : m ≤ n) (hC : ClaimBelow n) : ClaimBelow m :=
  fun r u hu hl => hC r u hu (lt_of_lt_of_le hl h)

/-- One chart: the rectangle rule and `C ≥ 3` for the child at a nonbase chart word, from the
claim at the shorter words. -/
private theorem step_chart (hA : AgreementStatement) (hS : SupportStatement) {r : ℕ} {u : Word}
    (hu : IsChartWord r u) (hb : ¬ Tiles.Standard.IsBase u) (hC : ClaimBelow u.length) :
    RectRuleAt r u ∧ ChildMixedAt r u := by
  have key : ∀ v one N, u = donorWord v one N → ∀ eps ≤ 1,
      (rectData r v one N eps).RectRule ∧ (rectData r v one N eps).ChildMixed := by
    intro v one N hvw eps heps
    subst hvw
    have hD := validStatement r v one N hu hb eps heps
    obtain ⟨hAd, hFr, hSP, hSR, hTC, hSO, -⟩ := readingsStatement _ hD
    have hCv : ClaimBelow (v.length + 1) :=
      claimBelow_mono (length_origin_lt_donorWord v one N) hC
    have hOv := overlapStatement r v one N hu hb hCv eps heps
    have hAg := hA _ hD hAd hFr hSP hSR hOv hTC hSO
    have hCo := coverageStatement _ hD
    have hSl := slopeStatement _ hD hTC
    obtain ⟨hSu, hAx⟩ := hS _ hD hAd hFr hSR hTC hAg hCo
    have hR := assemblyStatement _ hD hAd hAg hCo hSl hSu hAx
    have hPM := pieceMixedStatement r v one N hu hb hC eps heps
    exact ⟨hR, mixedStatement _ hD hR hCo hPM⟩
  exact ⟨fun v one N h eps he => (key v one N h eps he).1,
    fun v one N h eps he => (key v one N h eps he).2⟩

/-- A physical base word is `3^k`. -/
private theorem base_eq_threes {w : Word} (hw : IsChartWord 1 w) (hb : Tiles.Standard.IsBase w) :
    w = List.replicate w.length Digit.three := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl, ?_⟩
  rcases hb with rfl | h | h
  · simp
  · exact h
  · by_cases hne : w = []
    · subst hne; simp
    · exact absurd h (hw.not_all_two hne)

private theorem swapW_threes (k : ℕ) :
    Tiles.Standard.swapW (List.replicate k Digit.three) = List.replicate k Digit.two := by
  simp [Tiles.Standard.swapW, List.map_replicate, Digit.swapTwoThree]

/-- The induction step at a physical word, from the claim at all shorter chart words. -/
private theorem step (hA : AgreementStatement) (hS : SupportStatement) {w : Word}
    (hw : IsChartWord 1 w) (hC : ClaimBelow w.length) :
    InductionClaim 1 w ∧ InductionClaim 2 (Tiles.Standard.swapW w) := by
  have hw2 : IsChartWord 2 (Tiles.Standard.swapW w) := (isChartWord_two_swapW w).2 hw
  by_cases hb : Tiles.Standard.IsBase w
  · have hb2 : Tiles.Standard.IsBase (Tiles.Standard.swapW w) := (isBase_swapW w).2 hb
    have hw3 := base_eq_threes hw hb
    obtain ⟨-, h1, h2⟩ := baseStatement w.length
    rw [← swapW_threes, ← hw3] at h2
    rw [← hw3] at h1
    exact ⟨⟨fun h => absurd hb h, h1⟩, ⟨fun h => absurd hb2 h, h2⟩⟩
  · have hb2 : ¬ Tiles.Standard.IsBase (Tiles.Standard.swapW w) :=
      fun h => hb ((isBase_swapW w).1 h)
    have hC2 : ClaimBelow (Tiles.Standard.swapW w).length := by
      rw [length_swap]; exact hC
    obtain ⟨hR1, hM1⟩ := step_chart hA hS hw hb hC
    obtain ⟨hR2, hM2⟩ := step_chart hA hS hw2 hb2 hC2
    obtain ⟨hX1, hX2⟩ := chartMixedStatement w hw hb hM1 hM2
    exact ⟨⟨fun _ => hR1, hX1⟩, ⟨fun _ => hR2, hX2⟩⟩

/-- **The rectangle induction** from the agreement and the support statements. -/
theorem rectangleInduction_of (hA : AgreementStatement) (hS : SupportStatement) :
    RectangleInduction := by
  suffices H : ∀ n, ClaimBelow n by
    intro w hw
    exact step hA hS hw (H w.length)
  intro n
  induction n with
  | zero => intro r u _ hl; exact absurd hl (Nat.not_lt_zero _)
  | succ n ih =>
    intro r u hu hl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
    · exact ih r u hu hl
    · subst hl
      rcases hu.r_cases with rfl | rfl
      · exact (step hA hS hu ih).1
      · have hu1 : IsChartWord 1 (Tiles.Standard.swapW u) := (isChartWord_one_swapW u).2 hu
        have := (step hA hS hu1 (by rw [length_swap]; exact ih)).2
        rwa [swap_swap] at this

/-- **Physical `C ≥ 3`** for the four tiles at every physical word, from the agreement and the
support statements. -/
theorem physicalC_of (hA : AgreementStatement) (hS : SupportStatement) : PhysicalC := by
  intro w hw i j
  obtain ⟨hP, hQ, hJ, hH⟩ := ((rectangleInduction_of hA hS w hw).1).2
  have e : ∀ (V : ℤ → ℤ → ℤ), MixedGood (chartOrient 1) V → 3 ≤ mixed V i j := by
    intro V hV
    have := hV j i
    rw [mixed_eq_sqMixed]
    simpa [chartOrient] using this
  exact ⟨e _ hP, e _ hQ, e _ hJ, e _ hH⟩

end FLatticePaper.Section9.SlopeGrid
