import FLatticePaper.Tiles.CorrectedBaseHeads
import FLatticePaper.Tiles.LHeadCompatNear

/-! # The two L entries of the corrected children after a `3` at a base head register

The counterpart of `CorrectedRegularHeads.L_pair` when the odd register `w₀` of the prefix `stemPrefix v = w₀ s` is a base word.
Three cases: the prefix is not a word in `2` alone (`CorrectedBaseHeads.L_pair_base_regular`); the double prefix `2^(t+1)` with
the elongated length or with trailing `3`s (`CorrectedBaseHeads.L_pair_base_double`); the double prefix with the ordinary length
and no trailing `3` (`LHeadCompatNear.ordinary_L_pair`). The separations of the feet are hypotheses. -/

namespace FLatticePaper.Tiles.CorrectedBasePair

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointInduction JointRot CorrectedHeadColumn CorrectedEvenPlacement CorrectedChildColumns
open FLatticePaper.Tiles.LCorrecProps (altOddT)

/-- A base word followed by a letter `1` or `2` is a base word only as `2^(t+1)`. -/
theorem double_of_base (w0 : Word) (one : Bool) (h : IsBase (w0 ++ [CorrectedPlacementFrames.exit one])) :
    one = false ∧ w0 = List.replicate w0.length Digit.two := by
  rcases h with h | h | h
  · simp at h
  · exfalso
    have := h (CorrectedPlacementFrames.exit one) (by simp)
    cases one <;> simp [CorrectedPlacementFrames.exit] at this
  · have e := h (CorrectedPlacementFrames.exit one) (by simp)
    refine ⟨?_, ?_⟩
    · cases one with
      | true => exact absurd e (by decide)
      | false => rfl
    exact List.eq_replicate_iff.2 ⟨rfl, fun x hx => h x (List.mem_append_left _ hx)⟩

/-- **The two L entries at a base head register** are compatible in both index orders (`CorrectedRegularHeads.L_pair` for the
base words), given the separations of the feet. -/
theorem L_pair_base (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v w0 : Word) (one long : Bool)
    (pre : stemPrefix v = w0 ++ [CorrectedPlacementFrames.exit one]) (bw : IsBase w0)
    (hg : GoodBelow D f (v ++ [Digit.three]).length)
    (S1 : ∀ z, z - evenOff v true long ∈ evenFoot v true → z - evenOff v false long ∈ evenFoot v false → False)
    (S2 : (long = true ∨ 1 ≤ trailingCount Digit.three v ∨ ¬ IsBase (stemPrefix v)) → ∀ z,
      z - evenOff v true long ∈ evenFoot v true →
      z - (ConnectedAltL.eHeadPos v false 0 + evenOff v false long) ∈ altOddT w0 → False)
    (S3 : (long = true ∨ 1 ≤ trailingCount Digit.three v ∨ ¬ IsBase (stemPrefix v)) → ∀ z,
      z - evenOff v false long ∈ evenFoot v false →
      z - (ConnectedAltL.eHeadPos v true 0 + evenOff v true long) ∈ altOddT w0 → False) :
    let W := v ++ [Digit.three]
    let ps := if long then TileStepAssembly.aEP D f W else TileStepAssembly.tOP D f W
    let i := if long then 0 else if W1Odd W then 2 else 3
    let j := if long then 3 else if W1Odd W then 5 else 4
    TileCompatInputs.PairCompat ps i j ∧ TileCompatInputs.PairCompat ps j i := by
  by_cases nd : IsBase (stemPrefix v)
  · rw [pre] at nd
    obtain ⟨rfl, hw0⟩ := double_of_base w0 one nd
    have hpre : stemPrefix v = List.replicate (w0.length + 1) Digit.two := by
      rw [pre, hw0, List.length_replicate, List.replicate_succ']; rfl
    by_cases hlk : long = true ∨ 1 ≤ trailingCount Digit.three v
    · have h2 := S2 (hlk.elim Or.inl (fun h => Or.inr (Or.inl h)))
      have h3 := S3 (hlk.elim Or.inl (fun h => Or.inr (Or.inl h)))
      rw [hw0] at h2 h3
      exact CorrectedBaseHeads.L_pair_base_double D hS hB f v w0.length long hpre hg S1 h2 h3
    · have hl : long = false := by
        cases long with
        | false => rfl
        | true => exact absurd (Or.inl rfl) hlk
      have hk : trailingCount Digit.three v = 0 := by
        by_contra h
        exact hlk (Or.inr (by omega))
      have hv : v = List.replicate (w0.length + 1) Digit.two := by
        have e := strip_append_replicate Digit.three v
        rw [hk, List.replicate_zero, List.append_nil] at e
        rw [← e]; exact hpre
      subst hl
      have hW : W1Odd (v ++ [Digit.three]) = false := by
        have e1 : W1Odd (v ++ [Digit.three]) = W1Odd v := by unfold W1Odd; exact phase_snoc_three v
        have e2 := W1Odd_append_replicate [] (w0.length + 1) Digit.two (by decide)
        rw [List.nil_append] at e2
        rw [e1, hv, e2]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hW]
      rw [hv] at hg ⊢
      exact LHeadCompatNear.ordinary_L_pair D hS hA f w0.length hg
  · exact CorrectedBaseHeads.L_pair_base_regular D hS hB f v w0 one long pre bw nd hg S1
      (S2 (Or.inr (Or.inr nd))) (S3 (Or.inr (Or.inr nd)))

end FLatticePaper.Tiles.CorrectedBasePair
