import FLatticePaper.Tiles.OddBaseK0Unfold

/-! # The short odd base case `k = 0` at `3^(m+1)` (plus sign)

The short L-correction (`elong = false`) has one head fewer than the elongated one: its pieces are the first three pieces of
the elongated list (`nh = 2(k+1) - 1`). The constants `kap0` agree on the first three indices, so the short agreement is the
prefix of the elongated one (`piecesAgree_take`). -/

namespace FLatticePaper.Tiles.OddBaseK0Short

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.SurgicalWeak FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointGlue
open FLatticePaper.Tiles.OddBaseK0 FLatticePaper.Construction FLatticePaper.Tiles.Standard

/-- The pieces of `oddPs` at `3^(m+1)`, plus and short: the stem, the bridge and the first head. -/
theorem oddPs_three_short (D : JointData) (f : Word → JSlice) (m : ℕ) :
    LStepAssembly.oddPs D f (List.replicate (m + 1) Digit.three) true false =
      [ { odo := (below f (List.replicate (m + 1) Digit.three) (List.replicate m Digit.three)).tEven,
          off := (0, 0), aff := (0, 0) },
        { odo := D.S.zeroO, off := (-(2 * ((m : ℤ) + 1)), 2 * ((m : ℤ) + 1) + 1),
          aff := (1, -(2 * ((m : ℤ) + 1) + 1)) },
        { odo := (below f (List.replicate (m + 1) Digit.three) (List.replicate m Digit.three)).aEven,
          off := (2 * ((m : ℤ) + 1), 2), aff := (0, -1),
          exc := {x | x - (2 * ((m : ℤ) + 1), 2) ∈ paperStairAltA (2 * ((m : ℤ) + 1) + 1) ∧
            x + ((0 : ℤ), (0 : ℤ)) ∈ (below f (List.replicate (m + 1) Digit.three) (List.replicate m Digit.three)).tEven.dom} } ] := by
  have hpre : stripTrailing Digit.two (List.replicate (m + 1) Digit.three) = List.replicate (m + 1) Digit.three :=
    TripleBaseProof.tb_strip (m + 1)
  have hk : trailingCount Digit.two (List.replicate (m + 1) Digit.three) = 0 := TripleBaseProof.tb_trail (m + 1)
  have ho : W1Odd (List.replicate (m + 1) Digit.three) = false := TripleBaseProof.tb_W1 (m + 1)
  have hreg : regsAt (List.replicate (m + 1) Digit.three) = (none, some (List.replicate m Digit.three)) :=
    FLatticePaper.Tiles.SwapNonvac.regsAt_three_succ m
  unfold LStepAssembly.oddPs oddLPieces
  simp only [hpre, hk, ho, hreg, TripleBaseProof.tb_init_true, TripleBaseProof.tb_aff_true]
  simp [oddKCoeff, LCorrections.oddBridgeShift, altOff, altAff, FLatticePaper.Tiles.SurgicalAlt.coeffOff,
    FLatticePaper.Tiles.SurgicalAlt.coeffAffine, vP1, vP2, vQ1, vQ2, TripleBaseProof.tb_par, texV1Odd, texV2,
    texV1Even, stdPiece, regOdo]

/-- The prefix of a family of pieces agreeing with constants agrees with the same constants. -/
theorem piecesAgree_take (ps : List Piece) (κ : ℕ → ℤ) (n : ℕ) (h : PiecesAgree ps κ) :
    PiecesAgree (ps.take n) κ := by
  intro i j p q hp hq
  rw [List.getElem?_take] at hp hq
  split_ifs at hp hq with hi hj
  exact h i j p q hp hq

/-- The short odd L-pieces at `3^(m+1)` (plus) agree with the constants `kap0 (m+1)`. -/
theorem oddPs_short_k0_agree (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m : ℕ)
    (hG : FLatticePaper.Tiles.JointInduction.GoodBelow D f (List.replicate (m + 1) Digit.three).length) :
    PiecesAgree (LStepAssembly.oddPs D f (List.replicate (m + 1) Digit.three) true false)
      (kap0 ((m : ℤ) + 1)) := by
  rw [oddPs_three_short]
  have h4 := FLatticePaper.Tiles.OddBaseK0Unfold.oddPs_k0_agree D hS hA f m hG
  rw [FLatticePaper.Tiles.OddBaseK0Unfold.oddPs_three_list] at h4
  have h3 := piecesAgree_take _ _ 3 h4
  simpa using h3

end FLatticePaper.Tiles.OddBaseK0Short
