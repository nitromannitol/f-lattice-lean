import FLatticePaper.Tiles.OddBaseK0
import FLatticePaper.Tiles.LStepAssembly
import FLatticePaper.Tiles.TripleBaseProof
import FLatticePaper.Tiles.SwapNonvac
import FLatticePaper.Tiles.SwapBaseTiles
import FLatticePaper.Tiles.AltSevenFamilyB

/-! # The odd L-pieces at `3^(m+1)` (plus, elongated, base `k = 0`) and their agreement

The explicit list of the four pieces of `oddPs D f (3^(m+1)) true true`, computed from `oddLPieces` at `k = 0`, and the
agreement of these pieces (`OddBaseK0.piecesAgree_four`) with the base data of `f` at `3^m`. -/

namespace FLatticePaper.Tiles.OddBaseK0Unfold

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.SurgicalWeak FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointGlue
open FLatticePaper.Tiles.OddBaseK0 FLatticePaper.Construction FLatticePaper.Tiles.Standard

/-- The pieces of `oddPs` at `3^(m+1)`, plus and elongated: the stem, the bridge, and the two heads. -/
theorem oddPs_three_list (D : JointData) (f : Word → JSlice) (m : ℕ) :
    LStepAssembly.oddPs D f (List.replicate (m + 1) Digit.three) true true =
      [ { odo := (below f (List.replicate (m + 1) Digit.three) (List.replicate m Digit.three)).tEven,
          off := (0, 0), aff := (0, 0) },
        { odo := D.S.zeroO, off := (-(2 * ((m : ℤ) + 1)), 2 * ((m : ℤ) + 1) + 1),
          aff := (1, -(2 * ((m : ℤ) + 1) + 1)) },
        { odo := (below f (List.replicate (m + 1) Digit.three) (List.replicate m Digit.three)).aEven,
          off := (2 * ((m : ℤ) + 1), 2), aff := (0, -1),
          exc := {x | x - (2 * ((m : ℤ) + 1), 2) ∈ paperStairAltA (2 * ((m : ℤ) + 1) + 1) ∧
            x + ((0 : ℤ), (0 : ℤ)) ∈ (below f (List.replicate (m + 1) Digit.three) (List.replicate m Digit.three)).tEven.dom} },
        { odo := (below f (List.replicate (m + 1) Digit.three) (List.replicate m Digit.three)).aEven,
          off := (4 * ((m : ℤ) + 1) + 1, 3), aff := (0, -1) } ] := by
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
  all_goals (try simp only [if_true, true_and, and_true, List.range_succ,
    List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.cons.injEq,
    Piece.mk.injEq, Prod.mk.injEq])
  all_goals (repeat' constructor)
  all_goals (try (push_cast; ring))

/-- The odd L-pieces at `3^(m+1)` (plus, elongated, base `k = 0`) agree with the constants `kap0 (m+1)`. -/
theorem oddPs_k0_agree (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m : ℕ)
    (hG : FLatticePaper.Tiles.JointInduction.GoodBelow D f (List.replicate (m + 1) Digit.three).length) :
    PiecesAgree (LStepAssembly.oddPs D f (List.replicate (m + 1) Digit.three) true true)
      (kap0 ((m : ℤ) + 1)) := by
  rw [oddPs_three_list]
  have hu : (List.replicate m Digit.three).length < (List.replicate (m + 1) Digit.three).length := by simp
  have hb : Standard.IsBase (List.replicate m Digit.three) :=
    Or.inr (Or.inl fun d hd => List.eq_of_mem_replicate hd)
  have hPB := FLatticePaper.Tiles.SwapBaseTiles.base_tiles_paper D hS f _ hG _ hu hb
  obtain ⟨hEd, hEv⟩ := TripleBaseProof.tb_even_full m _ _ hPB
  obtain ⟨hAd, hAv⟩ := FLatticePaper.Tiles.AltSevenFamilyB.baseAEven_three D hA f _ hG m hu
  have hbelow : below f (List.replicate (m + 1) Digit.three) (List.replicate m Digit.three) =
      f (List.replicate m Digit.three) := by
    simp [below]
  rw [hbelow]
  have e : (2 : ℤ) * ((m : ℤ) + 1) + 1 = 2 * (m : ℤ) + 3 := by ring
  have hz : ∀ y : Site, y + ((0 : ℤ), (0 : ℤ)) = y := fun y => by simp
  refine OddBaseK0.piecesAgree_four ((m : ℤ) + 1) (by omega) _ _ _ _
    (fun y => by rw [hEd, e]) (fun y hy => by rw [hEv y hy, e]) rfl rfl
    (fun y => by rw [hS]; exact Iff.rfl) (fun y _ => by rw [hS]; rfl) rfl rfl
    (fun y => by rw [hAd y, hz, e]) (fun y hy => by rw [hAv y hy, hz, e]) rfl rfl
    (fun x => by simp only [Set.mem_setOf_eq, hz, hEd, e]) (fun y => by rw [hAd y, hz, e])
    (fun y hy => by rw [hAv y hy, hz, e]) rfl rfl

end FLatticePaper.Tiles.OddBaseK0Unfold
