import FLatticePaper.Tiles.CorrectedLQOppFamK0Local
import FLatticePaper.Tiles.EvenBaseK0Unfold

/-! # The plus opposite comparison at a short pure-two correction

The local comparison is translated from the L frame to the two indexed
entries of the odd standard decomposition.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppFamK0Plus

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.JointGlue FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.CorrectedLQOppStd (lIdx oIdx)
open FLatticePaper.Tiles.CorrectedLQOpp (oppOff oppAff)
open FLatticePaper.Tiles.TileStepAssembly (tOP)
open FLatticePaper.Tiles.CorrectedLQOppFamK0Local

/-- The opposite copy's displacement from the plus L-entry. -/
theorem opposite_displacement (m : ℕ) :
    p0Off (HeadQPieces.hqWord (m + 1)) .q1DMinus =
      (2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1) := by
  ext <;> simp [p0Off, SurgicalDict.offsetP0, HeadQPieces.hqW1Odd, vP1, vP2,
    HeadQPieces.hqParents, texV1Odd, texV2] <;> ring

/-- The affine factor of the opposite copy. -/
theorem opposite_affine (m : ℕ) :
    p0Aff (HeadQPieces.hqWord (m + 1)) .q1DMinus = ((m : ℤ) + 1, -(m : ℤ) - 2) := by
  ext <;> simp [p0Aff, HeadQPieces.hqW1Odd, HeadQPieces.hqParents, pairAffine, offsetA]
  all_goals ring

/-- The short plus L-entry and its opposite Q entry are compatible at `2^(m+1) 3`. -/
theorem opp_plus (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f (HeadQPieces.hqWord (m + 1)).length) :
    TileCompatInputs.PairCompat (tOP D f (HeadQPieces.hqWord (m + 1)))
      (lIdx (HeadQPieces.hqWord (m + 1)) true) (oIdx (HeadQPieces.hqWord (m + 1)) true) := by
  let u : Word := List.replicate (m + 1) Digit.two
  let v : Word := List.replicate m Digit.two
  let w : Word := HeadQPieces.hqWord (m + 1)
  have hw : w = u ++ [Digit.three] := rfl
  have hl : u.length < w.length := by rw [hw]; simp
  have hvl : v.length < w.length := by simp [v, w, HeadQPieces.hqWord]
  have hgU : GoodBelow D f u.length := fun t ht => hg t (lt_trans ht hl)
  have hbU : IsBase u := Or.inr (Or.inr fun d hd => List.eq_of_mem_replicate hd)
  have hpb := SwapBaseTiles.base_tiles_paper D hS f w.length hg u hl hbU
  obtain ⟨-, -, hEd, hEv⟩ := hpb.2.2 (m + 1) (by omega) rfl
  have he : 2 * ((m + 1 : ℕ) : ℤ) + 2 = 2 * (m : ℤ) + 4 := by push_cast; ring
  rw [he] at hEd hEv
  have ⟨hO, hA'⟩ := EvenBaseK0Unfold.base_two_conds D hS hA f m hgU
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u, v, List.replicate_succ']⟩
  have hR := (((hg u hl).1).2.2.2.2 true false hdef).1
  rw [EvenPlusBase.evenPieces_base_plus_short] at hR
  have hR' : RespectsPieces ((f u).lEven true false)
      [EvenPlusBase.PP0 (fun t => (f t).tOdd) m, EvenPlusBase.PP1 WeakStepPaper.paperS,
       EvenPlusBase.PP2, EvenPlusBase.PP3 (fun t => (f t).tOdd) (fun t => (f t).aOdd) m] := by
    simpa only [EvenPlusBase.PP0, EvenPlusBase.PP1, EvenPlusBase.PP2, EvenPlusBase.PP3, u, v, EvenBaseK0Unfold.below_two, hS] using hR
  obtain ⟨c, hc⟩ := short_plus_local m (fun t => (f t).tOdd) (fun t => (f t).tEven)
    (fun t => (f t).aOdd) (fun t => (f t).aEven) ((f u).lEven true false) (f u).tEven hO hA' hEd hEv hR'
  have hr1u : (regsAt u).1 = some v := by
    simpa [u, v] using SwapVacuousV27.regsAt_rep_two_fst [] m
  have hr : regsAt w = (some v, some u) := by
    rw [hw, WeakStepPaper.regsAt_snoc]
    simp [regStep, hr1u]
  have hW : W1Odd w = false := HeadQPieces.hqW1Odd (m + 1)
  have hdrop : w.dropLast = u := by rw [hw]; simp
  have h3 : w.getLast? = some Digit.three := by rw [hw]; simp
  have hL := (TileHalfTurnCorr.tOP_corr D f w v u hr hvl hl h3).2 hW
  have hrq : (regsAt w).2 = some w.dropLast := by rw [hr, hdrop]
  have hQ := CorrectedLQOppStd.tOP_opp D f w (by rw [hdrop]; exact hl) h3 hrq true
  have hpAff : p0Aff w .q1DPlus = 0 := by
    simp [w, p0Aff, HeadQPieces.hqW1Odd, pairAffine, offsetA]
  have hpOff : p0Off w .q1DPlus = 0 := by simp [w, p0Off, SurgicalDict.offsetP0, HeadQPieces.hqW1Odd]
  have hqa : oppAff w true = ((m : ℤ) + 1, -(m : ℤ) - 2) := opposite_affine m
  have hqo : oppOff w true =
      (2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1) + vQ1 w := by
    simp only [oppOff, if_true, hW, Bool.false_eq_true, if_false]
    rw [show p0Off w .q1DMinus = _ from opposite_displacement m]
  have hp : (tOP D f w)[lIdx w true]? = some (stdPiece ((f u).lEven true false) (vQ1 w) 0) := by
    rw [hL]
    simp [lIdx, hW, hpOff, hpAff, hdrop, JointRot.below_of_lt f w u hl]
  rw [hdrop, hqo, hqa] at hQ
  intro p q hp' hq'
  rw [hp, Option.some.injEq] at hp'
  rw [hQ, Option.some.injEq] at hq'
  subst hp' hq'
  refine ⟨c - dotS ((m : ℤ) + 1, -(m : ℤ) - 2) (vQ1 w), ?_⟩
  intro x hxL hxQ _ _
  have hyL := (LTransport.mem_placed_std _ _ _ _).mp hxL
  have hyQ : x - vQ1 w ∈ (oppositePiece m (f u).tEven).placed := by
    rw [EvenPlusBase.placed_iff]
    have h := (LTransport.mem_placed_std _ _ _ _).mp hxQ
    change x - vQ1 w - ((2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1) : Site) ∈ (f u).tEven.dom
    have e : x - vQ1 w - ((2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1) : Site) =
        x - (((2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1) : Site) + vQ1 w) := by abel
    rw [e]
    exact h
  have h := hc (x - vQ1 w) hyL hyQ
  have e : x - (((2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1) : Site) + vQ1 w) =
      x - vQ1 w - ((2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1) : Site) := by abel
  simp only [pieceVal, oppositePiece, stdPiece, e, dotS, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at h ⊢
  linear_combination h

end FLatticePaper.Tiles.CorrectedLQOppFamK0Plus
