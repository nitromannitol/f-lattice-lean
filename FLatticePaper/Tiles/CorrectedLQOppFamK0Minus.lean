import FLatticePaper.Tiles.CorrectedLQOppFamK0Plus

/-! # The minus opposite comparison at a short pure-two correction

The physical half-turn sends the minus L and Q entries to their plus partners.
Their doubled value differences have the same linear part, which cancels in
the comparison.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppFamK0Minus

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.Standard
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.SurgicalWeak (regsAt regStep)
open FLatticePaper.Tiles.TileStepAssembly (tOP)
open FLatticePaper.Tiles.CorrectedLQOppStd (lIdx oIdx)
open FLatticePaper.Tiles.CorrectedLQOppFamK0Glue (pairCompat_of_halfturn)

/-- The short minus L-entry and its opposite Q entry are compatible at `2^(m+1) 3`. -/
theorem opp_minus (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f (HeadQPieces.hqWord (m + 1)).length) :
    TileCompatInputs.PairCompat (tOP D f (HeadQPieces.hqWord (m + 1)))
      (lIdx (HeadQPieces.hqWord (m + 1)) false) (oIdx (HeadQPieces.hqWord (m + 1)) false) := by
  let u : Word := List.replicate (m + 1) Digit.two
  let v : Word := List.replicate m Digit.two
  let w : Word := HeadQPieces.hqWord (m + 1)
  have hw : w = u ++ [Digit.three] := rfl
  have hl : u.length < w.length := by rw [hw]; simp
  have hvl : v.length < w.length := by simp [v, w, HeadQPieces.hqWord]
  have hgU : GoodBelow D f (u.length + 1) := by simpa [u, HeadQPieces.hqWord] using hg
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u, v, List.replicate_succ']⟩
  have hr1u : (regsAt u).1 = some v := by
    simpa [u, v] using SwapVacuousV27.regsAt_rep_two_fst [] m
  have hr : regsAt w = (some v, some u) := by
    rw [hw, WeakStepPaper.regsAt_snoc]
    simp [regStep, hr1u]
  have hr2 : (regsAt w).2 = some u := by rw [hr]
  have hW : W1Odd w = false := HeadQPieces.hqW1Odd (m + 1)
  have hdrop : w.dropLast = u := by rw [hw]; simp
  have h3 : w.getLast? = some Digit.three := by rw [hw]; simp
  have hlist := (TileHalfTurnCorr.tOP_corr D f w v u hr hvl hl h3).2 hW
  have hparent : (parentsAt w).even = (parentsAt u).current .even :=
    (WeakStepAssembly.regsAt_parents w).2 u hr2
  have hcross := TileHalfTurnLRot.lHalfTurn_even_rot D f u hgU hdef false false
  simp only [Bool.not_false] at hcross
  rw [← hparent] at hcross
  have hraw := TileHalfTurnInput.raw_reg_even D hS hA f w.length hg w u hr2 hl
  obtain ⟨_, _, o25, _, o43, _⟩ := TileHalfTurnStd.odd_offs w
  obtain ⟨_, aQQ⟩ := TileHalfTurnStd.odd_affs w
  have hp : (tOP D f w)[lIdx w false]? =
      some (stdPiece ((f u).lEven false false) (p0Off w .q1DMinus) (p0Aff w .q1DMinus)) := by
    rw [hlist]
    simp [lIdx, hW, hdrop, JointRot.below_of_lt f w u hl]
  have hq : (tOP D f w)[oIdx w false]? =
      some (stdPiece (f u).tEven (p0Off w .q1DPlus) (p0Aff w .q1DPlus)) := by
    rw [hlist]
    simp [oIdx, hW]
  have hp' : (tOP D f w)[lIdx w true]? =
      some (stdPiece ((f u).lEven true false) (p0Off w .q1DPlus + vQ1 w) (p0Aff w .q1DPlus)) := by
    rw [hlist]
    simp [lIdx, hW, hdrop, JointRot.below_of_lt f w u hl]
  have hq' : (tOP D f w)[oIdx w true]? =
      some (stdPiece (f u).tEven (p0Off w .q1DMinus + vQ1 w) (p0Aff w .q1DMinus)) := by
    rw [hlist]
    simp [oIdx, hW]
  apply pairCompat_of_halfturn (tOP D f w) (lIdx w false) (oIdx w false) (lIdx w true) (oIdx w true)
    _ _ _ _ (TileHalfTurnStd.cOdd ((parentsAt w).current .odd)) (TileHalfTurnStd.aF ((parentsAt w).current .odd))
    hp hq hp' hq'
  · exact TileHalfTurnCorr.cross_pair _ _ _ _ hcross _ _ _ _ _ _ o43 ((add_comm _ _).trans aQQ)
  · exact TileHalfTurnGlue.std_pair _ _ _ hraw _ _ _ _ _ _ o25 aQQ
  · exact CorrectedLQOppFamK0Plus.opp_plus D hS hA f m hg

/-- Both signs of the short opposite comparison at `2^(m+1) 3`. -/
theorem opp_k0 (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f (HeadQPieces.hqWord (m + 1)).length) (plus : Bool) :
    TileCompatInputs.PairCompat (tOP D f (HeadQPieces.hqWord (m + 1)))
      (lIdx (HeadQPieces.hqWord (m + 1)) plus) (oIdx (HeadQPieces.hqWord (m + 1)) plus) := by
  cases plus
  · exact opp_minus D hS hA f m hg
  · exact CorrectedLQOppFamK0Plus.opp_plus D hS hA f m hg

end FLatticePaper.Tiles.CorrectedLQOppFamK0Minus
