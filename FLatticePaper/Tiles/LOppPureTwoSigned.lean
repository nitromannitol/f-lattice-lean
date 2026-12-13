import FLatticePaper.Tiles.CorrectedLQOppFamK0Glue
import FLatticePaper.Tiles.LOppPureTwoPair
import FLatticePaper.Tiles.TileHalfTurnLRot

/-! # Both signs of the opposite pair at a pure-two prefix

A physical half-turn transports the positive comparison to the negative
correction and its opposite standard copy. -/

namespace FLatticePaper.Tiles.LOppPureTwoSigned

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.Standard
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.SurgicalWeak (regsAt regStep)
open FLatticePaper.Tiles.TileStepAssembly (tOP)
open FLatticePaper.Tiles.CorrectedLQOppStd (lIdx oIdx)
open FLatticePaper.Tiles.CorrectedLQOppFamK0Glue (pairCompat_of_halfturn)
open FLatticePaper.Tiles.LOppPureTwoGeometry (word word_succ word_phase word_register_odd)

/-- The negative short L entry is compatible with its opposite standard copy
at a pure-two prefix followed by a nonempty run of threes. -/
theorem opp_std2_negative (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m k : ℕ)
    (hg : GoodBelow D f (word m (k + 1) ++ [Digit.three]).length) :
    let w := word m (k + 1) ++ [Digit.three]
    TileCompatInputs.PairCompat (tOP D f w) (lIdx w false) (oIdx w false) := by
  let u : Word := word m (k + 1)
  let v : Word := LBaseHeads.twos m
  let w : Word := u ++ [Digit.three]
  change TileCompatInputs.PairCompat (tOP D f w) (lIdx w false) (oIdx w false)
  have hw : w = u ++ [Digit.three] := rfl
  have hl : u.length < w.length := by rw [hw]; simp
  have hgU : GoodBelow D f (u.length + 1) := by
    simpa [w, u, List.length_append] using hg
  have hdef : EvenLDefined u := by
    refine ⟨v, Digit.two, k + 1, by decide, ?_⟩
    simp [u, v, word, LBaseHeads.twos, List.replicate_succ', List.append_assoc]
  have hr1u : (regsAt u).1 = some v := word_register_odd m (k + 1)
  have hr : regsAt w = (some v, some u) := by
    rw [hw, WeakStepPaper.regsAt_snoc]
    simp [regStep, hr1u]
  have hr1 : (regsAt w).1 = some v := by rw [hr]
  have hr2 : (regsAt w).2 = some u := by rw [hr]
  have hvl : v.length < w.length := JointInduction.regsAt_lt w v (Or.inl hr1)
  have hW : W1Odd w = false := by
    change W1Odd (word m (k + 1) ++ [Digit.three]) = false
    rw [← word_succ m (k + 1)]
    exact word_phase m (k + 1 + 1)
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
  · exact LOppPureTwoPair.opp_std2_positive D hS hA hB f m k hg

/-- Both signs of the short opposite comparison after a nonempty run of threes. -/
theorem opp_std2_signed (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice) (m k : ℕ)
    (hg : GoodBelow D f (word m (k + 1) ++ [Digit.three]).length) (plus : Bool) :
    let w := word m (k + 1) ++ [Digit.three]
    TileCompatInputs.PairCompat (tOP D f w) (lIdx w plus) (oIdx w plus) := by
  cases plus
  · exact opp_std2_negative D hS hA hB f m k hg
  · exact LOppPureTwoPair.opp_std2_positive D hS hA hB f m k hg

end FLatticePaper.Tiles.LOppPureTwoSigned
