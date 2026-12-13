import FLatticePaper.Tiles.CorrectedLQOppFamK0Glue
import FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreePositive
import FLatticePaper.Tiles.TileHalfTurnLRot

/-! # Both signs of the opposite pair after threes

The physical half-turn carries the negative short correction and its opposite
even copy to the positive pair, with a common affine change. -/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeSigned

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.Standard
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.SurgicalWeak (regsAt regStep)
open FLatticePaper.Tiles.TileStepAssembly (tOP)
open FLatticePaper.Tiles.CorrectedLQOppStd (lIdx oIdx)
open FLatticePaper.Tiles.CorrectedLQOppFamK0Glue (pairCompat_of_halfturn)

/-- The negative short correction is compatible with its opposite even copy
after a nonempty run of threes followed by two. -/
theorem negative_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.two]) ++ [Digit.three]).length) :
    let w := (List.replicate (m + 1) Digit.three ++ [Digit.two]) ++ [Digit.three]
    TileCompatInputs.PairCompat (tOP D f w) (lIdx w false) (oIdx w false) := by
  let v : Word := List.replicate (m + 1) Digit.three
  let u : Word := v ++ [Digit.two]
  let w : Word := u ++ [Digit.three]
  change TileCompatInputs.PairCompat (tOP D f w) (lIdx w false) (oIdx w false)
  have hw : w = u ++ [Digit.three] := rfl
  have hl : u.length < w.length := by rw [hw]; simp
  have hvl : v.length < w.length := by simp [w, u]
  have hgW : GoodBelow D f w.length := by simpa [w, u, v] using hg
  have hgU : GoodBelow D f (u.length + 1) := by simpa [w, u, v] using hg
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  have hr1u : (regsAt u).1 = some v := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    rfl
  have hr : regsAt w = (some v, some u) := by
    rw [hw, WeakStepPaper.regsAt_snoc]
    simp [regStep, hr1u]
  have hr2 : (regsAt w).2 = some u := by rw [hr]
  have hW : W1Odd w = false := by
    rw [hw, ConnectedAltL.W1Odd_snoc_three]
    simp [u, v, W1Odd, phase, List.count_append, List.count_replicate]
  have hdrop : w.dropLast = u := by rw [hw]; simp
  have h3 : w.getLast? = some Digit.three := by rw [hw]; simp
  have hlist := (TileHalfTurnCorr.tOP_corr D f w v u hr hvl hl h3).2 hW
  have hparent : (parentsAt w).even = (parentsAt u).current .even :=
    (WeakStepAssembly.regsAt_parents w).2 u hr2
  have hcross := TileHalfTurnLRot.lHalfTurn_even_rot D f u hgU hdef false false
  simp only [Bool.not_false] at hcross
  rw [← hparent] at hcross
  have hraw := TileHalfTurnInput.raw_reg_even D hS hA f w.length hgW w u hr2 hl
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
  · simpa [w, u, v] using CorrectedLQOppTwoBaseThreePositive.positive_pair D hS hA hlS f m hg

/-- Both signs of the short opposite comparison after a nonempty run of threes
followed by two. -/
theorem signed_pair (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (m : ℕ)
    (hg : GoodBelow D f ((List.replicate (m + 1) Digit.three ++ [Digit.two]) ++ [Digit.three]).length)
    (plus : Bool) :
    let w := (List.replicate (m + 1) Digit.three ++ [Digit.two]) ++ [Digit.three]
    TileCompatInputs.PairCompat (tOP D f w) (lIdx w plus) (oIdx w plus) := by
  cases plus
  · exact negative_pair D hS hA hlS f m hg
  · exact CorrectedLQOppTwoBaseThreePositive.positive_pair D hS hA hlS f m hg

end FLatticePaper.Tiles.CorrectedLQOppTwoBaseThreeSigned
