import FLatticePaper.Tiles.CorrectedLQOppAlt
import FLatticePaper.Tiles.CorrectedLQOppTwoNonbasePair

/-! # The short part of the alternate opposite overlap -/

namespace FLatticePaper.Tiles.LOppAltZeroShortComparison

open FLatticePaper.Farey FLatticePaper.Tiles
open Standard JointFamily JointInduction JointGlue TileStepAssembly TileCompatInputs
open CorrectedLQ CorrectedLQOpp CorrectedLQOppStd CorrectedHeadColumn CorrectedHeadHeights

/-- On the short domain, the elongated correction and the opposite
standard copy have one value difference in the alternate frame. -/
theorem short_part_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (u : Word)
    (hg : GoodBelow D f (u ++ [Digit.three]).length) (hdef : EvenLDefined u) (plus : Bool)
    (hshort : PairCompat (tOP D f (u ++ [Digit.three])) (lIdx (u ++ [Digit.three]) plus)
      (oIdx (u ++ [Digit.three]) plus)) :
    let w := u ++ [Digit.three]
    let L := outer f u plus true
    let Q := stdPiece (f u).tEven (offQ w (!plus)) (affQ w (!plus))
    ∃ C : ℤ, ∀ z : Site, z - L.off ∈ ((f u).lEven plus false).dom →
      z ∈ Q.placed → pieceVal L z - pieceVal Q z = C := by
  let w := u ++ [Digit.three]
  let S := evenOff u plus false
  let O := offL w plus
  let L := outer f u plus true
  let Q := stdPiece (f u).tEven (offQ w (!plus)) (affQ w (!plus))
  let P := stdPiece ((f u).lEven plus false) S (outerAff u plus false)
  let R := stdPiece (f u).tEven (oppOff w plus) (oppAff w plus)
  have hlu : u.length < w.length := by simp [w]
  have hdrop : w.dropLast = u := by simp [w]
  have h3 : w.getLast? = some Digit.three := by simp [w]
  have hr : (SurgicalWeak.regsAt w).2 = some w.dropLast := by
    rw [hdrop]
    exact ConnectedAltL.regs_snoc_three u
  have heP : (tOP D f w)[lIdx w plus]? = some P :=
    (CorrectedLAdjacentP.entries D f u plus false).1
  have heR : (tOP D f w)[oIdx w plus]? = some R := by
    have h := tOP_opp D f w (by rw [hdrop]; exact hlu) h3 hr plus
    rw [hdrop] at h
    exact h
  obtain ⟨c, hc⟩ := hshort P R heP heR
  obtain ⟨δ, hδ⟩ := CorrectedEdges.elong_const D hS hA f w.length hg u hlu hdef plus
  have hoff : offQ w (!plus) = O + (oppOff w plus - S) :=
    CorrectedLQOppAlt.rel_off u plus
  have haff := CorrectedLQOppAlt.rel_aff u plus
  change affQ w (!plus) = outerAff u plus true + (oppAff w plus - outerAff u plus false) at haff
  change ∃ C : ℤ, ∀ z : Site, z - O ∈ ((f u).lEven plus false).dom →
    z ∈ Q.placed → pieceVal L z - pieceVal Q z = C
  refine ⟨c + δ + dotS (oppAff w plus - outerAff u plus false) (S - O), ?_⟩
  intro z hz hq
  let z' := z - O + S
  have eP : z' - S = z - O := by dsimp only [z']; abel
  have eR : z' - oppOff w plus = z - offQ w (!plus) := by
    rw [hoff]
    dsimp only [z']
    abel
  have hq' : z - offQ w (!plus) ∈ (f u).tEven.dom := JointRot.mem_placed.mp hq
  have hpR : z' ∈ P.placed := JointRot.mem_placed.mpr (eP.symm ▸ hz)
  have hqR : z' ∈ R.placed := JointRot.mem_placed.mpr (eR.symm ▸ hq')
  have hx := hc z' hpR hqR (by simp [P, stdPiece]) (by simp [R, stdPiece])
  have hv := (hδ _ hz).2
  change ((f u).lEven plus false).val (z' - S) + dotS (outerAff u plus false) z' -
    ((f u).tEven.val (z' - oppOff w plus) + dotS (oppAff w plus) z') = c at hx
  change ((f u).lEven plus true).val (z - O) + dotS (outerAff u plus true) z -
    ((f u).tEven.val (z - offQ w (!plus)) + dotS (affQ w (!plus)) z) = _
  rw [eP, eR] at hx
  rw [hv, haff]
  dsimp only [z'] at hx
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hx ⊢
  linear_combination hx

/-- Both phases of the nonbase two exit have the same short-part
comparison, with the actual offsets of the elongated correction. -/
theorem exit_two (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    let u := v ++ [Digit.two]
    let w := u ++ [Digit.three]
    let L := outer f u true true
    let Q := stdPiece (f u).tEven (offQ w false) (affQ w false)
    ∃ C : ℤ, ∀ z : Site, z - L.off ∈ ((f u).lEven true false).dom →
      z ∈ Q.placed → pieceVal L z - pieceVal Q z = C := by
  have hdef : EvenLDefined (v ++ [Digit.two]) := ⟨v, Digit.two, 0, by decide, by simp⟩
  exact short_part_comparison D hS hA f (v ++ [Digit.two]) hg hdef true
    (CorrectedLQOppTwoNonbasePair.positive_pair D hS hB hlS f v hv hg)

end FLatticePaper.Tiles.LOppAltZeroShortComparison
