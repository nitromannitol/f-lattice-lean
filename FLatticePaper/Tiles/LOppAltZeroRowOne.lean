import FLatticePaper.Tiles.LOppAltZeroRegister
import FLatticePaper.Tiles.AltParentMinusCopies
import FLatticePaper.Tiles.CorrectedLQFam

/-! # The first row-one overlap at an alternate zero-run exit

The first head and the first-row standard register copy are the negative
interface of the preceding alternate child, translated by one common vector.
The Case 3 cover locates their overlap in the two common grandparents. -/

namespace FLatticePaper.Tiles.LOppAltZeroRowOne

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open AltParentSharedSites AltParentMinusSites LCorrecProps

/-- The translation from the Case 3 negative interface to the zero-run
first-head interface. -/
def caseShift (v : Word) : Site :=
  if W1Odd v then 0 else vP1 (v ++ [Digit.one])

/-- The actual first head and row-one register have the offsets of the
Case 3 negative interface after the same translation. -/
theorem case_offsets (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    (CorrectedHeadHeights.head D f u true true 0).off = caseShift v + headCorner v true ∧
      q0Off u .q1Plus + CorrectedLQ.offQ w false = caseShift v + negCorner v true := by
  have ho : W1Odd (v ++ [Digit.one]) = !W1Odd v := ConnectedAltL.W1Odd_snoc_one v
  have hword : (v ++ [Digit.one]) ++ [Digit.three] = v ++ [Digit.one, Digit.three] := by
    simp [List.append_assoc]
  have hw : W1Odd (v ++ [Digit.one, Digit.three]) = W1Odd (v ++ [Digit.one]) :=
    hword ▸ ConnectedAltL.W1Odd_snoc_three (v ++ [Digit.one])
  have hparents : parentsAt (v ++ [Digit.one, Digit.three]) =
      ((parentsAt v).step Digit.one).step Digit.three := by
    rw [← hword, parentsAt_append_singleton, parentsAt_append_singleton]
  cases h : W1Odd v <;> constructor <;> apply Prod.ext
  all_goals simp [caseShift, CorrectedHeadHeights.head, JointRot.eHead, JointRot.eK,
    JointRot.stripTrailing_snoc, JointRot.trailingCount_snoc, evenKCoeff, evenLInitOff,
    CorrectedHeadColumn.evenOff, CorrectedLQ.offQ, q0Off, offsetQ0, altOff, coeffOff,
    altQ0Coeff, stdPiece, headCorner, headOff, negCorner, negOff, ho, hw, h, hparents,
    vP1, vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step, Parents.current,
    Parents.combine, texV1Odd, texV1Even, texV2]
  all_goals ring

/-- At exit `1`, an overlap of the first positive head with the actual
row-one register copy lies either on the named vertical side of the odd
grandparent or in the even grandparent. Both phases use the same statement. -/
theorem first_overlap_cover (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hn : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 0
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    ∃ p q : Word, (regsAt v).1 = some p ∧ (regsAt v).2 = some q ∧
      ∀ z ∈ H.placed, z ∈ Q.placed →
        (z - (caseShift v + headCorner v true + localCorner v true false) ∈ oddTile p ∧
          z - (caseShift v + headCorner v true + localCorner v true false) ∈
            sideSites p true (W1Odd v)) ∨
          z - (caseShift v + headCorner v true + localCorner v true true) ∈ evenTile q := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true 0
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
    (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
  have hv : v.length < w.length := by simp [u, w]
  have hJ := (hg v hv).1
  have hEven : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := JointRot.regs_some v hn
  obtain ⟨_, _, tile, _⟩ := hJ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
  have hDom := had.trans (hB v).1
  have ho : H.odo = (f v).aOdd := LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 0
  have frames := case_offsets D f v
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hn false
  refine ⟨p, q, hp, hq, fun z hzH hzQ => ?_⟩
  let z' := z - caseShift v
  have hhead : z' - headCorner v true ∈ altOddT v := by
    have h := JointRot.mem_placed.mp hzH
    rw [ho, hDom] at h
    have e : z' - headCorner v true = z - H.off := by
      dsimp [z']
      rw [frames.1]
      abel
    rw [e]
    exact h
  have hstd : z' - negCorner v true ∈ evenTile v := by
    have h := JointRot.mem_placed.mp hzQ
    change z - Q.off ∈ (f v).tEven.dom at h
    rw [hEven] at h
    have e : z' - negCorner v true = z - Q.off := by
      dsimp [z', Q, stdPiece]
      rw [frames.2]
      abel
    rw [e]
    exact h
  have cover := AltParentMinusSites.cover v p q true hn hp hq mixed z' hhead hstd
  simpa only [z', sub_sub, add_assoc] using cover

end FLatticePaper.Tiles.LOppAltZeroRowOne
