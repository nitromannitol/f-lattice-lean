import FLatticePaper.Tiles.LOppAltZeroSecondRowOne
import FLatticePaper.Tiles.CorrectedFirstPolygons

/-! # The actual second-head overlap and its first-period translate

The second-head overlap has a direct description in the positive Case 3
frame. It is not in general contained in the first-period translate. -/

namespace FLatticePaper.Tiles.LOppAltZeroPeriodCover

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointInduction JointGlue SurgicalWeak SurgicalDict LCorrecProps
open AltParentSharedSites LOppAltZeroRowOne LOppAltZeroSecondRowOne CorrectedCellsBands

/-- The physical point expressed relative to the positive Case 3 head. -/
def casePoint (v : Word) (z : Site) : Site :=
  z - positiveShift v - headCorner v true

/-- The actual second-head and row-one intersection in the positive Case 3
frame. The alternate domain is at the signed period shift; no membership in
the unshifted alternate domain is imposed. -/
theorem actual_overlap_iff (D : JointData) (f : Word → JSlice) (v : Word) (z : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    z ∈ H.placed ∧ z ∈ Q.placed ↔
      casePoint v z + periodShift v ∈ (f v).aOdd.dom ∧
      casePoint v z + headCorner v true - stdCorner v true ∈ (f v).tEven.dom := by
  let u := v ++ [Digit.one]
  have h := second_overlap_iff D f v z
  have eH : z - (caseShift v + vP2 u) - headCorner v true =
      casePoint v z + periodShift v := by
    simp only [casePoint, positiveShift]
    abel
  have eQ : z - positiveShift v - stdCorner v true =
      casePoint v z + headCorner v true - stdCorner v true := by
    simp only [casePoint]
    abel
  dsimp only [u] at eH
  dsimp only at h ⊢
  rw [eH, eQ] at h
  exact h

/-- Three sites in the exact registered domains at the first non-base word.
The third site is outside the alternate domain. -/
theorem first_word_sites :
    ((7 : ℤ), (4 : ℤ)) ∈ altOddT [Digit.one] ∧
      ((-3 : ℤ), (8 : ℤ)) ∈ evenTile [Digit.one] ∧
      ((-3 : ℤ), (0 : ℤ)) ∉ altOddT [Digit.one] := by
  constructor
  · rw [CorrectedFirstPolygons.odd]
    norm_num [Band, allowances, oddSite, probe, cross, mulI]
  constructor
  · rw [CorrectedCellsBands.even_band]
    change Band (7, 3) (-4, 10) 0 0 (-3, 8)
    norm_num [Band, allowances, oddSite, probe, cross, mulI]
  · rw [CorrectedFirstPolygons.odd]
    norm_num [Band, allowances, oddSite, probe, cross, mulI]

/-- The proposed period cover fails for the actual inherited domains at
`v = [1]` and the physical site `(4,19)`. -/
theorem period_cover_counterexample (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    ¬ IsBase v ∧ W1Odd v = true ∧ ((4 : ℤ), (19 : ℤ)) ∈ H.placed ∧
      ((4 : ℤ), (19 : ℤ)) ∈ Q.placed ∧
      ((4 : ℤ), (19 : ℤ)) ∉ (periodHead f v).placed := by
  let v : Word := [Digit.one]
  let z : Site := (4, 19)
  have hv : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp [v]
  have hJ := (hg v hv).1
  have hEven : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
  obtain ⟨_, _, tile, _⟩ := hJ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
  have hAlt : (f v).aOdd.dom = altOddT v := had.trans (hB v).1
  have eH : z - (caseShift v + vP2 (v ++ [Digit.one])) - headCorner v true = (7, 4) := by decide
  have eQ : z - positiveShift v - stdCorner v true = (-3, 8) := by decide
  have eR : z - positiveShift v - headCorner v true = (-3, 0) := by decide
  have both := (second_overlap_iff D f v z).2 (by
    rw [eH, eQ, hAlt, hEven]
    exact ⟨first_word_sites.1, first_word_sites.2.1⟩)
  have outside : z ∉ (periodHead f v).placed := by
    intro hz
    have h := (mem_period_head f v z).1 hz
    rw [eR, hAlt] at h
    exact first_word_sites.2.2 h
  refine ⟨?_, ?_, both.1, both.2, outside⟩
  · simp [IsBase]
  · decide

/-- The corresponding three domain tests at the even-phase word `[1,1]`. -/
theorem second_word_sites :
    ((-2 : ℤ), (6 : ℤ)) ∈ altOddT [Digit.one, Digit.one] ∧
      ((8 : ℤ), (30 : ℤ)) ∈ evenTile [Digit.one, Digit.one] ∧
      ((22 : ℤ), (16 : ℤ)) ∉ altOddT [Digit.one, Digit.one] := by
  have hn : ¬ IsBase [Digit.one, Digit.one] := by simp [IsBase]
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed [Digit.one, Digit.one] hn false
  have hm (z : Site) : z ∈ altOddT [Digit.one, Digit.one] ↔
      Band (17, 7) (-7, 17) 0 0 z ∨ Band (17, 7) (-7, 17) 0 0 (z - (4, 10)) := by
    have h := mixed z
    change z ∈ altOddT [Digit.one, Digit.one] ↔
      Band (17, 7) (-7, 17) 0 0 z ∨ Band (17, 7) (-7, 17) 0 0 (z - (4, 10)) at h
    exact h
  constructor
  · rw [hm]
    norm_num [Band, allowances, oddSite, probe, cross, mulI]
  constructor
  · have h : Band (17, 7) (-10, 24) 0 0 (8, 30) := by
      norm_num [Band, allowances, oddSite, probe, cross, mulI]
    exact (CorrectedCellsBands.even_band [Digit.one, Digit.one] ((8, 30) : Site)).mpr h
  · rw [hm]
    norm_num [Band, allowances, oddSite, probe, cross, mulI]

/-- The period cover also fails in the even phase, at `v = [1,1]` and
the physical site `(25,57)`. -/
theorem even_period_cover_counterexample (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    ¬ IsBase v ∧ W1Odd v = false ∧ ((25 : ℤ), (57 : ℤ)) ∈ H.placed ∧
      ((25 : ℤ), (57 : ℤ)) ∈ Q.placed ∧
      ((25 : ℤ), (57 : ℤ)) ∉ (periodHead f v).placed := by
  let v : Word := [Digit.one, Digit.one]
  let z : Site := (25, 57)
  have hv : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp [v]
  have hJ := (hg v hv).1
  have hEven : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
  obtain ⟨_, _, tile, _⟩ := hJ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
  have hAlt : (f v).aOdd.dom = altOddT v := had.trans (hB v).1
  have eH : z - (caseShift v + vP2 (v ++ [Digit.one])) - headCorner v true = (-2, 6) := by decide
  have eQ : z - positiveShift v - stdCorner v true = (8, 30) := by decide
  have eR : z - positiveShift v - headCorner v true = (22, 16) := by decide
  have both := (second_overlap_iff D f v z).2 (by
    rw [eH, eQ, hAlt, hEven]
    exact ⟨second_word_sites.1, second_word_sites.2.1⟩)
  have outside : z ∉ (periodHead f v).placed := by
    intro hz
    have h := (mem_period_head f v z).1 hz
    rw [eR, hAlt] at h
    exact second_word_sites.2.2 h
  refine ⟨?_, ?_, both.1, both.2, outside⟩
  · simp [IsBase]
  · decide

end FLatticePaper.Tiles.LOppAltZeroPeriodCover
