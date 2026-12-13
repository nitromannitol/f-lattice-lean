import FLatticePaper.Tiles.LOppAltZeroActualInterface

/-! # The first exit-one head in the physical frame

The actual first head is described by the two ordinary bands of its
alternate odd register. -/

namespace FLatticePaper.Tiles.LOppAltZeroFirstHeadBands

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction SurgicalWeak SurgicalDict LCorrecProps
open AltParentSharedSites LOppAltZeroRowOne CorrectedCellsBands

/-- Membership in the first physical head is exactly the disjunction of
its two alternate-register band tests, in either phase. -/
theorem first_head_band_iff (D : JointData) (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hn : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site) :
    let u := v ++ [Digit.one]
    let H := CorrectedHeadHeights.head D f u true true 0
    let a := vP1 v + vQ1 v
    let b := vP2 v + vQ2 v
    let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
    let y := z - caseShift v - headCorner v true
    z ∈ H.placed ↔ Band a b 0 0 y ∨ Band a b 0 0 (y - gap) := by
  let u := v ++ [Digit.one]
  let H := CorrectedHeadHeights.head D f u true true 0
  let a := vP1 v + vQ1 v
  let b := vP2 v + vQ2 v
  let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
  have hv : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  have hJ := (hg v hv).1
  obtain ⟨_, _, tile, _⟩ := hJ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
  have hAlt : (f v).aOdd.dom = altOddT v := had.trans (hB v).1
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hn false
  have hpoly (y : Site) : y ∈ altOddT v ↔ Band a b 0 0 y ∨ Band a b 0 0 (y - gap) := by
    have h := mixed y
    change y ∈ altOddT v ↔ Band a b 0 0 y ∨
      Band a b 0 0 (y - (vP2 v + (-(parentsAt v).odd.det (parentsAt v).even) • vQ1 v)) at h
    rw [AltParentSharedSites.phase_at v] at h
    cases ph : W1Odd v <;> simpa [gap, ph] using h
  have ho : H.odo = (f v).aOdd := LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 0
  have hf : H.off = caseShift v + headCorner v true := (case_offsets D f v).1
  have he : z - H.off = z - caseShift v - headCorner v true := by rw [hf]; abel
  let y := z - caseShift v - headCorner v true
  change z ∈ H.placed ↔ Band a b 0 0 y ∨ Band a b 0 0 (y - gap)
  rw [JointRot.mem_placed, ho, he, hAlt, hpoly]

end FLatticePaper.Tiles.LOppAltZeroFirstHeadBands
