import FLatticePaper.Tiles.LOppAltZeroPeriodCover

/-! # The actual second-head interface

Subtracting the common translation and affine factor gives the Case 3
alternate head and the standard even tile at its actual shifted offset. -/

namespace FLatticePaper.Tiles.LOppAltZeroActualInterface

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalDict LCorrecProps
open AltParentSharedSites AltParentMinusSites LOppAltZeroRowOne LOppAltZeroSecondRowOne
open CorrectedCellsBands

/-- The common physical translation of the actual second interface. -/
def interfaceShift (v : Word) : Site := caseShift v + vP2 (v ++ [Digit.one])

/-- The standard even offset in the frame of the alternate head. -/
def standardOffset (v : Word) : Site :=
  if W1Odd v then vP1 (v ++ [Digit.one]) else 0

/-- The actual piece offsets and affine factors after the common translation. -/
theorem interface_frames (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let a := aP2 u
    H.off = interfaceShift v + headCorner v true ∧
      H.aff = a + a ∧
      q0Off u .q1Plus + CorrectedLQ.offQ w false = interfaceShift v + standardOffset v ∧
      q0Aff u .q1Plus + CorrectedLQ.affQ w false = a := by
  have frames := second_frames D f v
  have ha := LOppAltZeroContact.child_transverse_affine v Digit.one (by decide)
  have axes := AltParentSharedSites.axes_at v true
  have hA : vP1 (v ++ [Digit.one]) = vP1 v + vQ1 v + vQ1 v := axes.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [frames.1]
    simp only [interfaceShift]
    abel
  · rw [frames.2.1, ha]
  · rw [frames.2.2.1]
    cases h : W1Odd v
    · simp [interfaceShift, standardOffset, positiveShift, periodShift, stdCorner, stdOff, h]
      rw [hA]
      abel
    · simp [interfaceShift, standardOffset, positiveShift, periodShift, stdCorner, stdOff, h]
  · rw [frames.2.2.2, ha]

/-- The values of the two actual pieces reduce exactly to the values in the
common interface frame, with the common affine correction retained. -/
theorem interface_value_difference (D : JointData) (f : Word → JSlice) (v : Word) (z : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    let A := stdPiece (f v).aOdd (headCorner v true) (aP2 u)
    let B := stdPiece (f v).tEven (standardOffset v) 0
    pieceVal H z - pieceVal Q z =
      pieceVal A (z - interfaceShift v) - pieceVal B (z - interfaceShift v) +
        dotS (aP2 u) (interfaceShift v) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true 1
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
    (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
  let A := stdPiece (f v).aOdd (headCorner v true) (aP2 u)
  let B := stdPiece (f v).tEven (standardOffset v) 0
  let t := interfaceShift v
  have frames := interface_frames D f v
  have ho : H.odo = (f v).aOdd := LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1
  have hq : Q.off = t + standardOffset v := frames.2.2.1
  have hqa : Q.aff = aP2 u := frames.2.2.2
  have eH : z - (t + headCorner v true) = z - t - headCorner v true := by abel
  have eQ : z - (t + standardOffset v) = z - t - standardOffset v := by abel
  change H.odo.val (z - H.off) + dotS H.aff z -
      ((f v).tEven.val (z - Q.off) + dotS Q.aff z) =
    ((f v).aOdd.val (z - t - headCorner v true) + dotS (aP2 u) (z - t)) -
      ((f v).tEven.val (z - t - standardOffset v) + dotS 0 (z - t)) + dotS (aP2 u) t
  rw [ho, frames.1, frames.2.1, hq, hqa, eH, eQ]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
  ring

/-- The actual intersection is the intersection of the two unmodified
registered domains in the interface frame. -/
theorem interface_overlap_iff (D : JointData) (f : Word → JSlice) (v : Word) (z : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    z ∈ H.placed ∧ z ∈ Q.placed ↔
      z - interfaceShift v - headCorner v true ∈ (f v).aOdd.dom ∧
      z - interfaceShift v - standardOffset v ∈ (f v).tEven.dom := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true 1
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
    (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
  have frames := interface_frames D f v
  have ho : H.odo = (f v).aOdd := LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1
  have eh : z - H.off = z - interfaceShift v - headCorner v true := by
    rw [frames.1]
    abel
  have eq : z - Q.off = z - interfaceShift v - standardOffset v := by
    change z - (q0Off u .q1Plus + CorrectedLQ.offQ w false) = _
    rw [frames.2.2.1]
    abel
  change z ∈ H.placed ∧ z ∈ Q.placed ↔
    z - interfaceShift v - headCorner v true ∈ (f v).aOdd.dom ∧
    z - interfaceShift v - standardOffset v ∈ (f v).tEven.dom
  have hQodo : Q.odo = (f v).tEven := rfl
  simp only [JointRot.mem_placed, ho, hQodo, eh, eq]

/-- The two registered membership conditions are the actual alternate
two-band test and the standard even-band test in the common frame. -/
theorem interface_band_iff (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hn : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    let a := vP1 v + vQ1 v
    let b := vP2 v + vQ2 v
    let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
    let y := z - interfaceShift v - headCorner v true
    let x := z - interfaceShift v - standardOffset v
    z ∈ H.placed ∧ z ∈ Q.placed ↔
      (Band a b 0 0 y ∨ Band a b 0 0 (y - gap)) ∧
        Band (texV1Even (fracEven v)) (texV2 (fracEven v)) 0 0 x := by
  let a := vP1 v + vQ1 v
  let b := vP2 v + vQ2 v
  let gap := vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)
  have hv : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  have hJ := (hg v hv).1
  have hEven : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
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
  have h := interface_overlap_iff D f v z
  rw [hAlt, hEven, hpoly, CorrectedCellsBands.even_band] at h
  exact h

/-- At the first non-base word the shifted Case 3 overlap is the single
site `(7,4)`. -/
theorem first_interface_singleton (z : Site) (hH : z ∈ altOddT [Digit.one])
    (hQ : z + ((-10 : ℤ), (4 : ℤ)) ∈ evenTile [Digit.one]) : z = (7, 4) := by
  obtain ⟨x, y⟩ := z
  rw [CorrectedFirstPolygons.odd] at hH
  rw [CorrectedCellsBands.even_band] at hQ
  change Band (7, 3) (-4, 10) 0 0 (((x, y) : Site) + (-10, 4)) at hQ
  have eH : oddSite (((x, y) : Site) - ((-4 : ℤ), (2 : ℤ))) = oddSite (x, y) := by
    have e : (x - (-4) + (y - 2)) % 2 = (x + y) % 2 := by omega
    simp only [oddSite, Prod.fst_sub, Prod.snd_sub, e]
  have eQ : oddSite (((x, y) : Site) + ((-10 : ℤ), (4 : ℤ))) = oddSite (x, y) := by
    have e : (x + (-10) + (y + 4)) % 2 = (x + y) % 2 := by omega
    simp only [oddSite, Prod.fst_add, Prod.snd_add, e]
  simp only [Band, eH, eQ] at hH hQ
  rcases hH with hH | hH <;> cases h : oddSite ((x, y) : Site) <;>
    norm_num [allowances, probe, cross, mulI, h] at hH hQ
  all_goals simp only [oddSite, decide_eq_true_eq, decide_eq_false_iff_not] at h
  all_goals first
    | apply Prod.ext <;> simp <;> omega
    | obtain ⟨h1, h2, h3, h4⟩ := hH
      obtain ⟨q1, q2, q3, q4⟩ := hQ
      have hlo : 6 < x := by linarith only [h1, h2, h3, h4, q1, q2, q3, q4]
      have hhi : x < 8 := by linarith only [h1, h2, h3, h4, q1, q2, q3, q4]
      have hx : x = 7 := by omega
      subst x
      apply Prod.ext
      all_goals simp <;> omega

/-- For `v = [1]`, every point of the actual second-head row-one overlap is
the physical site `(4,19)`. -/
theorem first_word_overlap_singleton (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    ∀ z ∈ H.placed, z ∈ Q.placed → z = (4, 19) := by
  let v : Word := [Digit.one]
  have hv : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp [v]
  have hJ := (hg v hv).1
  have hEven : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
  obtain ⟨_, _, tile, _⟩ := hJ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
  have hAlt : (f v).aOdd.dom = altOddT v := had.trans (hB v).1
  dsimp only
  intro z hzH hzQ
  have h := (interface_overlap_iff D f v z).1 ⟨hzH, hzQ⟩
  rw [hAlt, hEven] at h
  have hdiff : headCorner v true - standardOffset v = ((-10 : ℤ), (4 : ℤ)) := by decide
  have e : z - interfaceShift v - standardOffset v =
      (z - interfaceShift v - headCorner v true) + ((-10 : ℤ), (4 : ℤ)) := by
    rw [← hdiff]
    abel
  have hy := first_interface_singleton _ h.1 (by rw [← e]; exact h.2)
  have hoff : interfaceShift v + headCorner v true = ((-3 : ℤ), (15 : ℤ)) := by decide
  rw [sub_sub, hoff] at hy
  have hx := congrArg Prod.fst hy
  have hy' := congrArg Prod.snd hy
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] at hx hy' ⊢ <;> omega

/-- At `v = [1]` the actual second head has one value difference against
the opposite entry on the entire row-one overlap. -/
theorem first_word_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    (TileStepAssembly.aEP D f w)[2]? = some P ∧
      ∃ C : ℤ, ∀ z ∈ H.placed, z ∈ Q.placed → pieceVal H z - pieceVal P z = C := by
  let v : Word := [Digit.one]
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true 1
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  have hn : ¬ IsBase v := by simp [v, IsBase]
  have hreg := (LOppAltZeroRegister.even_register_exits v).1
  obtain ⟨he, _, _⟩ := LOppAltZeroRegister.row_one_placed D f v Digit.one (by decide) hn v hreg hg
  refine ⟨he, pieceVal H (4, 19) - pieceVal P (4, 19), fun z hzH hzQ => ?_⟩
  have hz := first_word_overlap_singleton D hS hB f hg z hzH hzQ
  rw [hz]

end FLatticePaper.Tiles.LOppAltZeroActualInterface
