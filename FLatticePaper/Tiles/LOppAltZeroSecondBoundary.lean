import FLatticePaper.Tiles.LOppAltZeroActualInterface
import FLatticePaper.Tiles.OverlapSides

/-! # Boundary witnesses at an even-phase second-head interface

At the word `[1,1]`, the actual overlap has three sites. In the head frame
they lie on the left boundary of the even register of the preceding word. -/

namespace FLatticePaper.Tiles.LOppAltZeroSecondBoundary

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict LCorrecProps
open CorrectedCellsBands AltParentSharedSites LOppAltZeroActualInterface
open TileStepAssembly

/-- In the even phase the forward even register is entry 4 of the odd
alternate decomposition, and its opposite standard placement is entry 5 of
the even standard decomposition. -/
theorem even_register_entries (D : JointData) (f : Word → JSlice) (v q : Word)
    (phase : W1Odd v = false) (hq : (regsAt v).2 = some q) :
    (aOP D f v)[4]? = some (stdPiece (f q).tEven 0 0) ∧
      (tEP D f v)[5]? = some (stdPiece (f q).tEven
        (vP1 v + vP2 v + vP2 v) (aP2 v + aP2 v)) := by
  have hqv : q.length < v.length := regsAt_lt v q (Or.inr hq)
  have he : below f v q = f q := JointRot.below_of_lt f v q hqv
  constructor
  · simp [aOP, tileAltOddPieces, hq, regOdo, he, phase, altOff, altAff,
      altP0Coeff, coeffOff, coeffAffine, Prod.mk_zero_zero]
  · simp [tEP, tileEvenPieces, hq, regOdo, he, phase, q0Off, q0Aff, offsetQ0,
      pairAffine, offsetA, aP2, two_mul]

/-- The exact alternate polygon test at the even-phase word `[1,1]`. -/
theorem second_word_alt_band (z : Site) : z ∈ altOddT [Digit.one, Digit.one] ↔
    Band (17, 7) (-7, 17) 0 0 z ∨ Band (17, 7) (-7, 17) 0 0 (z - (4, 10)) := by
  have hn : ¬ IsBase [Digit.one, Digit.one] := by simp [IsBase]
  have h := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed [Digit.one, Digit.one] hn false z
  change z ∈ altOddT [Digit.one, Digit.one] ↔
    Band (17, 7) (-7, 17) 0 0 z ∨ Band (17, 7) (-7, 17) 0 0 (z - (4, 10)) at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- The shifted interface at `[1,1]` consists exactly of these three sites. -/
theorem second_word_interface (z : Site) :
    (z ∈ altOddT [Digit.one, Digit.one] ∧
    z + ((10 : ℤ), (24 : ℤ)) ∈ evenTile [Digit.one, Digit.one]) ↔
      z = ((-2 : ℤ), (6 : ℤ)) ∨ z = ((-1 : ℤ), (3 : ℤ)) ∨ z = 0 := by
  have hEven (y : Site) : y ∈ evenTile [Digit.one, Digit.one] ↔ Band (17, 7) (-10, 24) 0 0 y :=
    CorrectedCellsBands.even_band [Digit.one, Digit.one] y
  constructor
  · rintro ⟨hH, hQ⟩
    obtain ⟨x, y⟩ := z
    rw [second_word_alt_band] at hH
    rw [hEven] at hQ
    have eH : oddSite (((x, y) : Site) - ((4 : ℤ), (10 : ℤ))) = oddSite (x, y) := by
      have e : (x - 4 + (y - 10)) % 2 = (x + y) % 2 := by omega
      simp only [oddSite, Prod.fst_sub, Prod.snd_sub, e]
    have eQ : oddSite (((x, y) : Site) + ((10 : ℤ), (24 : ℤ))) = oddSite (x, y) := by
      have e : (x + 10 + (y + 24)) % 2 = (x + y) % 2 := by omega
      simp only [oddSite, Prod.fst_add, Prod.snd_add, e]
    simp only [Band, eH, eQ] at hH hQ
    rcases hH with hH | hH <;> cases h : oddSite ((x, y) : Site) <;>
      norm_num [allowances, probe, cross, mulI, h] at hH hQ
    all_goals
      simp only [oddSite, decide_eq_true_eq, decide_eq_false_iff_not] at h
      obtain ⟨h1, h2, h3, h4⟩ := hH
      obtain ⟨q1, q2, q3, q4⟩ := hQ
      first
      | exfalso
        linarith only [h1, h2, h3, h4, q1, q2, q3, q4]
      | have hxl : -3 < x := by linarith only [h1, h2, h3, h4, q1, q2, q3, q4]
        have hxh : x < 1 := by linarith only [h1, h2, h3, h4, q1, q2, q3, q4]
        have hyl : -1 < y := by linarith only [h1, h2, h3, h4, q1, q2, q3, q4]
        have hyh : y < 7 := by linarith only [h1, h2, h3, h4, q1, q2, q3, q4]
        have hcases : (x = -2 ∧ y = 6) ∨ (x = -1 ∧ y = 3) ∨ (x = 0 ∧ y = 0) := by
          have hx : x = -2 ∨ x = -1 ∨ x = 0 := by omega
          rcases hx with rfl | rfl | rfl <;> omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl) <;> rw [second_word_alt_band, hEven] <;>
      norm_num [Band, allowances, oddSite, probe, cross, mulI]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Each of the three sites is on the left boundary of the even register
`T(q₁)` at `[1]`, in overlap form. The shifted point also lies in that
register tile. -/
theorem second_word_register_side (z : Site)
    (hH : z ∈ altOddT [Digit.one, Digit.one])
    (hQ : z + ((10 : ℤ), (24 : ℤ)) ∈ evenTile [Digit.one, Digit.one]) :
    z ∈ evenTile [Digit.one] ∧
      z + texV1Even (fracEven [Digit.one]) ∈ evenTile [Digit.one] ∧
      z + ((6 : ℤ), (6 : ℤ)) ∈ evenTile [Digit.one] ∧
      F2Word.sum (StandardBoundary.evenRight [Digit.one]) - z ∈
        F2Word.walk 0 (StandardBoundary.evenRight [Digit.one]) := by
  have sites := (second_word_interface z).1 ⟨hH, hQ⟩
  have reg : z ∈ evenTile [Digit.one] ∧
      z + texV1Even (fracEven [Digit.one]) ∈ evenTile [Digit.one] ∧
      z + ((6 : ℤ), (6 : ℤ)) ∈ evenTile [Digit.one] := by
    rcases sites with rfl | rfl | rfl <;> decide +kernel
  refine ⟨reg.1, reg.2.1, reg.2.2, ?_⟩
  exact OverlapSides.even_left_of_overlap [Digit.one] z reg.1 reg.2.1

/-- The actual second-head overlap at `[1,1]` is carried by the named left
side of the inherited even register, with its second standard-register
coordinate also in that register. -/
theorem actual_second_word_register_side (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    ∀ z ∈ H.placed, z ∈ Q.placed →
      let y := z - interfaceShift v - headCorner v true
      y ∈ evenTile [Digit.one] ∧
        y + texV1Even (fracEven [Digit.one]) ∈ evenTile [Digit.one] ∧
        y + ((6 : ℤ), (6 : ℤ)) ∈ evenTile [Digit.one] ∧
        F2Word.sum (StandardBoundary.evenRight [Digit.one]) - y ∈
          F2Word.walk 0 (StandardBoundary.evenRight [Digit.one]) := by
  let v : Word := [Digit.one, Digit.one]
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
  have e : headCorner v true - standardOffset v = ((10 : ℤ), (24 : ℤ)) := by decide
  have hQ : (z - interfaceShift v - headCorner v true) + ((10 : ℤ), (24 : ℤ)) ∈ evenTile v := by
    rw [← e]
    convert h.2 using 1; abel
  exact second_word_register_side _ h.1 hQ

/-- At `[1,1]` the overlap points are carried by entries 4 and 5 of the
actual inherited decompositions, with the left boundary walk explicit. -/
theorem actual_second_word_subpieces (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    let R := stdPiece (f [Digit.one]).tEven 0 0
    let S := stdPiece (f [Digit.one]).tEven (4, 18) (4, -10)
    (aOP D f v)[4]? = some R ∧ (tEP D f v)[5]? = some S ∧
      ∀ z ∈ H.placed, z ∈ Q.placed →
        let y := z - interfaceShift v - headCorner v true
        y ∈ R.placed ∧ y + ((10 : ℤ), (24 : ℤ)) ∈ S.placed ∧
          F2Word.sum (StandardBoundary.evenRight [Digit.one]) - y ∈
            F2Word.walk 0 (StandardBoundary.evenRight [Digit.one]) := by
  let v : Word := [Digit.one, Digit.one]
  let q : Word := [Digit.one]
  let R := stdPiece (f q).tEven 0 0
  let S := stdPiece (f q).tEven (4, 18) (4, -10)
  have ph : W1Odd v = false := by decide
  have hr : (regsAt v).2 = some q := by
    have h := ConnectedAltL.regs_snoc_one q
    exact congrArg Prod.snd h
  have hp : vP1 v + vP2 v + vP2 v = ((4 : ℤ), (18 : ℤ)) := by decide
  have ha : aP2 v + aP2 v = ((4 : ℤ), (-10 : ℤ)) := by decide
  obtain ⟨eR, eS⟩ := even_register_entries D f v q ph hr
  rw [hp, ha] at eS
  have hq : q.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp [v, q]
  have hd : (f q).tEven.dom = evenTile q := CorrectedLQFam.tEven_dom D hS f q (hg q hq).1
  refine ⟨eR, eS, fun z hzH hzQ => ?_⟩
  let y := z - interfaceShift v - headCorner v true
  have side := actual_second_word_register_side D hS hB f hg z hzH hzQ
  refine ⟨?_, ?_, side.2.2.2⟩
  · rw [JointRot.mem_placed]
    change y - (0 : Site) ∈ (f q).tEven.dom
    simpa only [sub_zero, hd] using side.1
  · rw [JointRot.mem_placed]
    change y + ((10 : ℤ), (24 : ℤ)) - ((4 : ℤ), (18 : ℤ)) ∈ (f q).tEven.dom
    have e : y + ((10 : ℤ), (24 : ℤ)) - ((4 : ℤ), (18 : ℤ)) = y + ((6 : ℤ), (6 : ℤ)) := by
      apply Prod.ext <;> simp <;> ring
    rw [e, hd]
    exact side.2.2.1

end FLatticePaper.Tiles.LOppAltZeroSecondBoundary
