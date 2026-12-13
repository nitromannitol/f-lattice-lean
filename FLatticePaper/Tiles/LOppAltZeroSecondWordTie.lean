import FLatticePaper.Tiles.LOppAltZeroEvenRegisterValues
import FLatticePaper.Tiles.LOppAltZeroRowOneValues

/-! # The second-word row-one constants

Three explicit witnesses reduce the relation between the two head constants
and the row-one constant to a single registered value identity. -/

namespace FLatticePaper.Tiles.LOppAltZeroSecondWordTie

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedCellsBands AltParentSharedSites
open LOppAltZeroActualInterface LOppAltZeroSecondBoundary

/-- Local domain tests for the three pairwise overlap witnesses. -/
theorem witness_domains :
    (0 : Site) ∈ altOddT [Digit.one, Digit.one] ∧
    ((-6 : ℤ), (17 : ℤ)) ∈ altOddT [Digit.one, Digit.one] ∧
    ((1 : ℤ), (0 : ℤ)) ∈ altOddT [Digit.one, Digit.one] ∧
    ((17 : ℤ), (7 : ℤ)) ∈ evenTile [Digit.one, Digit.one] ∧
    ((10 : ℤ), (24 : ℤ)) ∈ evenTile [Digit.one, Digit.one] := by
  have hU : texV1Even (SiteInduction.curE [Digit.one, Digit.one]) = ((17, 7) : Site) := by decide
  have hV : texV2 (SiteInduction.curE [Digit.one, Digit.one]) = ((-10, 24) : Site) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (second_word_alt_band _).2
    left
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]
  · apply (second_word_alt_band _).2
    left
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]
  · apply (second_word_alt_band _).2
    left
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]
  · rw [CorrectedCellsBands.even_band, hU, hV]
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]
  · rw [CorrectedCellsBands.even_band, hU, hV]
    norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI]

/-- The three witnesses lie in the actual head and row-one register pieces. -/
theorem witness_placements (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    ((34 : ℤ), (34 : ℤ)) ∈ (H 0).placed ∧
      ((34 : ℤ), (34 : ℤ)) ∈ Q.placed ∧
      ((28 : ℤ), (51 : ℤ)) ∈ (H 0).placed ∧
      ((28 : ℤ), (51 : ℤ)) ∈ (H 1).placed ∧
      ((27 : ℤ), (51 : ℤ)) ∈ (H 1).placed ∧
      ((27 : ℤ), (51 : ℤ)) ∈ Q.placed := by
  let v : Word := [Digit.one, Digit.one]
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
    (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
  have hv : v.length < w.length := by simp [v, u, w]
  have hJ := (hg v hv).1
  have hEven : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
  have hAlt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := hJ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have ho (i : ℕ) : (H i).odo = (f v).aOdd :=
    LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) i
  have h0 : (H 0).off = ((34 : ℤ), (34 : ℤ)) := by
    rw [(LOppAltZeroRowOne.case_offsets D f v).1]
    decide
  have h1 : (H 1).off = ((27 : ℤ), (51 : ℤ)) := by
    rw [(interface_frames D f v).1]
    decide
  have hq : Q.off = ((17 : ℤ), (27 : ℤ)) := by
    change q0Off u .q1Plus + CorrectedLQ.offQ w false = _
    rw [(interface_frames D f v).2.2.1]
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [JointRot.mem_placed, ho, h0, hAlt]
    simpa using witness_domains.1
  · rw [JointRot.mem_placed, hq]
    change ((34 : ℤ), (34 : ℤ)) - ((17 : ℤ), (27 : ℤ)) ∈ (f v).tEven.dom
    rw [hEven]
    simpa using witness_domains.2.2.2.1
  · rw [JointRot.mem_placed, ho, h0, hAlt]
    simpa using witness_domains.2.1
  · rw [JointRot.mem_placed, ho, h1, hAlt]
    simpa using witness_domains.2.2.1
  · rw [JointRot.mem_placed, ho, h1, hAlt]
    simpa using witness_domains.1
  · rw [JointRot.mem_placed, hq]
    change ((27 : ℤ), (51 : ℤ)) - ((17 : ℤ), (27 : ℤ)) ∈ (f v).tEven.dom
    rw [hEven]
    simpa using witness_domains.2.2.2.2

/-- The cycle difference at the three witnesses is this explicit difference
of values of the two inherited odometers. -/
theorem witness_cycle (D : JointData) (f : Word → JSlice) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    (pieceVal (H 0) (34, 34) - pieceVal Q (34, 34)) -
      (pieceVal (H 0) (28, 51) - pieceVal (H 1) (28, 51)) -
      (pieceVal (H 1) (27, 51) - pieceVal Q (27, 51)) =
        (f v).tEven.val (10, 24) - (f v).tEven.val (17, 7) +
          (f v).aOdd.val (1, 0) - (f v).aOdd.val (-6, 17) + 5 := by
  let v : Word := [Digit.one, Digit.one]
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
    (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
  have ho (i : ℕ) : (H i).odo = (f v).aOdd :=
    LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) i
  have h0 : (H 0).off = ((34 : ℤ), (34 : ℤ)) := by
    rw [(LOppAltZeroRowOne.case_offsets D f v).1]
    decide
  have h1 : (H 1).off = ((27 : ℤ), (51 : ℤ)) := by
    rw [(interface_frames D f v).1]
    decide
  have hq : Q.off = ((17 : ℤ), (27 : ℤ)) := by
    change q0Off u .q1Plus + CorrectedLQ.offQ w false = _
    rw [(interface_frames D f v).2.2.1]
    decide
  have hqo : Q.odo = (f v).tEven := rfl
  have ha0 : (H 0).aff = ((5 : ℤ), (-12 : ℤ)) := by
    rw [(LOppAltZeroRowOneValues.case_affines D f v).1]
    decide
  have ha1 : (H 1).aff = ((10 : ℤ), (-24 : ℤ)) := by
    rw [(interface_frames D f v).2.1]
    decide
  have haq : Q.aff = ((5 : ℤ), (-12 : ℤ)) := by
    change q0Aff u .q1Plus + CorrectedLQ.affQ w false = _
    rw [(interface_frames D f v).2.2.2]
    decide
  change (pieceVal (H 0) (34, 34) - pieceVal Q (34, 34)) -
    (pieceVal (H 0) (28, 51) - pieceVal (H 1) (28, 51)) -
    (pieceVal (H 1) (27, 51) - pieceVal Q (27, 51)) =
      (f v).tEven.val (10, 24) - (f v).tEven.val (17, 7) +
        (f v).aOdd.val (1, 0) - (f v).aOdd.val (-6, 17) + 5
  simp only [pieceVal, ho, hqo, h0, h1, hq, ha0, ha1, haq]
  norm_num [dotS]; ring

/-- The equality of the three actual overlap constants is equivalent to one
value identity in the inherited alternate and standard tiles. -/
theorem row_one_constant_tie_iff (D : JointData)
    (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hL : D.lSides = paperLSides) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    (aEP D f w)[2]? = some P ∧
      ((∀ x ∈ (H 0).placed, x ∈ Q.placed →
          ∀ y ∈ (H 0).placed, y ∈ (H 1).placed →
          ∀ z ∈ (H 1).placed, z ∈ Q.placed →
          (pieceVal (H 0) x - pieceVal P x) -
            (pieceVal (H 0) y - pieceVal (H 1) y) =
              pieceVal (H 1) z - pieceVal P z) ↔
        (f v).tEven.val (10, 24) - (f v).tEven.val (17, 7) +
          (f v).aOdd.val (1, 0) - (f v).aOdd.val (-6, 17) + 5 = 0) := by
  let v : Word := [Digit.one, Digit.one]
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  have hn : ¬ IsBase v := by simp [v, IsBase]
  have hr : (regsAt (v ++ [Digit.one])).2 = some v :=
    (LOppAltZeroRegister.even_register_exits v).1
  obtain ⟨he, T, hT⟩ := LOppAltZeroRegister.row_one_placed D f v Digit.one
    (by decide) hn v hr hg
  obtain ⟨_, C0, hC0⟩ := LOppAltZeroRowOneValues.first_head_opposite_on_row_one
    D hS hB hL f v hn hg
  obtain ⟨C1, hC1⟩ := LOppAltZeroContact.placed_head_difference D f v Digit.one (by decide) hg
  obtain ⟨_, C2, hC2⟩ := LOppAltZeroEvenRegisterValues.second_word_row_one_difference
    D hS hA hB f hg
  obtain ⟨hx0, hxQ, hy0, hy1, hz1, hzQ⟩ := witness_placements D hS hB f hg
  have hcycle := witness_cycle D f
  change (pieceVal (H 0) (34, 34) - pieceVal Q (34, 34)) -
    (pieceVal (H 0) (28, 51) - pieceVal (H 1) (28, 51)) -
    (pieceVal (H 1) (27, 51) - pieceVal Q (27, 51)) =
      (f v).tEven.val (10, 24) - (f v).tEven.val (17, 7) +
        (f v).aOdd.val (1, 0) - (f v).aOdd.val (-6, 17) + 5 at hcycle
  have hTx := hT (34, 34) hxQ
  have hTz := hT (27, 51) hzQ
  have hw0 := hC0 (34, 34) hx0 hxQ
  have hw1 := hC1 (28, 51) hy0 hy1
  have hw2 := hC2 (27, 51) hz1 hzQ
  change pieceVal P (34, 34) = pieceVal Q (34, 34) + T at hTx
  change pieceVal P (27, 51) = pieceVal Q (27, 51) + T at hTz
  change pieceVal (H 0) (34, 34) - pieceVal P (34, 34) = C0 at hw0
  change pieceVal (H 0) (28, 51) - pieceVal (H 1) (28, 51) = C1 at hw1
  change pieceVal (H 1) (27, 51) - pieceVal P (27, 51) = C2 at hw2
  refine ⟨he, ?_⟩
  constructor
  · intro hall
    have h := hall (34, 34) hx0 hxQ (28, 51) hy0 hy1 (27, 51) hz1 hzQ
    change (pieceVal (H 0) (34, 34) - pieceVal P (34, 34)) -
      (pieceVal (H 0) (28, 51) - pieceVal (H 1) (28, 51)) =
        pieceVal (H 1) (27, 51) - pieceVal P (27, 51) at h
    change (f v).tEven.val (10, 24) - (f v).tEven.val (17, 7) +
      (f v).aOdd.val (1, 0) - (f v).aOdd.val (-6, 17) + 5 = 0
    linarith only [h, hTx, hTz, hcycle]
  · intro hs x hx hxq y hy hy' z hz hzq
    change (f v).tEven.val (10, 24) - (f v).tEven.val (17, 7) +
      (f v).aOdd.val (1, 0) - (f v).aOdd.val (-6, 17) + 5 = 0 at hs
    have h0 := hC0 x hx hxq
    have h1 := hC1 y hy hy'
    have h2 := hC2 z hz hzq
    change pieceVal (H 0) x - pieceVal P x = C0 at h0
    change pieceVal (H 0) y - pieceVal (H 1) y = C1 at h1
    change pieceVal (H 1) z - pieceVal P z = C2 at h2
    change (pieceVal (H 0) x - pieceVal P x) -
      (pieceVal (H 0) y - pieceVal (H 1) y) = pieceVal (H 1) z - pieceVal P z
    linarith only [hs, hTx, hTz, hcycle, hw0, hw1, hw2, h0, h1, h2]

/-- The remaining value identity says that the standard-tile difference at
the two row-one witnesses equals the alternate transverse-period constant. -/
theorem scalar_tie_iff_period (D : JointData)
    (hB : PaperAltBdry D) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    ∃ K : ℤ,
      (∀ x ∈ (f v).aOdd.dom, x + vP2 u ∈ (f v).aOdd.dom →
        (f v).aOdd.val (x + vP2 u) - (f v).aOdd.val x - dotS (aP2 u) x = K) ∧
      ((f v).tEven.val (10, 24) - (f v).tEven.val (17, 7) +
        (f v).aOdd.val (1, 0) - (f v).aOdd.val (-6, 17) + 5 = 0 ↔
          (f v).tEven.val (10, 24) - (f v).tEven.val (17, 7) = K) := by
  let v : Word := [Digit.one, Digit.one]
  let u := v ++ [Digit.one]
  have hv : v.length < (u ++ [Digit.three]).length := by simp [v, u]
  have hJ := (hg v hv).1
  have hAlt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := hJ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  obtain ⟨K, hK⟩ := LOppAltZeroContact.head_register_period D f v Digit.one (by decide) hg
  have hp : vP2 u = ((-7 : ℤ), (17 : ℤ)) := by decide
  have ha : aP2 u = ((5 : ℤ), (-12 : ℤ)) := by decide
  have hx : ((1 : ℤ), (0 : ℤ)) ∈ (f v).aOdd.dom := by
    rw [hAlt]
    exact witness_domains.2.2.1
  have hxp : ((1 : ℤ), (0 : ℤ)) + vP2 u ∈ (f v).aOdd.dom := by
    rw [hp, hAlt]
    simpa using witness_domains.2.1
  have h := hK ((1 : ℤ), (0 : ℤ)) hx hxp
  rw [hp, ha] at h
  norm_num [dotS] at h
  exact ⟨K, hK, by constructor <;> intro ht <;> linarith only [ht, h]⟩

/-- The row-one constant tie is equivalent to the standard value difference
matching the inherited alternate transverse-period constant. -/
theorem row_one_constant_tie_iff_period (D : JointData)
    (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hL : D.lSides = paperLSides) (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    ∃ K : ℤ,
      (∀ x ∈ (f v).aOdd.dom, x + vP2 u ∈ (f v).aOdd.dom →
        (f v).aOdd.val (x + vP2 u) - (f v).aOdd.val x - dotS (aP2 u) x = K) ∧
      (aEP D f w)[2]? = some P ∧
      ((∀ x ∈ (H 0).placed, x ∈ Q.placed →
          ∀ y ∈ (H 0).placed, y ∈ (H 1).placed →
          ∀ z ∈ (H 1).placed, z ∈ Q.placed →
          (pieceVal (H 0) x - pieceVal P x) -
            (pieceVal (H 0) y - pieceVal (H 1) y) =
              pieceVal (H 1) z - pieceVal P z) ↔
        (f v).tEven.val (10, 24) - (f v).tEven.val (17, 7) = K) := by
  obtain ⟨he, htie⟩ := row_one_constant_tie_iff D hS hA hB hL f hg
  obtain ⟨K, hK, hscalar⟩ := scalar_tie_iff_period D hB f hg
  exact ⟨K, hK, he, htie.trans hscalar⟩

end FLatticePaper.Tiles.LOppAltZeroSecondWordTie
