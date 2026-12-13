import FLatticePaper.Tiles.LOppAltZeroSecondBoundary
import FLatticePaper.Tiles.LOppAltZeroRegister

/-! # Values on the even-register boundary

The two inherited even-register pieces at the second head have a common
value difference along the actual three-site interface at `[1,1]`. -/

namespace FLatticePaper.Tiles.LOppAltZeroEvenRegisterValues

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps SiteStrings TileStepAssembly CorrectedCellsBands AltParentSharedSites
open LOppAltZeroActualInterface LOppAltZeroSecondBoundary MixedCompatEdges

/-- The left boundary of an even standard tile has one vertical intercept. -/
theorem even_left_trace (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice)
    (w : Word) (n : ℕ) (hg : GoodBelow D f n) (hw : w.length < n) :
    ∃ K : ℤ, ∀ x ∈ (f w).tEven.dom,
      edge (hWordOf w true) (hWordOf (swapW w) false)
        (texV1Even (fracEven w)) (texV2 (fracEven w)) .vMinus x →
      (f w).tEven.val x + h0 x = K := by
  have hr : (swapW w).length < n := by rwa [JointRot.length_swapW]
  have sl (k : Word) (hk : k.length < n) :=
    JointRot.family_slopes D f k.length (fun l hl => (hg l (lt_of_le_of_lt hl hk)).1)
      (JointRot.baseSlopes_paper D hS hA) k le_rfl
  have res (k : Word) (hk : k.length < n) :=
    WeakStepAssembly.slice_respects D f k (hg k hk).1
  have ht : ∃ K : ℤ, ∀ x ∈ (f w).tEven.dom,
      edge (hWordOf w true) (hWordOf (swapW w) false)
        (texV1Even (fracEven w)) (texV2 (fracEven w)) .vMinus x →
      (f w).tEven.val x -
        edgeHeight (texV1Even (fracEven w)) ((fracEven w).num, -(fracEven w).den) .vMinus x = K := by
    exact four_edges _ _ _ _ _ _ _ _ _
      (hWordOf_head_last w true).1 (hWordOf_head_last w true).2
      (hWordOf_head_last (swapW w) false).1 (hWordOf_head_last (swapW w) false).2
      (res w hw).2 (res (swapW w) hr).1 (sl w hw).2.1 (sl (swapW w) hr).1
      (hg w hw).2.2.1.2.2.2.1 (hg w hw).2.2.2.1.2.1 .vMinus
  obtain ⟨K, hK⟩ := ht
  refine ⟨K, fun x hx he => ?_⟩
  have h := hK x hx he
  simp only [edgeHeight] at h
  omega

/-- The first-period increment and two values on the same left trace cancel
the quadratic correction, leaving one constant. -/
theorem trace_period_difference (o : PartialOdometer) (U d : Site) (E : Site → Prop)
    (hd : EvenSite d) (K L : ℤ)
    (period : ∀ x ∈ o.dom, x + U ∈ o.dom → o.val (x + U) - o.val x = K)
    (trace : ∀ x ∈ o.dom, E x → o.val x + h0 x = L)
    (y : Site) (hy : y ∈ o.dom) (hyd : y + d ∈ o.dom)
    (hydu : y + d + U ∈ o.dom) (ey : E y) (eyd : E (y + d)) :
    o.val y - o.val (y + d + U) + dotS (JointRot.hHalf d) y =
      -K - centeredQuarterTurnCorrection d := by
  have h1 := trace y hy ey
  have h2 := trace (y + d) hyd eyd
  have hp := period (y + d) hyd hydu
  have hh := JointRot.h0_sub (y + d) d hd
  rw [add_sub_cancel_right, JointRot.dotS_add] at hh
  linarith only [h1, h2, hp, hh]

private theorem second_left_edge (x : Site)
    (hx : x = (-3, 9) ∨ x = (-2, 6) ∨ x = (-1, 3) ∨ x = 0) :
    edge (hWordOf [Digit.one] true) (hWordOf (swapW [Digit.one]) false)
      (texV1Even (fracEven [Digit.one])) (texV2 (fracEven [Digit.one])) .vMinus x := by
  change ∃ y ∈ F2Word.walk 0 (gH (hWordOf (swapW [Digit.one]) false)),
    ((7, 3) : Site) + (-4, 10) + (1, -1) - x = mulI y + ((7, 3) - ((0, 1) : Site))
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(1, 0), by decide, by decide⟩
  · exact ⟨(4, 1), by decide, by decide⟩
  · exact ⟨(7, 2), by decide, by decide⟩
  · exact ⟨(10, 3), by decide, by decide⟩

set_option maxHeartbeats 1000000 in
/-- Both points needed for the trace comparison lie on the left edge of the
inherited even tile at each site of the second-word interface. -/
theorem second_word_shifted_left_sides (y : Site)
    (hs : y = ((-2 : ℤ), (6 : ℤ)) ∨ y = ((-1 : ℤ), (3 : ℤ)) ∨ y = 0) :
    y + ((-1 : ℤ), (3 : ℤ)) ∈ evenTile [Digit.one] ∧
    edge (hWordOf [Digit.one] true) (hWordOf (swapW [Digit.one]) false)
      (texV1Even (fracEven [Digit.one])) (texV2 (fracEven [Digit.one])) .vMinus y ∧
    edge (hWordOf [Digit.one] true) (hWordOf (swapW [Digit.one]) false)
      (texV1Even (fracEven [Digit.one])) (texV2 (fracEven [Digit.one])) .vMinus
        (y + ((-1 : ℤ), (3 : ℤ))) := by
  have hU : texV1Even (SiteInduction.curE [Digit.one]) = ((7, 3) : Site) := by decide
  have hV : texV2 (SiteInduction.curE [Digit.one]) = ((-4, 10) : Site) := by decide
  rcases hs with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (apply second_left_edge; decide)
    | (rw [CorrectedCellsBands.even_band, hU, hV]
       norm_num [Band, allowances, oddSite, probe, CorrectedCellsBands.cross, mulI])

/-- The actual second head and the inherited first-row standard copy have a
single value difference on their overlap at `[1,1]`. -/
theorem second_word_registered_difference (D : JointData)
    (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
      (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
    ∃ C : ℤ, ∀ z ∈ H.placed, z ∈ Q.placed → pieceVal H z - pieceVal Q z = C := by
  let v : Word := [Digit.one, Digit.one]
  let q : Word := [Digit.one]
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true 1
  let Q := stdPiece (f v).tEven (q0Off u .q1Plus + CorrectedLQ.offQ w false)
    (q0Aff u .q1Plus + CorrectedLQ.affQ w false)
  let R := stdPiece (f q).tEven 0 0
  let S := stdPiece (f q).tEven (4, 18) (4, -10)
  let d : Site := (-1, 3)
  have hv : v.length < w.length := by simp [v, u, w]
  have hq : q.length < w.length := by simp [v, q, u, w]
  have hn : ¬ IsBase v := by simp [v, IsBase]
  have hJ := (hg v hv).1
  have hEven : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
  have hAlt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := hJ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hd : (f q).tEven.dom = evenTile q := CorrectedLQFam.tEven_dom D hS f q (hg q hq).1
  obtain ⟨eR, eS, hpieces⟩ := actual_second_word_subpieces D hS hB f hg
  have hRA := ((hJ.2.2.1.2.1 hn).2.2.1 : RespectsPieces (f v).aOdd (aOP D f v))
  have hRS := ((hJ.2.2.1.2.1 hn).2.1 : RespectsPieces (f v).tEven (tEP D f v))
  obtain ⟨cR, hR⟩ := hRA.2 R (List.mem_of_getElem? eR)
  obtain ⟨cS, hS'⟩ := hRS.2 S (List.mem_of_getElem? eS)
  obtain ⟨K, hK⟩ := WeakStepAssembly.translation_v1 _ _ _ _ (hg q hq).2.2.1.2.1
  obtain ⟨L, hL⟩ := even_left_trace D hS hA f q w.length hg hq
  have hU : texV1Even (fracEven q) = ((7 : ℤ), (3 : ℤ)) := by decide
  have hhalf : JointRot.hHalf d = ((1 : ℤ), (-2 : ℤ)) := by decide
  have heven : EvenSite d := by decide
  have hcorner : headCorner v true = ((10 : ℤ), (24 : ℤ)) := by decide
  have hstd : standardOffset v = 0 := by decide
  have haff : aP2 u = ((5 : ℤ), (-12 : ℤ)) := by decide
  refine ⟨cR - cS - K - centeredQuarterTurnCorrection d +
    dotS ((1 : ℤ), (-2 : ℤ)) ((10 : ℤ), (24 : ℤ)) +
    dotS (aP2 u) (interfaceShift v), ?_⟩
  intro z hzH hzQ
  let y := z - interfaceShift v - headCorner v true
  have hgeom := (interface_overlap_iff D f v z).1 ⟨hzH, hzQ⟩
  rw [hAlt, hEven] at hgeom
  have hQ : y + ((10 : ℤ), (24 : ℤ)) ∈ evenTile v := by
    have e : y + ((10 : ℤ), (24 : ℤ)) = z - interfaceShift v - standardOffset v := by
      dsimp [y]
      rw [← hcorner, hstd]
      abel
    rw [e]
    exact hgeom.2
  have hsites := (second_word_interface y).1 ⟨hgeom.1, hQ⟩
  have hsides := second_word_shifted_left_sides y hsites
  have hreg := actual_second_word_register_side D hS hB f hg z hzH hzQ
  have hplaced := hpieces z hzH hzQ
  have hy : y ∈ (f q).tEven.dom := by rw [hd]; exact hreg.1
  have hyd : y + d ∈ (f q).tEven.dom := by rw [hd]; exact hsides.1
  have hydu : y + d + texV1Even (fracEven q) ∈ (f q).tEven.dom := by
    rw [hd, hU]
    have e : y + d + ((7 : ℤ), (3 : ℤ)) = y + ((6 : ℤ), (6 : ℤ)) := by
      dsimp [d]
      abel
    rw [e]
    exact hreg.2.2.1
  have htrace := trace_period_difference (f q).tEven (texV1Even (fracEven q)) d
    (edge (hWordOf q true) (hWordOf (swapW q) false)
      (texV1Even (fracEven q)) (texV2 (fracEven q)) .vMinus)
    heven K L hK hL y hy hyd hydu hsides.2.1 hsides.2.2
  rw [hhalf, hU] at htrace
  have eperiod : y + d + ((7 : ℤ), (3 : ℤ)) = y + ((6 : ℤ), (6 : ℤ)) := by
    dsimp [d]
    abel
  rw [eperiod] at htrace
  have hRv := hR y hplaced.1 (by simp [R, stdPiece])
  have hSv := hS' (y + ((10 : ℤ), (24 : ℤ))) hplaced.2.1 (by simp [S, stdPiece])
  change (f v).aOdd.val y = (f q).tEven.val (y - 0) + dotS 0 y + cR at hRv
  change (f v).tEven.val (y + ((10 : ℤ), (24 : ℤ))) =
    (f q).tEven.val (y + ((10 : ℤ), (24 : ℤ)) - ((4 : ℤ), (18 : ℤ))) +
      dotS ((4 : ℤ), (-10 : ℤ)) (y + ((10 : ℤ), (24 : ℤ))) + cS at hSv
  have esub : y + ((10 : ℤ), (24 : ℤ)) - ((4 : ℤ), (18 : ℤ)) =
      y + ((6 : ℤ), (6 : ℤ)) := by abel
  rw [esub] at hSv
  have hframe := interface_value_difference D f v z
  have ez : z - interfaceShift v = y + ((10 : ℤ), (24 : ℤ)) := by
    dsimp [y]
    rw [← hcorner]
    abel
  rw [ez] at hframe
  change pieceVal H z - pieceVal Q z =
    ((f v).aOdd.val (y + ((10 : ℤ), (24 : ℤ)) - headCorner v true) +
      dotS (aP2 u) (y + ((10 : ℤ), (24 : ℤ)))) -
    ((f v).tEven.val (y + ((10 : ℤ), (24 : ℤ)) - standardOffset v) +
      dotS 0 (y + ((10 : ℤ), (24 : ℤ)))) + dotS (aP2 u) (interfaceShift v) at hframe
  rw [hcorner, hstd, add_sub_cancel_right, sub_zero, haff] at hframe
  rw [haff]
  simp only [sub_zero, dotS, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
    Prod.snd_zero, zero_mul, add_zero] at hRv hSv htrace hframe ⊢
  linarith only [hRv, hSv, htrace, hframe]

/-- The second head has one value difference with the actual first-row entry
of the opposite even L-piece at `[1,1]`. -/
theorem second_word_row_one_difference (D : JointData)
    (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (f : Word → JSlice)
    (hg : GoodBelow D f ((([Digit.one, Digit.one] ++ [Digit.one]) ++ [Digit.three]).length)) :
    let v : Word := [Digit.one, Digit.one]
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f v).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ, ∀ z ∈ H.placed, z ∈ Q.placed → pieceVal H z - pieceVal P z = C := by
  let v : Word := [Digit.one, Digit.one]
  have hn : ¬ IsBase v := by simp [v, IsBase]
  have hr : (regsAt (v ++ [Digit.one])).2 = some v :=
    (LOppAltZeroRegister.even_register_exits v).1
  obtain ⟨he, T, hT⟩ := LOppAltZeroRegister.row_one_placed D f v Digit.one
    (by decide) hn v hr hg
  obtain ⟨C, hC⟩ := second_word_registered_difference D hS hA hB f hg
  refine ⟨he, C - T, fun z hzH hzQ => ?_⟩
  have h := hC z hzH hzQ
  have h' := hT z hzQ
  simp only [v, pieceVal, stdPiece] at h h' ⊢
  linarith only [h, h']

end FLatticePaper.Tiles.LOppAltZeroEvenRegisterValues
