import FLatticePaper.Tiles.LSidesOddTriple
import FLatticePaper.Tiles.TripleValues
import FLatticePaper.Tiles.BaseCasePseudoSquares
import FLatticePaper.Tiles.BaseVertVp
import FLatticePaper.Tiles.BaseVertPiece
import FLatticePaper.Tiles.SpecialCells

/-! # The base fact `TripleBaseInput` of the triple case `3^j`

The closed forms at `w = 3^j` (`W_1` even, parents `⟨0/1, 1/(2j+1)⟩`): the initial offsets and affine factors of the odd
L-correction, the bridge of the `-` odd L-correction, and the covering of the vertical side by the even base tile of `3^(j-1)`
and the zero tile at the bridge (the pieces `piece_left` and `piece_right` of the ladder). The odometer values are those of
`PaperBaseCond`. -/

namespace FLatticePaper.Tiles.TripleBaseProof

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.SiteStrings FLatticePaper.Tiles.JointFamily
open FLatticePaper.Construction FLatticePaper.Tiles.Standard FLatticePaper.Tiles.TripleValues
open FLatticePaper.Tiles.LSidesOddTriple
open FLatticePaper.Tiles.LSidesOddV (PlacedEqA)
open FLatticePaper.Tiles.TileHalfTurnL (oBridgePos oAffAt oBridgeC)
open FLatticePaper.Tiles.WeakStepPaper (paperS)

/-! ### Closed forms at `3^j` -/

theorem tb_W1 (j : ℕ) : W1Odd (List.replicate j Digit.three) = false := by
  simp [W1Odd, phase, List.count_replicate]

theorem tb_par (j : ℕ) :
    parentsAt (List.replicate j Digit.three) = ⟨⟨0, 1⟩, ⟨1, 2 * j + 1⟩⟩ :=
  SpecialCells.parents_threes j

theorem tb_strip (j : ℕ) : stripTrailing Digit.two (List.replicate j Digit.three) = List.replicate j Digit.three := by
  simp [stripTrailing, trailingCount]

theorem tb_trail (j : ℕ) : trailingCount Digit.two (List.replicate j Digit.three) = 0 := by
  simp [trailingCount]

/-- The initial offset of the odd L-correction of `3^j`, the `+` sign. -/
theorem tb_init_true (j : ℕ) : oddLInitOff (List.replicate j Digit.three) true = (0, 0) := by
  simp [oddLInitOff, p0Off, FLatticePaper.Tiles.SurgicalDict.offsetP0, tb_W1]
  rfl

/-- The initial offset of the odd L-correction of `3^j`, the `-` sign. -/
theorem tb_init_false (j : ℕ) : oddLInitOff (List.replicate j Digit.three) false = (2 * (j : ℤ) + 2, 2) := by
  simp [oddLInitOff, p0Off, FLatticePaper.Tiles.SurgicalDict.offsetP0, tb_W1, vP1, vP2, vQ1, tb_par, texV1Odd, texV2, texV1Even]
  ring

theorem tb_aff_true (j : ℕ) : oddLInitAff (List.replicate j Digit.three) true = (0, 0) := by
  simp [oddLInitAff, p0Aff, tb_W1, tb_par, pairAffine, offsetA]

theorem tb_aff_false (j : ℕ) : oddLInitAff (List.replicate j Digit.three) false = (0, -1) := by
  simp [oddLInitAff, p0Aff, tb_W1, tb_par, pairAffine, offsetA]

/-- The bridge of the `+` odd L-correction of `3^j`, with the shift `(0,-1)`. -/
theorem tb_bridge_true (j : ℕ) :
    oBridgePos (List.replicate j Digit.three) true + LCorrections.oddBridgeShift true false true =
      (-(2 * (j : ℤ)), 2 * (j : ℤ) + 1) := by
  simp [oBridgePos, oddKCoeff, LCorrections.oddBridgeShift, altOff, tb_strip, tb_trail, tb_W1, tb_par,
    FLatticePaper.Tiles.SurgicalAlt.coeffOff, vP1, vP2, vQ1, vQ2, texV1Odd, texV2, texV1Even, tb_init_true]

/-- The bridge of the `-` odd L-correction of `3^j`, with the shift `(1,-1)`. -/
theorem tb_bridge_false (j : ℕ) :
    oBridgePos (List.replicate j Digit.three) false + LCorrections.oddBridgeShift true false false =
      (4 * (j : ℤ) + 3, 1) := by
  simp [oBridgePos, oddKCoeff, LCorrections.oddBridgeShift, altOff, tb_strip, tb_trail, tb_W1, tb_par,
    FLatticePaper.Tiles.SurgicalAlt.coeffOff, vP1, vP2, vQ1, vQ2, texV1Odd, texV2, texV1Even, tb_init_false]
  ring

/-- The affine factor of the bridge of the `+` odd L-correction. -/
theorem tb_affB_true (j : ℕ) :
    oAffAt (List.replicate j Digit.three) true (oBridgeC (List.replicate j Digit.three) true) =
      (1, -(2 * (j : ℤ) + 1)) := by
  simp [oAffAt, oBridgeC, oddKCoeff, altAff, FLatticePaper.Tiles.SurgicalAlt.coeffAffine, tb_strip, tb_trail, tb_W1, tb_par, tb_aff_true]

/-- The affine factor of the bridge of the `-` odd L-correction. -/
theorem tb_affB_false (j : ℕ) :
    oAffAt (List.replicate j Digit.three) false (oBridgeC (List.replicate j Digit.three) false) = (0, 0) := by
  simp [oAffAt, oBridgeC, oddKCoeff, altAff, FLatticePaper.Tiles.SurgicalAlt.coeffAffine, tb_strip, tb_trail, tb_W1, tb_par, tb_aff_false]

/-! ### The odometers of `PaperBaseCond` -/

/-- The odd base odometer of `3^(m+1)`: the ladder `2m+4` and its values. -/
theorem tb_odd_full (m : ℕ) (O E : PartialOdometer)
    (h : SurgicalWeak.PaperBaseCond (List.replicate (m + 1) Digit.three) O E) :
    O.dom = ladderF (2 * (m : ℤ) + 4) ∧ ∀ x ∈ O.dom, O.val x = paperLadderValue (2 * (m : ℤ) + 4) x := by
  obtain ⟨h1, h2, -, -⟩ := (h.2.1 (m + 1) (by omega) rfl)
  refine ⟨?_, ?_⟩
  · rw [h1]
    congr 1
  · intro x hx
    rw [h2 x hx]
    congr 1

/-- The even base odometer of `3^m`: the stair `2m+3` and its values. -/
theorem tb_even_full (m : ℕ) (O E : PartialOdometer)
    (h : SurgicalWeak.PaperBaseCond (List.replicate m Digit.three) O E) :
    E.dom = stairF (2 * (m : ℤ) + 3) ∧ ∀ x ∈ E.dom, E.val x = paperStairValue (2 * (m : ℤ) + 3) x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨-, -, hE, hEv⟩ := (h.1 (by simp))
    refine ⟨by simpa using hE, ?_⟩
    intro x hx
    simpa using hEv x hx
  · obtain ⟨-, -, hE, hEv⟩ := h.2.1 m hm rfl
    exact ⟨hE, hEv⟩

/-! ### The covering of the vertical sides -/

/-- The plus side, from the left string of the ladder: the one tile at `0` and the zero tiles at `(-jj, 1+jj)`, `jj ≤ 2J`. -/
theorem cov_plus (J : ℤ) (hJ : 1 ≤ J) (jj : ℕ) (hjj : (jj : ℤ) ≤ 2 * J) (x1 x2 : ℤ)
    (hz : zeroAt (-(jj : ℤ), 1 + (jj : ℤ)) (x1, x2)) :
    (x1, x2) ∈ (stairF (2 * J + 1) : Finset (ℤ × ℤ)) ∨
      (x1 - -(2 * J), x2 - (2 * J + 1)) ∈ (zeroTile : Finset (ℤ × ℤ)) := by
  simp only [zeroAt] at hz
  by_cases h2 : (jj : ℤ) = 2 * J
  · right
    rw [zeroTile_iff]
    omega
  · left
    simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    try dsimp only
    omega

/-- The one tile at `0` is in the stair tile. -/
theorem cov_plus_one (J : ℤ) (hJ : 1 ≤ J) (x1 x2 : ℤ) (hx : oneAt (0, 0) (x1, x2)) :
    (x1, x2) ∈ (stairF (2 * J + 1) : Finset (ℤ × ℤ)) := by
  simp only [oneAt] at hx
  simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  try dsimp only
  omega

/-! ### The zero tile value, as a function -/

theorem zeroOdo_ite (y1 y2 : ℤ) :
    FLatticePaper.Tiles.zeroOdometer (y1, y2) =
      if (y1 = 0 ∧ y2 = 2) ∨ (y1 = 1 ∧ y2 = 2) then -1 else 0 := by
  simp only [FLatticePaper.Tiles.zeroOdometer, Prod.mk.injEq]

/-! ### The main theorem -/

theorem triple_base_input_proof : LSidesOddTriple.TripleBaseInput := by
  intro j hj O E O' E' hO hO' plus
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hO'
  obtain ⟨hOd, hOv⟩ := tb_odd_full m O E hO
  obtain ⟨hEd, hEv⟩ := tb_even_full m O' E' hO'
  have e4 : (2 : ℤ) * (m : ℤ) + 3 + 1 = 2 * (m : ℤ) + 4 := by ring
  have e5 : (2 : ℤ) * ((m : ℤ) + 1) + 2 = 2 * (m : ℤ) + 4 := by ring
  refine ⟨?_, ?_, ?_⟩
  · -- the odd copy of the even base odometer of `3^m`
    cases plus
    · rw [tb_init_false, tb_aff_false]
      unfold PlacedEqA
      refine ⟨2, fun y hy => ?_⟩
      obtain ⟨y1, y2⟩ := y
      have hyS : (y1, y2) ∈ stairF (2 * (m : ℤ) + 3) := by rw [← hEd]; exact hy
      have hmem := mem_ladder_of_stair_shift (2 * (m : ℤ) + 3) y1 y2 (by omega) hyS
      have hs := val_shift (2 * (m : ℤ) + 3) y1 y2 (by omega) hyS
      rw [e4] at hmem hs
      have e0 : (2 * ((m + 1 : ℕ) : ℤ) + 2) = 2 * (m : ℤ) + 4 := by push_cast; ring
      rw [e0]
      have hO' : (y1 + (2 * (m : ℤ) + 4), y2 + 2) ∈ O.dom := by rw [hOd]; exact hmem
      have hd : dotS (0, -1) (y1 + (2 * (m : ℤ) + 4), y2 + 2) = -(y2 + 2) := by simp [dotS]
      simp only [Prod.mk_add_mk]
      refine ⟨hO', ?_⟩
      rw [hOv _ hO', hs, hEv _ hy, hd]
      ring
    · rw [tb_init_true, tb_aff_true]
      unfold PlacedEqA
      refine ⟨0, fun y hy => ?_⟩
      obtain ⟨y1, y2⟩ := y
      have hyS : (y1, y2) ∈ stairF (2 * (m : ℤ) + 3) := by rw [← hEd]; exact hy
      have hmem := mem_ladder_of_stair (2 * (m : ℤ) + 3) y1 y2 (by omega) hyS
      have hv := val_plus (2 * (m : ℤ) + 3) y1 y2 (by omega) hyS
      rw [e4] at hmem hv
      have hO' : (y1, y2) ∈ O.dom := by rw [hOd]; exact hmem
      have h0 : ((y1, y2) : ℤ × ℤ) + ((0 : ℤ), (0 : ℤ)) = (y1, y2) := by simp
      rw [h0]
      refine ⟨hO', ?_⟩
      rw [hOv _ hO', hv, hEv _ hy]
      simp [dotS]
  · -- the bridge copy of `o_{0/1}`
    cases plus
    · rw [tb_bridge_false, tb_affB_false]
      push_cast
      unfold PlacedEqA
      refine ⟨0, fun y hy => ?_⟩
      obtain ⟨y1, y2⟩ := y
      have hyZ : ((y1, y2) : ℤ × ℤ) ∈ (zeroTile : Finset (ℤ × ℤ)) := hy
      have hm := zero_minus_mem ((m : ℤ) + 1) y1 y2 (by omega) ((zeroTile_iff y1 y2).1 hyZ)
      have hv := zero_minus_val ((m : ℤ) + 1) y1 y2 (by omega) ((zeroTile_iff y1 y2).1 hyZ)
      rw [e5] at hm hv
      have hmO : (y1 + (4 * ((m : ℤ) + 1) + 3), y2 + 1) ∈ O.dom := by rw [hOd]; exact hm
      have hz : paperS.zeroO.val (y1, y2) = FLatticePaper.Tiles.zeroOdometer (y1, y2) := rfl
      simp only [Prod.mk_add_mk]
      refine ⟨hmO, ?_⟩
      rw [hOv _ hmO, hv, hz, zeroOdo_ite]
      simp [dotS]
    · rw [tb_bridge_true, tb_affB_true]
      push_cast
      unfold PlacedEqA
      refine ⟨2 * ((m : ℤ) + 1) ^ 2 + 3 * ((m : ℤ) + 1), fun y hy => ?_⟩
      obtain ⟨y1, y2⟩ := y
      have hyZ : ((y1, y2) : ℤ × ℤ) ∈ (zeroTile : Finset (ℤ × ℤ)) := hy
      have hm := zero_plus_mem ((m : ℤ) + 1) y1 y2 (by omega) ((zeroTile_iff y1 y2).1 hyZ)
      have hv := zero_plus_val ((m : ℤ) + 1) y1 y2 (by omega) ((zeroTile_iff y1 y2).1 hyZ)
      rw [e5] at hm hv
      have hmO : (y1 + -(2 * ((m : ℤ) + 1)), y2 + (2 * ((m : ℤ) + 1) + 1)) ∈ O.dom := by rw [hOd]; exact hm
      have hz : paperS.zeroO.val (y1, y2) = FLatticePaper.Tiles.zeroOdometer (y1, y2) := rfl
      simp only [Prod.mk_add_mk]
      refine ⟨hmO, ?_⟩
      rw [hOv _ hmO, hv, hz, zeroOdo_ite]
      simp [dotS]
      ring
  · -- the covering of the vertical side
    intro x hx
    obtain ⟨x1, x2⟩ := x
    have hzd : paperS.zeroO.dom = zeroTile := rfl
    cases plus
    · rw [tb_init_false, tb_bridge_false, hEd]
      simp only [sideString, Bool.false_eq_true, if_false] at hx
      have ha := FLatticePaper.Tiles.BaseVertVp.anchor_three (m + 1)
      rw [Prod.mk_zero_zero] at ha
      rw [ha] at hx
      rw [FLatticePaper.Tiles.BaseVertPiece.vWordOf_three_false (m + 1)] at hx
      have hx' : ((x1, x2) : ℤ × ℤ) ∈ placedSites (vStringAt (ladderV (m + 1)) (4 * ((m + 1 : ℕ) : ℤ) + 3, 1)) := hx
      rw [FLatticePaper.Tiles.piece_right m _ (x1, x2)] at hx'
      rcases hx' with ⟨jj, hjj, hz⟩ | h1
      · simp only [zeroAt] at hz
        by_cases hj0 : jj = 0
        · subst hj0
          right
          rw [hzd]
          simp only [Prod.mk_sub_mk]
          rw [zeroTile_iff]
          push_cast at hz
          omega
        · left
          simp only [Prod.mk_sub_mk]
          simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          try dsimp only
          push_cast at hz hjj ⊢
          omega
      · left
        simp only [Prod.mk_sub_mk]
        simp only [oneAt] at h1
        simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        try dsimp only
        push_cast at h1 ⊢
        omega
    · rw [tb_init_true, tb_bridge_true, hEd]
      simp only [sideString, if_true] at hx
      rw [FLatticePaper.Tiles.BaseVertPiece.vWordOf_three_false (m + 1)] at hx
      have hx' : ((x1, x2) : ℤ × ℤ) ∈ placedSites (vRevStringAt (ladderV (m + 1)).reverse (0, 0)) := hx
      rw [FLatticePaper.Tiles.piece_left m (0, 0) (x1, x2)] at hx'
      rcases hx' with h1 | ⟨jj, hjj, hz⟩
      · left
        simp only [Prod.mk_sub_mk, sub_zero]
        simp only [oneAt] at h1
        simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        try dsimp only
        push_cast at h1 ⊢
        omega
      · simp only [zeroAt] at hz
        by_cases h2 : jj = 2 * (m + 1)
        · right
          subst h2
          rw [hzd]
          simp only [Prod.mk_sub_mk]
          rw [zeroTile_iff]
          push_cast at hz
          omega
        · left
          simp only [Prod.mk_sub_mk, sub_zero]
          simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          try dsimp only
          push_cast at hz hjj h2 ⊢
          omega

end FLatticePaper.Tiles.TripleBaseProof
