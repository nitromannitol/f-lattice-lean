import FLatticePaper.Tiles.LSidesBaseFacts
import FLatticePaper.Tiles.TripleValues
import FLatticePaper.Tiles.BaseCasePseudoSquares
import FLatticePaper.Tiles.BaseTileProps
import FLatticePaper.Tiles.BaseHpLadder
import FLatticePaper.Tiles.BaseHpStair
import FLatticePaper.Tiles.BaseInsideAlong
import FLatticePaper.Tiles.TileHalfTurnL
import FLatticePaper.Tiles.LCorrections
import FLatticePaper.Tiles.WeakStepPaper
import FLatticePaper.Tiles.LSidesOddH
import FLatticePaper.Tiles.LSidesOddV

/-! # The base fact `TripleBottomBaseInput` (the bottom string of the odd base tile of `3^j`)

For `j = m+1` the odd base odometer `O` of `3^j` is `paperLadderValue (2m+4)` on `ladderF (2m+4)`, the even base odometer `E'`
of `3^m` is `paperStairValue (2m+3)` on `stairF (2m+3)`, and the bridge is `o_{0/1}` at `oBridgePos (3^j) false` shifted by
`(1,-1)`, which is `(4m+7, 1)`. The bottom string of `3^j` is `ladderH (m+1)` at the origin, whose first run is the bottom string
`stairH m` of `3^m` at the origin, whose second run is that string at `(2m+3, 1)`, and whose last tile is the zero tile at
`(4m+7, 1)`.

The value identities are those of `TripleValues`, plus the one for the second copy: at the bottom string of `3^m` the ladder
value at `+(2m+3, 1)` equals the stair value (`val_A_shift`). -/

namespace FLatticePaper.Tiles.TripleBottomBase

open FLatticePaper.Farey
open FLatticePaper.Construction
open FLatticePaper.Construction (texV1Even)
open FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.WeakStepPaper (paperS)
open FLatticePaper.Tiles.LSidesOddV (PlacedEqA)
open FLatticePaper.Tiles.LSidesOddH (StrEq)
open FLatticePaper.Tiles.TileHalfTurnL (oBridgePos)

/-! ### The paper base data of `3^j` -/

/-- The odd base odometer of `3^(m+1)`. -/
theorem pbc_plus (m : ℕ) (O E : PartialOdometer)
    (h : SurgicalWeak.PaperBaseCond (List.replicate (m + 1) Digit.three) O E) :
    O.dom = ladderF (2 * (m : ℤ) + 4) ∧ ∀ x ∈ O.dom, O.val x = paperLadderValue (2 * (m : ℤ) + 4) x := by
  unfold SurgicalWeak.PaperBaseCond at h
  obtain ⟨hOd, hOv, -, -⟩ := h.2.1 (m + 1) (by omega) rfl
  have e : (2 * ((m + 1 : ℕ) : ℤ) + 2) = 2 * (m : ℤ) + 4 := by push_cast; ring
  rw [e] at hOd hOv
  exact ⟨hOd, hOv⟩

/-- The even base odometer of `3^m`. -/
theorem pbc_minus (m : ℕ) (O E : PartialOdometer)
    (h : SurgicalWeak.PaperBaseCond (List.replicate m Digit.three) O E) :
    E.dom = stairF (2 * (m : ℤ) + 3) ∧ ∀ x ∈ E.dom, E.val x = paperStairValue (2 * (m : ℤ) + 3) x := by
  unfold SurgicalWeak.PaperBaseCond at h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨-, -, hEd, hEv⟩ := h.1 (by simp)
    have e : (2 * ((0 : ℕ) : ℤ) + 3) = 3 := by norm_num
    rw [e]
    exact ⟨hEd, hEv⟩
  · obtain ⟨-, -, hEd, hEv⟩ := h.2.1 m hm rfl
    exact ⟨hEd, hEv⟩

/-! ### The words and the shifts -/

/-- The even shift `v_{q_1,1}` of `3^(m+1)` is `(2m+3, 1)`. -/
theorem shift_three (m : ℕ) : texV1Even (parentsAt (List.replicate (m + 1) Digit.three)).even = (2 * (m : ℤ) + 3, 1) := by
  rw [FLatticePaper.Tiles.BaseTileProps.parents_three]
  show ((2 * ((m + 1 : ℕ) : ℤ) + 1), (1 : ℤ)) = (2 * (m : ℤ) + 3, 1)
  exact Prod.ext (by push_cast; ring) rfl

/-- The bridge `oBridgePos (3^j) false` is `(4j+2, 2)`. -/
theorem bridge_three (j : ℕ) :
    oBridgePos (List.replicate j Digit.three) false = (4 * (j : ℤ) + 2, 2) := by
  have hW : W1Odd (List.replicate j Digit.three) = false := by
    simp [W1Odd, phase, List.count_replicate]
  have hT : trailingCount Digit.two (List.replicate j Digit.three) = 0 := by
    cases j with
    | zero => rfl
    | succ n => simp [trailingCount]
  have hS : stripTrailing Digit.two (List.replicate j Digit.three) = List.replicate j Digit.three := by
    simp [stripTrailing, hT]
  have hP := FLatticePaper.Tiles.BaseTileProps.parents_three j
  unfold oBridgePos
  simp only [hW, hT, hS, Nat.cast_zero, zero_smul, zero_add]
  simp [oddLInitOff, p0Off, FLatticePaper.Tiles.SurgicalDict.offsetP0, altOff, vP1, vP2, vQ1, vQ2, oddKCoeff,
    FLatticePaper.Tiles.SurgicalAlt.coeffOff, texV1Odd, texV2, texV1Even, hP, hW]
  omega

/-- The bridge with the sign `(1,-1)` of `oddBridgeShift`: `(4(m+1)+3, 1)`. -/
theorem s_three (m : ℕ) :
    oBridgePos (List.replicate (m + 1) Digit.three) false + LCorrections.oddBridgeShift true false false =
      (4 * (m : ℤ) + 7, 1) := by
  rw [bridge_three]
  simp only [LCorrections.oddBridgeShift]
  simp
  omega

/-! ### The bottom string of `3^m` and its shifts -/

/-- The placed sites of the forward string `stairH m` at the origin (the bottom string of `3^m`). -/
theorem mem_A (m : ℕ) (x : GInt) :
    x ∈ placedSites (hStringAt (stairH m) 0) ↔ oneAt 0 x ∨ ∃ j : ℕ, j ≤ m ∧ zeroAt (2 + (j : ℤ) * 2, 0) x := by
  rw [mem_hLower]
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add]

/-- The shape of the bottom string of `3^m`. -/
theorem A_shape (m : ℕ) (x1 x2 : ℤ) (hx : (x1, x2) ∈ placedSites (hStringAt (stairH m) 0)) :
    (0 ≤ x1 ∧ x1 ≤ 1 ∧ 0 ≤ x2 ∧ x2 ≤ 1) ∨ (2 ≤ x1 ∧ x1 ≤ 2 * (m : ℤ) + 3 ∧ 0 ≤ x2 ∧ x2 ≤ 2) := by
  rw [mem_A] at hx
  rcases hx with h | ⟨j, hj, h⟩
  · left
    simp only [oneAt, Prod.fst_zero, Prod.snd_zero] at h
    omega
  · right
    simp only [zeroAt] at h
    have hj' : (j : ℤ) ≤ (m : ℤ) := by exact_mod_cast hj
    omega

/-- The bottom string of `3^m` lies in `stairF (2m+3)`. -/
theorem A_stairF (m : ℕ) (x1 x2 : ℤ) (hx : (x1, x2) ∈ placedSites (hStringAt (stairH m) 0)) :
    (x1, x2) ∈ stairF (2 * (m : ℤ) + 3) := by
  rcases A_shape m x1 x2 hx with h | h
  · simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  · simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega

/-- The bottom string of `3^m` shifted by `(2m+3, 1)` lies in `ladderF (2m+4)`. -/
theorem A_ladder_shift (m : ℕ) (x1 x2 : ℤ) (hx : (x1, x2) ∈ placedSites (hStringAt (stairH m) 0)) :
    (x1 + (2 * (m : ℤ) + 3), x2 + 1) ∈ ladderF (2 * (m : ℤ) + 4) := by
  rcases A_shape m x1 x2 hx with h | h
  · simp only [ladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  · simp only [ladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega

/-- The ladder value on the shifted bottom string of `3^m` is the stair value there. -/
theorem val_A_shift (m : ℕ) (x1 x2 : ℤ) (hx : (x1, x2) ∈ placedSites (hStringAt (stairH m) 0)) :
    paperLadderValue (2 * (m : ℤ) + 4) (x1 + (2 * (m : ℤ) + 3), x2 + 1) =
      paperStairValue (2 * (m : ℤ) + 3) (x1, x2) := by
  rw [TripleValues.pLV_eq, TripleValues.pSV_eq]
  have hq : (x2 + 1) * (x2 + 1 + 1) / 2 = x2 * (x2 + 1) / 2 + (x2 + 1) := by
    have e : (x2 + 1) * (x2 + 1 + 1) = x2 * (x2 + 1) + 2 * (x2 + 1) := by ring
    rw [e]
    generalize x2 * (x2 + 1) = P
    omega
  rw [hq]
  rcases A_shape m x1 x2 hx with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hx2 : x2 = 0 ∨ x2 = 1 := by omega
    have hx1 : x1 = 0 ∨ x1 = 1 := by omega
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> norm_num <;>
      simp only [min_def, max_def] <;> split_ifs <;> omega
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hx2 : x2 = 0 ∨ x2 = 1 ∨ x2 = 2 := by omega
    rcases hx2 with rfl | rfl | rfl <;> norm_num <;>
      simp only [min_def, max_def] <;> split_ifs <;> omega

/-! ### The covering of the bottom string of `3^(m+1)` -/

/-- The bottom string of `3^(m+1)` is covered by the two copies and the zero tile. -/
theorem covering (m : ℕ) (x : GInt)
    (hx : x ∈ placedSites (hStringAt (ladderH (m + 1)) 0)) :
    x ∈ placedSites (hStringAt (stairH m) 0) ∨
      x - (2 * (m : ℤ) + 3, 1) ∈ placedSites (hStringAt (stairH m) 0) ∨
      x - (4 * (m : ℤ) + 7, 1) ∈ paperS.zeroO.dom := by
  obtain ⟨x1, x2⟩ := x
  rw [piece_lower] at hx
  simp only [hOffset_p, zero_add] at hx
  rw [mem_A, mem_A]
  rcases hx with h | ⟨j, hj, h⟩ | h | ⟨j, hj, h⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨j, hj, h⟩)
  · refine Or.inr (Or.inl (Or.inl ?_))
    simp only [oneAt, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at h ⊢
    omega
  · rcases Nat.lt_or_ge j (m + 1) with hjm | hjm
    · refine Or.inr (Or.inl (Or.inr ⟨j, by omega, ?_⟩))
      simp only [zeroAt, Prod.fst_sub, Prod.snd_sub] at h ⊢
      omega
    · have hjm' : j = m + 1 := by omega
      subst hjm'
      refine Or.inr (Or.inr ?_)
      show ((x1 - (4 * (m : ℤ) + 7), x2 - 1) : ℤ × ℤ) ∈ (FLatticePaper.Tiles.Standard.zeroTile : Finset (ℤ × ℤ))
      rw [TripleValues.zeroTile_iff]
      simp only [zeroAt] at h
      push_cast at h
      omega

/-! ### The base fact -/

/-- **`TripleBottomBaseInput`**: the bottom string of the odd base tile of `3^(m+1)`, with the two copies of the even base tile of
`3^m` and the copy of `o_{0/1}` at the bridge. -/
theorem tripleBottomBaseInput : LSidesBaseFacts.TripleBottomBaseInput := by
  unfold LSidesBaseFacts.TripleBottomBaseInput
  intro j hj O E O' E' hO hE
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hE ⊢
  have hw : hWordOf (List.replicate m Digit.three) true = stairH m :=
    FLatticePaper.Tiles.BaseHpStair.hWordOf_three_true m
  have hwl : hWordOf (List.replicate (m + 1) Digit.three) false = ladderH (m + 1) := by
    rw [FLatticePaper.Tiles.BaseHpLadder.hWordOf_three_false, ladderH_eq_wL]
  obtain ⟨hOd, hOv⟩ := pbc_plus m O E hO
  obtain ⟨hEd, hEv⟩ := pbc_minus m O' E' hE
  rw [hw, shift_three, s_three, hwl]
  refine ⟨?_, ?_, ?_, fun x hx => covering m x hx⟩
  · -- clause 1: the bottom string of 3^m, against E' with shift 0
    refine ⟨0, fun y hy => ?_⟩
    obtain ⟨y1, y2⟩ := y
    have hS := A_stairF m y1 y2 hy
    have hL : (y1, y2) ∈ ladderF (2 * (m : ℤ) + 4) := by
      have h := TripleValues.mem_ladder_of_stair (2 * (m : ℤ) + 3) y1 y2 (by omega) hS
      rwa [show 2 * (m : ℤ) + 3 + 1 = 2 * (m : ℤ) + 4 by ring] at h
    have hV : paperLadderValue (2 * (m : ℤ) + 4) (y1, y2) = paperStairValue (2 * (m : ℤ) + 3) (y1, y2) := by
      have h := TripleValues.val_plus (2 * (m : ℤ) + 3) y1 y2 (by omega) hS
      rwa [show 2 * (m : ℤ) + 3 + 1 = 2 * (m : ℤ) + 4 by ring] at h
    refine ⟨?_, ?_⟩
    · rw [add_zero, hOd]
      exact hL
    · rw [add_zero, hOv (y1, y2) (by rw [hOd]; exact hL), hEv (y1, y2) (by rw [hEd]; exact hS), hV]
      simp [dotS]
  · -- clause 2: the bottom string of 3^m, against E' with the shift (2m+3, 1)
    refine ⟨0, fun y hy => ?_⟩
    obtain ⟨y1, y2⟩ := y
    have hS := A_stairF m y1 y2 hy
    have hL := A_ladder_shift m y1 y2 hy
    have hV := val_A_shift m y1 y2 hy
    have e : (y1, y2) + (2 * (m : ℤ) + 3, 1) = (y1 + (2 * (m : ℤ) + 3), y2 + 1) := rfl
    refine ⟨?_, ?_⟩
    · rw [e, hOd]
      exact hL
    · rw [e, hOv _ (by rw [hOd]; exact hL), hV, hEv (y1, y2) (by rw [hEd]; exact hS)]
      simp [dotS]
  · -- clause 3: the bridge copy of o_{0/1}
    unfold PlacedEqA
    refine ⟨0, fun y hy => ?_⟩
    obtain ⟨y1, y2⟩ := y
    have hy' : (y1, y2) ∈ (FLatticePaper.Tiles.Standard.zeroTile : Finset (ℤ × ℤ)) := hy
    rw [TripleValues.zeroTile_iff] at hy'
    have hJ : (1 : ℤ) ≤ (m : ℤ) + 1 := by omega
    have hL := TripleValues.zero_minus_mem ((m : ℤ) + 1) y1 y2 hJ hy'
    have hV := TripleValues.zero_minus_val ((m : ℤ) + 1) y1 y2 hJ hy'
    rw [show 4 * ((m : ℤ) + 1) + 3 = 4 * (m : ℤ) + 7 by ring,
      show 2 * ((m : ℤ) + 1) + 2 = 2 * (m : ℤ) + 4 by ring] at hL hV
    have e : (y1, y2) + (4 * (m : ℤ) + 7, 1) = (y1 + (4 * (m : ℤ) + 7), y2 + 1) := rfl
    have hz : FLatticePaper.Tiles.zeroOdometer (y1, y2) =
        (if (y1 = 0 ∧ y2 = 2) ∨ (y1 = 1 ∧ y2 = 2) then -1 else 0) := by
      unfold FLatticePaper.Tiles.zeroOdometer
      by_cases h : (y1 = 0 ∧ y2 = 2) ∨ (y1 = 1 ∧ y2 = 2)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · have h' : ¬ ((y1, y2) = (0, 2) ∨ (y1, y2) = (1, 2)) := by
          rintro (h1 | h1) <;> simp_all [Prod.ext_iff]
        simp [h]
    refine ⟨?_, ?_⟩
    · show (y1 + (4 * (m : ℤ) + 7), y2 + 1) ∈ O.dom
      rw [hOd]
      exact hL
    · show O.val ((y1, y2) + (4 * (m : ℤ) + 7, 1)) =
        FLatticePaper.Tiles.zeroOdometer (y1, y2) + dotS 0 ((y1, y2) + (4 * (m : ℤ) + 7, 1)) + 0
      rw [e, hOv (y1 + (4 * (m : ℤ) + 7), y2 + 1) (by rw [hOd]; exact hL), hV, hz]
      simp [dotS]

end FLatticePaper.Tiles.TripleBottomBase
