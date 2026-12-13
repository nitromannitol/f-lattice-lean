import FLatticePaper.Tiles.LSidesBaseFacts
import FLatticePaper.Tiles.DoubleLeftHelpers

/-! # `DoubleLeftBaseInput`: the left string of the even base tile of `2^j` (`j ≥ 1`)

The left string of the even base tile of `2^j` is covered by the two copies of the odd base tile of `2^(j-1)` at
`v_{q,2}` and `v_{q,2} + v_{p,2}` and by `T_{1/1}` at `0`; the copies agree with the base odometers, the moved left string
avoids the exceptional stair of the first head, and the link identity holds. The index is `j = m + 1`. -/

namespace FLatticePaper.Tiles.DoubleLeftBaseInput

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.SurgicalWeak FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.DoubleLeftStrings FLatticePaper.Tiles.DoubleLeftValues FLatticePaper.Tiles.DoubleLeftHelpers
open FLatticePaper.Tiles.LSidesOddH FLatticePaper.Tiles.LSidesOddV FLatticePaper.Tiles.WeakStepPaper

theorem placedSites_append' (A B : List (ZTile × GInt)) :
    placedSites (A ++ B) = placedSites A ++ placedSites B := by
  simp [placedSites]

theorem pt_one (y1 y2 : ℤ) : (y1, y2) + ((0 : ℤ), (1 : ℤ)) = (y1, y2 + 1) := by
  simp

theorem pt_two (y1 y2 : ℤ) : (y1, y2) + ((0 : ℤ), (2 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (y1, y2 + 3) := by
  simp only [Prod.mk_add_mk]
  congr 1 <;> ring

theorem pt_three (m y1 y2 : ℤ) :
    (y1, y2) + (((0 : ℤ), (2 : ℤ)) + ((-1 : ℤ), (2 * m + 3))) + ((0 : ℤ), (1 : ℤ)) =
      (y1 - 1, y2 + 2 * m + 6) := by
  simp only [Prod.mk_add_mk]
  congr 1 <;> ring

/-- The odd left string of `2^m` is the rectangle `{0,1} × [0, 2m+3]`. -/
theorem mem_L (m : ℕ) (y : ℤ × ℤ) :
    y ∈ placedSites (vRevStringAt (vWordOf (List.replicate m Digit.two) false).reverse 0) ↔
      0 ≤ y.1 ∧ y.1 ≤ 1 ∧ 0 ≤ y.2 ∧ y.2 ≤ 2 * (m : ℤ) + 3 := by
  rw [odd_rev, rect_qrun]
  simp

/-- The even left string of `2^(m+1)`: the rectangle `{0,1} × [0, 2m+5]` and the rectangle `{-1,0} × [2m+5, 4m+8]`. -/
theorem mem_LE (m : ℕ) (z : ℤ × ℤ) :
    z ∈ placedSites (vRevStringAt (vWordOf (List.replicate (m + 1) Digit.two) true).reverse 0) ↔
      (0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2 * (m : ℤ) + 5) ∨
        (-1 ≤ z.1 ∧ z.1 ≤ 0 ∧ 2 * (m : ℤ) + 5 ≤ z.2 ∧ z.2 ≤ 4 * (m : ℤ) + 8) := by
  have eB : Letter.q :: (List.replicate m Letter.q ++ [Letter.p]) = List.replicate (m + 1) Letter.q ++ [Letter.p] := by
    simp [List.replicate_succ]
  rw [even_rev, junction_qrun (m + 1) 0 (List.replicate m Letter.q ++ [Letter.p]), placedSites_append',
    List.mem_append, rect_qrun, eB, rect_qrun]
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add, zero_add]
  push_cast
  omega

theorem double_left_base_input : LSidesBaseFacts.DoubleLeftBaseInput := by
  unfold LSidesBaseFacts.DoubleLeftBaseInput
  intro j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]
  push_cast
  refine ⟨?_, ?_⟩
  · -- the moved left string avoids the exceptional stair of the first head
    intro y hy h
    obtain ⟨h1, h1', h2, h2'⟩ := (mem_L m y).1 hy
    simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at h
    omega
  · intro O E O' E' hE hO'
    obtain ⟨hEd, hEv⟩ := even_data (m + 1) (by omega) O E hE
    obtain ⟨hOd, hOv⟩ := odd_data m O' E' hO'
    push_cast at hEd hEv
    have hdE : (2 : ℤ) * ((m : ℤ) + 1) + 2 = 2 * (m : ℤ) + 4 := by ring
    rw [hdE] at hEd hEv
    rw [texV2_even, texV2_odd, aQ2_eq, aP2_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- the first copy
      unfold StrEq
      refine ⟨0, ?_⟩
      rintro ⟨y1, y2⟩ hy
      obtain ⟨h1, h1', h2, h2'⟩ := (mem_L m (y1, y2)).1 hy
      have hmemE : (y1, y2) + ((0 : ℤ), (2 : ℤ)) ∈ E.dom := by
        rw [hEd, FLatticePaper.Tiles.DoubleLeftHelpers.mem_nladderN]
        simp only [nladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add]
        omega
      have hmemO : (y1, y2) ∈ O'.dom := by
        rw [hOd, FLatticePaper.Tiles.DoubleLeftHelpers.mem_nstairN]
        simp only [nstairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      refine ⟨hmemE, ?_⟩
      rw [hEv _ hmemE, pt_two, hOv _ hmemO, pt_one, copy1_val m y1 y2 h1 h1' h2 h2']
      simp only [dotS, Prod.fst_add, Prod.snd_add]
      ring
    · -- the second copy
      unfold StrEq
      refine ⟨((m : ℤ) + 2) * ((m : ℤ) + 3), ?_⟩
      rintro ⟨y1, y2⟩ hy
      obtain ⟨h1, h1', h2, h2'⟩ := (mem_L m (y1, y2)).1 hy
      have hmemE : (y1, y2) + (((0 : ℤ), (2 : ℤ)) + ((-1 : ℤ), (2 * (m : ℤ) + 3))) ∈ E.dom := by
        rw [hEd, FLatticePaper.Tiles.DoubleLeftHelpers.mem_nladderN]
        simp only [nladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add]
        omega
      have hmemO : (y1, y2) ∈ O'.dom := by
        rw [hOd, FLatticePaper.Tiles.DoubleLeftHelpers.mem_nstairN]
        simp only [nstairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      refine ⟨hmemE, ?_⟩
      rw [hEv _ hmemE, pt_three, hOv _ hmemO, pt_one, copy2_val m y1 y2 h1 h1' h2 h2']
      simp only [dotS, Prod.fst_add, Prod.snd_add]
      ring
    · -- the odd base tile agrees with the empty-word tile `T_{1/1}`
      unfold PlacedEqA
      refine ⟨0, ?_⟩
      rintro ⟨y1, y2⟩ hy
      have hy' : 0 ≤ y1 ∧ y1 ≤ 1 ∧ 0 ≤ y2 ∧ y2 ≤ 1 := by
        simp only [paperS, oneTile, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
        omega
      obtain ⟨h1, h1', h2, h2'⟩ := hy'
      have hmemE : (y1, y2) + 0 ∈ E.dom := by
        rw [hEd, FLatticePaper.Tiles.DoubleLeftHelpers.mem_nladderN]
        simp only [nladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add,
          Prod.fst_zero, Prod.snd_zero]
        omega
      refine ⟨hmemE, ?_⟩
      rw [hEv _ hmemE, add_zero, pt_one, one_copy m y1 y2 h1 h1' h2 h2']
      simp [paperS, dotS]
    · -- the covering of the even left string
      rintro ⟨z1, z2⟩ hz
      rw [mem_LE] at hz
      rw [mem_L, mem_L]
      simp only [paperS, oneTile, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.fst_sub,
        Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hz ⊢
      omega
    · -- the link identity
      have h12 : ((1 : ℤ), (2 : ℤ)) ∈ E.dom := by
        rw [hEd, FLatticePaper.Tiles.DoubleLeftHelpers.mem_nladderN]
        simp only [nladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      have h11 : ((1 : ℤ), (1 : ℤ)) ∈ E.dom := by
        rw [hEd, FLatticePaper.Tiles.DoubleLeftHelpers.mem_nladderN]
        simp only [nladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      have h01 : ((0 : ℤ), (1 : ℤ)) ∈ O'.dom := by
        rw [hOd, FLatticePaper.Tiles.DoubleLeftHelpers.mem_nstairN]
        simp only [nstairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      have h00 : ((0 : ℤ), (0 : ℤ)) ∈ O'.dom := by
        rw [hOd, FLatticePaper.Tiles.DoubleLeftHelpers.mem_nstairN]
        simp only [nstairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      rw [hEv _ h12, hEv _ h11, hOv _ h01, hOv _ h00]
      rw [show ((1 : ℤ), (2 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (1, 3) by norm_num,
        show ((0 : ℤ), (1 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (0, 2) by norm_num,
        show ((1 : ℤ), (1 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (1, 2) by norm_num,
        show ((0 : ℤ), (0 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (0, 1) by norm_num]
      exact link_val m

end FLatticePaper.Tiles.DoubleLeftBaseInput
