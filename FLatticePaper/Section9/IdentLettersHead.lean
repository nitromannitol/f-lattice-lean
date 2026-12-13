import FLatticePaper.Section9.IdentLetters
import FLatticePaper.Section9.IdentPlaceStdTwoBump

/-! # The end letters: the bumped heads (the proof of Proposition 9.2)

A leaf without a source occurs only for the tiles `Q`, `J` at the words `3^(k+1) 2^(m+1)`: it is
the bridge `T_{0/1}` of the odd L-corrections, whose odd register is empty after `3^(k+1)`. Read
in chart two at the turn `2^(k+1) 3^(m+1)`, where `a = 1`, `q = 0`, `δ = 2`, the first head next
to it is the strip part `J_0` (sign `+`) or `J_{t-1}` (sign `-`) of the rectangle rule, with the
raised corner `(1, 0)` or `(0, h)` (`adjJ`). On these parts the strip grid is the integer
profile `2 b x y - x` (`b = -(k + 2)`), and the physical `H` of `3^k` is `(2k + 4) i j + i`, both
read exactly on their axes. The two turns compose to a translation for the sign `-` and, through
the reversed strip coordinates, to a reversal for the sign `+`; the raised corner of the child is
the upper right corner `(1, 1)` of the base part of `H`. This proves `LetterHeadBump`, hence
`letterStatement_of`. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.Standard (swapW)

/-! ### The grids on the parts -/

/-- A grid function whose profile has integer coefficients and an axis through every point is
the profile. -/
private theorem gridFun_eq_of_axes {a b : ℕ} {L : Profile} (ha : 0 < a) (hb : 0 < b)
    {A B C E : ℤ} (hL : L = ⟨A, B, C, E⟩) (hax : ∀ j i, OnAxis a b L j i) (j i : ℤ) :
    gridFun a b L j i = A * i * j + B * i + C * j + E := by
  have hadm : Admissible a b L :=
    { a_pos := ha, b_pos := hb, exists_axis := ⟨0, 0, hax 0 0⟩,
      integral := fun j i _ => ⟨A * i * j + B * i + C * j + E, by
        subst hL; simp [Profile.eval]⟩ }
  have h := (gridFun_spec hadm).2.1 j i (hax j i)
  subst hL
  simp only [Profile.eval] at h
  exact_mod_cast h

/-- The physical `H` of the base word `3^k`: every row is an axis, and the grid is
`(2k + 4) i j + i`. -/
private theorem physGrid_threes_H (k : ℕ) (j i : ℤ) :
    physGrid (List.replicate k Digit.three) .H j i = (2 * k + 4) * i * j + i := by
  have hP := Place.parents_three_rep k
  have hz : (tileNums 1 (List.replicate k Digit.three)).z = 0 := by
    rw [tileNums_one_z, hP]
  have hq : (tileNums 1 (List.replicate k Digit.three)).q = 1 := by
    rw [tileNums_one_q, hP]
  have hwz : (tileNums 1 (List.replicate k Digit.three)).wz = 1 := by
    rw [tileNums_one_wz, hP]; norm_num
  have hwq : (tileNums 1 (List.replicate k Digit.three)).wq = 2 * k + 2 := by
    rw [tileNums_one_wq, hP]; ring
  rw [physGrid_eq_chartGrid]
  show gridFun 1 2 (nativeH 1 _) j i = _
  have hL : nativeH 1 (tileNums 1 (List.replicate k Digit.three)) =
      ⟨((2 * k + 4 : ℤ) : ℚ), ((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ), ((0 : ℤ) : ℚ)⟩ := by
    simp only [nativeH, xyProfile, TileNums.wh, TileNums.h, hz, hq, hwz, hwq]
    push_cast
    ring_nf
  rw [gridFun_eq_of_axes (by norm_num) (by norm_num) hL]
  · ring
  · intro j i
    left
    refine ⟨(2 * k + 4) * i, ?_⟩
    rw [hL]; simp [Profile.hslope]

/-- On the strip parts of chart two at `a = 1`, `q = 0`, `δ = 2`, the child's grid is
`2 b x y - x` with the two raised corners `(1, 0)` and `(0, h)`. -/
private theorem childGrid_strip {D : RectData} (hr : D.r = 2) (ha : D.a = 1) (hq : D.q = 0)
    (hone : D.one = false) (hRule : D.RectRule) {k : ℕ} (hk : k < D.t) {x y : ℤ}
    (hx : x = 0 ∨ x = 1) (hy1 : (k : ℤ) ≤ y) (hy2 : y ≤ k + 2) :
    D.childGrid x y = 2 * D.b * y * x - x + (if (x, y) = (1, 0) then 1 else 0) +
      (if (x, y) = (0, D.h) then 1 else 0) := by
  have hg : D.g = 0 := by simp [RectData.g, hone, hq]
  have hreg : (x, y) ∈ (D.pieceJ k).region := by
    simp only [RectData.pieceJ, RectData.regionJ, xyBox, hr, hg, ha, hq, Set.mem_union,
      Set.mem_setOf_eq]
    push_cast
    omega
  rw [hRule _ (RectData.mem_pieces_J_spt hk) _ hreg]
  simp only [RectData.pieceJ, RectData.stripVal, RectData.adjJ, hq, hone, RectData.ix, hr,
    true_and, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, SlopeGrid.bump]
  have hL : D.starProfile =
      ⟨((2 * D.b : ℤ) : ℚ), ((0 : ℤ) : ℚ), ((-1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)⟩ := by
    simp only [RectData.starProfile, xyProfile, hr, ha]
    push_cast
    ring_nf
  have hs : D.starGrid x y = 2 * D.b * y * x - x := by
    rw [RectData.starGrid, hr, chartGrid]
    rw [gridFun_eq_of_axes (by norm_num) (by decide) hL]
    · ring
    · intro j i
      right
      refine ⟨2 * D.b * j, ?_⟩
      rw [hL]; simp [Profile.vslope, vUnit]
  rw [hs]
  simp only [Prod.mk.injEq]
  ring

/-- The word `3^(k+1) 2^(m+1)` of the end letters. -/
private abbrev lw (k m : ℕ) : Word := Place.pw (List.replicate k Digit.three) false (m + 1)

private theorem threes (k : ℕ) : ∀ x ∈ List.replicate k Digit.three, x = Digit.three :=
  fun _ hx => (List.mem_replicate.1 hx).2

private theorem parents_lw (k m : ℕ) :
    parentsAt (lw k m) = ⟨⟨m + 1, (m + 1) * (2 * k + 3) + 1⟩, ⟨1, 2 * k + 3⟩⟩ := by
  rw [Place.parentsAt_pw, Place.parentsAt_dt, Place.parents_three_rep]
  simp only [Place.dt, Bool.false_eq_true, ↓reduceIte, Parents.step, Parents.current,
    Parents.combine]
  congr 2 <;> push_cast <;> ring

private theorem sign_lw (k m : ℕ) : chartSign (lw k m) = 1 := by
  rw [Place.sign_three (threes k)]; rfl

private theorem nums_lw (k m : ℕ) :
    (tileNums 1 (lw k m)).z = m + 1 ∧ (tileNums 1 (lw k m)).q = 1 ∧
      (tileNums 1 (lw k m)).wz = (m + 1) * (2 * k + 4) + 1 ∧
      (tileNums 1 (lw k m)).wq = 2 * k + 4 ∧ (tileNums 1 (lw k m)).e = 1 := by
  refine ⟨?_, ?_, ?_, ?_, sign_lw k m⟩
  · rw [tileNums_one_z, parents_lw]
  · rw [tileNums_one_q, parents_lw]
  · rw [tileNums_one_wz, parents_lw]; ring
  · rw [tileNums_one_wq, parents_lw]; ring

private theorem rect_lw (k m eps : ℕ) :
    (rectData 2 (swapW (List.replicate k Digit.three)) false (m + 1) eps).a = 1 ∧
      (rectData 2 (swapW (List.replicate k Digit.three)) false (m + 1) eps).b = -(k + 2) ∧
      (rectData 2 (swapW (List.replicate k Digit.three)) false (m + 1) eps).q = 0 := by
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 (List.replicate k Digit.three) false (m + 1) eps
  rw [Place.parents_three_rep] at hd hz hq hφ
  rw [Place.sign_three (threes k)] at hγ hφ
  simp only [Bool.false_eq_true, ↓reduceIte] at hγ hφ
  simp only at hd hz hq hφ
  refine ⟨?_, ?_, hq⟩
  · simp only [RectData.a, hz, hq]; ring
  · simp only [RectData.b, hγ, hφ]; omega

/-- The physical `Q` (`ε = 0`) and `J` (`ε = 1`) of `3^(k+1) 2^(m+1)` read from the child's grid
of chart two: `U(J, I) = G(m + 2 - I, J) + ((m + 2)(2k + 4) + 1) J` up to a constant. -/
private theorem child_lw (k m : ℕ) {t : TileType} {eps : ℕ}
    (ht : (t = .Q ∧ eps = 0) ∨ (t = .J ∧ eps = 1)) :
    ∃ K0 : ℤ, ∀ J I, physGrid (lw k m) t J I =
      (rectData 2 (swapW (List.replicate k Digit.three)) false (m + 1) eps).childGrid
        (m + 2 - I) J + ((m + 2) * (2 * k + 4) + 1) * J + K0 := by
  obtain ⟨hz, hq, hwz, hwq, he⟩ := nums_lw k m
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨K0, hK⟩ := Place.child_Q2 (List.replicate k Digit.three) false (m + 1)
    have hc := Place.ix_c (List.replicate k Digit.three) false (m + 1) 0
    have hd := (Place.c2_eq (List.replicate k Digit.three) false (m + 1) 0).2
    rw [parents_lw, sign_lw] at hd
    rw [parents_lw] at hc
    simp only at hc hd
    refine ⟨K0, fun J I => ?_⟩
    rw [hK J I]
    simp only [he, hc, Place.sOff, Place.rho, ↓reduceIte, TileNums.h, TileNums.wh, hz, hq, hwz, hwq]
    have : (rectData 2 (swapW (List.replicate k Digit.three)) false (m + 1) 0).d =
      -((m + 1) * (2 * k + 4) + 1) := by linear_combination -hd
    rw [this]
    ring_nf
  · obtain ⟨K0, hK⟩ := Place.child_J2 (List.replicate k Digit.three) false (m + 1)
    refine ⟨K0, fun J I => ?_⟩
    rw [hK J I]
    simp only [he, Place.sOff, Place.rho, ↓reduceIte, TileNums.a, TileNums.wa, hz, hq, hwz, hwq]
    ring_nf

private theorem mem_part_threes_H {k : ℕ} {c : ℤ × ℤ}
    (hc : c ∈ physPart (List.replicate k Digit.three) .H) :
    -1 ≤ c.1 ∧ c.1 ≤ 1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1 := by
  have hP := Place.parents_three_rep k
  have hz : (tileNums 1 (List.replicate k Digit.three)).z = 0 := by rw [tileNums_one_z, hP]
  have hq : (tileNums 1 (List.replicate k Digit.three)).q = 1 := by rw [tileNums_one_q, hP]
  have he : (tileNums 1 (List.replicate k Digit.three)).e = 1 := by
    show chartSign _ = 1
    simp [chartSign, hP, Fraction.det]
  simp only [physPart, normPart, partRegionH, xyBox, he, ↓reduceIte, Set.mem_union,
    Set.mem_setOf_eq, TileNums.h, TileNums.a, hz, hq, Nat.cast_one, one_mul] at hc
  omega

private theorem mem_part_lw_Q {k m : ℕ} {c : ℤ × ℤ} (h1 : 0 ≤ c.1) (h2 : c.1 ≤ 2 * m + 3)
    (h3 : 0 ≤ c.2) (h4 : c.2 ≤ 2 * m + 3) : c ∈ physPart (lw k m) .Q := by
  obtain ⟨hz, hq, -, -, he⟩ := nums_lw k m
  simp only [physPart, normPart, partRegionQ, xyBox, he, ↓reduceIte, Set.mem_setOf_eq,
    TileNums.h, hz, hq, Nat.cast_one, one_mul]
  omega

private theorem mem_part_lw_J {k m : ℕ} {c : ℤ × ℤ}
    (h : (0 ≤ c.1 ∧ c.1 ≤ 2 * m + 3 ∧ 0 ≤ c.2 ∧ c.2 ≤ m + 2) ∨
      (1 ≤ c.1 ∧ c.1 ≤ 2 * m + 4 ∧ m + 1 ≤ c.2 ∧ c.2 ≤ 2 * m + 3)) :
    c ∈ physPart (lw k m) .J := by
  obtain ⟨hz, hq, -, -, he⟩ := nums_lw k m
  simp only [physPart, normPart, partRegionJ, xyBox, he, ↓reduceIte, Set.mem_union,
    Set.mem_setOf_eq, TileNums.a, hz, hq, Nat.cast_one, one_mul]
  omega

private theorem h_lw (k m eps : ℕ) :
    (rectData 2 (swapW (List.replicate k Digit.three)) false (m + 1) eps).h = 2 * m + 3 + eps ∧
      (rectData 2 (swapW (List.replicate k Digit.three)) false (m + 1) eps).t =
        2 * (m + 1) + eps := by
  obtain ⟨ha, -, hq⟩ := rect_lw k m eps
  refine ⟨?_, rfl⟩
  simp only [RectData.h, RectData.t, RectData.g, rectData_one, rectData_N, rectData_eps, ha, hq,
    Bool.false_eq_true, ↓reduceIte]
  push_cast; ring

/-- The `-` copy: the bumped `H` of `3^k` placed by a translation on the top strip part. -/
private theorem placed_minus (k m : ℕ) {t : TileType} {eps : ℕ}
    (ht : (t = .Q ∧ eps = 0) ∨ (t = .J ∧ eps = 1)) (hw : Physical (lw k m))
    (hb : ¬ Standard.IsBase (lw k m)) :
    ∃ K : ℤ, BumpPlacedIn (lw k m) t (List.replicate k Digit.three)
      ⟨false, 2 * m + 2 + eps, m + 1, (2 * k + 4) * (2 * m + 2 + eps),
        (m + 1) * (2 * k + 4) + 1, K⟩ := by
  obtain ⟨K0, hK⟩ := child_lw k m ht
  have heps : eps ≤ 1 := by omega
  have hR := Place.rule2 hw hb eps heps
  obtain ⟨ha, hbD, hq⟩ := rect_lw k m eps
  obtain ⟨hh, htD⟩ := h_lw k m eps
  refine ⟨-(2 * k + 4) * (2 * m + 2 + eps) - 1 + ((m + 2) * (2 * k + 4) + 1) *
    (2 * m + 2 + eps) + K0, ⟨(k + 2) * (2 * m + 2 + eps), by ring⟩, fun c hc => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := mem_part_threes_H hc
  simp only [Placement.cell, Placement.grid, Bool.false_eq_true, ↓reduceIte, shiftGrid,
    add_sub_cancel_right, Ident.bump, physGrid_threes_H]
  refine ⟨?_, ?_⟩
  · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_part_lw_Q (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    · exact mem_part_lw_J (Or.inr (by simp; omega))
  · rw [hK, childGrid_strip rfl ha hq rfl hR (k := 2 * m + 1 + eps) (by rw [htD]; omega)
      (by omega) (by push_cast; omega) (by push_cast; omega), hbD, hh]
    by_cases h11 : c.1 = 1 ∧ c.2 = 1
    · rw [if_neg (by simp only [Prod.mk.injEq]; omega),
        if_pos (by simp only [Prod.mk.injEq]; omega), if_pos (by simp only [Prod.mk.injEq]; omega)]
      obtain ⟨e1, e2⟩ := h11
      rw [e1, e2]; ring
    · rw [if_neg (by simp only [Prod.mk.injEq]; omega),
        if_neg (by simp only [Prod.mk.injEq]; omega), if_neg (by simp only [Prod.mk.injEq]; omega)]
      ring

/-- The `+` copy: the bumped `H` of `3^k` placed by a reversal on the bottom strip part. -/
private theorem placed_plus (k m : ℕ) {t : TileType} {eps : ℕ}
    (ht : (t = .Q ∧ eps = 0) ∨ (t = .J ∧ eps = 1)) (hw : Physical (lw k m))
    (hb : ¬ Standard.IsBase (lw k m)) :
    ∃ K : ℤ, BumpPlacedIn (lw k m) t (List.replicate k Digit.three)
      ⟨true, 1, m + 2, -(2 * k + 6), -((m + 2) * (2 * k + 4) + 1), K⟩ := by
  obtain ⟨K0, hK⟩ := child_lw k m ht
  have heps : eps ≤ 1 := by omega
  have hR := Place.rule2 hw hb eps heps
  obtain ⟨ha, hbD, hq⟩ := rect_lw k m eps
  obtain ⟨hh, htD⟩ := h_lw k m eps
  refine ⟨K0 - (2 * k + 6) * (m + 2), ⟨-(k + 3), by ring⟩, fun c hc => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := mem_part_threes_H hc
  simp only [Placement.cell, Placement.grid, ↓reduceIte, reverseGrid, sub_sub_cancel,
    Ident.bump, physGrid_threes_H]
  refine ⟨?_, ?_⟩
  · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_part_lw_Q (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    · exact mem_part_lw_J (Or.inl (by simp; omega))
  · rw [hK, childGrid_strip rfl ha hq rfl hR (k := 0) (by rw [htD]; omega)
      (by omega) (by push_cast; omega) (by push_cast; omega), hbD, hh]
    by_cases h11 : c.1 = 1 ∧ c.2 = 1
    · rw [if_pos (by simp only [Prod.mk.injEq]; omega),
        if_neg (by simp only [Prod.mk.injEq]; omega), if_pos (by simp only [Prod.mk.injEq]; omega)]
      obtain ⟨e1, e2⟩ := h11
      rw [e1, e2]; ring
    · rw [if_neg (by simp only [Prod.mk.injEq]; omega),
        if_neg (by simp only [Prod.mk.injEq]; omega), if_neg (by simp only [Prod.mk.injEq]; omega)]
      ring

open FLatticePaper.Tiles.SurgicalDict (offsetP0 offsetQ0 altShifts)
open FLatticePaper.Tiles.LCorrections (oddBridgeShift)
open FLatticePaper.Tiles.SurgicalAlt (coeffOff coeffAffine altP0Coeff)

private theorem parents_pw3 (k M : ℕ) :
    parentsAt (Place.pw (List.replicate k Digit.three) false M) =
      ⟨⟨M, M * (2 * k + 3) + 1⟩, ⟨1, 2 * k + 3⟩⟩ := by
  rw [Place.parentsAt_pw, Place.parentsAt_dt, Place.parents_three_rep]
  simp only [Place.dt, Bool.false_eq_true, ↓reduceIte, Parents.step, Parents.current,
    Parents.combine]
  congr 2 <;> push_cast <;> ring

private theorem parents_pre3 (k : ℕ) :
    parentsAt (List.replicate k Digit.three ++ [Place.dt false]) = ⟨⟨0, 1⟩, ⟨1, 2 * k + 3⟩⟩ := by
  rw [Place.parentsAt_dt, Place.parents_three_rep]
  simp only [Place.dt, Bool.false_eq_true, ↓reduceIte, Parents.step, Parents.current,
    Parents.combine]
  congr 2; push_cast; ring

private theorem w1_pw3 (k M : ℕ) :
    W1Odd (Place.pw (List.replicate k Digit.three) false M) = false := by
  have h := Place.w1Odd_iff (Place.pw (List.replicate k Digit.three) false M)
  rw [Place.sign_three (threes k)] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases hw : W1Odd (Place.pw (List.replicate k Digit.three) false M)
  · rfl
  · exact absurd (h.1 hw) (by norm_num)

private theorem fracEven_threes (k : ℕ) :
    (fracEven (List.replicate k Digit.three)).den = 2 * k + 3 := by
  simp only [fracEven, Place.parents_three_rep, Parents.current, Parents.combine]; ring

private theorem triple_threes (k : ℕ) :
    (!(List.replicate k Digit.three ++ [Place.dt false]).isEmpty &&
      (List.replicate k Digit.three ++ [Place.dt false]).all (fun d => decide (d = Digit.three))) =
        true := by
  simp [Place.dt]

set_option hygiene false in
local macro "lett_off" : tactic => `(tactic| (
  simp only [q0Off, q0Aff, offsetQ0, p0Off, p0Aff, offsetP0, oddBridgeShift, altOff, altAff,
    coeffOff, coeffAffine, altShifts, altP0Coeff, oddKCoeff, oddLInitOff, oddLInitAff, vP1, vP2,
    vQ1, vQ2, aP2, pairAffine, offsetA, Construction.texV1Odd, Construction.texV1Even,
    Construction.texV2, w1_pw3, parents_pw3, parents_pre3, fracEven_threes,
    Placement.vec, Placement.slope, triple_threes, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    Bool.and_true, Bool.true_and, Prod.smul_mk, smul_eq_mul]
  refine ⟨?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
      Prod.snd_zero, Prod.fst_neg, Prod.snd_neg] <;> push_cast <;> ring))


/-! ### The leaves without a source -/

private theorem mem_zipWith_rep {α β γ : Type*} {f : α → β → γ} {L : List α} {b : β}
    {n : ℕ} {x : γ} (hx : x ∈ List.zipWith f L (List.replicate n b)) : ∃ a ∈ L, x = f a b := by
  induction L generalizing n with
  | nil => simp at hx
  | cons a L ih =>
    cases n with
    | zero => simp at hx
    | succ n =>
      simp only [List.replicate_succ, List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨a, by simp, rfl⟩
      · obtain ⟨a', ha', rfl⟩ := ih hx
        exact ⟨a', by simp [ha'], rfl⟩

/-- A leaf of an odd L-correction at `v δ̃ 2^M` without a source is its bridge `T_{0/1}`, after
an empty odd register. -/
private theorem mem_oddLLeaves_none {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    {plus elong : Bool} {l : Leaf} (hl : l ∈ oddLLeaves f (Place.pw v one M) plus elong)
    (hsrc : l.src = none) :
    (regsAt (v ++ [Place.dt one])).1 = none ∧
      l.piece = stdPiece WeakStepPaper.paperS.zeroO
        (oddLInitOff (Place.pw v one M) plus +
          altOff (v ++ [Place.dt one]) ((M : ℤ) • (oddKCoeff (W1Odd (Place.pw v one M)) plus).1 +
            (oddKCoeff (W1Odd (Place.pw v one M)) plus).2.1) +
          oddBridgeShift (!(v ++ [Place.dt one]).isEmpty &&
            (v ++ [Place.dt one]).all (fun d => decide (d = Digit.three)))
            (W1Odd (Place.pw v one M)) plus)
        (oddLInitAff (Place.pw v one M) plus +
          altAff (v ++ [Place.dt one]) ((M : ℤ) • (oddKCoeff (W1Odd (Place.pw v one M)) plus).1 +
            (oddKCoeff (W1Odd (Place.pw v one M)) plus).2.1)) := by
  have hQ : (regsAt (v ++ [Place.dt one])).2 = some v := by rw [Place.regsAt_dt]
  simp only [oddLLeaves, oddLPieces, oddLSrcs, Place.strip_pw, Place.trailing_pw] at hl
  rw [List.zipWith_append (by simp), List.zipWith_append (by simp)] at hl
  simp only [List.mem_append, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.mem_singleton] at hl
  rcases hl with (hl | hl) | hl
  · obtain ⟨p, -, rfl⟩ := mem_zipWith_rep hl
    simp [regSrc, hQ] at hsrc
  · subst hl
    simp only [regSrc, Option.map_eq_none_iff] at hsrc
    refine ⟨hsrc, ?_⟩
    simp only [hsrc, SurgicalWeak.regOdo]
    rfl
  · obtain ⟨p, -, rfl⟩ := mem_zipWith_rep hl
    simp [regSrc, hQ] at hsrc

/-- An empty odd register after `v δ̃` forces `δ̃ = 3` and `v = 3^k`. -/
private theorem threes_of_none {v : Word} {one : Bool}
    (h : (regsAt (v ++ [Place.dt one])).1 = none) :
    one = false ∧ v = List.replicate v.length Digit.three := by
  have hall := (JointRot.regs_none _).1 h
  refine ⟨?_, List.eq_replicate_iff.2 ⟨rfl, fun d hd => hall d (by simp [hd])⟩⟩
  have := hall (Place.dt one) (by simp)
  cases one
  · rfl
  · simp [Place.dt] at this

/-- The conclusion of `LetterHeadBump` at one leaf. -/
private def HeadAt (w : Word) (t : TileType) (l : Leaf) : Prop :=
  l.piece.odo = WeakStepPaper.paperS.zeroO ∧
    ∃ (k : ℕ) (P : Placement),
      BumpPlacedIn w t (List.replicate k Digit.three) P ∧
      ((P.rev = false ∧
          P.vec = l.piece.off - (((fracEven (List.replicate k Digit.three)).den : ℤ) + 1, 0) ∧
          P.slope = l.piece.aff) ∨
        (P.rev = true ∧
          P.vec = l.piece.off + (((fracEven (List.replicate k Digit.three)).den : ℤ) + 2, 2) ∧
          P.slope = -l.piece.aff + (0, 1)))

private theorem not_base_of_none {v : Word} {one : Bool}
    (hb : ¬ Standard.IsBase (Place.pw v one 0)) : (regsAt (v ++ [Place.dt one])).1 ≠ none := by
  intro h
  obtain ⟨rfl, hv⟩ := threes_of_none h
  refine hb (Or.inr (Or.inl fun d hd => ?_))
  rw [Place.pw_zero, hv] at hd
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton, Place.dt,
    Bool.false_eq_true, ↓reduceIte] at hd
  rcases hd with ⟨-, rfl⟩ | rfl <;> rfl

/-- The leaves of `Q` without a source. -/
private theorem head_Q {f : Word → JSlice} {v : Word} {one : Bool} {N : ℕ}
    (hw : Physical (Place.pw v one N)) (hb : ¬ Standard.IsBase (Place.pw v one N)) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v one N) .Q) (hsrc : l.src = none) :
    HeadAt (Place.pw v one N) .Q l := by
  have hsQ := Place.regsAt_pw_snd v one N
  cases N with
  | zero =>
    exfalso
    have hc2 : decide ((Place.pw v one 0).getLast? = some Digit.two) = false := by
      rw [Place.getLast_pw_zero]; cases one <;> rfl
    have hsP := Place.regsAt_pw_fst_zero v one
    simp only [leaves, expand, tileEvenPieces, hc2, Bool.false_eq_true, ↓reduceIte,
      List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons, List.flatten_nil,
      List.mem_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [regSrc, Option.map_eq_none_iff, hsQ, hsP, reduceCtorEq] at hsrc <;>
      exact not_base_of_none hb hsrc
  | succ M =>
    have hc2 : decide ((Place.pw v one (M + 1)).getLast? = some Digit.two) = true := by
      rw [Place.getLast_pw_succ]; rfl
    have hsP := Place.regsAt_pw_fst_succ v one M
    simp only [leaves, expand, tileEvenPieces, hc2, ↓reduceIte, Place.dropLast_pw_succ,
      List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
      List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
      List.mem_map] at hl
    rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
    · simp [regSrc, hsP] at hsrc
    · obtain ⟨hn, hp⟩ := mem_oddLLeaves_none ha hsrc
      obtain ⟨rfl, hv⟩ := threes_of_none hn
      obtain ⟨k, rfl⟩ : ∃ k, v = List.replicate k Digit.three := ⟨_, hv⟩
      refine ⟨by simp [composePiece, hp, stdPiece], k, ?_⟩
      obtain ⟨K, hK⟩ := placed_minus k M (t := .Q) (eps := 0) (Or.inl ⟨rfl, rfl⟩) hw hb
      refine ⟨_, hK, Or.inl ⟨rfl, ?_⟩⟩
      simp only [composePiece, hp, stdPiece]
      lett_off
    · obtain ⟨hn, hp⟩ := mem_oddLLeaves_none ha hsrc
      obtain ⟨rfl, hv⟩ := threes_of_none hn
      obtain ⟨k, rfl⟩ : ∃ k, v = List.replicate k Digit.three := ⟨_, hv⟩
      refine ⟨by simp [composePiece, hp, stdPiece], k, ?_⟩
      obtain ⟨K, hK⟩ := placed_plus k M (t := .Q) (eps := 0) (Or.inl ⟨rfl, rfl⟩) hw hb
      refine ⟨_, hK, Or.inr ⟨rfl, ?_⟩⟩
      simp only [composePiece, hp, stdPiece]
      lett_off
    · simp [regSrc, hsP] at hsrc
    · simp [regSrc, hsQ] at hsrc
    · simp [regSrc, hsQ] at hsrc

/-- The leaves of `J` without a source. -/
private theorem head_J {f : Word → JSlice} {v : Word} {one : Bool} {N : ℕ}
    (hw : Physical (Place.pw v one N)) (hb : ¬ Standard.IsBase (Place.pw v one N)) {l : Leaf}
    (hl : l ∈ leaves f (Place.pw v one N) .J) (hsrc : l.src = none) :
    HeadAt (Place.pw v one N) .J l := by
  have hsQ := Place.regsAt_pw_snd v one N
  simp only [leaves, expand, tileAltOddPieces] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · exfalso
    generalize (SurgicalAlt.altTypeOf (Place.pw v one N)).bind _ = x at hl
    cases x <;> simp at hl
    subst hl
    simp [regSrc, hsQ] at hsrc
  cases N with
  | zero =>
    exfalso
    have hc2 : decide ((Place.pw v one 0).getLast? = some Digit.two) = false := by
      rw [Place.getLast_pw_zero]; cases one <;> rfl
    have hsP := Place.regsAt_pw_fst_zero v one
    simp only [hc2, Bool.false_eq_true, ↓reduceIte,
      List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons, List.flatten_nil,
      List.mem_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [regSrc, Option.map_eq_none_iff, hsQ, hsP, reduceCtorEq] at hsrc <;>
      exact not_base_of_none hb hsrc
  | succ M =>
    have hc2 : decide ((Place.pw v one (M + 1)).getLast? = some Digit.two) = true := by
      rw [Place.getLast_pw_succ]; rfl
    have hsP := Place.regsAt_pw_fst_succ v one M
    simp only [hc2, ↓reduceIte, Place.dropLast_pw_succ,
      List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
      List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil, stdPiece,
      List.mem_map] at hl
    rcases hl with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
    · simp [regSrc, hsP] at hsrc
    · obtain ⟨hn, hp⟩ := mem_oddLLeaves_none ha hsrc
      obtain ⟨rfl, hv⟩ := threes_of_none hn
      obtain ⟨k, rfl⟩ : ∃ k, v = List.replicate k Digit.three := ⟨_, hv⟩
      refine ⟨by simp [composePiece, hp, stdPiece], k, ?_⟩
      obtain ⟨K, hK⟩ := placed_minus k M (t := .J) (eps := 1) (Or.inr ⟨rfl, rfl⟩) hw hb
      refine ⟨_, hK, Or.inl ⟨rfl, ?_⟩⟩
      simp only [composePiece, hp, stdPiece]
      lett_off
    · obtain ⟨hn, hp⟩ := mem_oddLLeaves_none ha hsrc
      obtain ⟨rfl, hv⟩ := threes_of_none hn
      obtain ⟨k, rfl⟩ : ∃ k, v = List.replicate k Digit.three := ⟨_, hv⟩
      refine ⟨by simp [composePiece, hp, stdPiece], k, ?_⟩
      obtain ⟨K, hK⟩ := placed_plus k M (t := .J) (eps := 1) (Or.inr ⟨rfl, rfl⟩) hw hb
      refine ⟨_, hK, Or.inr ⟨rfl, ?_⟩⟩
      simp only [composePiece, hp, stdPiece]
      lett_off
    · simp [regSrc, hsP] at hsrc
    · simp [regSrc, hsQ] at hsrc
    · simp [regSrc, hsQ] at hsrc

/-! ### The tiles read in chart one have no leaf without a source -/

private theorem trailing_donor3 (v : Word) (one : Bool) (M : ℕ) :
    trailingCount Digit.three (donorWord v one M) = M := by
  induction M with
  | zero => rw [Place.donorWord_zero, JointRot.trailingCount_snoc]; cases one <;> rfl
  | succ M ih => rw [Place.donorWord_succ, JointRot.trailingCount_snoc, if_pos rfl, ih]

private theorem strip_donor3 (v : Word) (one : Bool) (M : ℕ) :
    stripTrailing Digit.three (donorWord v one M) = v ++ [Place.dl one] := by
  induction M with
  | zero => rw [Place.donorWord_zero, JointRot.stripTrailing_snoc]; cases one <;> rfl
  | succ M ih => rw [Place.donorWord_succ, JointRot.stripTrailing_snoc, if_pos rfl, ih]

private theorem regsAt_dl3 (v : Word) (one : Bool) :
    regsAt (v ++ [Place.dl one]) = (some v, if one then some v else (regsAt v).2) := by
  rw [JointRot.regsAt_append_singleton]
  cases one <;> rfl

/-- At a physical `v δ 3^N` the even register of `v δ` is not empty. -/
private theorem even_reg_ne_none {v : Word} {one : Bool} {N : ℕ}
    (hw : Physical (donorWord v one N)) : (if one then some v else (regsAt v).2) ≠ none := by
  cases one
  · simp only [Bool.false_eq_true, ↓reduceIte]
    intro h
    have hall := (JointRot.regs_none v).2 h
    rcases v with _ | ⟨d, v'⟩
    · rcases hw with h0 | h0 | h0 <;> simp [donorWord] at h0
    · have hd := hall d (by simp)
      subst hd
      rcases hw with h0 | h0 | h0 <;> simp [donorWord] at h0
  · simp

/-- At a physical `v δ 3^N` the word `v δ` is not a power of `2`. -/
private theorem not_double {v : Word} {one : Bool} {N : ℕ} (hw : Physical (donorWord v one N)) :
    (!(v ++ [Place.dl one]).isEmpty &&
        (v ++ [Place.dl one]).all (fun d => decide (d = Digit.two))) = false := by
  cases one
  · rcases v with _ | ⟨d, v'⟩
    · rcases hw with h0 | h0 | h0 <;> simp [donorWord] at h0
    · rcases hw with h0 | h0 | h0
      · simp [donorWord] at h0
      · simp only [donorWord, List.cons_append, List.head?_cons, Option.some.injEq] at h0
        subst h0; simp
      · simp only [donorWord, List.cons_append, List.head?_cons, Option.some.injEq] at h0
        subst h0; simp
  · simp [Place.dl]

/-- The leaves of an even L-correction at a physical `v δ 3^M` all have a source. -/
private theorem evenL_src_ne_none {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (donorWord v one M)) {plus elong : Bool} {l : Leaf}
    (hl : l ∈ evenLLeaves f (donorWord v one M) plus elong) : l.src ≠ none := by
  have hd := not_double hw
  have hQ := even_reg_ne_none hw
  simp only [evenLLeaves, evenLPieces, evenLSrcs, strip_donor3, trailing_donor3, hd,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hl
  rw [List.zipWith_append (by simp), List.zipWith_append (by simp)] at hl
  simp only [List.mem_append, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.mem_singleton] at hl
  rcases hl with (hl | hl) | hl
  · obtain ⟨p, -, rfl⟩ := mem_zipWith_rep hl
    simp [regSrc, regsAt_dl3]
  · subst hl
    simp only [regSrc, regsAt_dl3, ne_eq, Option.map_eq_none_iff]
    exact hQ
  · obtain ⟨p, -, rfl⟩ := mem_zipWith_rep hl
    simp [regSrc, regsAt_dl3]

private theorem not_none_P {f : Word → JSlice} {v : Word} {one : Bool} {N : ℕ}
    (hw : Physical (donorWord v one N)) {l : Leaf} (hl : l ∈ leaves f (donorWord v one N) .P) :
    l.src ≠ none := by
  have hsP := Place.regsAt_donor_fst v one N
  cases N with
  | zero =>
    have hc3 : decide ((donorWord v one 0).getLast? = some Digit.three) = false := by
      rw [Place.getLast_donor_zero]; cases one <;> rfl
    have hsQ : (regsAt (donorWord v one 0)).2 = if one then some v else (regsAt v).2 := by
      rw [Place.donorWord_zero, regsAt_dl3]
    have hQ := even_reg_ne_none hw
    simp only [leaves, expand, tileOddPieces, hc3, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
      List.flatten_nil, List.mem_append, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [regSrc, ne_eq, Option.map_eq_none_iff, hsP, hsQ, reduceCtorEq,
        not_false_eq_true] <;> exact hQ
  | succ M =>
    have hc3 : decide ((donorWord v one (M + 1)).getLast? = some Digit.three) = true := by
      rw [Place.getLast_donor_succ]; rfl
    have hsQ := Place.regsAt_donor_snd_succ v one M
    have hw' : Physical (donorWord v one M) := by
      rcases hw with h0 | h0 | h0
      · simp [donorWord] at h0
      all_goals rcases v with _ | ⟨d, v'⟩ <;>
        simp_all [Physical, donorWord]
    simp only [leaves, expand, tileOddPieces, hc3, Bool.true_and, Place.dropLast_donor_succ] at hl
    generalize W1Odd (donorWord v one (M + 1)) = o at hl
    cases o <;>
    simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
      List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons,
      List.flatten_nil, List.mem_append, List.mem_singleton, List.append_nil,
      List.mem_map] at hl <;>
    rcases hl with rfl | rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
    first
      | (simp [regSrc, hsP, hsQ]; done)
      | exact (evenL_src_ne_none hw' ha : a.src ≠ none)

private theorem not_none_H {f : Word → JSlice} {v : Word} {one : Bool} {N : ℕ}
    (hw : Physical (donorWord v one N)) {l : Leaf} (hl : l ∈ leaves f (donorWord v one N) .H) :
    l.src ≠ none := by
  have hsP := Place.regsAt_donor_fst v one N
  simp only [leaves, expand, tileAltEvenPieces] at hl
  rw [List.zipWith_append (by simp), List.flatten_append, List.mem_append] at hl
  rcases hl with hl | hl
  swap
  · generalize (SurgicalAlt.altTypeOf (donorWord v one N)).bind _ = x at hl
    cases x <;> simp at hl
    subst hl
    simp [regSrc, hsP]
  cases N with
  | zero =>
    have hc3 : decide ((donorWord v one 0).getLast? = some Digit.three) = false := by
      rw [Place.getLast_donor_zero]; cases one <;> rfl
    have hsQ : (regsAt (donorWord v one 0)).2 = if one then some v else (regsAt v).2 := by
      rw [Place.donorWord_zero, regsAt_dl3]
    have hQ := even_reg_ne_none hw
    simp only [hc3, Bool.false_eq_true, ↓reduceIte, List.zipWith_cons_cons,
      List.zipWith_nil_right, List.flatten_cons, List.flatten_nil, List.mem_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [regSrc, ne_eq, Option.map_eq_none_iff, hsP, hsQ, reduceCtorEq,
        not_false_eq_true] <;> exact hQ
  | succ M =>
    have hc3 : decide ((donorWord v one (M + 1)).getLast? = some Digit.three) = true := by
      rw [Place.getLast_donor_succ]; rfl
    have hsQ := Place.regsAt_donor_snd_succ v one M
    have hw' : Physical (donorWord v one M) := by
      rcases hw with h0 | h0 | h0
      · simp [donorWord] at h0
      all_goals rcases v with _ | ⟨d, v'⟩ <;>
        simp_all [Physical, donorWord]
    simp only [hc3, ↓reduceIte, Place.dropLast_donor_succ, List.zipWith_cons_cons,
      List.zipWith_nil_right, List.flatten_cons, List.flatten_nil, List.mem_append,
      List.mem_singleton, List.append_nil, List.mem_map] at hl
    rcases hl with ⟨a, ha, rfl⟩ | rfl | rfl | ⟨a, ha, rfl⟩ | rfl | rfl <;>
    first
      | (simp [regSrc, hsP, hsQ]; done)
      | exact (evenL_src_ne_none hw' ha : a.src ≠ none)

/-! ### The heads next to the end letters -/

private theorem eq_pw3 {w : Word} (h : ¬ Standard.IsBase w) : ∃ v one N, w = Place.pw v one N := by
  rcases Word.eq_threes_or_eq_donorWord (swapW w) with ⟨k, hk⟩ | ⟨v, one, N, hv⟩
  · refine absurd (Or.inr (Or.inr fun d hd => ?_)) h
    have hd' : Digit.swapTwoThree d ∈ swapW w := List.mem_map_of_mem hd
    rw [hk] at hd'
    have := List.eq_of_mem_replicate hd'
    cases d <;> simp_all [Digit.swapTwoThree]
  · refine ⟨swapW v, one, N, ?_⟩
    have h2 := Place.swapW_pw (swapW v) one N
    rw [AltRotStep.swapW_swapW] at h2
    rw [← AltRotStep.swapW_swapW w, hv, ← h2, AltRotStep.swapW_swapW]

private theorem eq_donor3 {w : Word} (h : ¬ Standard.IsBase w) :
    ∃ v one N, w = donorWord v one N := by
  rcases Word.eq_threes_or_eq_donorWord w with ⟨k, rfl⟩ | h'
  · exact absurd (Or.inr (Or.inl fun _ hd => List.eq_of_mem_replicate hd)) h
  · exact h'

/-- **The heads next to the end letters** (the proof of Proposition 9.2): every leaf without a source is the
bridge `T_{0/1}` of an odd L-correction at `3^(k+1) 2^(m+1)`, next to the even alternate of `3^k`
with its upper right corner increased, placed in the part of the child. -/
theorem letterHeadBump : LetterHeadBump := by
  intro f _ w hw hb t l hl hsrc
  cases t with
  | P =>
    obtain ⟨v, one, N, rfl⟩ := eq_donor3 hb
    exact absurd hsrc (not_none_P hw hl)
  | Q =>
    obtain ⟨v, one, N, rfl⟩ := eq_pw3 hb
    exact head_Q hw hb hl hsrc
  | J =>
    obtain ⟨v, one, N, rfl⟩ := eq_pw3 hb
    exact head_J hw hb hl hsrc
  | H =>
    obtain ⟨v, one, N, rfl⟩ := eq_donor3 hb
    exact absurd hsrc (not_none_H hw hl)

/-- **The end letters** (the proof of Proposition 9.2): at every nonbase physical word the part of the child
determines the readings of every leaf without a source, up to a constant. -/
theorem letterStatement_of (hB : BaseReadingsStatement) : LetterStatement :=
  letterStatement_of_head hB letterHeadBump

end FLatticePaper.Section9.Ident
