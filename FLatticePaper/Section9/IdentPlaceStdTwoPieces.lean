import FLatticePaper.Section9.IdentPlaceStdPieces
import FLatticePaper.Section9.IdentLeafRead

/-! # Placements in chart two with standard sources: the pieces (the proof of Lemma 9.3, Section 9.7)

The pieces of Lemma 9.8 for the tiles `Q`, `J` (read in chart two) and the standard
sources `P`, `Q`. A nonbase physical word is `w = v δ̃ 2^N` (`δ̃ = 1, 3`, `Place.pw`), whose turn
is the chart-two word `swapW w = (swapW v) δ 3^N` (`Place.swapW_pw`). The rectangle rule of chart
two at `swapW w` (`rectangleInduction`) gives the child's normalized grid on the pieces `F_*`,
`P_k`, `S_*` and their opposites; the physical `Q` and `J` of `w` are that child's grid turned
(`Place.child_Q2` from `ChildLinkP` and the standard turn, `Place.child_J2` from `ChildLinkH`,
`normH_two` and `NormLinkJ`). A chart-two standard of size `u` is the turned chart-one standard
of size `u` (`P_k`, source `Q`) or `u / 2` (`F_*`, `S_*`, source `P`) (`Place.swap_std_Q`,
`Place.swap_std_P`). The composite of the two turns is a translation for the lower pieces and a
reversal for their opposites (`Place.direct2`, `Place.opp2`). The statements `Place.w2F`, …,
`Place.w2So` place each piece at `v δ̃ 2^N` once its plane vector and gradient are given. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.Standard (swapW)

/-- A chart-two standard of size `A` is the chart-one standard of size `A` turned. -/
theorem Place.swap_std_Q {A B : ℤ} (hA : A ≠ 0) (j i : ℤ) :
    stdGrid 2 A B j i = stdGrid 1 A (-2 * B) i (A - j) + 2 * B * i := by
  have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA
  have hprof : stdProfile 2 A B = (stdProfile 1 A (-2 * B)).swapChart A 0 0 (2 * B) 0 := by
    simp only [stdProfile, xyProfile, Profile.swapChart, Profile.mk.injEq]
    push_cast
    refine ⟨by ring, ?_, by ring, by ring⟩
    field_simp
    ring
  have hadm : Admissible 1 2 (stdProfile 1 A (-2 * B)) := admissible_xyMixed (Or.inl rfl) _
  rw [stdGrid, hprof, chartGrid_two_swapChart hadm (dvd_zero _)]
  simp [swapGrid, stdGrid]

/-- A chart-two standard of size `2A` is the chart-one standard of size `A` turned. -/
theorem Place.swap_std_P {A B : ℤ} (hA : A ≠ 0) (j i : ℤ) :
    stdGrid 2 (2 * A) B j i = stdGrid 1 A (-B) i (A - j) + B * i := by
  have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA
  have hprof : stdProfile 2 (2 * A) B = (stdProfile 1 A (-B)).swapChart A 0 0 B 0 := by
    simp only [stdProfile, xyProfile, Profile.swapChart, Profile.mk.injEq]
    push_cast
    refine ⟨by field_simp, by field_simp; ring, by ring, by ring⟩
  have hadm : Admissible 1 2 (stdProfile 1 A (-B)) := admissible_xyMixed (Or.inl rfl) _
  rw [stdGrid, hprof, chartGrid_two_swapChart hadm (dvd_zero _)]
  simp [swapGrid, stdGrid]


/-- The letter `δ̃` of chart one: `1` or `3`. -/
def Place.dt (one : Bool) : Digit := if one then .one else .three

/-- The physical word `v δ̃ 2^N`, the turn of the chart-two word `(swapW v) δ 3^N`. -/
def Place.pw (v : Word) (one : Bool) (N : ℕ) : Word :=
  v ++ [Place.dt one] ++ List.replicate N Digit.two

theorem Place.swapW_pw (v : Word) (one : Bool) (N : ℕ) :
    swapW (Place.pw v one N) = donorWord (swapW v) one N := by
  simp only [Place.pw, donorWord, JointRot.swapW_append, AltRotStep.swapW_replicate_two]
  cases one <;> rfl

/-- The physical even standard is the chart-one standard of its numbers. -/
private theorem physGrid_Q_nums (w : Word) :
    physGrid w .Q = stdGrid 1 (tileNums 1 w).h (tileNums 1 w).wh := by
  rw [physGrid_eq_chartGrid]; rfl

/-- The normalized chart-two odd standard is a standard. -/
private theorem chartGrid_normP_two (T : TileNums) :
    chartGrid 2 (normP 2 T) = stdGrid 2 T.a (T.e * T.wa) := by
  simp only [normP, stdGrid, stdProfile]; push_cast; rfl

/-- The physical `Q` of `v δ̃ 2^N` is the child's grid of chart two at `ε = 0`, turned. -/
theorem Place.child_Q2 (v : Word) (one : Bool) (N : ℕ) :
    let w := Place.pw v one N
    let D := rectData 2 (swapW v) one N 0
    let T := tileNums 1 w
    ∃ K0 : ℤ, ∀ J I, physGrid w .Q J I =
      D.childGrid (T.h - D.ix D.c - I) (T.e * J + Place.sOff T.e (1 * T.h)) +
        (T.wh + D.d * T.e) * J + (-Place.rho T.e (1 * T.wh)) * I + K0 := by
  intro w D T
  have S := swapNums w
  have hC : ChildLinkP 2 (swapW v) one N := childLinkP (swapW v) one N (Or.inr rfl)
  simp only [ChildLinkP] at hC
  rw [← Place.swapW_pw] at hC
  have hA : (tileNums 2 (swapW w)).a = T.h := S.a₂
  have hB : -2 * ((tileNums 2 (swapW w)).e * (tileNums 2 (swapW w)).wa) = T.e * T.wh := by
    rw [S.e_eq]; linear_combination (-T.e) * S.wa₂
  have he : T.e = 1 ∨ T.e = -1 := S.e_cases
  have hW : (2 : ℤ) ∣ 1 * T.wh := by
    rw [one_mul, tileNums_one_wh]
    exact even_iff_two_dvd.mp (Int.even_iff.mpr (by have := fracEven_parity w; omega))
  have hh : T.h ≠ 0 := S.h_pos.ne'
  refine ⟨(T.e * T.wh + D.d) * Place.sOff T.e (1 * T.h), fun J I => ?_⟩
  have h1 := hC (T.h - D.ix D.c - I) (T.e * J + Place.sOff T.e (1 * T.h))
  have hB2 : 2 * ((tileNums 2 (swapW (Place.pw v one N))).e *
      (tileNums 2 (swapW (Place.pw v one N))).wa) = -(T.e * T.wh) := by linear_combination -hB
  rw [chartGrid_normP_two, Place.swap_std_Q (by rw [hA]; exact hh), hA, hB, hB2,
    show T.h - (T.h - D.ix D.c - I + D.ix D.c) = I by ring] at h1
  have h2 := Place.std_side' (σ := T.e) (u := T.h) (W := T.wh) (μ := 1) he hh hW (J, I)
  rw [physGrid_Q_nums, h1]
  simp only at h2
  rw [h2]
  have hee : T.e * T.e = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  linear_combination T.wh * J * hee

/-- The physical `J` of `v δ̃ 2^N` is the child's grid of chart two at `ε = 1`, turned. -/
theorem Place.child_J2 (v : Word) (one : Bool) (N : ℕ) :
    ∃ K0 : ℤ, ∀ J I, physGrid (Place.pw v one N) .J J I =
      (rectData 2 (swapW v) one N 1).childGrid ((tileNums 1 (Place.pw v one N)).a - I)
        ((tileNums 1 (Place.pw v one N)).e * J +
          Place.sOff (tileNums 1 (Place.pw v one N)).e (lZeroJ (tileNums 1 (Place.pw v one N)))) +
        (tileNums 1 (Place.pw v one N)).wa * J +
        (-Place.rho (tileNums 1 (Place.pw v one N)).e (reflJ (tileNums 1 (Place.pw v one N)))) * I +
          K0 := by
  have S := swapNums (Place.pw v one N)
  have hC : ChildLinkH 2 (swapW v) one N := childLinkH (swapW v) one N 2
  simp only [ChildLinkH] at hC
  rw [← Place.swapW_pw] at hC
  have hN : NormLinkJ 1 (Place.pw v one N) := normLinkJ (Or.inl rfl) (Place.pw v one N)
  simp only [NormLinkJ] at hN
  have hsw : ∀ j i, (rectData 2 (swapW v) one N 1).childGrid j i =
      chartGrid 1 (normJ 1 (tileNums 1 (Place.pw v one N))) i
          ((tileNums 1 (Place.pw v one N)).a - j) +
        (-((tileNums 1 (Place.pw v one N)).e * (tileNums 1 (Place.pw v one N)).wa)) * i := by
    intro j i
    rw [hC, S.normH_two, chartGrid_two_swapChart (admissible_normJ_one _) (dvd_zero _)]
    simp only [swapGrid, sub_zero, zero_mul, add_zero]
  have hph : physGrid (Place.pw v one N) .J =
      chartGrid 1 (nativeJ 1 (tileNums 1 (Place.pw v one N))) :=
    physGrid_eq_chartGrid _ .J
  rcases S.e_cases with he | he
  · refine ⟨0, fun J I => ?_⟩
    rw [he, if_pos rfl] at hN
    rw [hsw, he, hph, ← hN]
    simp only [Place.sOff, Place.rho, ↓reduceIte, one_mul, sub_sub_cancel, neg_zero, zero_mul]
    ring
  · refine ⟨-((tileNums 1 (Place.pw v one N)).wa * lZeroJ (tileNums 1 (Place.pw v one N))),
      fun J I => ?_⟩
    rw [he, if_neg (by decide)] at hN
    have h3 := congrFun (congrFun hN (lZeroJ (tileNums 1 (Place.pw v one N)) - J)) I
    simp only [hReflectGrid, Nat.cast_one, Int.ediv_one, sub_sub_cancel] at h3
    rw [hsw, he, hph]
    simp only [Place.sOff, Place.rho, show ¬ ((-1 : ℤ) = 1) by decide, ↓reduceIte, sub_sub_cancel]
    rw [show -1 * J + lZeroJ (tileNums 1 (Place.pw v one N)) =
      lZeroJ (tileNums 1 (Place.pw v one N)) - J by ring, h3]
    ring

/-! ### Cores through the turn -/

/-- A lower piece of chart two read back to a chart-one source through the turn: a
translation. -/
theorem Place.direct2 {G CG X Y S Xv : ℤ → ℤ → ℤ} {R B : Set (ℤ × ℤ)}
    {σ m1 m0 κ1 κ0 K0 x0 y0 pp β2 s1 ρ l1 l2 l0 : ℤ} (hσ : σ * σ = 1)
    (hG : ∀ J I, G J I = CG (m1 - I) (σ * J + m0) + κ1 * J + κ0 * I + K0)
    (hC : ∀ p ∈ R, CG p.1 p.2 = Xv p.1 p.2)
    (hX : ∀ p ∈ R, Xv p.1 p.2 = X (p.1 - x0) (p.2 - y0) + l1 * p.1 + l2 * p.2 + l0)
    (hW : ∀ j i, X j i = Y i (pp - j) + β2 * i)
    (hS : ∀ c ∈ B, Y (σ * c.1 + s1) c.2 = S c.1 c.2 + ρ * c.2)
    (hR : ∀ c ∈ B, (x0 + pp - c.2, σ * c.1 + s1 + y0) ∈ R) :
    ∀ c ∈ B, G (c.1 + σ * (s1 + y0 - m0)) (c.2 + (m1 - x0 - pp)) =
      S c.1 c.2 + (ρ - l1 + κ0) * c.2 + (σ * (β2 + l2) + κ1) * c.1 +
        (β2 * s1 + l1 * (x0 + pp) + l2 * (s1 + y0) + l0 + κ1 * (σ * (s1 + y0 - m0)) +
          κ0 * (m1 - x0 - pp) + K0) := by
  intro c hc
  have hp := hR c hc
  have e1 : σ * (c.1 + σ * (s1 + y0 - m0)) + m0 = σ * c.1 + s1 + y0 := by
    linear_combination (s1 + y0 - m0) * hσ
  have e2 : m1 - (c.2 + (m1 - x0 - pp)) = x0 + pp - c.2 := by ring
  rw [hG, e1, e2, hC _ hp, hX _ hp]
  simp only
  rw [show x0 + pp - c.2 - x0 = pp - c.2 by ring, show σ * c.1 + s1 + y0 - y0 = σ * c.1 + s1 by
    ring, hW, show pp - (pp - c.2) = c.2 by ring, hS c hc]
  ring

/-- An opposite piece of chart two read back through the turn: a reversal. -/
theorem Place.opp2 {G CG X Y S Xv : ℤ → ℤ → ℤ} {R B : Set (ℤ × ℤ)}
    {σ m1 m0 κ1 κ0 K0 x0 y0 pp β2 s1 ρ l1 l2 l0 A2 H ℓ B2 C0 : ℤ} (hσ : σ * σ = 1)
    (hG : ∀ J I, G J I = CG (m1 - I) (σ * J + m0) + κ1 * J + κ0 * I + K0)
    (hC : ∀ p : ℤ × ℤ, (A2 - p.1, H - p.2) ∈ R →
      CG p.1 p.2 = Xv (A2 - p.1) (H - p.2) - ℓ * (A2 - p.1) - B2 * (H - p.2) + C0)
    (hX : ∀ p ∈ R, Xv p.1 p.2 = X (p.1 - x0) (p.2 - y0) + l1 * p.1 + l2 * p.2 + l0)
    (hW : ∀ j i, X j i = Y i (pp - j) + β2 * i)
    (hS : ∀ c ∈ B, Y (σ * c.1 + s1) c.2 = S c.1 c.2 + ρ * c.2)
    (hR : ∀ c ∈ B, (x0 + pp - c.2, σ * c.1 + s1 + y0) ∈ R) :
    ∀ c ∈ B, G (σ * (H - m0 - y0 - s1) - c.1) (pp + m1 + x0 - A2 - c.2) =
      S c.1 c.2 + (ρ - (l1 - ℓ) - κ0) * c.2 + (σ * (β2 + (l2 - B2)) - κ1) * c.1 +
        (β2 * s1 + (l1 - ℓ) * (x0 + pp) + (l2 - B2) * (s1 + y0) + l0 + C0 +
          κ1 * (σ * (H - m0 - y0 - s1)) + κ0 * (pp + m1 + x0 - A2) + K0) := by
  intro c hc
  have hp := hR c hc
  have e1 : σ * (σ * (H - m0 - y0 - s1) - c.1) + m0 = H - (σ * c.1 + s1 + y0) := by
    linear_combination (H - m0 - y0 - s1) * hσ
  have e2 : m1 - (pp + m1 + x0 - A2 - c.2) = A2 - (x0 + pp - c.2) := by ring
  have hp' : (A2 - (A2 - (x0 + pp - c.2)), H - (H - (σ * c.1 + s1 + y0))) ∈ R := by
    simpa only [sub_sub_cancel] using hp
  rw [hG, e1, e2, hC (A2 - (x0 + pp - c.2), H - (σ * c.1 + s1 + y0)) hp']
  simp only [sub_sub_cancel]
  rw [hX _ hp]
  simp only
  rw [show x0 + pp - c.2 - x0 = pp - c.2 by ring, show σ * c.1 + s1 + y0 - y0 = σ * c.1 + s1 by
    ring, hW, show pp - (pp - c.2) = c.2 by ring, hS c hc]
  ring

/-! ### Placed cells inside the part of the tile -/
/-- The part of the child of chart two read back in the part of the tile `(w, t)`: a set of
cells holding the lower pieces, closed under the opposite point `(a - j, h - i)`, whose cells
turned by `(j, i) = (m₁ - I, σ J + m₀)` lie in `physPart w t`. -/
def Place.PartIn (D : RectData) (w : Word) (t : TileType) (σ m1 m0 : ℤ) : Prop :=
  ∃ U : Set (ℤ × ℤ), (∀ P ∈ D.lowerPieces, P.region ⊆ U) ∧
    (∀ p ∈ U, (D.a - p.1, D.h - p.2) ∈ U) ∧
    ∀ J I, (m1 - I, σ * J + m0) ∈ U → (J, I) ∈ physPart w t

/-- The cells placed by a lower piece lie in the part of the tile. -/
theorem Place.in_low {w : Word} {t : TileType} {U R B : Set (ℤ × ℤ)}
    {σ m1 m0 x0 pp s1 y0 : ℤ} (hσ : σ * σ = 1)
    (hin : ∀ J I, (m1 - I, σ * J + m0) ∈ U → (J, I) ∈ physPart w t) (hRU : R ⊆ U)
    (hR : ∀ c ∈ B, (x0 + pp - c.2, σ * c.1 + s1 + y0) ∈ R) :
    ∀ c ∈ B, (c.1 + σ * (s1 + y0 - m0), c.2 + (m1 - x0 - pp)) ∈ physPart w t := by
  intro c hc
  apply hin
  have e1 : σ * (c.1 + σ * (s1 + y0 - m0)) + m0 = σ * c.1 + s1 + y0 := by
    linear_combination (s1 + y0 - m0) * hσ
  have e2 : m1 - (c.2 + (m1 - x0 - pp)) = x0 + pp - c.2 := by ring
  rw [e1, e2]
  exact hRU (hR c hc)

/-- The cells placed by an opposite piece lie in the part of the tile. -/
theorem Place.in_opp {w : Word} {t : TileType} {U R B : Set (ℤ × ℤ)}
    {σ m1 m0 x0 pp s1 y0 A2 H : ℤ} (hσ : σ * σ = 1)
    (hin : ∀ J I, (m1 - I, σ * J + m0) ∈ U → (J, I) ∈ physPart w t) (hRU : R ⊆ U)
    (hsym : ∀ p ∈ U, (A2 - p.1, H - p.2) ∈ U)
    (hR : ∀ c ∈ B, (x0 + pp - c.2, σ * c.1 + s1 + y0) ∈ R) :
    ∀ c ∈ B, (σ * (H - m0 - y0 - s1) - c.1, pp + m1 + x0 - A2 - c.2) ∈ physPart w t := by
  intro c hc
  apply hin
  have e1 : σ * (σ * (H - m0 - y0 - s1) - c.1) + m0 = H - (σ * c.1 + s1 + y0) := by
    linear_combination (H - m0 - y0 - s1) * hσ
  have e2 : m1 - (pp + m1 + x0 - A2 - c.2) = A2 - (x0 + pp - c.2) := by ring
  rw [e1, e2]
  exact hsym _ (hRU (hR c hc))

/-- A translation that reads the source on its part, inside the part of the tile, places it
inside the part of the tile. -/
private theorem gridPlaced_shift {w u : Word} {t t' : TileType} {off aff : Site}
    {n b α β K : ℤ} (hα : Even α)
    (h : ∀ c ∈ physPart u t', physGrid w t (c.1 + n) (c.2 + b) =
      physGrid u t' c.1 c.2 + α * c.2 + β * c.1 + K)
    (hin : ∀ c ∈ physPart u t', (c.1 + n, c.2 + b) ∈ physPart w t)
    (hm : ((α + 2 * b - β - n, β + n) : Site) = off ∧ ((b, b - β) : Site) = aff) :
    GridPlaced w t u t' off aff := by
  refine ⟨⟨false, n, b, α, β, K⟩, physGrid u t', hα, Or.inl rfl, fun c hc => ⟨?_, ?_⟩, ?_⟩
  · simp only [Placement.cell, Bool.false_eq_true, ↓reduceIte]
    exact hin c hc
  · simp only [Placement.cell, Placement.grid, Bool.false_eq_true, ↓reduceIte, shiftGrid,
      add_sub_cancel_right]
    exact h c hc
  · simpa [Placement.Matches, Placement.vec, Placement.slope] using hm

/-- A reversal that reads the source on its part, inside the part of the tile, places it
inside the part of the tile. -/
private theorem gridPlaced_rev {w u : Word} {t t' : TileType} {off aff : Site}
    {n b α β K : ℤ} (hα : Even α)
    (h : ∀ c ∈ physPart u t', physGrid w t (n - c.1) (b - c.2) =
      physGrid u t' c.1 c.2 + α * c.2 + β * c.1 + K)
    (hin : ∀ c ∈ physPart u t', (n - c.1, b - c.2) ∈ physPart w t)
    (hm : ((2 * b + β - n + 1 - α, n - 1 - β) : Site) = off + physCentre u t' ∧
      ((-b, -(b + β)) : Site) = -aff - physSlope u t') :
    GridPlaced w t u t' off aff := by
  refine ⟨⟨true, n, b, α, β, K + α * b + β * n⟩, physGrid u t', hα, Or.inl rfl,
    fun c hc => ⟨?_, ?_⟩, ?_⟩
  · simp only [Placement.cell, ↓reduceIte]
    exact hin c hc
  · simp only [Placement.cell, Placement.grid, ↓reduceIte, reverseGrid, sub_sub_cancel]
    rw [h c hc]
    ring
  · simpa [Placement.Matches, Placement.vec, Placement.slope] using hm

/-! ### The part of the child of chart two -/

/-- The part of the child `Q` in chart two: `[-c, 2a + c] × [0, h]`. -/
private def partQ2 (D : RectData) : Set (ℤ × ℤ) :=
  {p | -D.c ≤ 2 * p.1 ∧ 2 * p.1 ≤ 2 * D.a + D.c ∧ 0 ≤ p.2 ∧ p.2 ≤ D.h}

/-- The part of the child `J` in chart two: `[0, 2a + c] × [0, a + c] ∪ [-c, 2a] × [a, h]`. -/
private def partJ2 (D : RectData) : Set (ℤ × ℤ) :=
  {p | (0 ≤ 2 * p.1 ∧ 2 * p.1 ≤ 2 * D.a + D.c ∧ 0 ≤ p.2 ∧ p.2 ≤ D.a + D.c) ∨
    (-D.c ≤ 2 * p.1 ∧ 2 * p.1 ≤ 2 * D.a ∧ D.a ≤ p.2 ∧ p.2 ≤ D.h)}

private theorem low_bounds {D : RectData} (hr : D.r = 2) (hz : 0 ≤ D.z) (hq : 0 ≤ D.q)
    {P : SlopeGrid.Piece} (hP : P ∈ D.lowerPieces) {p : ℤ × ℤ} (hp : p ∈ P.region) :
    0 ≤ 2 * p.1 ∧ 2 * p.1 ≤ 2 * D.a + D.c ∧ 0 ≤ p.2 ∧ p.2 ≤ D.a + D.c := by
  have ha : D.a = D.z + D.q := rfl
  have hc : D.c = D.g + 2 * ((D.N : ℤ) * D.a) := by simp only [RectData.c]; ring
  have hg : 0 ≤ D.g := by
    simp only [RectData.g]; split_ifs <;> omega
  have hNa : 0 ≤ (D.N : ℤ) * D.a := mul_nonneg (by positivity) (by omega)
  simp only [RectData.lowerPieces, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton] at hP
  rcases hP with (hF | ⟨k, hk, rfl⟩) | rfl
  · split_ifs at hF with hg0
    · simp at hF
    · simp only [List.mem_singleton] at hF
      subst hF
      simp only [RectData.pieceF, xyBox, hr, Set.mem_setOf_eq, Nat.cast_ofNat] at hp
      omega
  · have hka : (k : ℤ) * D.a ≤ D.N * D.a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_succ_iff.mp hk)) (by omega)
    have hk0 : 0 ≤ (k : ℤ) * D.a := mul_nonneg (by positivity) (by omega)
    simp only [RectData.pieceP, RectData.uP, xyBox, hr, Set.mem_setOf_eq, Nat.cast_ofNat] at hp
    constructor <;> [skip; constructor <;> [skip; constructor]] <;> nlinarith
  · simp only [RectData.pieceS, xyBox, hr, Set.mem_setOf_eq, Nat.cast_ofNat] at hp
    omega

private theorem c_nonneg {D : RectData} (hz : 0 ≤ D.z) (hq : 0 ≤ D.q) : 0 ≤ D.c := by
  have ha : D.a = D.z + D.q := rfl
  have hc : D.c = D.g + 2 * ((D.N : ℤ) * D.a) := by simp only [RectData.c]; ring
  have hg : 0 ≤ D.g := by
    simp only [RectData.g]; split_ifs <;> omega
  have hNa : 0 ≤ (D.N : ℤ) * D.a := mul_nonneg (by positivity) (by omega)
  omega

private theorem h_eq (D : RectData) : D.h = D.c + (D.eps + 1) * D.a := by
  simp only [RectData.h, RectData.c, RectData.t]
  push_cast
  ring

/-- The lower pieces lie in the part of the child `Q`, and it is closed under opposites. -/
private theorem partQ2_low {D : RectData} (hr : D.r = 2) (heps : D.eps = 0) (hz : 0 ≤ D.z)
    (hq : 0 ≤ D.q) :
    (∀ P ∈ D.lowerPieces, P.region ⊆ partQ2 D) ∧
      ∀ p ∈ partQ2 D, (D.a - p.1, D.h - p.2) ∈ partQ2 D := by
  have hh := h_eq D
  rw [heps] at hh
  have hc0 : 0 ≤ D.c := c_nonneg hz hq
  refine ⟨fun P hP p hp => ?_, fun p hp => ?_⟩
  · have := low_bounds hr hz hq hP hp
    simp only [partQ2, Set.mem_setOf_eq]
    push_cast at hh
    omega
  · simp only [partQ2, Set.mem_setOf_eq] at hp ⊢
    push_cast at hh
    omega

/-- The lower pieces lie in the part of the child `J`, and it is closed under opposites. -/
private theorem partJ2_low {D : RectData} (hr : D.r = 2) (heps : D.eps = 1) (hz : 0 ≤ D.z)
    (hq : 0 ≤ D.q) :
    (∀ P ∈ D.lowerPieces, P.region ⊆ partJ2 D) ∧
      ∀ p ∈ partJ2 D, (D.a - p.1, D.h - p.2) ∈ partJ2 D := by
  have hh := h_eq D
  rw [heps] at hh
  push_cast at hh
  refine ⟨fun P hP p hp => ?_, fun p hp => ?_⟩
  · have := low_bounds hr hz hq hP hp
    simp only [partJ2, Set.mem_setOf_eq]
    left
    exact this
  · simp only [partJ2, Set.mem_setOf_eq] at hp ⊢
    omega

/-! ### Standard sources -/

/-- The index box `[0, X] × [0, Y]`. -/
def Place.box (X Y : ℤ) : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ p.1 ≤ X ∧ 0 ≤ p.2 ∧ p.2 ≤ Y}

theorem Place.physGrid_P2 (u : Word) :
    physGrid u .P = stdGrid 1 (fracOdd u).num ((fracOdd u).den + (fracOdd u).num) := by
  rw [physGrid_eq_chartGrid]
  show chartGrid 1 (nativeP 1 (tileNums 1 u)) = _
  simp only [nativeP, stdGrid, stdProfile, tileNums_one_a, tileNums_one_wa]

theorem Place.physGrid_Q2 (u : Word) :
    physGrid u .Q = stdGrid 1 (fracEven u).num ((fracEven u).den + (fracEven u).num) := by
  rw [physGrid_eq_chartGrid]
  show chartGrid 1 (nativeQ 1 (tileNums 1 u)) = _
  simp only [nativeQ, stdGrid, stdProfile, tileNums_one_h, tileNums_one_wh]

theorem Place.physPart_P2 (u : Word) :
    physPart u .P = Place.box (2 * (fracOdd u).num) (fracOdd u).num := by
  ext p
  simp only [physPart, normPart, partRegionP, xyBox, lZero, lZeroP, tileNums_one_a, Place.box,
    Nat.cast_one, one_mul]
  split_ifs <;> simp only [Set.mem_setOf_eq] <;> omega

theorem Place.physPart_Q2 (u : Word) :
    physPart u .Q = Place.box (fracEven u).num (fracEven u).num := by
  ext p
  simp only [physPart, normPart, partRegionQ, xyBox, lZero, lZeroQ, tileNums_one_h, Place.box,
    Nat.cast_one, one_mul]
  split_ifs <;> simp only [Set.mem_setOf_eq] <;> omega

theorem Place.physCentre_Q2 (u : Word) :
    physCentre u .Q = ((fracEven u).num + 1, 2 * (fracEven u).num + (fracEven u).den - 1) := by
  simp only [physCentre, physD, physV, Construction.texV1Even, Construction.texV2]
  ext <;> simp <;> ring

theorem Place.physSlope_Q2 (u : Word) :
    physSlope u .Q = ((fracEven u).num, -(fracEven u).den) := by
  simp only [physSlope, physV, hZero, Construction.texV2]
  ext <;> simp <;> omega

theorem Place.even_rho2 (σ : ℤ) {X : ℤ} (h : Even X) : Even (Place.rho σ X) := by
  unfold Place.rho
  split_ifs
  · exact ⟨0, by ring⟩
  · exact h.neg

theorem Place.sq_of_sign2 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

/-! ### The rectangle rule in chart two -/

theorem Place.rule_opp2 {D : RectData} (hr : D.r = 2) (hRule : D.RectRule)
    {P : SlopeGrid.Piece} (hP : P ∈ D.lowerPieces) :
    ∀ p : ℤ × ℤ, (D.a - p.1, D.h - p.2) ∈ P.region →
      D.childGrid p.1 p.2 = P.val (D.a - p.1) (D.h - p.2) - 2 * D.ell * (D.a - p.1) -
        2 * D.b * (D.h - p.2) + (2 * D.a * D.ell + 1) := by
  have hix : D.ix (2 * D.a) = D.a := by
    simp only [RectData.ix, hr, Nat.cast_ofNat]; omega
  intro p hp
  have hmem : D.oppPiece P ∈ D.pieces := by
    simp only [RectData.pieces, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨P, hP, rfl⟩)
  have h := hRule _ hmem p (by simpa [RectData.oppPiece, RectData.oppPt, hix] using hp)
  rw [h]
  simp only [RectData.oppPiece, hix, hr, Nat.cast_ofNat]
  ring

private theorem val_F2 {D : RectData} (hr : D.r = 2) (hq : D.q ≠ 0 ∨ D.one = false)
    (p : ℤ × ℤ) :
    D.pieceF.val p.1 p.2 = stdGrid 2 D.g D.f (p.1 - 0) (p.2 - 0) + 0 * p.1 + 0 * p.2 + 0 := by
  have h0 : ¬ (D.q = 0 ∧ D.one = true) := by rcases hq with h | h <;> simp [h]
  simp [RectData.pieceF, RectData.adjF, h0, hr]

private theorem val_P2 {D : RectData} (hr : D.r = 2) {k : ℕ}
    (hq : k ≠ 0 ∨ D.q ≠ 0 ∨ D.one = true) {x0 : ℤ} (hx : D.ix (D.uP k) = x0)
    (p : ℤ × ℤ) :
    (D.pieceP k).val p.1 p.2 =
      stdGrid 2 D.a D.b (p.1 - x0) (p.2 - 0) + 0 * p.1 + (D.f + 2 * k * D.b) * p.2 + 0 := by
  have h0 : (if k = 0 then D.adjP p.1 p.2 else 0) = 0 := by
    rcases hq with h | h | h
    · simp [h]
    · simp [RectData.adjP, h]
    · simp [RectData.adjP, h]
  simp only [RectData.pieceP, hx, hr, h0]
  ring

private theorem val_S2 {D : RectData} (hr : D.r = 2) (p : ℤ × ℤ) :
    D.pieceS.val p.1 p.2 =
      stdGrid 2 D.c D.d (p.1 - D.a) (p.2 - D.a) + 2 * D.b * p.1 + 2 * D.b * p.2 +
        (-(2 * D.b * D.a) - 1) := by
  have hix : D.ix (2 * D.a) = D.a := by
    simp only [RectData.ix, hr, Nat.cast_ofNat]; omega
  simp only [RectData.pieceS, hix, hr, Nat.cast_ofNat]
  ring

theorem Place.reg_F2 {D : RectData} (hr : D.r = 2) {σ g' : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hg : D.g = 2 * g') :
    ∀ c ∈ Place.box (2 * g') g', (0 + g' - c.2, σ * c.1 + Place.sOff σ (2 * g') + 0) ∈
      D.pieceF.region := by
  intro c hc
  simp only [Place.box, Set.mem_setOf_eq] at hc
  simp only [RectData.pieceF, xyBox, hr, hg, Nat.cast_ofNat, Set.mem_setOf_eq, Place.sOff]
  rcases hσ with rfl | rfl <;> simp <;> omega

theorem Place.reg_P2 {D : RectData} (hr : D.r = 2) {σ x0 : ℤ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (hx : 2 * x0 = D.uP k) :
    ∀ c ∈ Place.box D.a D.a, (x0 + D.a - c.2, σ * c.1 + Place.sOff σ (1 * D.a) + 0) ∈
      (D.pieceP k).region := by
  intro c hc
  simp only [Place.box, Set.mem_setOf_eq] at hc
  simp only [RectData.pieceP, xyBox, hr, Nat.cast_ofNat, Set.mem_setOf_eq, Place.sOff]
  rcases hσ with rfl | rfl <;> simp <;> omega

private theorem reg_S2 {D : RectData} (hr : D.r = 2) {σ c' : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hc : D.c = 2 * c') :
    ∀ c ∈ Place.box (2 * c') c', (D.a + c' - c.2, σ * c.1 + Place.sOff σ (2 * c') + D.a) ∈
      D.pieceS.region := by
  intro c hc'
  simp only [Place.box, Set.mem_setOf_eq] at hc'
  simp only [RectData.pieceS, xyBox, hr, hc, Nat.cast_ofNat, Set.mem_setOf_eq, Place.sOff]
  rcases hσ with rfl | rfl <;> simp <;> omega

/-! ### The six standard pieces of chart two -/

/-- `F_*`: the odd source of size `g / 2`, turned, placed by a translation. -/
private theorem placed2_F {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m1 m0 κ1 κ0 K0 W : ℤ} (hr : D.r = 2) (hRule : D.RectRule) (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J I, physGrid w t J I = D.childGrid (m1 - I) (σ * J + m0) + κ1 * J + κ0 * I + K0)
    (hκ : Even κ0) (hP : Place.PartIn D w t σ m1 m0) {g' : ℤ}
    (hq : D.q ≠ 0 ∨ D.one = false) (hg0 : D.g ≠ 0)
    (hg : D.g = 2 * g') (hg' : g' ≠ 0)
    (hsrc : physGrid u .P = stdGrid 1 g' W) (hpart : physPart u .P = Place.box (2 * g') g')
    (hf : -D.f = σ * W)
    (hm : ((Place.rho σ (2 * W) - 0 + κ0) + 2 * (m1 - 0 - g') - (σ * (D.f + 0) + κ1) -
          σ * (Place.sOff σ (2 * g') + 0 - m0),
        (σ * (D.f + 0) + κ1) + σ * (Place.sOff σ (2 * g') + 0 - m0)) = off ∧
      ((m1 - 0 - g', (m1 - 0 - g') - (σ * (D.f + 0) + κ1)) : Site) = aff) :
    GridPlaced w t u .P off aff := by
  obtain ⟨U, hUl, hUs, hin⟩ := hP
  refine gridPlaced_shift (K := ?K)
    (((Place.even_rho2 σ (even_two_mul W)).sub (⟨0, rfl⟩ : Even (0 : ℤ))).add hκ)
    ?h ?hin hm
  case hin =>
    intro c hc
    rw [hpart] at hc
    exact Place.in_low (Place.sq_of_sign2 hσ) hin (hUl _ (Place.mem_F hg0))
      (Place.reg_F2 hr hσ hg) c hc
  case h =>
  intro c hc
  rw [hpart] at hc
  exact Place.direct2 (G := physGrid w t) (S := physGrid u .P) (Place.sq_of_sign2 hσ) hG
    (Place.rule_low hRule (Place.mem_F hg0)) (fun p _ => val_F2 hr hq p)
    (fun j i => by rw [hg]; exact Place.swap_std_P hg' j i)
    (fun c _ => by rw [hf, hsrc]; exact Place.std_side' hσ hg' (dvd_mul_right 2 W) c)
    (Place.reg_F2 hr hσ hg) c hc

/-- The opposite of `F_*`, placed by a reversal. -/
private theorem placed2_Fo {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m1 m0 κ1 κ0 K0 W : ℤ} (hr : D.r = 2) (hRule : D.RectRule) (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J I, physGrid w t J I = D.childGrid (m1 - I) (σ * J + m0) + κ1 * J + κ0 * I + K0)
    (hκ : Even κ0) (hP : Place.PartIn D w t σ m1 m0) {g' : ℤ}
    (hq : D.q ≠ 0 ∨ D.one = false) (hg0 : D.g ≠ 0)
    (hg : D.g = 2 * g') (hg' : g' ≠ 0)
    (hsrc : physGrid u .P = stdGrid 1 g' W) (hpart : physPart u .P = Place.box (2 * g') g')
    (hf : -D.f = σ * W)
    (hm : (2 * (g' + m1 + 0 - D.a) + (σ * (D.f + (0 - 2 * D.b)) - κ1) -
          σ * (D.h - m0 - 0 - Place.sOff σ (2 * g')) + 1 -
          (Place.rho σ (2 * W) - (0 - 2 * D.ell) - κ0),
        σ * (D.h - m0 - 0 - Place.sOff σ (2 * g')) - 1 - (σ * (D.f + (0 - 2 * D.b)) - κ1)) =
          off + physCentre u .P ∧
      ((-(g' + m1 + 0 - D.a), -((g' + m1 + 0 - D.a) + (σ * (D.f + (0 - 2 * D.b)) - κ1))) :
        Site) = -aff - physSlope u .P) :
    GridPlaced w t u .P off aff := by
  obtain ⟨U, hUl, hUs, hin⟩ := hP
  refine gridPlaced_rev (K := ?K)
    (((Place.even_rho2 σ (even_two_mul W)).sub
      (Even.sub (⟨0, rfl⟩ : Even (0 : ℤ)) (even_two_mul D.ell))).sub hκ) ?h ?hin hm
  case hin =>
    intro c hc
    rw [hpart] at hc
    exact Place.in_opp (Place.sq_of_sign2 hσ) hin (hUl _ (Place.mem_F hg0)) hUs
      (Place.reg_F2 hr hσ hg) c hc
  case h =>
  intro c hc
  rw [hpart] at hc
  exact Place.opp2 (G := physGrid w t) (S := physGrid u .P) (Place.sq_of_sign2 hσ) hG
    (Place.rule_opp2 hr hRule (Place.mem_F hg0)) (fun p _ => val_F2 hr hq p)
    (fun j i => by rw [hg]; exact Place.swap_std_P hg' j i)
    (fun c _ => by rw [hf, hsrc]; exact Place.std_side' hσ hg' (dvd_mul_right 2 W) c)
    (Place.reg_F2 hr hσ hg) c hc

/-- `P_k`: the even source of size `a`, turned, placed by a translation. -/
private theorem placed2_P {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m1 m0 κ1 κ0 K0 W : ℤ} (hr : D.r = 2) (hRule : D.RectRule) (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J I, physGrid w t J I = D.childGrid (m1 - I) (σ * J + m0) + κ1 * J + κ0 * I + K0)
    (hκ : Even κ0) (hP : Place.PartIn D w t σ m1 m0) {x0 : ℤ} {k : ℕ}
    (hq : k ≠ 0 ∨ D.q ≠ 0 ∨ D.one = true) (hk : k ≤ D.N)
    (hx : 2 * x0 = D.uP k) (hx' : D.ix (D.uP k) = x0) (ha : D.a ≠ 0)
    (hsrc : physGrid u .Q = stdGrid 1 D.a W) (hpart : physPart u .Q = Place.box D.a D.a)
    (hb : -2 * D.b = σ * W) (hW : Even W)
    (hm : ((Place.rho σ (1 * W) - 0 + κ0) + 2 * (m1 - x0 - D.a) -
          (σ * (2 * D.b + (D.f + 2 * k * D.b)) + κ1) - σ * (Place.sOff σ (1 * D.a) + 0 - m0),
        (σ * (2 * D.b + (D.f + 2 * k * D.b)) + κ1) + σ * (Place.sOff σ (1 * D.a) + 0 - m0)) = off ∧
      ((m1 - x0 - D.a, (m1 - x0 - D.a) - (σ * (2 * D.b + (D.f + 2 * k * D.b)) + κ1)) : Site) =
        aff) :
    GridPlaced w t u .Q off aff := by
  obtain ⟨U, hUl, hUs, hin⟩ := hP
  refine gridPlaced_shift (K := ?K)
    (((Place.even_rho2 σ (by simpa using hW)).sub (⟨0, rfl⟩ : Even (0 : ℤ))).add hκ) ?h ?hin hm
  case hin =>
    intro c hc
    rw [hpart] at hc
    exact Place.in_low (Place.sq_of_sign2 hσ) hin (hUl _ (Place.mem_P hk))
      (Place.reg_P2 hr hσ k hx) c hc
  case h =>
  intro c hc
  rw [hpart] at hc
  exact Place.direct2 (G := physGrid w t) (S := physGrid u .Q) (Place.sq_of_sign2 hσ) hG
    (Place.rule_low hRule (Place.mem_P hk)) (fun p _ => val_P2 hr hq hx' p)
    (fun j i => Place.swap_std_Q ha j i)
    (fun c _ => by rw [hb, hsrc]; exact Place.std_side' hσ ha (by simpa using hW.two_dvd) c)
    (Place.reg_P2 hr hσ k hx) c hc

/-- The opposite of `P_k`, placed by a reversal. -/
private theorem placed2_Po {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m1 m0 κ1 κ0 K0 W : ℤ} (hr : D.r = 2) (hRule : D.RectRule) (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J I, physGrid w t J I = D.childGrid (m1 - I) (σ * J + m0) + κ1 * J + κ0 * I + K0)
    (hκ : Even κ0) (hP : Place.PartIn D w t σ m1 m0) {x0 : ℤ} {k : ℕ}
    (hq : k ≠ 0 ∨ D.q ≠ 0 ∨ D.one = true) (hk : k ≤ D.N)
    (hx : 2 * x0 = D.uP k) (hx' : D.ix (D.uP k) = x0) (ha : D.a ≠ 0)
    (hsrc : physGrid u .Q = stdGrid 1 D.a W) (hpart : physPart u .Q = Place.box D.a D.a)
    (hb : -2 * D.b = σ * W) (hW : Even W)
    (hm : (2 * (D.a + m1 + x0 - D.a) + (σ * (2 * D.b + ((D.f + 2 * k * D.b) - 2 * D.b)) - κ1) -
          σ * (D.h - m0 - 0 - Place.sOff σ (1 * D.a)) + 1 -
          (Place.rho σ (1 * W) - (0 - 2 * D.ell) - κ0),
        σ * (D.h - m0 - 0 - Place.sOff σ (1 * D.a)) - 1 -
          (σ * (2 * D.b + ((D.f + 2 * k * D.b) - 2 * D.b)) - κ1)) = off + physCentre u .Q ∧
      ((-(D.a + m1 + x0 - D.a), -((D.a + m1 + x0 - D.a) +
        (σ * (2 * D.b + ((D.f + 2 * k * D.b) - 2 * D.b)) - κ1))) : Site) =
          -aff - physSlope u .Q) :
    GridPlaced w t u .Q off aff := by
  obtain ⟨U, hUl, hUs, hin⟩ := hP
  refine gridPlaced_rev (K := ?K)
    (((Place.even_rho2 σ (by simpa using hW)).sub
      (Even.sub (⟨0, rfl⟩ : Even (0 : ℤ)) (even_two_mul D.ell))).sub hκ) ?h ?hin hm
  case hin =>
    intro c hc
    rw [hpart] at hc
    exact Place.in_opp (Place.sq_of_sign2 hσ) hin (hUl _ (Place.mem_P hk)) hUs
      (Place.reg_P2 hr hσ k hx) c hc
  case h =>
  intro c hc
  rw [hpart] at hc
  exact Place.opp2 (G := physGrid w t) (S := physGrid u .Q) (Place.sq_of_sign2 hσ) hG
    (Place.rule_opp2 hr hRule (Place.mem_P hk)) (fun p _ => val_P2 hr hq hx' p)
    (fun j i => Place.swap_std_Q ha j i)
    (fun c _ => by rw [hb, hsrc]; exact Place.std_side' hσ ha (by simpa using hW.two_dvd) c)
    (Place.reg_P2 hr hσ k hx) c hc

/-- `S_*`: the odd source of size `c / 2`, turned, placed by a translation. -/
private theorem placed2_S {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m1 m0 κ1 κ0 K0 W : ℤ} (hr : D.r = 2) (hRule : D.RectRule) (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J I, physGrid w t J I = D.childGrid (m1 - I) (σ * J + m0) + κ1 * J + κ0 * I + K0)
    (hκ : Even κ0) (hP : Place.PartIn D w t σ m1 m0) {c' : ℤ} (hc : D.c = 2 * c')
    (hc' : c' ≠ 0)
    (hsrc : physGrid u .P = stdGrid 1 c' W) (hpart : physPart u .P = Place.box (2 * c') c')
    (hd : -D.d = σ * W)
    (hm : ((Place.rho σ (2 * W) - 2 * D.b + κ0) + 2 * (m1 - D.a - c') -
          (σ * (D.d + 2 * D.b) + κ1) - σ * (Place.sOff σ (2 * c') + D.a - m0),
        (σ * (D.d + 2 * D.b) + κ1) + σ * (Place.sOff σ (2 * c') + D.a - m0)) = off ∧
      ((m1 - D.a - c', (m1 - D.a - c') - (σ * (D.d + 2 * D.b) + κ1)) : Site) = aff) :
    GridPlaced w t u .P off aff := by
  obtain ⟨U, hUl, hUs, hin⟩ := hP
  refine gridPlaced_shift (K := ?K)
    (((Place.even_rho2 σ (even_two_mul W)).sub (even_two_mul D.b)).add hκ) ?h ?hin hm
  case hin =>
    intro c hc''
    rw [hpart] at hc''
    exact Place.in_low (Place.sq_of_sign2 hσ) hin (hUl _ Place.mem_S)
      (reg_S2 hr hσ hc) c hc''
  case h =>
  intro c hc''
  rw [hpart] at hc''
  exact Place.direct2 (G := physGrid w t) (S := physGrid u .P) (Place.sq_of_sign2 hσ) hG
    (Place.rule_low hRule Place.mem_S) (fun p _ => val_S2 hr p)
    (fun j i => by rw [hc]; exact Place.swap_std_P hc' j i)
    (fun c _ => by rw [hd, hsrc]; exact Place.std_side' hσ hc' (dvd_mul_right 2 W) c)
    (reg_S2 hr hσ hc) c hc''

/-- The opposite of `S_*`, placed by a reversal. -/
private theorem placed2_So {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m1 m0 κ1 κ0 K0 W : ℤ} (hr : D.r = 2) (hRule : D.RectRule) (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J I, physGrid w t J I = D.childGrid (m1 - I) (σ * J + m0) + κ1 * J + κ0 * I + K0)
    (hκ : Even κ0) (hP : Place.PartIn D w t σ m1 m0) {c' : ℤ} (hc : D.c = 2 * c')
    (hc' : c' ≠ 0)
    (hsrc : physGrid u .P = stdGrid 1 c' W) (hpart : physPart u .P = Place.box (2 * c') c')
    (hd : -D.d = σ * W)
    (hm : (2 * (c' + m1 + D.a - D.a) + (σ * (D.d + (2 * D.b - 2 * D.b)) - κ1) -
          σ * (D.h - m0 - D.a - Place.sOff σ (2 * c')) + 1 -
          (Place.rho σ (2 * W) - (2 * D.b - 2 * D.ell) - κ0),
        σ * (D.h - m0 - D.a - Place.sOff σ (2 * c')) - 1 -
          (σ * (D.d + (2 * D.b - 2 * D.b)) - κ1)) = off + physCentre u .P ∧
      ((-(c' + m1 + D.a - D.a), -((c' + m1 + D.a - D.a) +
        (σ * (D.d + (2 * D.b - 2 * D.b)) - κ1))) : Site) = -aff - physSlope u .P) :
    GridPlaced w t u .P off aff := by
  obtain ⟨U, hUl, hUs, hin⟩ := hP
  refine gridPlaced_rev (K := ?K)
    (((Place.even_rho2 σ (even_two_mul W)).sub
      ((even_two_mul D.b).sub (even_two_mul D.ell))).sub hκ)
    ?h ?hin hm
  case hin =>
    intro c hc''
    rw [hpart] at hc''
    exact Place.in_opp (Place.sq_of_sign2 hσ) hin (hUl _ Place.mem_S) hUs
      (reg_S2 hr hσ hc) c hc''
  case h =>
  intro c hc''
  rw [hpart] at hc''
  exact Place.opp2 (G := physGrid w t) (S := physGrid u .P) (Place.sq_of_sign2 hσ) hG
    (Place.rule_opp2 hr hRule Place.mem_S) (fun p _ => val_S2 hr p)
    (fun j i => by rw [hc]; exact Place.swap_std_P hc' j i)
    (fun c _ => by rw [hd, hsrc]; exact Place.std_side' hσ hc' (dvd_mul_right 2 W) c)
    (reg_S2 hr hσ hc) c hc''

/-! ### The words `v δ̃ 2^N` -/

theorem Place.pw_zero (v : Word) (one : Bool) : Place.pw v one 0 = v ++ [Place.dt one] := by
  simp [Place.pw]

private theorem pw_succ (v : Word) (one : Bool) (M : ℕ) :
    Place.pw v one (M + 1) = Place.pw v one M ++ [Digit.two] := by
  simp [Place.pw, List.replicate_succ', List.append_assoc]

theorem Place.dropLast_pw_succ (v : Word) (one : Bool) (M : ℕ) :
    (Place.pw v one (M + 1)).dropLast = Place.pw v one M := by
  rw [pw_succ, List.dropLast_concat]

theorem Place.getLast_pw_zero (v : Word) (one : Bool) :
    (Place.pw v one 0).getLast? = some (Place.dt one) := by
  rw [Place.pw_zero, List.getLast?_concat]

theorem Place.getLast_pw_succ (v : Word) (one : Bool) (M : ℕ) :
    (Place.pw v one (M + 1)).getLast? = some Digit.two := by
  rw [pw_succ, List.getLast?_concat]

theorem Place.regsAt_dt (v : Word) (one : Bool) :
    regsAt (v ++ [Place.dt one]) = (if one then some v else (regsAt v).1, some v) := by
  rw [JointRot.regsAt_append_singleton]
  cases one <;> rfl

theorem Place.regsAt_pw_snd (v : Word) (one : Bool) (N : ℕ) :
    (regsAt (Place.pw v one N)).2 = some v := by
  induction N with
  | zero => rw [Place.pw_zero, Place.regsAt_dt]
  | succ M ih =>
    rw [pw_succ, JointRot.regsAt_append_singleton]
    simpa [SurgicalWeak.regStep] using ih

theorem Place.regsAt_pw_fst_zero (v : Word) (one : Bool) :
    (regsAt (Place.pw v one 0)).1 = (regsAt (v ++ [Place.dt one])).1 := by rw [Place.pw_zero]

theorem Place.regsAt_pw_fst_succ (v : Word) (one : Bool) (M : ℕ) :
    (regsAt (Place.pw v one (M + 1))).1 = some (Place.pw v one M) := by
  rw [pw_succ, JointRot.regsAt_append_singleton]
  rfl

theorem Place.trailing_pw (v : Word) (one : Bool) (M : ℕ) :
    trailingCount Digit.two (Place.pw v one M) = M := by
  induction M with
  | zero => rw [Place.pw_zero, JointRot.trailingCount_snoc]; cases one <;> rfl
  | succ M ih => rw [pw_succ, JointRot.trailingCount_snoc, if_pos rfl, ih]

theorem Place.strip_pw (v : Word) (one : Bool) (M : ℕ) :
    stripTrailing Digit.two (Place.pw v one M) = v ++ [Place.dt one] := by
  induction M with
  | zero => rw [Place.pw_zero, JointRot.stripTrailing_snoc]; cases one <;> rfl
  | succ M ih => rw [pw_succ, JointRot.stripTrailing_snoc, if_pos rfl, ih]

theorem Place.w1Odd_pw_succ (v : Word) (one : Bool) (M : ℕ) :
    W1Odd (Place.pw v one (M + 1)) = W1Odd (Place.pw v one M) := by
  rw [pw_succ, W1Odd, W1Odd, JointRot.phase_snoc_two]

theorem Place.parentsAt_dt (v : Word) (one : Bool) :
    parentsAt (v ++ [Place.dt one]) = (parentsAt v).step (Place.dt one) :=
  parentsAt_append_singleton v (Place.dt one)

/-- The parents of `v δ̃ 2^N`: the odd parent gains `N` times the even parent. -/
theorem Place.parentsAt_pw (v : Word) (one : Bool) (N : ℕ) :
    parentsAt (Place.pw v one N) =
      ⟨⟨(parentsAt (v ++ [Place.dt one])).odd.num + N * (parentsAt (v ++ [Place.dt one])).even.num,
        (parentsAt (v ++ [Place.dt one])).odd.den + N * (parentsAt (v ++ [Place.dt one])).even.den⟩,
        (parentsAt (v ++ [Place.dt one])).even⟩ := by
  induction N with
  | zero => rw [Place.pw_zero]; simp
  | succ M ih =>
    rw [pw_succ, parentsAt_append_singleton, ih]
    simp only [Parents.step, Parents.current, Parents.combine, Nat.cast_add, Nat.cast_one]
    congr 2 <;> ring

/-- The numbers of chart two at `(swapW v) δ 3^N` in the parents of `v`: `m₂` is half the
slope of the even parent. -/
theorem Place.facts2 (v : Word) (one : Bool) (N eps : ℕ) :
    ∃ m2 : ℤ, (parentsAt v).even.den = 2 * m2 - (parentsAt v).even.num ∧
      (rectData 2 (swapW v) one N eps).z = (parentsAt v).even.num ∧
      (rectData 2 (swapW v) one N eps).q = 2 * (parentsAt v).odd.num ∧
      (rectData 2 (swapW v) one N eps).γ = -(chartSign (Place.pw v one N) * m2) ∧
      (rectData 2 (swapW v) one N eps).φ =
        -(chartSign (Place.pw v one N) * ((parentsAt v).odd.den + (parentsAt v).odd.num)) := by
  have hv := parentsAt_valid v
  have hpe : ((parentsAt v).even.num + (parentsAt v).even.den) % 2 = 0 := hv.even_parity
  have hs : chartSign (donorWord (swapW v) one N) = chartSign (Place.pw v one N) := by
    rw [← Place.swapW_pw, chartSign_swapW]
  refine ⟨((parentsAt v).even.den + (parentsAt v).even.num) / 2, by omega, ?_, ?_, ?_, ?_⟩
  · rw [rectData_z, Standard.parentsAt_swapW]
    simp only [Parents.rotate, Fraction.rotate_of_even hv.even_parity, chartOf_two]
    simp only [Chart.size, Chart.two]
    omega
  · rw [rectData_q, Standard.parentsAt_swapW]
    simp only [Parents.rotate, Fraction.rotate_of_odd hv.odd_parity, chartOf_two]
    simp only [Chart.size, Chart.two]
    omega
  · rw [rectData_γ, hs, Standard.parentsAt_swapW]
    simp only [Parents.rotate, Fraction.rotate_of_even hv.even_parity, chartOf_two]
    simp only [Chart.second, Chart.two]
    ring_nf
  · rw [rectData_φ, hs, Standard.parentsAt_swapW]
    simp only [Parents.rotate, Fraction.rotate_of_odd hv.odd_parity, chartOf_two]
    simp only [Chart.second, Chart.two]
    ring

/-! ### The pieces at `v δ̃ 2^N` -/

/-- The rectangle rule of chart two at the turn of a nonbase physical word. -/
theorem Place.rule2 {v : Word} {one : Bool} {N : ℕ} (hw : Physical (Place.pw v one N))
    (hb : ¬ Standard.IsBase (Place.pw v one N)) (eps : ℕ) (heps : eps ≤ 1) :
    (rectData 2 (swapW v) one N eps).RectRule := by
  have hc : IsChartWord 1 (Place.pw v one N) := (isChartWord_one_iff _).2 hw
  have hb' : ¬ Standard.IsBase (swapW (Place.pw v one N)) := by rwa [isBase_swapW]
  exact (rectangleInduction _ hc).2.1 hb' (swapW v) one N (Place.swapW_pw v one N) eps heps

theorem Place.sign2 (v : Word) (one : Bool) (N : ℕ) :
    chartSign (Place.pw v one N) = 1 ∨ chartSign (Place.pw v one N) = -1 := chartSign_eq_one_or _

theorem Place.a2_eq (v : Word) (one : Bool) (N eps : ℕ) :
    (rectData 2 (swapW v) one N eps).a = (fracEven v).num ∧
      -2 * (rectData 2 (swapW v) one N eps).b =
        chartSign (Place.pw v one N) * ((fracEven v).den + (fracEven v).num) := by
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v one N eps
  simp only [RectData.a, RectData.b, hz, hq, hγ, hφ, fracEven, Parents.current, Parents.combine]
  constructor
  · ring
  · rw [hd]; ring

theorem Place.g2_eq (v : Word) (one : Bool) (N eps : ℕ) :
    (rectData 2 (swapW v) one N eps).g = 2 * (parentsAt (v ++ [Place.dt one])).odd.num ∧
      -(rectData 2 (swapW v) one N eps).f = chartSign (Place.pw v one N) *
        ((parentsAt (v ++ [Place.dt one])).odd.den +
          (parentsAt (v ++ [Place.dt one])).odd.num) := by
  obtain ⟨m2, hd, hz, hq, hγ, hφ⟩ := Place.facts2 v one N eps
  rw [Place.parentsAt_dt]
  cases one <;>
    simp only [RectData.g, RectData.f, RectData.a, rectData_one, hz, hq, hγ, hφ, Place.dt,
      Parents.step, Parents.current, Parents.combine, Bool.false_eq_true, ↓reduceIte] <;>
    constructor
  all_goals first | trivial | ring1 | (rw [hd]; ring1)

theorem Place.c2_eq (v : Word) (one : Bool) (N eps : ℕ) :
    (rectData 2 (swapW v) one N eps).c = 2 * (parentsAt (Place.pw v one N)).odd.num ∧
      -(rectData 2 (swapW v) one N eps).d = chartSign (Place.pw v one N) *
        ((parentsAt (Place.pw v one N)).odd.den + (parentsAt (Place.pw v one N)).odd.num) := by
  obtain ⟨hg, hf⟩ := Place.g2_eq v one N eps
  obtain ⟨ha, hb⟩ := Place.a2_eq v one N eps
  have hEv : (parentsAt (v ++ [Place.dt one])).even = (parentsAt v).current .even := by
    rw [Place.parentsAt_dt]; cases one <;> rfl
  rw [Place.parentsAt_pw, hEv]
  simp only [RectData.c, RectData.d, rectData_N, hg, ha, fracEven] at *
  constructor
  · ring
  · linear_combination hf + (N : ℤ) * hb

/-- The index of `c` in chart two. -/
theorem Place.ix_c (v : Word) (one : Bool) (N eps : ℕ) :
    (rectData 2 (swapW v) one N eps).ix (rectData 2 (swapW v) one N eps).c =
      (parentsAt (Place.pw v one N)).odd.num := by
  rw [(Place.c2_eq v one N eps).1, RectData.ix, rectData_r]
  push_cast
  omega

theorem Place.even_W2 (x : Word) : Even ((fracEven x).den + (fracEven x).num) :=
  Int.even_iff.mpr (by have := fracEven_parity x; omega)

theorem Place.num_pos_of_reg {x u : Word} (h : (regsAt x).1 = some u) :
    0 < (parentsAt x).odd.num := by
  rw [← (JointRot.parents_of_regs x).1 u h]
  exact frac_num_pos u .P

/-- `F_*` at `v δ̃ 2^N`, with source the odd register of `v δ̃`. -/
theorem Place.w2F {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m1 m0 κ1 κ0 K0 : ℤ}
    (hw : Physical (Place.pw v one N)) (hb : ¬ Standard.IsBase (Place.pw v one N)) (heps : eps ≤ 1)
    (hG : ∀ J I, physGrid (Place.pw v one N) t J I =
      (rectData 2 (swapW v) one N eps).childGrid (m1 - I)
        (chartSign (Place.pw v one N) * J + m0) + κ1 * J + κ0 * I + K0) (hκ : Even κ0)
    (hP : Place.PartIn (rectData 2 (swapW v) one N eps) (Place.pw v one N) t
      (chartSign (Place.pw v one N)) m1 m0)
    {u : Word} (hu : (regsAt (v ++ [Place.dt one])).1 = some u)
    (hq : (parentsAt v).odd.num ≠ 0 ∨ one = false) {off aff : Site}
    (hm : let D := rectData 2 (swapW v) one N eps
      let σ := chartSign (Place.pw v one N)
      let F := (parentsAt (v ++ [Place.dt one])).odd
      ((Place.rho σ (2 * (F.den + F.num)) - 0 + κ0) + 2 * (m1 - 0 - F.num) - (σ * (D.f + 0) + κ1) -
          σ * (Place.sOff σ (2 * F.num) + 0 - m0),
        (σ * (D.f + 0) + κ1) + σ * (Place.sOff σ (2 * F.num) + 0 - m0)) = off ∧
      ((m1 - 0 - F.num, (m1 - 0 - F.num) - (σ * (D.f + 0) + κ1)) : Site) = aff) :
    GridPlaced (Place.pw v one N) t u .P off aff := by
  obtain ⟨hg, hf⟩ := Place.g2_eq v one N eps
  obtain ⟨m2, -, -, hq2, -, -⟩ := Place.facts2 v one N eps
  have hF : fracOdd u = (parentsAt (v ++ [Place.dt one])).odd := (JointRot.parents_of_regs _).1 u hu
  have hpos := Place.num_pos_of_reg hu
  exact placed2_F rfl (Place.rule2 hw hb eps heps) (Place.sign2 v one N) hG hκ hP
    (by rw [hq2, rectData_one]; rcases hq with h | h; · left; omega
        · right; exact h)
    (by omega) hg hpos.ne' (by rw [Place.physGrid_P2, hF]) (by rw [Place.physPart_P2, hF]) hf hm

/-- The opposite of `F_*` at `v δ̃ 2^N`. -/
theorem Place.w2Fo {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m1 m0 κ1 κ0 K0 : ℤ}
    (hw : Physical (Place.pw v one N)) (hb : ¬ Standard.IsBase (Place.pw v one N)) (heps : eps ≤ 1)
    (hG : ∀ J I, physGrid (Place.pw v one N) t J I =
      (rectData 2 (swapW v) one N eps).childGrid (m1 - I)
        (chartSign (Place.pw v one N) * J + m0) + κ1 * J + κ0 * I + K0) (hκ : Even κ0)
    (hP : Place.PartIn (rectData 2 (swapW v) one N eps) (Place.pw v one N) t
      (chartSign (Place.pw v one N)) m1 m0)
    {u : Word} (hu : (regsAt (v ++ [Place.dt one])).1 = some u)
    (hq : (parentsAt v).odd.num ≠ 0 ∨ one = false) {off aff : Site}
    (hm : let D := rectData 2 (swapW v) one N eps
      let σ := chartSign (Place.pw v one N)
      let F := (parentsAt (v ++ [Place.dt one])).odd
      (2 * (F.num + m1 + 0 - D.a) + (σ * (D.f + (0 - 2 * D.b)) - κ1) -
          σ * (D.h - m0 - 0 - Place.sOff σ (2 * F.num)) + 1 -
          (Place.rho σ (2 * (F.den + F.num)) - (0 - 2 * D.ell) - κ0),
        σ * (D.h - m0 - 0 - Place.sOff σ (2 * F.num)) - 1 - (σ * (D.f + (0 - 2 * D.b)) - κ1)) =
          off + (F.den + F.num + 1, 3 * F.num + F.den - 1) ∧
      ((-(F.num + m1 + 0 - D.a), -((F.num + m1 + 0 - D.a) + (σ * (D.f + (0 - 2 * D.b)) - κ1))) :
        Site) = -aff - (F.num, -F.den)) :
    GridPlaced (Place.pw v one N) t u .P off aff := by
  obtain ⟨hg, hf⟩ := Place.g2_eq v one N eps
  obtain ⟨m2, -, -, hq2, -, -⟩ := Place.facts2 v one N eps
  have hF : fracOdd u = (parentsAt (v ++ [Place.dt one])).odd := (JointRot.parents_of_regs _).1 u hu
  have hpos := Place.num_pos_of_reg hu
  refine placed2_Fo rfl (Place.rule2 hw hb eps heps) (Place.sign2 v one N) hG hκ hP
    (by rw [hq2, rectData_one]; rcases hq with h | h; · left; omega
        · right; exact h)
    (by omega) hg hpos.ne' (by rw [Place.physGrid_P2, hF]) (by rw [Place.physPart_P2, hF]) hf ?_
  rw [Place.physCentre_P, Place.physSlope_P, hF]
  exact hm

theorem Place.ix_uP2 {v : Word} {one : Bool} {N eps : ℕ} (k : ℕ) :
    2 * ((parentsAt (v ++ [Place.dt one])).odd.num + k * (rectData 2 (swapW v) one N eps).a) =
        (rectData 2 (swapW v) one N eps).uP k ∧
      (rectData 2 (swapW v) one N eps).ix ((rectData 2 (swapW v) one N eps).uP k) =
        (parentsAt (v ++ [Place.dt one])).odd.num + k * (rectData 2 (swapW v) one N eps).a := by
  have h1 : 2 * ((parentsAt (v ++ [Place.dt one])).odd.num +
      k * (rectData 2 (swapW v) one N eps).a) =
      (rectData 2 (swapW v) one N eps).uP k := by
    rw [RectData.uP, (Place.g2_eq v one N eps).1]; ring
  refine ⟨h1, ?_⟩
  rw [← h1, RectData.ix, rectData_r]
  push_cast
  omega

/-- `P_k` at `v δ̃ 2^N`, with source the even standard of `v`. -/
theorem Place.w2P {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m1 m0 κ1 κ0 K0 : ℤ}
    (hw : Physical (Place.pw v one N)) (hb : ¬ Standard.IsBase (Place.pw v one N)) (heps : eps ≤ 1)
    (hG : ∀ J I, physGrid (Place.pw v one N) t J I =
      (rectData 2 (swapW v) one N eps).childGrid (m1 - I)
        (chartSign (Place.pw v one N) * J + m0) + κ1 * J + κ0 * I + K0) (hκ : Even κ0)
    (hP : Place.PartIn (rectData 2 (swapW v) one N eps) (Place.pw v one N) t
      (chartSign (Place.pw v one N)) m1 m0)
    {k : ℕ} (hq : k ≠ 0 ∨ (parentsAt v).odd.num ≠ 0 ∨ one = true) (hk : k ≤ N) {off aff : Site}
    (hm : let D := rectData 2 (swapW v) one N eps
      let σ := chartSign (Place.pw v one N)
      let E := fracEven v
      let x0 := (parentsAt (v ++ [Place.dt one])).odd.num + k * D.a
      ((Place.rho σ (1 * (E.den + E.num)) - 0 + κ0) + 2 * (m1 - x0 - D.a) -
          (σ * (2 * D.b + (D.f + 2 * k * D.b)) + κ1) - σ * (Place.sOff σ (1 * D.a) + 0 - m0),
        (σ * (2 * D.b + (D.f + 2 * k * D.b)) + κ1) + σ * (Place.sOff σ (1 * D.a) + 0 - m0)) = off ∧
      ((m1 - x0 - D.a, (m1 - x0 - D.a) - (σ * (2 * D.b + (D.f + 2 * k * D.b)) + κ1)) : Site) =
        aff) :
    GridPlaced (Place.pw v one N) t v .Q off aff := by
  obtain ⟨ha, hb2⟩ := Place.a2_eq v one N eps
  obtain ⟨m2, -, -, hq2, -, -⟩ := Place.facts2 v one N eps
  obtain ⟨hx, hx'⟩ := Place.ix_uP2 (v := v) (one := one) (N := N) (eps := eps) k
  have hpos : 0 < (fracEven v).num := frac_num_pos v .Q
  exact placed2_P rfl (Place.rule2 hw hb eps heps) (Place.sign2 v one N) hG hκ hP
    (by rw [hq2, rectData_one]; rcases hq with h | h | h
        · left; exact h
        · right; left; omega
        · right; right; exact h)
    (by simpa using hk) hx hx' (by rw [ha]; omega) (by rw [Place.physGrid_Q2, ha])
    (by rw [Place.physPart_Q2, ha]) hb2 (Place.even_W2 v) hm

/-- The opposite of `P_k` at `v δ̃ 2^N`. -/
theorem Place.w2Po {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m1 m0 κ1 κ0 K0 : ℤ}
    (hw : Physical (Place.pw v one N)) (hb : ¬ Standard.IsBase (Place.pw v one N)) (heps : eps ≤ 1)
    (hG : ∀ J I, physGrid (Place.pw v one N) t J I =
      (rectData 2 (swapW v) one N eps).childGrid (m1 - I)
        (chartSign (Place.pw v one N) * J + m0) + κ1 * J + κ0 * I + K0) (hκ : Even κ0)
    (hP : Place.PartIn (rectData 2 (swapW v) one N eps) (Place.pw v one N) t
      (chartSign (Place.pw v one N)) m1 m0)
    {k : ℕ} (hq : k ≠ 0 ∨ (parentsAt v).odd.num ≠ 0 ∨ one = true) (hk : k ≤ N) {off aff : Site}
    (hm : let D := rectData 2 (swapW v) one N eps
      let σ := chartSign (Place.pw v one N)
      let E := fracEven v
      let x0 := (parentsAt (v ++ [Place.dt one])).odd.num + k * D.a
      (2 * (D.a + m1 + x0 - D.a) + (σ * (2 * D.b + ((D.f + 2 * k * D.b) - 2 * D.b)) - κ1) -
          σ * (D.h - m0 - 0 - Place.sOff σ (1 * D.a)) + 1 -
          (Place.rho σ (1 * (E.den + E.num)) - (0 - 2 * D.ell) - κ0),
        σ * (D.h - m0 - 0 - Place.sOff σ (1 * D.a)) - 1 -
          (σ * (2 * D.b + ((D.f + 2 * k * D.b) - 2 * D.b)) - κ1)) =
          off + (E.num + 1, 2 * E.num + E.den - 1) ∧
      ((-(D.a + m1 + x0 - D.a), -((D.a + m1 + x0 - D.a) +
        (σ * (2 * D.b + ((D.f + 2 * k * D.b) - 2 * D.b)) - κ1))) : Site) =
          -aff - (E.num, -E.den)) :
    GridPlaced (Place.pw v one N) t v .Q off aff := by
  obtain ⟨ha, hb2⟩ := Place.a2_eq v one N eps
  obtain ⟨m2, -, -, hq2, -, -⟩ := Place.facts2 v one N eps
  obtain ⟨hx, hx'⟩ := Place.ix_uP2 (v := v) (one := one) (N := N) (eps := eps) k
  have hpos : 0 < (fracEven v).num := frac_num_pos v .Q
  refine placed2_Po rfl (Place.rule2 hw hb eps heps) (Place.sign2 v one N) hG hκ hP
    (by rw [hq2, rectData_one]; rcases hq with h | h | h
        · left; exact h
        · right; left; omega
        · right; right; exact h)
    (by simpa using hk) hx hx' (by rw [ha]; omega) (by rw [Place.physGrid_Q2, ha])
    (by rw [Place.physPart_Q2, ha]) hb2 (Place.even_W2 v) ?_
  rw [Place.physCentre_Q2, Place.physSlope_Q2]
  exact hm

/-- `S_*` at `v δ̃ 2^N`, with source the odd register of `v δ̃ 2^N`. -/
theorem Place.w2S {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m1 m0 κ1 κ0 K0 : ℤ}
    (hw : Physical (Place.pw v one N)) (hb : ¬ Standard.IsBase (Place.pw v one N)) (heps : eps ≤ 1)
    (hG : ∀ J I, physGrid (Place.pw v one N) t J I =
      (rectData 2 (swapW v) one N eps).childGrid (m1 - I)
        (chartSign (Place.pw v one N) * J + m0) + κ1 * J + κ0 * I + K0) (hκ : Even κ0)
    (hP : Place.PartIn (rectData 2 (swapW v) one N eps) (Place.pw v one N) t
      (chartSign (Place.pw v one N)) m1 m0)
    {u : Word} (hu : (regsAt (Place.pw v one N)).1 = some u) {off aff : Site}
    (hm : let D := rectData 2 (swapW v) one N eps
      let σ := chartSign (Place.pw v one N)
      let F := (parentsAt (Place.pw v one N)).odd
      ((Place.rho σ (2 * (F.den + F.num)) - 2 * D.b + κ0) + 2 * (m1 - D.a - F.num) -
          (σ * (D.d + 2 * D.b) + κ1) - σ * (Place.sOff σ (2 * F.num) + D.a - m0),
        (σ * (D.d + 2 * D.b) + κ1) + σ * (Place.sOff σ (2 * F.num) + D.a - m0)) = off ∧
      ((m1 - D.a - F.num, (m1 - D.a - F.num) - (σ * (D.d + 2 * D.b) + κ1)) : Site) = aff) :
    GridPlaced (Place.pw v one N) t u .P off aff := by
  obtain ⟨hc, hd⟩ := Place.c2_eq v one N eps
  have hF : fracOdd u = (parentsAt (Place.pw v one N)).odd := (JointRot.parents_of_regs _).1 u hu
  have hpos := Place.num_pos_of_reg hu
  exact placed2_S rfl (Place.rule2 hw hb eps heps) (Place.sign2 v one N) hG hκ hP hc hpos.ne'
    (by rw [Place.physGrid_P2, hF]) (by rw [Place.physPart_P2, hF]) hd hm

/-- The opposite of `S_*` at `v δ̃ 2^N`. -/
theorem Place.w2So {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m1 m0 κ1 κ0 K0 : ℤ}
    (hw : Physical (Place.pw v one N)) (hb : ¬ Standard.IsBase (Place.pw v one N)) (heps : eps ≤ 1)
    (hG : ∀ J I, physGrid (Place.pw v one N) t J I =
      (rectData 2 (swapW v) one N eps).childGrid (m1 - I)
        (chartSign (Place.pw v one N) * J + m0) + κ1 * J + κ0 * I + K0) (hκ : Even κ0)
    (hP : Place.PartIn (rectData 2 (swapW v) one N eps) (Place.pw v one N) t
      (chartSign (Place.pw v one N)) m1 m0)
    {u : Word} (hu : (regsAt (Place.pw v one N)).1 = some u) {off aff : Site}
    (hm : let D := rectData 2 (swapW v) one N eps
      let σ := chartSign (Place.pw v one N)
      let F := (parentsAt (Place.pw v one N)).odd
      (2 * (F.num + m1 + D.a - D.a) + (σ * (D.d + (2 * D.b - 2 * D.b)) - κ1) -
          σ * (D.h - m0 - D.a - Place.sOff σ (2 * F.num)) + 1 -
          (Place.rho σ (2 * (F.den + F.num)) - (2 * D.b - 2 * D.ell) - κ0),
        σ * (D.h - m0 - D.a - Place.sOff σ (2 * F.num)) - 1 -
          (σ * (D.d + (2 * D.b - 2 * D.b)) - κ1)) =
          off + (F.den + F.num + 1, 3 * F.num + F.den - 1) ∧
      ((-(F.num + m1 + D.a - D.a), -((F.num + m1 + D.a - D.a) +
        (σ * (D.d + (2 * D.b - 2 * D.b)) - κ1))) : Site) = -aff - (F.num, -F.den)) :
    GridPlaced (Place.pw v one N) t u .P off aff := by
  obtain ⟨hc, hd⟩ := Place.c2_eq v one N eps
  have hF : fracOdd u = (parentsAt (Place.pw v one N)).odd := (JointRot.parents_of_regs _).1 u hu
  have hpos := Place.num_pos_of_reg hu
  refine placed2_So rfl (Place.rule2 hw hb eps heps) (Place.sign2 v one N) hG hκ hP hc hpos.ne'
    (by rw [Place.physGrid_P2, hF]) (by rw [Place.physPart_P2, hF]) hd ?_
  rw [Place.physCentre_P, Place.physSlope_P, hF]
  exact hm

/-! ### The parts of the children at `v δ̃ 2^N` -/

/-- The numbers of the child at `v δ̃ 2^N` in chart one, against those of chart two. -/
private theorem nums_pw (v : Word) (one : Bool) (N eps : ℕ) :
    (tileNums 1 (Place.pw v one N)).z =
        (rectData 2 (swapW v) one N eps).ix (rectData 2 (swapW v) one N eps).c ∧
      (rectData 2 (swapW v) one N eps).c =
        2 * (rectData 2 (swapW v) one N eps).ix (rectData 2 (swapW v) one N eps).c ∧
      (tileNums 1 (Place.pw v one N)).q = (rectData 2 (swapW v) one N eps).a ∧
      0 ≤ (rectData 2 (swapW v) one N eps).z ∧ 0 ≤ (rectData 2 (swapW v) one N eps).q := by
  obtain ⟨hc, -⟩ := Place.c2_eq v one N eps
  obtain ⟨ha, -⟩ := Place.a2_eq v one N eps
  obtain ⟨m2, -, hz, hq, -, -⟩ := Place.facts2 v one N eps
  have hix := Place.ix_c v one N eps
  have hv := parentsAt_valid v
  have hEv : (parentsAt (v ++ [Place.dt one])).even = (parentsAt v).current .even := by
    rw [Place.parentsAt_dt]; cases one <;> rfl
  refine ⟨?_, by rw [hix, hc], ?_, by rw [hz]; exact hv.even_bounds.2.1,
    by rw [hq]; have := hv.odd_bounds.2.1; omega⟩
  · rw [hix]; simp [tileNums, chartPair]
  · rw [ha]
    simp only [tileNums, chartPair, if_true, Place.parentsAt_pw, hEv]
    rfl

/-- The part of the child `Q` of chart two at the turn of `v δ̃ 2^N`, read back in the part of
the physical `Q`. -/
theorem Place.partIn_Q2 (v : Word) (one : Bool) (N : ℕ) :
    Place.PartIn (rectData 2 (swapW v) one N 0) (Place.pw v one N) .Q
      (tileNums 1 (Place.pw v one N)).e
      ((tileNums 1 (Place.pw v one N)).h -
        (rectData 2 (swapW v) one N 0).ix (rectData 2 (swapW v) one N 0).c)
      (Place.sOff (tileNums 1 (Place.pw v one N)).e (1 * (tileNums 1 (Place.pw v one N)).h)) := by
  obtain ⟨hTz, hc, hTq, hz, hq⟩ := nums_pw v one N 0
  have hh := h_eq (rectData 2 (swapW v) one N 0)
  simp only [rectData_eps, Nat.cast_zero, zero_add, one_mul] at hh
  obtain ⟨hl, hs⟩ := partQ2_low (D := rectData 2 (swapW v) one N 0) rfl rfl hz hq
  refine ⟨_, hl, hs, fun J I hJI => ?_⟩
  simp only [partQ2, Set.mem_setOf_eq] at hJI
  simp only [physPart, normPart, partRegionQ, xyBox, lZero, lZeroQ, TileNums.h, Nat.cast_one,
    one_mul, Set.mem_setOf_eq] at hJI ⊢
  rcases tileNums_e_cases (r := 1) (w := Place.pw v one N) with he | he <;>
    simp only [he, Place.sOff, ↓reduceIte, one_mul, neg_one_mul,
      show ¬ ((-1 : ℤ) = 1) by decide] at hJI ⊢ <;> omega

/-- The part of the child `J` of chart two at the turn of `v δ̃ 2^N`, read back in the part of
the physical `J`. -/
theorem Place.partIn_J2 (v : Word) (one : Bool) (N : ℕ) :
    Place.PartIn (rectData 2 (swapW v) one N 1) (Place.pw v one N) .J
      (tileNums 1 (Place.pw v one N)).e (tileNums 1 (Place.pw v one N)).a
      (Place.sOff (tileNums 1 (Place.pw v one N)).e (lZeroJ (tileNums 1 (Place.pw v one N)))) := by
  obtain ⟨hTz, hc, hTq, hz, hq⟩ := nums_pw v one N 1
  have hh := h_eq (rectData 2 (swapW v) one N 1)
  simp only [rectData_eps, Nat.cast_one] at hh
  obtain ⟨hl, hs⟩ := partJ2_low (D := rectData 2 (swapW v) one N 1) rfl rfl hz hq
  refine ⟨_, hl, hs, fun J I hJI => ?_⟩
  simp only [partJ2, Set.mem_setOf_eq] at hJI
  simp only [physPart, normPart, partRegionJ, xyBox, lZero, lZeroJ, TileNums.a, Nat.cast_one,
    one_mul, Set.mem_setOf_eq, Set.mem_union] at hJI ⊢
  rcases tileNums_e_cases (r := 1) (w := Place.pw v one N) with he | he <;>
    simp only [he, Place.sOff, ↓reduceIte, one_mul, neg_one_mul,
      show ¬ ((-1 : ℤ) = 1) by decide] at hJI ⊢ <;> omega

end FLatticePaper.Section9.Ident
