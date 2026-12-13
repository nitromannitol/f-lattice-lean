import FLatticePaper.Section9.IdentPlaceStdTwoBump
import FLatticePaper.Section9.IdentPlaceIn

/-! # Placements in chart two with alternate sources: the strip pieces (fl-a 869–874, 950–964)

The heads of the odd L-corrections of `Q` and `J` and the alternate parent of `J` are copies of
the even alternate `H` of `v` at the physical word `w = v δ̃ 2^N`, whose turn is the chart-two
word `(swapW v) δ 3^N`. On the strip part `J_k` of the rectangle rule of chart two the child's
grid is the strip grid `J_*` (with the corner increases at `q = 0`, `δ = 2`), which is the
normalized `J` of chart two at `swapW v` at the arguments of (args) (`argsLink`). Each upward
step of length `a` adds a multiple of `x`, and the normalized `J` of chart two is the normalized
`H` of chart one of `v` turned (`normJ_two`), which is the physical `H` of `v`, reflected on
`h` when the sign of `v` is `-1` (`normLinkH`). Read back through the turn of the child, the
strip part is a translation of `H` for `δ̃ = 3` (`Place.wH2tr`) and a reversal for `δ̃ = 1`
(`Place.wH2rev`), and its cells lie in the part of the child (`Place.inQ`, `Place.inJ`). -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.Standard (swapW)

/-- An upward step of length `k a` in the normalized `J` of chart two adds `2 k β j`. -/
private theorem normJ2_period (v : Word) (k j i : ℤ) :
    chartGrid 2 (normJ 2 (tileNums 2 v)) j (i + k * (tileNums 2 v).a) =
      chartGrid 2 (normJ 2 (tileNums 2 v)) j i +
        (2 * k * ((tileNums 2 v).e * (tileNums 2 v).wa)) * j := by
  have ha : ((tileNums 2 v).a : ℚ) ≠ 0 := by exact_mod_cast (tileNums_a_pos 2 v).ne'
  have h := gridFun_add_period (a := 2) (b := 1) (admissible_normJ_two v) (α := 0)
    (β := 2 * k * ((tileNums 2 v).e * (tileNums 2 v).wa)) (n := 0) (c := k * (tileNums 2 v).a)
    (K := 0) (dvd_zero _) ⟨k * ((tileNums 2 v).e * (tileNums 2 v).wa), by ring⟩ (fun j i => by
      simp only [normJ, xyProfile_eval]
      push_cast
      field_simp
      ring) j i
  simp only [add_zero, zero_mul] at h
  exact h

/-- The normalized `J` of chart two at the turn of `v`, read at the turned cell of `c` and
raised by `k a`, is the physical `H` of `v` plus an affine function. -/
private theorem src_H2 (v : Word) (k c1 c2 : ℤ) :
    chartGrid 2 (normJ 2 (tileNums 2 (swapW v))) ((tileNums 1 v).h - c2)
        ((tileNums 1 v).e * c1 + Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q +
          k * (tileNums 1 v).h) =
      physGrid v .H c1 c2 + Place.rho (tileNums 1 v).e (tileNums 1 v).wh * c2 -
        (tileNums 1 v).e * (tileNums 1 v).wq * ((tileNums 1 v).h - c2) -
        (tileNums 1 v).wh * c1 -
        (tileNums 1 v).e * (tileNums 1 v).wh * Place.sOff (tileNums 1 v).e (tileNums 1 v).h - 1 -
        k * (tileNums 1 v).e * (tileNums 1 v).wh * ((tileNums 1 v).h - c2) := by
  have S := swapNums v
  have hp := normJ2_period (swapW v) k ((tileNums 1 v).h - c2)
    ((tileNums 1 v).e * c1 + Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q)
  rw [S.a₂] at hp
  rw [hp, S.e_eq]
  rw [S.normJ_two, chartGrid_two_swapChart (admissible_normH_one v)
    ⟨(tileNums 1 v).e * (tileNums 2 (swapW v)).wz, by ring⟩]
  have hN : NormLinkH 1 v := normLinkH (Or.inl rfl) v
  simp only [NormLinkH] at hN
  simp only [swapGrid]
  rw [hN, physGrid_eq_chartGrid]
  show _ = chartGrid 1 (nativeH 1 _) _ _ + _ - _ - _ - _ - _ - _
  have hw2 := S.wa₂
  have hwq := S.wq_eq
  rcases S.e_cases with he | he <;>
    simp only [he, ↓reduceIte, Place.sOff, Place.rho, hReflectGrid, show ¬ ((-1 : ℤ) = 1) by decide,
      Nat.cast_one, Int.ediv_one, lZeroQ, reflQ] <;>
    simp only [one_mul, neg_mul, add_zero, add_sub_cancel_right, sub_sub_cancel]
  · linear_combination ((tileNums 1 v).h - c2) * hwq + k * ((tileNums 1 v).h - c2) * hw2
  · rw [show (tileNums 1 v).h - (-c1 + (tileNums 1 v).h) = c1 by ring]
    linear_combination -((tileNums 1 v).h - c2) * hwq - k * ((tileNums 1 v).h - c2) * hw2


/-- The numbers of chart two at the turn of `v` in the chart-one numbers of `v`. -/
private theorem dnums (v : Word) (one : Bool) (N eps : ℕ) :
    (rectData 2 (swapW v) one N eps).z = (tileNums 1 v).q ∧
      (rectData 2 (swapW v) one N eps).q = 2 * (tileNums 1 v).z ∧
      (rectData 2 (swapW v) one N eps).a = (tileNums 1 v).h := by
  have S := swapNums v
  have hz : (rectData 2 (swapW v) one N eps).z = (tileNums 2 (swapW v)).z := rfl
  have hq : (rectData 2 (swapW v) one N eps).q = (tileNums 2 (swapW v)).q := rfl
  refine ⟨by rw [hz, S.z_eq], by rw [hq, S.q_eq], ?_⟩
  rw [RectData.a, hz, hq, S.z_eq, S.q_eq, TileNums.h]
  ring

/-- The sign of `v δ̃ 2^N` is the sign of `v`, negated for `δ̃ = 1`. -/
theorem Place.sign_pw (v : Word) (one : Bool) (N : ℕ) :
    chartSign (Place.pw v one N) = (if one then -1 else 1) * (tileNums 1 v).e := by
  rw [← chartSign_swapW, Place.swapW_pw, chartSign_donorWord, chartSign_swapW]
  rfl

/-- A translation of a variant of the source, inside the part of the child. -/
private theorem placedIn_tr {w u : Word} {t t' : TileType} {off aff : Site} {V : ℤ → ℤ → ℤ}
    {n b α β K : ℤ} (hα : Even α) (hV : PartVariant u t' V)
    (h : ∀ c ∈ physPart u t', (c.1 + n, c.2 + b) ∈ physPart w t ∧
      physGrid w t (c.1 + n) (c.2 + b) = V c.1 c.2 + α * c.2 + β * c.1 + K)
    (hm : ((α + 2 * b - β - n, β + n) : Site) = off ∧ ((b, b - β) : Site) = aff) :
    GridPlaced w t u t' off aff := by
  refine ⟨⟨false, n, b, α, β, K⟩, V, hα, hV, fun c hc => ?_, ?_⟩
  · simp only [Placement.cell, Placement.grid, Bool.false_eq_true, ↓reduceIte, shiftGrid,
      add_sub_cancel_right]
    exact h c hc
  · simpa [Placement.Matches, Placement.vec, Placement.slope] using hm

/-- A reversal of a variant of the source, inside the part of the child. -/
private theorem placedIn_rev {w u : Word} {t t' : TileType} {off aff : Site} {V : ℤ → ℤ → ℤ}
    {n b α β K : ℤ} (hα : Even α) (hV : PartVariant u t' V)
    (h : ∀ c ∈ physPart u t', (n - c.1, b - c.2) ∈ physPart w t ∧
      physGrid w t (n - c.1) (b - c.2) = V c.1 c.2 + α * c.2 + β * c.1 + K)
    (hm : ((2 * b + β - n + 1 - α, n - 1 - β) : Site) = off + physCentre u t' ∧
      ((-b, -(b + β)) : Site) = -aff - physSlope u t') :
    GridPlaced w t u t' off aff := by
  refine ⟨⟨true, n, b, α, β, K + α * b + β * n⟩, V, hα, hV, fun c hc => ?_, ?_⟩
  · simp only [Placement.cell, Placement.grid, ↓reduceIte, reverseGrid, sub_sub_cancel]
    refine ⟨(h c hc).1, ?_⟩
    rw [(h c hc).2]
    ring
  · simpa [Placement.Matches, Placement.vec, Placement.slope] using hm

/-- The strip parts of chart two lie in the box `[0, a] × [0, h]`. -/
private theorem regionJ_box {D : RectData} (hr : D.r = 2) (hq : 0 ≤ D.q) (hg : 0 ≤ D.g)
    (ha : 0 ≤ D.a) {k : ℕ} (hk : k < D.t) {p : ℤ × ℤ} (hp : p ∈ D.regionJ k) :
    0 ≤ p.1 ∧ p.1 ≤ D.a ∧ 0 ≤ p.2 ∧ p.2 ≤ D.h := by
  have hkt : ((k : ℤ) + 2) * D.a ≤ ((D.t : ℤ) + 1) * D.a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show k + 2 ≤ D.t + 1 by omega)) ha
  have hk0 : 0 ≤ (k : ℤ) * D.a := mul_nonneg (by positivity) ha
  simp only [RectData.regionJ, xyBox, hr, Set.mem_union, Set.mem_setOf_eq, Nat.cast_ofNat] at hp
  simp only [RectData.h]
  rcases hp with hp | hp <;> refine ⟨by omega, by omega, by nlinarith, by nlinarith⟩

/-- The heads at `δ̃ = 3`: the turned cell of the part of `H` at `v` lies in the strip part. -/
private theorem reg_H2_tr {v : Word} {N eps k : ℕ} :
    ∀ c ∈ physPart v .H,
      ((tileNums 1 v).h - c.2, (rectData 2 (swapW v) false N eps).q +
        ((tileNums 1 v).e * c.1 + Place.sOff (tileNums 1 v).e (tileNums 1 v).h +
          (tileNums 1 v).q) + k * (rectData 2 (swapW v) false N eps).a) ∈
        (rectData 2 (swapW v) false N eps).regionJ k := by
  intro c hc
  obtain ⟨-, hq, ha⟩ := dnums v false N eps
  simp only [physPart, normPart, partRegionH, xyBox, lZero, lZeroQ, Set.mem_setOf_eq,
    Nat.cast_one, one_mul, Set.mem_union] at hc
  simp only [RectData.regionJ, xyBox, Set.mem_union, Set.mem_setOf_eq, rectData_r, RectData.g,
    rectData_one, Bool.false_eq_true, ↓reduceIte, ha, hq, Nat.cast_ofNat]
  generalize (k : ℤ) * (tileNums 1 v).h = Y
  simp only [TileNums.h, TileNums.a] at hc ⊢
  rcases (swapNums v).e_cases with he | he <;>
    simp only [he, Place.sOff, ↓reduceIte, show ¬ ((-1 : ℤ) = 1) by decide] at hc ⊢ <;> omega

/-- The heads at `δ̃ = 1`: the turned cell of the part of `H` at `v` lies in the strip part. -/
private theorem reg_H2_rev {v : Word} {N eps k : ℕ} :
    ∀ c ∈ physPart v .H,
      (c.2, (rectData 2 (swapW v) true N eps).a +
        ((tileNums 1 v).e * c.1 + Place.sOff (tileNums 1 v).e (tileNums 1 v).h +
          (tileNums 1 v).q) + k * (rectData 2 (swapW v) true N eps).a) ∈
        (rectData 2 (swapW v) true N eps).regionJ k := by
  intro c hc
  obtain ⟨hz, hq, ha⟩ := dnums v true N eps
  simp only [physPart, normPart, partRegionH, xyBox, lZero, lZeroQ, Set.mem_setOf_eq,
    Nat.cast_one, one_mul, Set.mem_union] at hc
  simp only [RectData.regionJ, xyBox, Set.mem_union, Set.mem_setOf_eq, rectData_r, RectData.g,
    rectData_one, ↓reduceIte, ha, hq, hz, Nat.cast_ofNat]
  generalize (k : ℤ) * (tileNums 1 v).h = Y
  simp only [TileNums.h, TileNums.a] at hc ⊢
  rcases (swapNums v).e_cases with he | he <;>
    simp only [he, Place.sOff, ↓reduceIte, show ¬ ((-1 : ℤ) = 1) by decide] at hc ⊢ <;> omega


private theorem even_H2 (v : Word) (k : ℤ) :
    Even (Place.rho (tileNums 1 v).e (tileNums 1 v).wh + (tileNums 1 v).e * (tileNums 1 v).wq +
      k * (tileNums 1 v).e * (tileNums 1 v).wh) := by
  have hwh : Even (tileNums 1 v).wh := by
    rw [tileNums_one_wh]; exact Place.even_W2 v
  have hwq : Even (tileNums 1 v).wq := even_iff_two_dvd.mpr (tileNums_one_wq_even (w := v))
  refine ((Place.even_rho2 _ hwh).add (hwq.mul_left _)).add (hwh.mul_left _)

/-- A head at `v 3 2^N`: a translation of a variant of the physical `H` of `v`, inside the part
of the child, once its plane vector and gradient are given. -/
theorem Place.wH2tr {v : Word} {N eps : ℕ} {t : TileType} {m1 m0 κ1 κ0 K0 : ℤ}
    (hw : Physical (Place.pw v false N)) (hb : ¬ Standard.IsBase (Place.pw v false N))
    (heps : eps ≤ 1)
    (hG : ∀ J I, physGrid (Place.pw v false N) t J I =
      (rectData 2 (swapW v) false N eps).childGrid (m1 - I)
        (chartSign (Place.pw v false N) * J + m0) + κ1 * J + κ0 * I + K0) (hκ : Even κ0)
    (hIn : ∀ jc ic : ℤ, 0 ≤ jc → jc ≤ (rectData 2 (swapW v) false N eps).a → 0 ≤ ic →
      ic ≤ (rectData 2 (swapW v) false N eps).h →
      (chartSign (Place.pw v false N) * (ic - m0), m1 - jc) ∈ physPart (Place.pw v false N) t)
    {k : ℕ} (hk : k < (rectData 2 (swapW v) false N eps).t) {V : ℤ → ℤ → ℤ}
    (hV : PartVariant v .H V)
    (hadj : ∀ c ∈ physPart v .H, physGrid v .H c.1 c.2 +
      (rectData 2 (swapW v) false N eps).adjJ ((tileNums 1 v).h - c.2)
        ((rectData 2 (swapW v) false N eps).q + ((tileNums 1 v).e * c.1 +
          Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q) +
          k * (rectData 2 (swapW v) false N eps).a) = V c.1 c.2)
    {off aff : Site}
    (hm : let D := rectData 2 (swapW v) false N eps
      let T := tileNums 1 v
      let σ := chartSign (Place.pw v false N)
      let α := Place.rho T.e T.wh + T.e * T.wq + k * T.e * T.wh - 2 * D.f + κ0
      let β := -T.wh + κ1
      let n := σ * (D.q + Place.sOff T.e T.h + T.q + k * D.a - m0)
      let b := m1 - T.h
      ((α + 2 * b - β - n, β + n) : Site) = off ∧ ((b, b - β) : Site) = aff) :
    GridPlaced (Place.pw v false N) t v .H off aff := by
  obtain ⟨-, hq, ha⟩ := dnums v false N eps
  have hσ : chartSign (Place.pw v false N) = (tileNums 1 v).e := by
    rw [Place.sign_pw]; simp
  have hee : (tileNums 1 v).e * (tileNums 1 v).e = 1 := chartSign_sq v
  have hRule := Place.rule2 hw hb eps heps
  have hA := argsLink (v := swapW v) (one := false) (N := N) (Or.inr rfl) eps
  simp only [ArgsLink, Bool.false_eq_true, ↓reduceIte] at hA
  have hα := ((even_H2 v k).sub (even_two_mul (rectData 2 (swapW v) false N eps).f)).add hκ
  refine placedIn_tr (K := -(tileNums 1 v).e * (tileNums 1 v).wq * (tileNums 1 v).h -
      (tileNums 1 v).e * (tileNums 1 v).wh * Place.sOff (tileNums 1 v).e (tileNums 1 v).h - 1 -
      k * (tileNums 1 v).e * (tileNums 1 v).wh * (tileNums 1 v).h +
      2 * (rectData 2 (swapW v) false N eps).f * (tileNums 1 v).h +
      κ1 * (chartSign (Place.pw v false N) * ((rectData 2 (swapW v) false N eps).q +
        Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q +
        k * (rectData 2 (swapW v) false N eps).a - m0)) +
      κ0 * (m1 - (tileNums 1 v).h) + K0) hα hV (fun c hc => ?_) hm
  have hR := reg_H2_tr (N := N) (eps := eps) (k := k) c hc
  have e1 : m1 - (c.2 + (m1 - (tileNums 1 v).h)) = (tileNums 1 v).h - c.2 := by ring
  have e2 : chartSign (Place.pw v false N) * (c.1 + chartSign (Place.pw v false N) *
      ((rectData 2 (swapW v) false N eps).q + Place.sOff (tileNums 1 v).e (tileNums 1 v).h +
        (tileNums 1 v).q + k * (rectData 2 (swapW v) false N eps).a - m0)) + m0 =
      (rectData 2 (swapW v) false N eps).q + ((tileNums 1 v).e * c.1 +
        Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q) +
        k * (rectData 2 (swapW v) false N eps).a := by
    rw [hσ]
    linear_combination ((rectData 2 (swapW v) false N eps).q +
      Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q +
      k * (rectData 2 (swapW v) false N eps).a - m0) * hee
  constructor
  · have hbox := regionJ_box rfl (rectData_q_nonneg 2 (swapW v) false N eps)
      (by simp only [RectData.g, rectData_one, Bool.false_eq_true, ↓reduceIte]
          exact rectData_q_nonneg 2 (swapW v) false N eps)
      (by rw [ha]; exact (swapNums v).h_pos.le) hk hR
    have h1 := hIn _ _ hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
    rw [← e2, ← e1] at h1
    convert h1 using 2
    · rw [hσ]; linear_combination (-c.1 - (tileNums 1 v).e * ((rectData 2 (swapW v) false N
        eps).q + Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q +
        k * (rectData 2 (swapW v) false N eps).a - m0)) * hee
    · ring
  · rw [hG, e1, e2, hRule _ (RectData.mem_pieces_J_spt hk) _ hR]
    simp only [RectData.pieceJ, RectData.stripVal]
    rw [hA, show (rectData 2 (swapW v) false N eps).q + ((tileNums 1 v).e * c.1 +
        Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q) +
        k * (rectData 2 (swapW v) false N eps).a - (rectData 2 (swapW v) false N eps).q =
        (tileNums 1 v).e * c.1 + Place.sOff (tileNums 1 v).e (tileNums 1 v).h +
          (tileNums 1 v).q + k * (tileNums 1 v).h by rw [ha]; ring, src_H2, ← hadj c hc]
    push_cast
    ring

/-- A head at `v 1 2^N`: a reversal of the physical `H` of `v`, inside the part of the child,
once its plane vector and gradient are given. -/
theorem Place.wH2rev {v : Word} {N eps : ℕ} {t : TileType} {m1 m0 κ1 κ0 K0 : ℤ}
    (hw : Physical (Place.pw v true N)) (hb : ¬ Standard.IsBase (Place.pw v true N))
    (heps : eps ≤ 1)
    (hG : ∀ J I, physGrid (Place.pw v true N) t J I =
      (rectData 2 (swapW v) true N eps).childGrid (m1 - I)
        (chartSign (Place.pw v true N) * J + m0) + κ1 * J + κ0 * I + K0) (hκ : Even κ0)
    (hIn : ∀ jc ic : ℤ, 0 ≤ jc → jc ≤ (rectData 2 (swapW v) true N eps).a → 0 ≤ ic →
      ic ≤ (rectData 2 (swapW v) true N eps).h →
      (chartSign (Place.pw v true N) * (ic - m0), m1 - jc) ∈ physPart (Place.pw v true N) t)
    {k : ℕ} (hk : k < (rectData 2 (swapW v) true N eps).t) {off aff : Site}
    (hm : let D := rectData 2 (swapW v) true N eps
      let T := tileNums 1 v
      let σ := chartSign (Place.pw v true N)
      let α := Place.rho T.e T.wh + T.e * T.wq + k * T.e * T.wh + 2 * D.b - κ0
      let β := -T.wh + 2 * D.b * T.e - κ1
      let n := σ * (D.a + Place.sOff T.e T.h + T.q + k * D.a - m0)
      let b := m1
      ((2 * b + β - n + 1 - α, n - 1 - β) : Site) = off + physCentre v .H ∧
        ((-b, -(b + β)) : Site) = -aff - physSlope v .H) :
    GridPlaced (Place.pw v true N) t v .H off aff := by
  obtain ⟨-, -, ha⟩ := dnums v true N eps
  have hσ : chartSign (Place.pw v true N) = -(tileNums 1 v).e := by
    rw [Place.sign_pw]; simp
  have hee : (tileNums 1 v).e * (tileNums 1 v).e = 1 := chartSign_sq v
  have hRule := Place.rule2 hw hb eps heps
  have hA := argsLink (v := swapW v) (one := true) (N := N) (Or.inr rfl) eps
  simp only [ArgsLink, ↓reduceIte] at hA
  have hix : (rectData 2 (swapW v) true N eps).ix (2 * (rectData 2 (swapW v) true N eps).a) =
      (rectData 2 (swapW v) true N eps).a := by
    simp only [RectData.ix, rectData_r, Nat.cast_ofNat]; omega
  have hα := ((even_H2 v k).add (even_two_mul (rectData 2 (swapW v) true N eps).b)).sub hκ
  refine placedIn_rev (K := -(tileNums 1 v).e * (tileNums 1 v).wq * (tileNums 1 v).h -
      (tileNums 1 v).e * (tileNums 1 v).wh * Place.sOff (tileNums 1 v).e (tileNums 1 v).h - 1 -
      k * (tileNums 1 v).e * (tileNums 1 v).wh * (tileNums 1 v).h +
      2 * (rectData 2 (swapW v) true N eps).b * (Place.sOff (tileNums 1 v).e (tileNums 1 v).h +
        (tileNums 1 v).q + k * (tileNums 1 v).h) - 1 +
      κ1 * (chartSign (Place.pw v true N) * ((rectData 2 (swapW v) true N eps).a +
        Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q +
        k * (rectData 2 (swapW v) true N eps).a - m0)) + κ0 * m1 + K0)
    hα (Or.inl rfl) (fun c hc => ?_) hm
  have hR := reg_H2_rev (N := N) (eps := eps) (k := k) c hc
  have e1 : m1 - (m1 - c.2) = c.2 := by ring
  have e2 : chartSign (Place.pw v true N) * (chartSign (Place.pw v true N) *
      ((rectData 2 (swapW v) true N eps).a + Place.sOff (tileNums 1 v).e (tileNums 1 v).h +
        (tileNums 1 v).q + k * (rectData 2 (swapW v) true N eps).a - m0) - c.1) + m0 =
      (rectData 2 (swapW v) true N eps).a + ((tileNums 1 v).e * c.1 +
        Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q) +
        k * (rectData 2 (swapW v) true N eps).a := by
    rw [hσ]
    linear_combination ((rectData 2 (swapW v) true N eps).a +
      Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q +
      k * (rectData 2 (swapW v) true N eps).a - m0) * hee
  constructor
  · have hbox := regionJ_box rfl (rectData_q_nonneg 2 (swapW v) true N eps)
      (by simp only [RectData.g, rectData_one, ↓reduceIte, RectData.a]
          linarith [rectData_q_nonneg 2 (swapW v) true N eps,
            rectData_z_nonneg 2 (swapW v) true N eps])
      (by rw [ha]; exact (swapNums v).h_pos.le) hk hR
    have h1 := hIn _ _ hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
    rw [← e2] at h1
    convert h1 using 2
    all_goals try ring
    rw [hσ]; linear_combination (c.1 + (tileNums 1 v).e * ((rectData 2 (swapW v) true N
        eps).a + Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q +
        k * (rectData 2 (swapW v) true N eps).a - m0)) * hee
  · rw [hG, e1, e2, hRule _ (RectData.mem_pieces_J_spt hk) _ hR]
    simp only [RectData.pieceJ, RectData.stripVal, RectData.adjJ, rectData_one, not_true_eq_false,
      and_false, ↓reduceIte, add_zero]
    rw [hA, hix, show (rectData 2 (swapW v) true N eps).a + ((tileNums 1 v).e * c.1 +
        Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q) +
        k * (rectData 2 (swapW v) true N eps).a - (rectData 2 (swapW v) true N eps).a =
        (tileNums 1 v).e * c.1 + Place.sOff (tileNums 1 v).e (tileNums 1 v).h +
          (tileNums 1 v).q + k * (tileNums 1 v).h by rw [ha]; ring, ha, src_H2]
    push_cast
    ring

/-- The chart-two numbers of the turn of `v δ̃ 2^N` and the chart-one numbers of the word. -/
private theorem wnums (v : Word) (one : Bool) (N eps : ℕ) :
    (tileNums 1 (Place.pw v one N)).q = (rectData 2 (swapW v) one N eps).a ∧
      2 * (tileNums 1 (Place.pw v one N)).z = (rectData 2 (swapW v) one N eps).c ∧
      (rectData 2 (swapW v) one N eps).h =
        (rectData 2 (swapW v) one N eps).a * (1 + eps) + (rectData 2 (swapW v) one N eps).c := by
  have S := swapNums (Place.pw v one N)
  rw [Place.swapW_pw] at S
  refine ⟨?_, ?_, ?_⟩
  · rw [← S.z_eq]; exact tileNums_donorWord_z 2 (swapW v) one N eps
  · rw [← S.q_eq]; exact tileNums_donorWord_q 2 (swapW v) one N eps
  · simp only [RectData.h, RectData.c, RectData.t, rectData_N, rectData_eps]
    push_cast
    ring

/-- The box of the strip parts, turned, lies in the part of `Q` at `v δ̃ 2^N`. -/
theorem Place.inQ (v : Word) (one : Bool) (N : ℕ) :
    ∀ jc ic : ℤ, 0 ≤ jc → jc ≤ (rectData 2 (swapW v) one N 0).a → 0 ≤ ic →
      ic ≤ (rectData 2 (swapW v) one N 0).h →
      (chartSign (Place.pw v one N) * (ic - Place.sOff (tileNums 1 (Place.pw v one N)).e
          (1 * (tileNums 1 (Place.pw v one N)).h)),
        ((tileNums 1 (Place.pw v one N)).h -
          (rectData 2 (swapW v) one N 0).ix (rectData 2 (swapW v) one N 0).c) - jc) ∈
        physPart (Place.pw v one N) .Q := by
  intro jc ic h1 h2 h3 h4
  obtain ⟨hq, hz, hh⟩ := wnums v one N 0
  have hix : (rectData 2 (swapW v) one N 0).ix (rectData 2 (swapW v) one N 0).c =
      (tileNums 1 (Place.pw v one N)).z := by
    rw [← hz, RectData.ix, rectData_r]; push_cast; omega
  rw [hix]
  simp only [Nat.cast_zero, zero_add, mul_one] at hh
  have hz0 : 0 ≤ (tileNums 1 (Place.pw v one N)).z :=
    rectData_z_nonneg 1 (Place.pw v one N) false 0 0
  simp only [physPart, normPart, partRegionQ, xyBox, lZero, lZeroQ, Set.mem_setOf_eq,
    Nat.cast_one, one_mul, tileNums_e]
  simp only [TileNums.h] at hh ⊢
  rcases chartSign_eq_one_or (Place.pw v one N) with he | he <;>
    simp only [he, Place.sOff, ↓reduceIte, show ¬ ((-1 : ℤ) = 1) by decide] <;> omega

/-- The box of the strip parts, turned, lies in the part of `J` at `v δ̃ 2^N`. -/
theorem Place.inJ (v : Word) (one : Bool) (N : ℕ) :
    ∀ jc ic : ℤ, 0 ≤ jc → jc ≤ (rectData 2 (swapW v) one N 1).a → 0 ≤ ic →
      ic ≤ (rectData 2 (swapW v) one N 1).h →
      (chartSign (Place.pw v one N) * (ic - Place.sOff (tileNums 1 (Place.pw v one N)).e
          (lZeroJ (tileNums 1 (Place.pw v one N)))),
        (tileNums 1 (Place.pw v one N)).a - jc) ∈ physPart (Place.pw v one N) .J := by
  intro jc ic h1 h2 h3 h4
  obtain ⟨hq, hz, hh⟩ := wnums v one N 1
  have hz0 : 0 ≤ (tileNums 1 (Place.pw v one N)).z :=
    rectData_z_nonneg 1 (Place.pw v one N) false 0 0
  simp only [Nat.cast_one] at hh
  simp only [physPart, normPart, partRegionJ, xyBox, lZero, lZeroJ, Set.mem_setOf_eq,
    Nat.cast_one, one_mul, tileNums_e, Set.mem_union]
  simp only [TileNums.a] at hh ⊢
  rcases chartSign_eq_one_or (Place.pw v one N) with he | he <;>
    simp only [he, Place.sOff, ↓reduceIte, show ¬ ((-1 : ℤ) = 1) by decide] <;> omega

/-! ### The corner increases and the heads -/

/-- At `δ̃ = 3` the strip reading is the physical `H` of `v`, or at `q = 0` (`v` a base word)
with a raised corner of its base part on the first and the last strip part. -/
theorem Place.variant (v : Word) (N eps k : ℕ) (hk : k < (rectData 2 (swapW v) false N eps).t)
    (hqt : (rectData 2 (swapW v) false N eps).q = 0 → 2 ≤ (rectData 2 (swapW v) false N eps).t) :
    ∃ V, PartVariant v .H V ∧ ∀ c ∈ physPart v .H, physGrid v .H c.1 c.2 +
      (rectData 2 (swapW v) false N eps).adjJ ((tileNums 1 v).h - c.2)
        ((rectData 2 (swapW v) false N eps).q + ((tileNums 1 v).e * c.1 +
          Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q) +
          k * (rectData 2 (swapW v) false N eps).a) = V c.1 c.2 := by
  by_cases hq0 : (rectData 2 (swapW v) false N eps).q = 0
  · obtain ⟨-, -, hq2, -, -⟩ := (Place.facts2 v false N eps).choose_spec
    have h3 := Place.three_of_odd_zero (by omega : (parentsAt v).odd.num = 0)
    have hP := Place.parents_of_three h3
    have hbase : Standard.IsBase v := Or.inr (Or.inl h3)
    have ht2 := hqt hq0
    obtain ⟨-, -, ha⟩ := dnums v false N eps
    have hT : (tileNums 1 v).z = 0 ∧ (tileNums 1 v).q = 1 ∧ (tileNums 1 v).e = 1 := by
      simp only [tileNums, chartSign, hP, chartPair, Fraction.det]
      refine ⟨rfl, rfl, by ring⟩
    obtain ⟨hz, hq, he⟩ := hT
    have hh : (tileNums 1 v).h = 1 := by simp only [TileNums.h, hz, hq]; norm_num
    have hDh : (rectData 2 (swapW v) false N eps).h = (rectData 2 (swapW v) false N eps).t + 1 := by
      simp only [RectData.h, RectData.g, rectData_one, Bool.false_eq_true, ↓reduceIte, hq0, ha, hh]
      ring
    have hix : (rectData 2 (swapW v) false N eps).ix 2 = 1 := by
      simp [RectData.ix]
    have hpart : ∀ c ∈ physPart v .H, -1 ≤ c.1 ∧ c.1 ≤ 1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1 := by
      intro c hc
      simp only [physPart, normPart, partRegionH, xyBox, he, ↓reduceIte, Set.mem_union,
        Set.mem_setOf_eq, Nat.cast_one, one_mul, TileNums.h, TileNums.a, hz, hq] at hc
      omega
    have hadj : ∀ c ∈ physPart v .H, (rectData 2 (swapW v) false N eps).adjJ
        ((tileNums 1 v).h - c.2) ((rectData 2 (swapW v) false N eps).q + ((tileNums 1 v).e * c.1 +
          Place.sOff (tileNums 1 v).e (tileNums 1 v).h + (tileNums 1 v).q) +
          k * (rectData 2 (swapW v) false N eps).a) =
        (if c = (-1, 0) ∧ k = 0 then 1 else 0) +
          (if c = (1, 1) ∧ k + 1 = (rectData 2 (swapW v) false N eps).t then 1 else 0) := by
      intro c hc
      have := hpart c hc
      simp only [RectData.adjJ, hq0, rectData_one, Bool.false_eq_true, not_false_eq_true,
        and_self, ↓reduceIte, hix, hDh, SlopeGrid.bump, Prod.mk.injEq, he, hh, hq, ha,
        Place.sOff, Prod.ext_iff]
      split_ifs <;> push_cast at * <;> omega
    by_cases hk0 : k = 0
    · refine ⟨Ident.bump (-1, 0) (physGrid v .H), Or.inr ⟨hbase, (-1, 0), by simp [baseCorners],
        rfl⟩, fun c hc => ?_⟩
      rw [hadj c hc, Ident.bump]
      have := hpart c hc
      split_ifs <;> simp_all <;> omega
    by_cases hkt : k + 1 = (rectData 2 (swapW v) false N eps).t
    · refine ⟨Ident.bump (1, 1) (physGrid v .H), Or.inr ⟨hbase, (1, 1), by simp [baseCorners],
        rfl⟩, fun c hc => ?_⟩
      rw [hadj c hc, Ident.bump]
      split_ifs <;> simp_all
    · refine ⟨physGrid v .H, Or.inl rfl, fun c hc => ?_⟩
      rw [hadj c hc]
      simp [hk0, hkt]
  · refine ⟨physGrid v .H, Or.inl rfl, fun c _ => ?_⟩
    simp [RectData.adjJ, hq0]

private theorem mem_zipWith_replicate {α β γ : Type*} {f : α → β → γ} {L : List α} {b : β}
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

/-- The leaves of the odd L-correction `T^{L,±}(p_0)` at `v δ̃ 2^M` whose source is an
alternate: the heads, copies of `H` of `v` at `M K₁ + K₂ + K₃ + (i + 1) K₄`,
`i < 2(M + 1) - z`. -/
theorem Place.mem_oddLLeaves_head {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    {plus elong : Bool} {l : Leaf}
    (hl : l ∈ oddLLeaves f (Place.pw v one M) plus elong) {u : Word} {t' : TileType}
    (hsrc : l.src = some (u, t')) (hs : ¬ StdType t') :
    ∃ i : ℕ, i < 2 * (M + 1) - (if elong then 0 else 1) ∧
      l.piece.off = oddLInitOff (Place.pw v one M) plus +
        altOff (v ++ [Place.dt one])
          ((M : ℤ) • (oddKCoeff (W1Odd (Place.pw v one M)) plus).1 +
            (oddKCoeff (W1Odd (Place.pw v one M)) plus).2.1 +
            (oddKCoeff (W1Odd (Place.pw v one M)) plus).2.2.1 +
            ((i : ℤ) + 1) • (oddKCoeff (W1Odd (Place.pw v one M)) plus).2.2.2) ∧
      l.piece.aff = oddLInitAff (Place.pw v one M) plus +
        altAff (v ++ [Place.dt one])
          ((M : ℤ) • (oddKCoeff (W1Odd (Place.pw v one M)) plus).1 +
            (oddKCoeff (W1Odd (Place.pw v one M)) plus).2.1 +
            (oddKCoeff (W1Odd (Place.pw v one M)) plus).2.2.1 +
            ((i : ℤ) + 1) • (oddKCoeff (W1Odd (Place.pw v one M)) plus).2.2.2) ∧
      u = v ∧ t' = .H := by
  have hQ : (regsAt (v ++ [Place.dt one])).2 = some v := by rw [Place.regsAt_dt]
  simp only [oddLLeaves, oddLPieces, oddLSrcs, Place.strip_pw, Place.trailing_pw] at hl
  rw [List.zipWith_append (by simp), List.zipWith_append (by simp)] at hl
  simp only [List.mem_append, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.mem_singleton] at hl
  rcases hl with (hl | hl) | hl
  · obtain ⟨p, -, rfl⟩ := mem_zipWith_replicate hl
    simp only [regSrc, hQ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsrc
    exact absurd (Or.inr hsrc.2.symm) hs
  · subst hl
    simp only [regSrc] at hsrc
    obtain ⟨u', -, hsrc'⟩ := Option.map_eq_some_iff.mp hsrc
    simp only [Prod.mk.injEq] at hsrc'
    exact absurd (Or.inl hsrc'.2.symm) hs
  · obtain ⟨p, hp, rfl⟩ := mem_zipWith_replicate hl
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    simp only [regSrc, hQ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsrc
    exact ⟨i, hi, rfl, rfl, hsrc.1.symm, hsrc.2.symm⟩

/-- The centre of the half-turn of `H` in the parents. -/
theorem Place.physCentre_H (v : Word) :
    physCentre v .H =
      (2 * (parentsAt v).odd.den + (1 - chartSign v) * (parentsAt v).even.den +
          2 * ((parentsAt v).odd.num - (parentsAt v).odd.den) +
          ((parentsAt v).even.num - (parentsAt v).even.den) + 1,
        2 * (parentsAt v).odd.num + (1 - chartSign v) * (parentsAt v).even.num +
          2 * ((parentsAt v).odd.num + (parentsAt v).odd.den) +
          ((parentsAt v).even.num + (parentsAt v).even.den) - 1) := by
  simp only [physCentre, physD, physV, Construction.texV1Odd, Construction.texV1Even,
    Construction.texV2, chartSign_eq_wordSign]
  ext <;> simp <;> ring

/-- The gradient of the half-turn of `H` in the parents. -/
theorem Place.physSlope_H (v : Word) :
    physSlope v .H = (2 * (parentsAt v).odd.num + (parentsAt v).even.num,
      -(2 * (parentsAt v).odd.den + (parentsAt v).even.den)) := by
  simp only [physSlope, physV, hZero, Construction.texV2]
  ext <;> simp <;> omega

end FLatticePaper.Section9.Ident
