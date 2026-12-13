import FLatticePaper.Section9.IdentPlaceStdPieces
import FLatticePaper.Section9.IdentPlaceIn

/-! # Placements in chart one with alternate sources: the strip pieces (fl-a 869–874, 950–964)

The heads `J_i` of the even L-corrections and the alternate parent of `H` are copies of the odd
alternate `J` of `v` at the chart word `w = v δ 3^N`. On the strip part `J_k` of the rectangle
rule the child's normalized grid is the strip grid `J_*` (`RectRule`, `pieceJ`), which is the
normalized `J` of `v` at the arguments of (args) (`argsLink`): `(2a - x, y - a)` adding
`b x + 2b (y - a) - 1` for `δ = 1`, `(x, y - q)` adding `f x` for `δ = 2`. Each upward step of
length `a` adds `β x` (`β` the signed slope of `v`), and the normalized `J` of `v` is its
physical grid reflected on `2a - q` when the sign of `v` is `-1` (`normLinkJ`). The sign of `w`
is the sign of `v`, negated exactly for `δ = 1`, so the composite with the child's normalization
is always a translation (`Place.wJ`). -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt)

/-! ### The odd alternate of `v` -/

/-- An upward step of length `k a` in the normalized `J` adds `k β x`. -/
private theorem normJ_period (v : Word) (k x y : ℤ) :
    chartGrid 1 (normJ 1 (tileNums 1 v)) x (y + k * (tileNums 1 v).a) =
      chartGrid 1 (normJ 1 (tileNums 1 v)) x y +
        (k * ((tileNums 1 v).e * (tileNums 1 v).wa)) * x := by
  have ha : ((tileNums 1 v).a : ℚ) ≠ 0 := by exact_mod_cast (tileNums_a_pos 1 v).ne'
  have h := gridFun_add_period (a := 1) (b := 2) (admissible_normJ_one v) (α := 0)
    (β := k * ((tileNums 1 v).e * (tileNums 1 v).wa)) (n := 0) (c := k * (tileNums 1 v).a)
    (K := 0) (dvd_zero _) (one_dvd _) (fun j i => by
      simp only [normJ, xyProfile_eval]
      push_cast
      field_simp
      ring) x y
  simp only [add_zero, zero_mul] at h
  exact h

/-- The normalized `J` of `v`, read at `e c₁ + s` (`s = 0` or `2a - q`) and raised by `k a`, is
the physical `J` of `v` plus an affine function. -/
private theorem src_J (v : Word) (k c1 c2 : ℤ) :
    chartGrid 1 (normJ 1 (tileNums 1 v))
        ((tileNums 1 v).e * c1 + (if (tileNums 1 v).e = 1 then 0 else lZeroJ (tileNums 1 v)))
        (c2 + k * (tileNums 1 v).a) =
      physGrid v .J c1 c2 + (if (tileNums 1 v).e = 1 then 0 else -reflJ (tileNums 1 v)) * c2 +
        (k * ((tileNums 1 v).e * (tileNums 1 v).wa) * (tileNums 1 v).e) * c1 +
        k * ((tileNums 1 v).e * (tileNums 1 v).wa) *
          (if (tileNums 1 v).e = 1 then 0 else lZeroJ (tileNums 1 v)) := by
  rw [normJ_period]
  have hN : NormLinkJ 1 v := normLinkJ (Or.inl rfl) v
  simp only [NormLinkJ] at hN
  rw [hN, physGrid_eq_chartGrid]
  show _ = chartGrid 1 (nativeJ 1 _) _ _ + _ + _ + _
  rcases chartSign_eq_one_or v with he | he <;>
    simp only [tileNums_e, he, ↓reduceIte, hReflectGrid, show ¬ ((-1 : ℤ) = 1) by decide,
      Nat.cast_one, Int.ediv_one]
  · ring_nf
  · ring_nf

/-! ### The strip read back to its source -/

/-- A strip part read back to the odd alternate of `v`: a translation. -/
private theorem head_core {G CG Xv V S : ℤ → ℤ → ℤ} {R B : Set (ℤ × ℤ)}
    {σ τ σv m0 κ0 x0 y0 Y s1 l1 l2 l0 ρ π π0 : ℤ} (hσ : σ * σ = 1) (hτ : τ * τ = 1)
    (hστ : σ = τ * σv)
    (hG : ∀ J i, G J i = CG (σ * J + m0) i + κ0 * i)
    (hC : ∀ p ∈ R, CG p.1 p.2 = Xv p.1 p.2)
    (hX : ∀ p : ℤ × ℤ, Xv p.1 p.2 = V (τ * p.1 + x0) (p.2 - y0) + l1 * p.1 + l2 * p.2 + l0)
    (hS : ∀ c ∈ B, V (σv * c.1 + s1) (c.2 + Y) = S c.1 c.2 + ρ * c.2 + π * c.1 + π0)
    (hR : ∀ c ∈ B, (τ * (σv * c.1 + s1 - x0), c.2 + y0 + Y) ∈ R) :
    ∀ c ∈ B, G (c.1 + σ * (τ * (s1 - x0) - m0)) (c.2 + (y0 + Y)) =
      S c.1 c.2 + (ρ + l2 + κ0) * c.2 + (π + l1 * σ) * c.1 +
        (π0 + l1 * τ * (s1 - x0) + (l2 + κ0) * (y0 + Y) + l0) := by
  intro c hc
  have e1 : σ * (c.1 + σ * (τ * (s1 - x0) - m0)) + m0 = τ * (σv * c.1 + s1 - x0) := by
    linear_combination c.1 * hστ + (τ * (s1 - x0) - m0) * hσ
  have e2 : c.2 + (y0 + Y) = c.2 + y0 + Y := by ring
  have hp := hR c hc
  rw [hG, e1, e2, hC _ hp, hX]
  simp only
  have e3 : τ * (τ * (σv * c.1 + s1 - x0)) + x0 = σv * c.1 + s1 := by
    linear_combination (σv * c.1 + s1 - x0) * hτ
  have e4 : c.2 + y0 + Y - y0 = c.2 + Y := by ring
  rw [e3, e4, hS c hc]
  linear_combination -(l1 * c.1) * hστ

/-- The parts `J_k` lie in the strip region, read from the part of `J` at `v`. -/
private theorem reg_J {v : Word} {one : Bool} {N eps k : ℕ} :
    ∀ c ∈ physPart v .J,
      ((if one then -1 else 1) * ((tileNums 1 v).e * c.1 +
          (if (tileNums 1 v).e = 1 then 0 else lZeroJ (tileNums 1 v)) -
          (if one then 2 * (rectData 1 v one N eps).a else 0)),
        c.2 + (if one then (rectData 1 v one N eps).a else (rectData 1 v one N eps).q) +
          k * (rectData 1 v one N eps).a) ∈ ((rectData 1 v one N eps).pieceJ k).region := by
  intro c hc
  simp only [physPart, normPart, partRegionJ, xyBox, lZero, lZeroJ, Set.mem_setOf_eq,
    Nat.cast_one, one_mul] at hc
  simp only [RectData.pieceJ, RectData.regionJ, xyBox, Set.mem_union, Set.mem_setOf_eq,
    rectData_r, Nat.cast_one, one_mul, RectData.g, rectData_one, lZeroJ]
  simp only [RectData.a, TileNums.a, rectData, tileNums] at hc ⊢
  generalize (k : ℤ) * ((chartPair 1 (parentsAt v).odd).1 + (chartPair 1 (parentsAt v).even).1)
    = Y
  rcases chartSign_eq_one_or v with he | he <;>
    simp only [he, ↓reduceIte, show ¬ ((-1 : ℤ) = 1) by decide, Set.mem_union,
      Set.mem_setOf_eq] at hc ⊢ <;>
    cases one <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem even_reflJ (v : Word) :
    Even (if (tileNums 1 v).e = 1 then 0 else -reflJ (tileNums 1 v)) := by
  split_ifs
  · exact ⟨0, by ring⟩
  · obtain ⟨m, hm⟩ := tileNums_one_wq_even v
    exact ⟨-(tileNums 1 v).wa + m, by simp only [reflJ]; rw [hm]; ring⟩

/-- A translation that reads the source on the part, up to an affine function, and carries the
part of the source into the part of the child, places it inside the part of the child. -/
private theorem gridPlaced_shift {w u : Word} {t t' : TileType} {off aff : Site}
    {n b α β K : ℤ} (hα : Even α)
    (hin : ∀ c ∈ physPart u t', (c.1 + n, c.2 + b) ∈ physPart w t)
    (h : ∀ c ∈ physPart u t', physGrid w t (c.1 + n) (c.2 + b) =
      physGrid u t' c.1 c.2 + α * c.2 + β * c.1 + K)
    (hm : ((α + 2 * b - β - n, β + n) : Site) = off ∧ ((b, b - β) : Site) = aff) :
    GridPlaced w t u t' off aff := by
  refine ⟨⟨false, n, b, α, β, K⟩, physGrid u t', hα, Or.inl rfl,
    fun c hc => ⟨?_, ?_⟩, ?_⟩
  · simpa only [Placement.cell, Bool.false_eq_true, ↓reduceIte] using hin c hc
  · simp only [Placement.cell, Placement.grid, Bool.false_eq_true, ↓reduceIte, shiftGrid,
      add_sub_cancel_right]
    exact h c hc
  · simpa [Placement.Matches, Placement.vec, Placement.slope] using hm

/-- `J_k` at `v δ 3^N`, with source the odd alternate of `v`: a translation of the physical `J`
of `v` into the part of the child, once its plane vector and gradient are given and the strip
part `J_k`, read in the child's normalized coordinates, lies in the part of the child. -/
theorem Place.wJ {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m0 κ0 : ℤ}
    (hw : Physical (donorWord v one N)) (heps : eps ≤ 1)
    (hG : ∀ J i, physGrid (donorWord v one N) t J i =
      (rectData 1 v one N eps).childGrid (chartSign (donorWord v one N) * J + m0) i + κ0 * i)
    (hκ : Even κ0) {k : ℕ} (hk : k < 2 * N + eps)
    (hpart : ∀ J i, (chartSign (donorWord v one N) * J + m0, i) ∈
      (rectData 1 v one N eps).regionJ k → (J, i) ∈ physPart (donorWord v one N) t)
    {off aff : Site}
    (hm : let D := rectData 1 v one N eps
      let T := tileNums 1 v
      let σ := chartSign (donorWord v one N)
      let τ : ℤ := if one then -1 else 1
      let x0 : ℤ := if one then 2 * D.a else 0
      let y0 : ℤ := if one then D.a else D.q
      let l1 : ℤ := if one then D.b else D.f
      let l2 : ℤ := if one then 2 * D.b else 0
      let s1 : ℤ := if T.e = 1 then 0 else lZeroJ T
      let ρ : ℤ := if T.e = 1 then 0 else -reflJ T
      let π : ℤ := k * (T.e * T.wa) * T.e
      let α := ρ + l2 + κ0
      let β := π + l1 * σ
      let n := σ * (τ * (s1 - x0) - m0)
      let b := y0 + k * D.a
      ((α + 2 * b - β - n, β + n) : Site) = off ∧ ((b, b - β) : Site) = aff) :
    GridPlaced (donorWord v one N) t v .J off aff := by
  have hRule := Place.rule_at hw eps heps
  have hq : 0 < (rectData 1 v one N eps).q := by
    show 0 < (tileNums 1 v).q
    rw [tileNums_one_q]; exact even_num_pos v
  have hσ := chartSign_sq (donorWord v one N)
  have hστ : chartSign (donorWord v one N) = (if one then -1 else 1) * (tileNums 1 v).e :=
    chartSign_donorWord v one N
  have hτ : ((if one then -1 else 1 : ℤ)) * (if one then -1 else 1) = 1 := by
    cases one <;> norm_num
  have hC : ∀ p ∈ ((rectData 1 v one N eps).pieceJ k).region,
      (rectData 1 v one N eps).childGrid p.1 p.2 = (rectData 1 v one N eps).starGrid p.1 p.2 := by
    intro p hp
    rw [hRule _ (RectData.mem_pieces_J_spt (by simpa [RectData.t] using hk)) p hp]
    exact RectData.stripVal_pos_spt hq p.1 p.2
  have hX : ∀ p : ℤ × ℤ, (rectData 1 v one N eps).starGrid p.1 p.2 =
      chartGrid 1 (normJ 1 (tileNums 1 v))
          ((if one then -1 else 1) * p.1 + (if one then 2 * (rectData 1 v one N eps).a else 0))
          (p.2 - (if one then (rectData 1 v one N eps).a else (rectData 1 v one N eps).q)) +
        (if one then (rectData 1 v one N eps).b else (rectData 1 v one N eps).f) * p.1 +
        (if one then 2 * (rectData 1 v one N eps).b else 0) * p.2 +
        (if one then -(2 * (rectData 1 v one N eps).b * (rectData 1 v one N eps).a) - 1
          else 0) := by
    intro p
    have h := argsLink v one N (Or.inl rfl) eps p.1 p.2
    simp only [RectData.ix, rectData_r, Nat.cast_one, Int.ediv_one, one_mul] at h
    rw [h]
    cases one <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring_nf
  have hS : ∀ c ∈ physPart v .J,
      chartGrid 1 (normJ 1 (tileNums 1 v))
          ((tileNums 1 v).e * c.1 + (if (tileNums 1 v).e = 1 then 0 else lZeroJ (tileNums 1 v)))
          (c.2 + k * (rectData 1 v one N eps).a) =
        physGrid v .J c.1 c.2 + (if (tileNums 1 v).e = 1 then 0 else -reflJ (tileNums 1 v)) * c.2 +
          (k * ((tileNums 1 v).e * (tileNums 1 v).wa) * (tileNums 1 v).e) * c.1 +
          k * ((tileNums 1 v).e * (tileNums 1 v).wa) *
            (if (tileNums 1 v).e = 1 then 0 else lZeroJ (tileNums 1 v)) :=
    fun c _ => src_J v k c.1 c.2
  have hα : Even ((if (tileNums 1 v).e = 1 then 0 else -reflJ (tileNums 1 v)) +
      (if one then 2 * (rectData 1 v one N eps).b else 0) + κ0) := by
    refine ((even_reflJ v).add ?_).add hκ
    split_ifs
    · exact even_two_mul _
    · exact ⟨0, by ring⟩
  refine gridPlaced_shift (K := ?K) hα ?hin ?hag hm
  case hag =>
    exact head_core hσ hτ hστ hG hC hX hS reg_J
  case hin =>
    intro c hc
    apply hpart
    have hr := reg_J (one := one) (N := N) (eps := eps) (k := k) c hc
    rw [show ((rectData 1 v one N eps).pieceJ k).region = (rectData 1 v one N eps).regionJ k
      from rfl] at hr
    convert hr using 2
    · linear_combination c.1 * hστ +
        (((if one then -1 else 1 : ℤ) * ((if (tileNums 1 v).e = 1 then 0
          else lZeroJ (tileNums 1 v)) - (if one then 2 * (rectData 1 v one N eps).a else 0)) -
          m0 : ℤ)) * hσ
    · ring

/-! ### The strip parts inside the part of the child -/

/-- The strip part `J_k` (`k < 2N`) of `ε = 0`, read through the normalization of `P` at
`v δ 3^N`, lies in the part of `P`. -/
theorem Place.partIn_P {v : Word} {one : Bool} {N k : ℕ} (hk : k < 2 * N + 0) (J i : ℤ)
    (h : ((tileNums 1 (donorWord v one N)).e * J +
        (if (tileNums 1 (donorWord v one N)).e = 1 then -(rectData 1 v one N 0).c
          else 2 * (tileNums 1 (donorWord v one N)).a - (rectData 1 v one N 0).c), i) ∈
      (rectData 1 v one N 0).regionJ k) :
    (J, i) ∈ physPart (donorWord v one N) .P := by
  have hz := rectData_z_nonneg 1 v one N 0
  have hq := rectData_q_nonneg 1 v one N 0
  have hWa : (tileNums 1 (donorWord v one N)).a =
      (rectData 1 v one N 0).a + (rectData 1 v one N 0).c := by
    rw [TileNums.a, tileNums_donorWord_z 1 v one N 0, tileNums_donorWord_q 1 v one N 0]
  have ha : (rectData 1 v one N 0).a = (rectData 1 v one N 0).z + (rectData 1 v one N 0).q :=
    rfl
  have hc : (rectData 1 v one N 0).c =
      (rectData 1 v one N 0).g + 2 * N * (rectData 1 v one N 0).a := rfl
  have hg : 0 ≤ (rectData 1 v one N 0).g := by
    simp only [RectData.g, rectData_one]; split_ifs <;> omega
  have hka : ((k : ℤ) + 1) * (rectData 1 v one N 0).a ≤ 2 * N * (rectData 1 v one N 0).a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by omega)
  have hk0 : 0 ≤ (k : ℤ) * (rectData 1 v one N 0).a := mul_nonneg (by positivity) (by omega)
  simp only [physPart, normPart, partRegionP, lZero, lZeroP, xyBox, RectData.regionJ,
    Set.mem_setOf_eq, Set.mem_union, Nat.cast_one, one_mul, rectData_r] at h ⊢
  rw [hWa] at h ⊢
  rcases chartSign_eq_one_or (donorWord v one N) with he | he <;>
    simp only [tileNums_e, he, ↓reduceIte, show ¬ ((-1 : ℤ) = 1) by decide] at h ⊢ <;>
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The strip part `J_k` (`k < 2N + 1`) of `ε = 1`, read through the normalization of `H` at
`v δ 3^N`, lies in the part of `H`. -/
theorem Place.partIn_H {v : Word} {one : Bool} {N k : ℕ} (hk : k < 2 * N + 1) (J i : ℤ)
    (h : ((tileNums 1 (donorWord v one N)).e * J +
        (if (tileNums 1 (donorWord v one N)).e = 1 then 0
          else (tileNums 1 (donorWord v one N)).h), i) ∈
      (rectData 1 v one N 1).regionJ k) :
    (J, i) ∈ physPart (donorWord v one N) .H := by
  have hz := rectData_z_nonneg 1 v one N 1
  have hq := rectData_q_nonneg 1 v one N 1
  have hWa : (tileNums 1 (donorWord v one N)).a =
      (rectData 1 v one N 1).a + (rectData 1 v one N 1).c := by
    rw [TileNums.a, tileNums_donorWord_z 1 v one N 1, tileNums_donorWord_q 1 v one N 1]
  have hWh : (tileNums 1 (donorWord v one N)).h =
      2 * (rectData 1 v one N 1).a + (rectData 1 v one N 1).c := by
    rw [TileNums.h, tileNums_donorWord_z 1 v one N 1, tileNums_donorWord_q 1 v one N 1]
  have hWz := tileNums_donorWord_z 1 v one N 1
  have hWq := tileNums_donorWord_q 1 v one N 1
  have ha : (rectData 1 v one N 1).a = (rectData 1 v one N 1).z + (rectData 1 v one N 1).q :=
    rfl
  have hc : (rectData 1 v one N 1).c =
      (rectData 1 v one N 1).g + 2 * N * (rectData 1 v one N 1).a := rfl
  have hg : 0 ≤ (rectData 1 v one N 1).g := by
    simp only [RectData.g, rectData_one]; split_ifs <;> omega
  have hka : (k : ℤ) * (rectData 1 v one N 1).a ≤ 2 * N * (rectData 1 v one N 1).a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 2 * N)) (by omega)
  have hk0 : 0 ≤ (k : ℤ) * (rectData 1 v one N 1).a := mul_nonneg (by positivity) (by omega)
  have hN0 : 0 ≤ (N : ℤ) * (rectData 1 v one N 1).a := mul_nonneg (by positivity) (by omega)
  simp only [physPart, normPart, partRegionH, lZero, lZeroQ, xyBox, RectData.regionJ,
    Set.mem_setOf_eq, Set.mem_union, Nat.cast_one, one_mul, rectData_r] at h ⊢
  rw [hWa, hWh, hWz, hWq] at ⊢
  rw [hWh] at h
  rcases chartSign_eq_one_or (donorWord v one N) with he | he <;>
    simp only [tileNums_e, he, ↓reduceIte, show ¬ ((-1 : ℤ) = 1) by decide] at h ⊢ <;>
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    (by_cases hy : i ≤ (rectData 1 v one N 1).a + (rectData 1 v one N 1).c
     · exact Or.inl ⟨by linarith, by linarith, by linarith, hy⟩
     · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)

end FLatticePaper.Section9.Ident
