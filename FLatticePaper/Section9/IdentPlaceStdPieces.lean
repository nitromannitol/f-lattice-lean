import FLatticePaper.Section9.IdentLeafRead
import FLatticePaper.Section9.SlopeGrid.ChartRectangle
import FLatticePaper.Tiles.JointRot

/-! # Placements in chart one with standard sources: the pieces (fl-a 852–949)

The pieces of Lemma "Placements" for the tiles `P`, `H` read in chart one and the standard
sources `P`, `Q`. At a nonbase physical word `w = v δ 3^N` the rectangle rule
(`rectangleInduction`) gives the child's normalized grid on the pieces `F_*`, `P_k`, `S_*` and
their opposites. The child's physical grid is its normalized grid read through `x = j`
(`e = 1`) or `x = L₀ - j` (`e = -1`) (`normLinkP`, `normLinkH`, `childLinkP`, `childLinkH`); a
standard piece of signed slope `e w` is the physical grid of its source, reflected on its width
when `e = -1` (`stdReflect`). The composite is a translation for the lower pieces and a reversal
for their opposites. The statements `Place.wP`, …, `Place.wSo` place each piece at `v δ 3^N`
once its plane vector and gradient are given; `Place.mem_evenLLeaves_std` lists the stems and
the bridge of the even L-corrections. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.SurgicalDict (offsetP0 offsetQ0 altShifts)
open FLatticePaper.Tiles.SurgicalAlt (coeffOff coeffAffine altQ0Coeff)

/-! ### Placed parts from cell identities -/

/-- A translation that reads the source on the part, up to an affine function, and carries
the part of the source into the part of the child, places it inside the part of the child. -/
private theorem gridPlaced_shift {w u : Word} {t t' : TileType} {off aff : Site}
    {n b α β K : ℤ} (hα : Even α)
    (h : ∀ c ∈ physPart u t', physGrid w t (c.1 + n) (c.2 + b) =
      physGrid u t' c.1 c.2 + α * c.2 + β * c.1 + K)
    (hin : ∀ c ∈ physPart u t', (c.1 + n, c.2 + b) ∈ physPart w t)
    (hm : ((α + 2 * b - β - n, β + n) : Site) = off ∧ ((b, b - β) : Site) = aff) :
    GridPlaced w t u t' off aff := by
  refine ⟨⟨false, n, b, α, β, K⟩, physGrid u t', hα, Or.inl rfl, fun c hc => ⟨?_, ?_⟩, ?_⟩
  · simpa only [Placement.cell, Bool.false_eq_true, ↓reduceIte] using hin c hc
  · simp only [Placement.cell, Placement.grid, Bool.false_eq_true, ↓reduceIte, shiftGrid,
      add_sub_cancel_right]
    exact h c hc
  · simpa [Placement.Matches, Placement.vec, Placement.slope] using hm

/-- A reversal that reads the source on the part, up to an affine function, and carries the
part of the source into the part of the child, places it inside the part of the child. -/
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
  · simpa only [Placement.cell, ↓reduceIte] using hin c hc
  · simp only [Placement.cell, Placement.grid, ↓reduceIte, reverseGrid, sub_sub_cancel]
    rw [h c hc]
    ring
  · simpa [Placement.Matches, Placement.vec, Placement.slope] using hm

/-! ### Standard sources -/

/-- The index box `[0, X] × [0, Y]`. -/
private def box (X Y : ℤ) : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ p.1 ≤ X ∧ 0 ≤ p.2 ∧ p.2 ≤ Y}

/-- The physical odd standard is the standard grid of its fraction. -/
private theorem physGrid_P (u : Word) :
    physGrid u .P = stdGrid 1 (fracOdd u).num ((fracOdd u).den + (fracOdd u).num) := by
  rw [physGrid_eq_chartGrid]
  show chartGrid 1 (nativeP 1 (tileNums 1 u)) = _
  simp only [nativeP, stdGrid, stdProfile, tileNums_one_a, tileNums_one_wa]

/-- The physical even standard is the standard grid of its fraction. -/
private theorem physGrid_Q (u : Word) :
    physGrid u .Q = stdGrid 1 (fracEven u).num ((fracEven u).den + (fracEven u).num) := by
  rw [physGrid_eq_chartGrid]
  show chartGrid 1 (nativeQ 1 (tileNums 1 u)) = _
  simp only [nativeQ, stdGrid, stdProfile, tileNums_one_h, tileNums_one_wh]

/-- The part of the odd standard is the box `[0, 2a] × [0, a]` in either orientation. -/
private theorem physPart_P (u : Word) :
    physPart u .P = box (2 * (fracOdd u).num) (fracOdd u).num := by
  ext p
  simp only [physPart, normPart, partRegionP, xyBox, lZero, lZeroP, tileNums_one_a, box,
    Nat.cast_one, one_mul]
  split_ifs <;> simp only [Set.mem_setOf_eq] <;> omega

/-- The part of the even standard is the box `[0, h]²` in either orientation. -/
private theorem physPart_Q (u : Word) :
    physPart u .Q = box (fracEven u).num (fracEven u).num := by
  ext p
  simp only [physPart, normPart, partRegionQ, xyBox, lZero, lZeroQ, tileNums_one_h, box,
    Nat.cast_one, one_mul]
  split_ifs <;> simp only [Set.mem_setOf_eq] <;> omega

/-- The centre of the half-turn of the odd standard. -/
theorem Place.physCentre_P (u : Word) :
    physCentre u .P = ((fracOdd u).den + (fracOdd u).num + 1,
      3 * (fracOdd u).num + (fracOdd u).den - 1) := by
  simp only [physCentre, physD, physV, Construction.texV1Odd, Construction.texV2]
  ext <;> simp <;> ring

/-- The centre of the half-turn of the even standard. -/
private theorem physCentre_Q (u : Word) :
    physCentre u .Q = ((fracEven u).num + 1, 2 * (fracEven u).num + (fracEven u).den - 1) := by
  simp only [physCentre, physD, physV, Construction.texV1Even, Construction.texV2]
  ext <;> simp <;> ring

/-- The gradient of the half-turn of the odd standard. -/
theorem Place.physSlope_P (u : Word) :
    physSlope u .P = ((fracOdd u).num, -(fracOdd u).den) := by
  simp only [physSlope, physV, hZero, Construction.texV2]
  ext <;> simp <;> omega

/-- The gradient of the half-turn of the even standard. -/
private theorem physSlope_Q (u : Word) :
    physSlope u .Q = ((fracEven u).num, -(fracEven u).den) := by
  simp only [physSlope, physV, hZero, Construction.texV2]
  ext <;> simp <;> omega

/-- A standard of signed slope `e W` read on its part is the standard of slope `W`, reflected
on its width `μ u` when `e = -1`. -/
private theorem std_side {e u W μ : ℤ} (he : e = 1 ∨ e = -1) (hu : u ≠ 0)
    (hμW : (2 : ℤ) ∣ μ * W) (c1 c2 : ℤ) :
    stdGrid 1 u (e * W) (e * c1 + if e = 1 then 0 else μ * u) c2 =
      stdGrid 1 u W c1 c2 + (if e = 1 then 0 else -(μ * W)) * c2 := by
  rcases he with rfl | rfl
  · simp
  · have h := stdReflect (r := 1) (Or.inl rfl) hu (μ := μ) (w := W) (by simp)
      (by simpa [vUnit_one] using hμW)
    simp only [StdReflect, Nat.cast_one, Int.ediv_one] at h
    rw [show (-1 : ℤ) * W = -W by ring, h]
    simp only [show ¬ ((-1 : ℤ) = 1) by decide, ↓reduceIte]
    rw [show μ * u - (-1 * c1 + μ * u) = c1 by ring]
    ring

/-! ### The child's physical grid read through the rectangle rule -/

/-- The shift `0` or `μ u` of a reflection on the width `μ u` (`e = -1`). -/
def Place.sOff (σ X : ℤ) : ℤ := if σ = 1 then 0 else X

/-- The vertical slope `0` or `-μ W` added by that reflection. -/
def Place.rho (σ X : ℤ) : ℤ := if σ = 1 then 0 else -X

/-- The physical `P` of `v δ 3^N` is the child's grid of `ε = 0` read at `e x + m₀`, plus
`κ₀ y`. -/
theorem Place.child_P (v : Word) (one : Bool) (N : ℕ) (J i : ℤ) :
    physGrid (donorWord v one N) .P J i =
      (rectData 1 v one N 0).childGrid ((tileNums 1 (donorWord v one N)).e * J +
          (if (tileNums 1 (donorWord v one N)).e = 1 then -(rectData 1 v one N 0).c
            else 2 * (tileNums 1 (donorWord v one N)).a - (rectData 1 v one N 0).c)) i +
        (if (tileNums 1 (donorWord v one N)).e = 1 then (rectData 1 v one N 0).d
          else (rectData 1 v one N 0).d + 2 * (tileNums 1 (donorWord v one N)).wa) * i := by
  have hC : ChildLinkP 1 v one N := childLinkP v one N (Or.inl rfl)
  have hN : NormLinkP 1 (donorWord v one N) := normLinkP (Or.inl rfl) _
  simp only [ChildLinkP] at hC
  simp only [NormLinkP] at hN
  rw [hC, physGrid_eq_chartGrid]
  show _ = chartGrid 1 (normP 1 _) _ _ - _ + _
  rw [hN]
  simp only [RectData.ix, rectData_r, Nat.cast_one, Int.ediv_one, nativeOf, lZeroP, reflP]
  rcases chartSign_eq_one_or (donorWord v one N) with he | he <;>
    simp only [tileNums_e, he, ↓reduceIte, hReflectGrid, show ¬ ((-1 : ℤ) = 1) by decide]
  · ring_nf
  · ring_nf

/-- The physical `H` of `v δ 3^N` is the child's grid of `ε = 1` read at `e x + m₀`, plus
`κ₀ y`. -/
theorem Place.child_H (v : Word) (one : Bool) (N : ℕ) (J i : ℤ) :
    physGrid (donorWord v one N) .H J i =
      (rectData 1 v one N 1).childGrid ((tileNums 1 (donorWord v one N)).e * J +
          (if (tileNums 1 (donorWord v one N)).e = 1 then 0
            else (tileNums 1 (donorWord v one N)).h)) i +
        (if (tileNums 1 (donorWord v one N)).e = 1 then 0
          else (tileNums 1 (donorWord v one N)).wh) * i := by
  have hC : ChildLinkH 1 v one N := childLinkH v one N 1
  have hN : NormLinkH 1 (donorWord v one N) := normLinkH (Or.inl rfl) _
  simp only [ChildLinkH] at hC
  simp only [NormLinkH] at hN
  rw [hC, physGrid_eq_chartGrid, hN]
  simp only [Nat.cast_one, Int.ediv_one, nativeOf, lZeroQ, reflQ]
  rcases chartSign_eq_one_or (donorWord v one N) with he | he <;>
    simp only [tileNums_e, he, ↓reduceIte, hReflectGrid, show ¬ ((-1 : ℤ) = 1) by decide]
  · ring_nf
  · ring_nf

/-- A lower piece read back to its source: a translation. -/
private theorem direct_core {G CG X S Xv : ℤ → ℤ → ℤ} {R B : Set (ℤ × ℤ)}
    {σ m0 κ0 x0 y0 s1 ρ l1 l2 l0 : ℤ} (hσ : σ * σ = 1)
    (hG : ∀ J i, G J i = CG (σ * J + m0) i + κ0 * i)
    (hC : ∀ p ∈ R, CG p.1 p.2 = Xv p.1 p.2)
    (hX : ∀ p ∈ R, Xv p.1 p.2 = X (p.1 - x0) (p.2 - y0) + l1 * p.1 + l2 * p.2 + l0)
    (hS : ∀ c ∈ B, X (σ * c.1 + s1) c.2 = S c.1 c.2 + ρ * c.2)
    (hR : ∀ c ∈ B, (x0 + σ * c.1 + s1, c.2 + y0) ∈ R) :
    ∀ c ∈ B, G (c.1 + σ * (x0 + s1 - m0)) (c.2 + y0) =
      S c.1 c.2 + (ρ + l2 + κ0) * c.2 + (σ * l1) * c.1 +
        (l1 * (x0 + s1) + l2 * y0 + l0 + κ0 * y0) := by
  intro c hc
  have e1 : σ * (c.1 + σ * (x0 + s1 - m0)) + m0 = x0 + σ * c.1 + s1 := by
    linear_combination (x0 + s1 - m0) * hσ
  have hp := hR c hc
  rw [hG, e1, hC _ hp, hX _ hp]
  simp only
  rw [show x0 + σ * c.1 + s1 - x0 = σ * c.1 + s1 by ring, add_sub_cancel_right, hS c hc]
  ring

/-- An opposite piece read back to its source: a reversal. -/
private theorem opp_core {G CG X S Xv : ℤ → ℤ → ℤ} {R B : Set (ℤ × ℤ)}
    {σ m0 κ0 x0 y0 s1 ρ l1 l2 l0 A2 H ℓ B2 C0 : ℤ} (hσ : σ * σ = 1)
    (hG : ∀ J i, G J i = CG (σ * J + m0) i + κ0 * i)
    (hC : ∀ p : ℤ × ℤ, (A2 - p.1, H - p.2) ∈ R →
      CG p.1 p.2 = Xv (A2 - p.1) (H - p.2) - ℓ * (A2 - p.1) - B2 * (H - p.2) + C0)
    (hX : ∀ p ∈ R, Xv p.1 p.2 = X (p.1 - x0) (p.2 - y0) + l1 * p.1 + l2 * p.2 + l0)
    (hS : ∀ c ∈ B, X (σ * c.1 + s1) c.2 = S c.1 c.2 + ρ * c.2)
    (hR : ∀ c ∈ B, (x0 + σ * c.1 + s1, c.2 + y0) ∈ R) :
    ∀ c ∈ B, G (σ * (A2 - x0 - s1 - m0) - c.1) (H - y0 - c.2) =
      S c.1 c.2 + (ρ + l2 - B2 - κ0) * c.2 + (σ * (l1 - ℓ)) * c.1 +
        ((l1 - ℓ) * (x0 + s1) + (l2 - B2) * y0 + l0 + C0 + κ0 * (H - y0)) := by
  intro c hc
  have e1 : σ * (σ * (A2 - x0 - s1 - m0) - c.1) + m0 = A2 - (x0 + σ * c.1 + s1) := by
    linear_combination (A2 - x0 - s1 - m0) * hσ
  have e2 : H - y0 - c.2 = H - (c.2 + y0) := by ring
  have hp := hR c hc
  have hp' : (A2 - (A2 - (x0 + σ * c.1 + s1)), H - (H - (c.2 + y0))) ∈ R := by
    simpa only [sub_sub_cancel] using hp
  rw [hG, e1, e2, hC (A2 - (x0 + σ * c.1 + s1), H - (c.2 + y0)) hp']
  simp only [sub_sub_cancel]
  rw [hX _ hp]
  simp only
  rw [show x0 + σ * c.1 + s1 - x0 = σ * c.1 + s1 by ring, add_sub_cancel_right, hS c hc]
  ring

/-! ### The six standard pieces -/

private theorem sq_of_sign {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

private theorem even_rho (σ : ℤ) {X : ℤ} (h : Even X) : Even (Place.rho σ X) := by
  unfold Place.rho
  split_ifs
  · exact ⟨0, by ring⟩
  · exact h.neg

/-- The source side of a standard piece: `std_side` in the notation `Place.sOff`, `Place.rho`. -/
theorem Place.std_side' {σ u W μ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hu : u ≠ 0)
    (hμW : (2 : ℤ) ∣ μ * W) (c : ℤ × ℤ) :
    stdGrid 1 u (σ * W) (σ * c.1 + Place.sOff σ (μ * u)) c.2 =
      stdGrid 1 u W c.1 c.2 + Place.rho σ (μ * W) * c.2 :=
  std_side hσ hu hμW c.1 c.2

/-- The rectangle rule on a lower piece. -/
theorem Place.rule_low {D : RectData} (hRule : D.RectRule) {P : SlopeGrid.Piece}
    (hP : P ∈ D.lowerPieces) : ∀ p ∈ P.region, D.childGrid p.1 p.2 = P.val p.1 p.2 :=
  hRule P (by simp [RectData.pieces, hP])

/-- The rectangle rule on the opposite of a lower piece. -/
private theorem rule_opp {D : RectData} (hr : D.r = 1) (hRule : D.RectRule)
    {P : SlopeGrid.Piece} (hP : P ∈ D.lowerPieces) :
    ∀ p : ℤ × ℤ, (2 * D.a - p.1, D.h - p.2) ∈ P.region →
      D.childGrid p.1 p.2 = P.val (2 * D.a - p.1) (D.h - p.2) - D.ell * (2 * D.a - p.1) -
        2 * D.b * (D.h - p.2) + (2 * D.a * D.ell + 1) := by
  intro p hp
  have hmem : D.oppPiece P ∈ D.pieces := by
    simp only [RectData.pieces, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨P, hP, rfl⟩)
  have h := hRule _ hmem p (by simpa [RectData.oppPiece, RectData.oppPt, RectData.ix, hr] using hp)
  rw [h]
  simp only [RectData.oppPiece, RectData.ix, hr, Nat.cast_one, Int.ediv_one, one_mul]
  ring

theorem Place.mem_F {D : RectData} (hg : D.g ≠ 0) : D.pieceF ∈ D.lowerPieces := by
  simp [RectData.lowerPieces, hg]

theorem Place.mem_P {D : RectData} {k : ℕ} (hk : k ≤ D.N) : D.pieceP k ∈ D.lowerPieces := by
  simp only [RectData.lowerPieces, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨k, by omega, rfl⟩)

theorem Place.mem_S {D : RectData} : D.pieceS ∈ D.lowerPieces := by
  simp [RectData.lowerPieces]

private theorem val_F {D : RectData} (hr : D.r = 1) (hq : D.q ≠ 0) (p : ℤ × ℤ) :
    D.pieceF.val p.1 p.2 =
      stdGrid 1 D.g D.f (p.1 - 0) (p.2 - 0) + 0 * p.1 + 0 * p.2 + 0 := by
  simp [RectData.pieceF, RectData.adjF, hq, hr]

private theorem val_P {D : RectData} (hr : D.r = 1) (hq : D.q ≠ 0) (k : ℕ) (p : ℤ × ℤ) :
    (D.pieceP k).val p.1 p.2 =
      stdGrid 1 D.a D.b (p.1 - D.uP k) (p.2 - 0) + 0 * p.1 + (D.f + 2 * k * D.b) * p.2 + 0 := by
  simp [RectData.pieceP, RectData.adjP, RectData.ix, hq, hr]

private theorem val_S {D : RectData} (hr : D.r = 1) (p : ℤ × ℤ) :
    D.pieceS.val p.1 p.2 =
      stdGrid 1 D.c D.d (p.1 - 2 * D.a) (p.2 - D.a) + D.b * p.1 + 2 * D.b * p.2 +
        (-(2 * D.b * D.a) - 1) := by
  simp only [RectData.pieceS, RectData.ix, hr, Nat.cast_one, Int.ediv_one, one_mul]
  ring

private theorem reg_F {D : RectData} (hr : D.r = 1) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ c ∈ box (1 * D.g) D.g, (0 + σ * c.1 + Place.sOff σ (1 * D.g), c.2 + 0) ∈ D.pieceF.region := by
  intro c hc
  simp only [box, Set.mem_setOf_eq] at hc
  simp only [RectData.pieceF, xyBox, hr, Nat.cast_one, one_mul, Set.mem_setOf_eq, Place.sOff]
  rcases hσ with rfl | rfl <;> simp <;> omega

private theorem reg_P {D : RectData} (hr : D.r = 1) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    ∀ c ∈ box (2 * D.a) D.a,
      (D.uP k + σ * c.1 + Place.sOff σ (2 * D.a), c.2 + 0) ∈ (D.pieceP k).region := by
  intro c hc
  simp only [box, Set.mem_setOf_eq] at hc
  simp only [RectData.pieceP, xyBox, hr, Nat.cast_one, one_mul, Set.mem_setOf_eq, Place.sOff]
  rcases hσ with rfl | rfl <;> simp <;> omega

private theorem reg_S {D : RectData} (hr : D.r = 1) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ c ∈ box (1 * D.c) D.c,
      (2 * D.a + σ * c.1 + Place.sOff σ (1 * D.c), c.2 + D.a) ∈ D.pieceS.region := by
  intro c hc
  simp only [box, Set.mem_setOf_eq] at hc
  simp only [RectData.pieceS, xyBox, hr, Nat.cast_one, one_mul, Set.mem_setOf_eq, Place.sOff]
  rcases hσ with rfl | rfl <;> simp <;> omega

/-! ### The part of the child in the child's coordinates -/

/-- The part of the child in the coordinates of the rectangle rule: `[-c, 2a + c] × [0, h]`
for `P` (`ε = 0`), and `[0, h] × [0, h - a] ∪ [-c, 2a] × [a, h]` for `H` (`ε = 1`). -/
def Place.childPart (D : RectData) : Set (ℤ × ℤ) :=
  if D.eps = 0 then {p | -D.c ≤ p.1 ∧ p.1 ≤ 2 * D.a + D.c ∧ 0 ≤ p.2 ∧ p.2 ≤ D.h}
  else {p | (0 ≤ p.1 ∧ p.1 ≤ D.h ∧ 0 ≤ p.2 ∧ p.2 ≤ D.h - D.a) ∨
    (-D.c ≤ p.1 ∧ p.1 ≤ 2 * D.a ∧ D.a ≤ p.2 ∧ p.2 ≤ D.h)}

private theorem nums_in {D : RectData} (hz : 0 ≤ D.z) (hq : 0 ≤ D.q) (heps : D.eps ≤ 1) :
    0 ≤ D.a ∧ 0 ≤ D.g ∧ D.c = D.g + 2 * (D.N : ℤ) * D.a ∧ 0 ≤ (D.N : ℤ) * D.a ∧
      ((D.eps = 0 ∧ D.h = 2 * (D.N : ℤ) * D.a + D.a + D.g) ∨
        (D.eps = 1 ∧ D.h = 2 * (D.N : ℤ) * D.a + 2 * D.a + D.g)) := by
  have ha : 0 ≤ D.a := by simp only [RectData.a]; omega
  refine ⟨ha, ?_, rfl, by positivity, ?_⟩
  · simp only [RectData.g, RectData.a]; split_ifs <;> omega
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp heps with h | h
    · refine Or.inl ⟨h, ?_⟩
      simp only [RectData.h, RectData.t, h]; push_cast; ring
    · refine Or.inr ⟨h, ?_⟩
      simp only [RectData.h, RectData.t, h]; push_cast; ring

/-- The lower pieces lie in the part of the child. -/
theorem Place.sub_low {D : RectData} (hr : D.r = 1) (hz : 0 ≤ D.z) (hq : 0 ≤ D.q)
    (heps : D.eps ≤ 1) {P : SlopeGrid.Piece} (hP : P ∈ D.lowerPieces) :
    ∀ p ∈ P.region, p ∈ Place.childPart D := by
  obtain ⟨ha, hg, hc, hNa, hh⟩ := nums_in hz hq heps
  intro p hp
  simp only [RectData.lowerPieces, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton] at hP
  rcases hP with (hP | ⟨k, hk, rfl⟩) | rfl
  · split_ifs at hP
    · simp at hP
    · simp only [List.mem_singleton] at hP
      subst hP
      simp only [RectData.pieceF, xyBox, hr, Nat.cast_one, one_mul, Set.mem_setOf_eq] at hp
      rcases hh with ⟨he, hh⟩ | ⟨he, hh⟩ <;>
        simp only [Place.childPart, he, ↓reduceIte, one_ne_zero, Set.mem_setOf_eq]
      · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hkN : (k : ℤ) * D.a ≤ (D.N : ℤ) * D.a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp hk) ha
    have hk0 : 0 ≤ (k : ℤ) * D.a := by positivity
    simp only [RectData.pieceP, RectData.uP, xyBox, hr, Nat.cast_one, one_mul,
      Set.mem_setOf_eq] at hp
    rcases hh with ⟨he, hh⟩ | ⟨he, hh⟩ <;>
      simp only [Place.childPart, he, ↓reduceIte, one_ne_zero, Set.mem_setOf_eq]
    · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [RectData.pieceS, xyBox, hr, Nat.cast_one, one_mul, Set.mem_setOf_eq] at hp
    rcases hh with ⟨he, hh⟩ | ⟨he, hh⟩ <;>
      simp only [Place.childPart, he, ↓reduceIte, one_ne_zero, Set.mem_setOf_eq]
    · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The opposites of the lower pieces lie in the part of the child. -/
theorem Place.sub_opp {D : RectData} (hr : D.r = 1) (hz : 0 ≤ D.z) (hq : 0 ≤ D.q)
    (heps : D.eps ≤ 1) {P : SlopeGrid.Piece} (hP : P ∈ D.lowerPieces) :
    ∀ p : ℤ × ℤ, (2 * D.a - p.1, D.h - p.2) ∈ P.region → p ∈ Place.childPart D := by
  obtain ⟨ha, hg, hc, hNa, hh⟩ := nums_in hz hq heps
  intro p hp
  simp only [RectData.lowerPieces, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton] at hP
  rcases hP with (hP | ⟨k, hk, rfl⟩) | rfl
  · split_ifs at hP
    · simp at hP
    · simp only [List.mem_singleton] at hP
      subst hP
      simp only [RectData.pieceF, xyBox, hr, Nat.cast_one, one_mul, Set.mem_setOf_eq] at hp
      rcases hh with ⟨he, hh⟩ | ⟨he, hh⟩ <;>
        simp only [Place.childPart, he, ↓reduceIte, one_ne_zero, Set.mem_setOf_eq]
      · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hkN : (k : ℤ) * D.a ≤ (D.N : ℤ) * D.a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp hk) ha
    have hk0 : 0 ≤ (k : ℤ) * D.a := by positivity
    simp only [RectData.pieceP, RectData.uP, xyBox, hr, Nat.cast_one, one_mul,
      Set.mem_setOf_eq] at hp
    rcases hh with ⟨he, hh⟩ | ⟨he, hh⟩ <;>
      simp only [Place.childPart, he, ↓reduceIte, one_ne_zero, Set.mem_setOf_eq]
    · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [RectData.pieceS, xyBox, hr, Nat.cast_one, one_mul, Set.mem_setOf_eq] at hp
    rcases hh with ⟨he, hh⟩ | ⟨he, hh⟩ <;>
      simp only [Place.childPart, he, ↓reduceIte, one_ne_zero, Set.mem_setOf_eq]
    · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The placed cells of a lower piece: the cells read through the piece. -/
private theorem direct_in {Z R B : Set (ℤ × ℤ)} {σ m0 x0 y0 s1 : ℤ} (hσ : σ * σ = 1)
    (hin : ∀ J i, (σ * J + m0, i) ∈ R → (J, i) ∈ Z)
    (hR : ∀ c ∈ B, (x0 + σ * c.1 + s1, c.2 + y0) ∈ R) :
    ∀ c ∈ B, (c.1 + σ * (x0 + s1 - m0), c.2 + y0) ∈ Z := by
  intro c hc
  have e1 : σ * (c.1 + σ * (x0 + s1 - m0)) + m0 = x0 + σ * c.1 + s1 := by
    linear_combination (x0 + s1 - m0) * hσ
  exact hin _ _ (by rw [e1]; exact hR c hc)

/-- The placed cells of an opposite piece: the cells read through the opposite piece. -/
private theorem opp_in {Z R B : Set (ℤ × ℤ)} {σ m0 x0 y0 s1 A2 H : ℤ} (hσ : σ * σ = 1)
    (hin : ∀ J i, (A2 - (σ * J + m0), H - i) ∈ R → (J, i) ∈ Z)
    (hR : ∀ c ∈ B, (x0 + σ * c.1 + s1, c.2 + y0) ∈ R) :
    ∀ c ∈ B, (σ * (A2 - x0 - s1 - m0) - c.1, H - y0 - c.2) ∈ Z := by
  intro c hc
  have e1 : A2 - (σ * (σ * (A2 - x0 - s1 - m0) - c.1) + m0) = x0 + σ * c.1 + s1 := by
    linear_combination -(A2 - x0 - s1 - m0) * hσ
  have e2 : H - (H - y0 - c.2) = c.2 + y0 := by ring
  exact hin _ _ (by rw [e1, e2]; exact hR c hc)

/-- `F_*`: the even source of size `g` placed by a translation. -/
private theorem placed_F {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m0 κ0 W : ℤ} (hr : D.r = 1) (hq : D.q ≠ 0) (hg : D.g ≠ 0) (hRule : D.RectRule)
    (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J i, physGrid w t J i = D.childGrid (σ * J + m0) i + κ0 * i) (hκ : Even κ0)
    (hsrc : physGrid u .Q = stdGrid 1 D.g W) (hpart : physPart u .Q = box (1 * D.g) D.g)
    (hf : D.f = σ * W) (hW : Even W)
    (hin : ∀ J i, (σ * J + m0, i) ∈ D.pieceF.region → (J, i) ∈ physPart w t)
    (hm : ((Place.rho σ (1 * W) + 0 + κ0 + 2 * 0 - σ * 0 - σ * (0 + Place.sOff σ (1 * D.g) - m0),
        σ * 0 + σ * (0 + Place.sOff σ (1 * D.g) - m0)) : Site) = off ∧
      (((0 : ℤ), 0 - σ * 0) : Site) = aff) :
    GridPlaced w t u .Q off aff := by
  refine gridPlaced_shift (K := ?K)
    (((even_rho σ (by simpa using hW)).add ⟨0, by ring⟩).add hκ) ?hag ?hin hm
  case hin =>
    intro c hc
    rw [hpart] at hc
    exact direct_in (sq_of_sign hσ) hin (reg_F hr hσ) c hc
  case hag =>
  intro c hc
  rw [hpart] at hc
  rw [hsrc]
  exact direct_core (sq_of_sign hσ) hG (Place.rule_low hRule (Place.mem_F hg))
      (fun p _ => val_F hr hq p)
    (fun c _ => by rw [hf]; exact Place.std_side' hσ (by omega) (by simpa using hW.two_dvd) c)
    (reg_F hr hσ) c hc

/-- The opposite of `F_*`: the even source of size `g` placed by a reversal. -/
private theorem placed_F_opp {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m0 κ0 W : ℤ} (hr : D.r = 1) (hq : D.q ≠ 0) (hg : D.g ≠ 0) (hRule : D.RectRule)
    (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J i, physGrid w t J i = D.childGrid (σ * J + m0) i + κ0 * i) (hκ : Even κ0)
    (hsrc : physGrid u .Q = stdGrid 1 D.g W) (hpart : physPart u .Q = box (1 * D.g) D.g)
    (hf : D.f = σ * W) (hW : Even W)
    (hin : ∀ J i, (2 * D.a - (σ * J + m0), D.h - i) ∈ D.pieceF.region →
      (J, i) ∈ physPart w t)
    (hm : ((2 * (D.h - 0) + σ * (0 - D.ell) - σ * (2 * D.a - 0 - Place.sOff σ (1 * D.g) - m0) + 1 -
          (Place.rho σ (1 * W) + 0 - 2 * D.b - κ0),
        σ * (2 * D.a - 0 - Place.sOff σ (1 * D.g) - m0) - 1 - σ * (0 - D.ell)) : Site) =
          off + physCentre u .Q ∧
      ((-(D.h - 0), -((D.h - 0) + σ * (0 - D.ell))) : Site) = -aff - physSlope u .Q) :
    GridPlaced w t u .Q off aff := by
  refine gridPlaced_rev (K := ?K) ((((even_rho σ (by simpa using hW)).add ⟨0, by ring⟩).sub
      (even_two_mul D.b)).sub hκ) ?hag ?hin hm
  case hin =>
    intro c hc
    rw [hpart] at hc
    exact opp_in (sq_of_sign hσ) hin (reg_F hr hσ) c hc
  case hag =>
  intro c hc
  rw [hpart] at hc
  rw [hsrc]
  exact opp_core (sq_of_sign hσ) hG (rule_opp hr hRule (Place.mem_F hg))
      (fun p _ => val_F hr hq p)
    (fun c _ => by rw [hf]; exact Place.std_side' hσ (by omega) (by simpa using hW.two_dvd) c)
    (reg_F hr hσ) c hc

/-- `P_k`: the odd source of size `a` placed by a translation. -/
private theorem placed_P {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m0 κ0 W : ℤ} {k : ℕ} (hr : D.r = 1) (hq : D.q ≠ 0) (hk : k ≤ D.N) (hRule : D.RectRule)
    (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J i, physGrid w t J i = D.childGrid (σ * J + m0) i + κ0 * i) (hκ : Even κ0)
    (hsrc : physGrid u .P = stdGrid 1 D.a W) (hpart : physPart u .P = box (2 * D.a) D.a)
    (hb : D.b = σ * W) (hfe : Even D.f) (ha : D.a ≠ 0)
    (hin : ∀ J i, (σ * J + m0, i) ∈ (D.pieceP k).region → (J, i) ∈ physPart w t)
    (hm : ((Place.rho σ (2 * W) + (D.f + 2 * k * D.b) + κ0 + 2 * 0 - σ * 0 -
          σ * (D.uP k + Place.sOff σ (2 * D.a) - m0),
        σ * 0 + σ * (D.uP k + Place.sOff σ (2 * D.a) - m0)) : Site) = off ∧
      (((0 : ℤ), 0 - σ * 0) : Site) = aff) :
    GridPlaced w t u .P off aff := by
  refine gridPlaced_shift (K := ?K)
    (((even_rho σ (even_two_mul W)).add (hfe.add ⟨k * D.b, by ring⟩)).add hκ) ?hag ?hin hm
  case hin =>
    intro c hc
    rw [hpart] at hc
    exact direct_in (sq_of_sign hσ) hin (reg_P hr hσ k) c hc
  case hag =>
  intro c hc
  rw [hpart] at hc
  rw [hsrc]
  exact direct_core (sq_of_sign hσ) hG (Place.rule_low hRule (Place.mem_P hk))
      (fun p _ => val_P hr hq k p)
    (fun c _ => by rw [hb]; exact Place.std_side' hσ ha (dvd_mul_right 2 W) c)
    (reg_P hr hσ k) c hc

/-- The opposite of `P_k`: the odd source of size `a` placed by a reversal. -/
private theorem placed_P_opp {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m0 κ0 W : ℤ} {k : ℕ} (hr : D.r = 1) (hq : D.q ≠ 0) (hk : k ≤ D.N) (hRule : D.RectRule)
    (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J i, physGrid w t J i = D.childGrid (σ * J + m0) i + κ0 * i) (hκ : Even κ0)
    (hsrc : physGrid u .P = stdGrid 1 D.a W) (hpart : physPart u .P = box (2 * D.a) D.a)
    (hb : D.b = σ * W) (hfe : Even D.f) (ha : D.a ≠ 0)
    (hin : ∀ J i, (2 * D.a - (σ * J + m0), D.h - i) ∈ (D.pieceP k).region →
      (J, i) ∈ physPart w t)
    (hm : ((2 * (D.h - 0) + σ * (0 - D.ell) - σ * (2 * D.a - D.uP k - Place.sOff σ (2 * D.a) - m0) +
          1 - (Place.rho σ (2 * W) + (D.f + 2 * k * D.b) - 2 * D.b - κ0),
        σ * (2 * D.a - D.uP k - Place.sOff σ (2 * D.a) - m0) - 1 - σ * (0 - D.ell)) : Site) =
          off + physCentre u .P ∧
      ((-(D.h - 0), -((D.h - 0) + σ * (0 - D.ell))) : Site) = -aff - physSlope u .P) :
    GridPlaced w t u .P off aff := by
  refine gridPlaced_rev (K := ?K)
    (((((even_rho σ (even_two_mul W)).add (hfe.add ⟨k * D.b, by ring⟩))).sub
      (even_two_mul D.b)).sub hκ) ?hag ?hin hm
  case hin =>
    intro c hc
    rw [hpart] at hc
    exact opp_in (sq_of_sign hσ) hin (reg_P hr hσ k) c hc
  case hag =>
  intro c hc
  rw [hpart] at hc
  rw [hsrc]
  exact opp_core (sq_of_sign hσ) hG (rule_opp hr hRule (Place.mem_P hk))
    (fun p _ => val_P hr hq k p)
    (fun c _ => by rw [hb]; exact Place.std_side' hσ ha (dvd_mul_right 2 W) c)
    (reg_P hr hσ k) c hc

/-- `S_*`: the even source of size `c` placed by a translation. -/
private theorem placed_S {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m0 κ0 W : ℤ} (hr : D.r = 1) (hRule : D.RectRule)
    (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J i, physGrid w t J i = D.childGrid (σ * J + m0) i + κ0 * i) (hκ : Even κ0)
    (hsrc : physGrid u .Q = stdGrid 1 D.c W) (hpart : physPart u .Q = box (1 * D.c) D.c)
    (hd : D.d = σ * W) (hW : Even W) (hc : D.c ≠ 0)
    (hin : ∀ J i, (σ * J + m0, i) ∈ D.pieceS.region → (J, i) ∈ physPart w t)
    (hm : ((Place.rho σ (1 * W) + 2 * D.b + κ0 + 2 * D.a - σ * D.b -
          σ * (2 * D.a + Place.sOff σ (1 * D.c) - m0),
        σ * D.b + σ * (2 * D.a + Place.sOff σ (1 * D.c) - m0)) : Site) = off ∧
      ((D.a, D.a - σ * D.b) : Site) = aff) :
    GridPlaced w t u .Q off aff := by
  refine gridPlaced_shift (K := ?K)
    (((even_rho σ (by simpa using hW)).add (even_two_mul D.b)).add hκ) ?hag ?hin hm
  case hin =>
    intro c hc'
    rw [hpart] at hc'
    exact direct_in (sq_of_sign hσ) hin (reg_S hr hσ) c hc'
  case hag =>
  intro c hc'
  rw [hpart] at hc'
  rw [hsrc]
  exact direct_core (sq_of_sign hσ) hG (Place.rule_low hRule Place.mem_S)
      (fun p _ => val_S hr p)
    (fun c _ => by rw [hd]; exact Place.std_side' hσ hc (by simpa using hW.two_dvd) c)
    (reg_S hr hσ) c hc'

/-- The opposite of `S_*`: the even source of size `c` placed by a reversal. -/
private theorem placed_S_opp {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m0 κ0 W : ℤ} (hr : D.r = 1) (hRule : D.RectRule)
    (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J i, physGrid w t J i = D.childGrid (σ * J + m0) i + κ0 * i) (hκ : Even κ0)
    (hsrc : physGrid u .Q = stdGrid 1 D.c W) (hpart : physPart u .Q = box (1 * D.c) D.c)
    (hd : D.d = σ * W) (hW : Even W) (hc : D.c ≠ 0)
    (hin : ∀ J i, (2 * D.a - (σ * J + m0), D.h - i) ∈ D.pieceS.region →
      (J, i) ∈ physPart w t)
    (hm : ((2 * (D.h - D.a) + σ * (D.b - D.ell) -
          σ * (2 * D.a - 2 * D.a - Place.sOff σ (1 * D.c) - m0) + 1 -
          (Place.rho σ (1 * W) + 2 * D.b - 2 * D.b - κ0),
        σ * (2 * D.a - 2 * D.a - Place.sOff σ (1 * D.c) - m0) - 1 - σ * (D.b - D.ell)) : Site) =
          off + physCentre u .Q ∧
      ((-(D.h - D.a), -((D.h - D.a) + σ * (D.b - D.ell))) : Site) = -aff - physSlope u .Q) :
    GridPlaced w t u .Q off aff := by
  refine gridPlaced_rev (K := ?K)
    ((((even_rho σ (by simpa using hW)).add (even_two_mul D.b)).sub
      (even_two_mul D.b)).sub hκ) ?hag ?hin hm
  case hin =>
    intro c hc'
    rw [hpart] at hc'
    exact opp_in (sq_of_sign hσ) hin (reg_S hr hσ) c hc'
  case hag =>
  intro c hc'
  rw [hpart] at hc'
  rw [hsrc]
  exact opp_core (sq_of_sign hσ) hG (rule_opp hr hRule Place.mem_S)
      (fun p _ => val_S hr p)
    (fun c _ => by rw [hd]; exact Place.std_side' hσ hc (by simpa using hW.two_dvd) c)
    (reg_S hr hσ) c hc'

/-! ### The words `v δ 3^N` -/

/-- The first vector of `w` is odd exactly when the sign of `w` is `-1`. -/
theorem Place.w1Odd_iff (w : Word) : W1Odd w = true ↔ chartSign w = -1 := by
  rw [chartSign_eq_wordSign, wordSign, W1Odd, phase]
  rcases Nat.even_or_odd (w.count Digit.one) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, pow_mul]; simp
  · rw [hk, pow_add, pow_mul]; simp


/-- The letter `δ`. -/
def Place.dl (one : Bool) : Digit := if one then .one else .two

/-- `v δ 3^0 = v δ`. -/
theorem Place.donorWord_zero (v : Word) (one : Bool) : donorWord v one 0 = v ++ [Place.dl one] := by
  simp [donorWord, Place.dl]

/-- `v δ 3^(M+1) = (v δ 3^M) 3`. -/
theorem Place.donorWord_succ (v : Word) (one : Bool) (M : ℕ) :
    donorWord v one (M + 1) = donorWord v one M ++ [Digit.three] := by
  simp [donorWord, List.replicate_succ', List.append_assoc]

private theorem regsAt_dl (v : Word) (one : Bool) :
    regsAt (v ++ [Place.dl one]) = (some v, if one then some v else (regsAt v).2) := by
  rw [JointRot.regsAt_append_singleton]
  cases one <;> rfl

/-- The odd register of `v δ 3^N` is `v`. -/
theorem Place.regsAt_donor_fst (v : Word) (one : Bool) (N : ℕ) :
    (regsAt (donorWord v one N)).1 = some v := by
  induction N with
  | zero => rw [Place.donorWord_zero, regsAt_dl]
  | succ M ih =>
    rw [Place.donorWord_succ, JointRot.regsAt_append_singleton]
    simpa [SurgicalWeak.regStep] using ih

private theorem regsAt_donor_snd_zero (v : Word) (one : Bool) :
    (regsAt (donorWord v one 0)).2 = if one then some v else (regsAt v).2 := by
  rw [Place.donorWord_zero, regsAt_dl]

/-- The even register of `v δ 3^(M+1)` is `v δ 3^M`. -/
theorem Place.regsAt_donor_snd_succ (v : Word) (one : Bool) (M : ℕ) :
    (regsAt (donorWord v one (M + 1))).2 = some (donorWord v one M) := by
  rw [Place.donorWord_succ, JointRot.regsAt_append_singleton]
  rfl

/-- Dropping the last letter of `v δ 3^(M+1)` gives `v δ 3^M`. -/
theorem Place.dropLast_donor_succ (v : Word) (one : Bool) (M : ℕ) :
    (donorWord v one (M + 1)).dropLast = donorWord v one M := by
  rw [Place.donorWord_succ, List.dropLast_concat]

/-- The last letter of `v δ` is `δ`. -/
theorem Place.getLast_donor_zero (v : Word) (one : Bool) :
    (donorWord v one 0).getLast? = some (Place.dl one) := by
  rw [Place.donorWord_zero, List.getLast?_concat]

/-- The last letter of `v δ 3^(M+1)` is `3`. -/
theorem Place.getLast_donor_succ (v : Word) (one : Bool) (M : ℕ) :
    (donorWord v one (M + 1)).getLast? = some Digit.three := by
  rw [Place.donorWord_succ, List.getLast?_concat]

private theorem trailing_donor (v : Word) (one : Bool) (M : ℕ) :
    trailingCount Digit.three (donorWord v one M) = M := by
  induction M with
  | zero => rw [Place.donorWord_zero, JointRot.trailingCount_snoc]; cases one <;> rfl
  | succ M ih => rw [Place.donorWord_succ, JointRot.trailingCount_snoc, if_pos rfl, ih]

private theorem strip_donor (v : Word) (one : Bool) (M : ℕ) :
    stripTrailing Digit.three (donorWord v one M) = v ++ [Place.dl one] := by
  induction M with
  | zero => rw [Place.donorWord_zero, JointRot.stripTrailing_snoc]; cases one <;> rfl
  | succ M ih => rw [Place.donorWord_succ, JointRot.stripTrailing_snoc, if_pos rfl, ih]

/-- A letter `3` keeps the parity of the first vector. -/
theorem Place.w1Odd_donor_succ (v : Word) (one : Bool) (M : ℕ) :
    W1Odd (donorWord v one (M + 1)) = W1Odd (donorWord v one M) := by
  rw [Place.donorWord_succ, W1Odd, W1Odd, JointRot.phase_snoc_three]

/-- The parents of `v δ` are the step of the parents of `v` by `δ`. -/
theorem Place.parentsAt_dl (v : Word) (one : Bool) :
    parentsAt (v ++ [Place.dl one]) = (parentsAt v).step (Place.dl one) :=
  parentsAt_append_singleton v (Place.dl one)

/-- In a physical word `v 2 3^N` the origin `v` is not a word of twos only. -/
private theorem not_all_two_of_physical {v : Word} {N : ℕ}
    (hw : Physical (donorWord v false N)) :
    ¬ (!(v ++ [Place.dl false]).isEmpty &&
        (v ++ [Place.dl false]).all (fun d => decide (d = Digit.two))) =
      true := by
  intro h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    decide_eq_true_eq] at h
  rcases v with _ | ⟨d, v'⟩
  · rcases hw with h0 | h0 | h0 <;> simp [donorWord] at h0
  · have hd := h.2 d (by simp)
    subst hd
    rcases hw with h0 | h0 | h0 <;> simp [donorWord] at h0

/-! ### The leaves of the even L-corrections with standard sources -/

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

/-- The leaves of the even L-correction `T^{L,±}(q_0)` at `v δ 3^M` whose source is a standard:
the stems `P` of `v` at `j K₁` (`j ≤ M`) and the bridge `Q` at `M K₁ + K₂`. -/
theorem Place.mem_evenLLeaves_std {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    (hw : Physical (donorWord v one M)) {plus elong : Bool} {l : Leaf}
    (hl : l ∈ evenLLeaves f (donorWord v one M) plus elong) {u : Word} {t' : TileType}
    (hsrc : l.src = some (u, t')) (hs : StdType t') :
    (∃ j : ℕ, j ≤ M ∧
      l.piece.off = evenLInitOff (donorWord v one M) plus +
        altOff (v ++ [Place.dl one])
          ((j : ℤ) • (evenKCoeff (W1Odd (donorWord v one M)) plus !one).1) ∧
      l.piece.aff = evenLInitAff (donorWord v one M) plus +
        altAff (v ++ [Place.dl one])
          ((j : ℤ) • (evenKCoeff (W1Odd (donorWord v one M)) plus !one).1) ∧
      u = v ∧ t' = .P) ∨
    (l.piece.off = evenLInitOff (donorWord v one M) plus +
        altOff (v ++ [Place.dl one])
          ((M : ℤ) • (evenKCoeff (W1Odd (donorWord v one M)) plus !one).1 +
          (evenKCoeff (W1Odd (donorWord v one M)) plus !one).2.1) ∧
      l.piece.aff = evenLInitAff (donorWord v one M) plus +
        altAff (v ++ [Place.dl one])
          ((M : ℤ) • (evenKCoeff (W1Odd (donorWord v one M)) plus !one).1 +
          (evenKCoeff (W1Odd (donorWord v one M)) plus !one).2.1) ∧
      (regsAt (v ++ [Place.dl one])).2 = some u ∧ t' = .Q) := by
  have hd : (!(v ++ [Place.dl one]).isEmpty &&
      (v ++ [Place.dl one]).all (fun d => decide (d = Digit.two))) = false := by
    cases one
    · simpa using not_all_two_of_physical hw
    · simp [Place.dl]
  have hs2 : decide ((v ++ [Place.dl one]).getLast? = some Digit.two) = !one := by
    cases one <;> simp [Place.dl]
  simp only [evenLLeaves, evenLPieces, evenLSrcs, strip_donor, trailing_donor, hd, hs2,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hl
  rw [List.zipWith_append (by simp), List.zipWith_append (by simp)] at hl
  simp only [List.mem_append, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.mem_singleton] at hl
  rcases hl with (hl | hl) | hl
  · obtain ⟨p, hp, rfl⟩ := mem_zipWith_replicate hl
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    left
    simp only [regSrc, regsAt_dl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsrc
    exact ⟨j, by omega, rfl, rfl, hsrc.1.symm, hsrc.2.symm⟩
  · subst hl
    right
    simp only [regSrc] at hsrc
    obtain ⟨u', hu', hsrc'⟩ := Option.map_eq_some_iff.mp hsrc
    simp only [Prod.mk.injEq] at hsrc'
    exact ⟨rfl, rfl, by rw [hu', hsrc'.1], hsrc'.2.symm⟩
  · obtain ⟨p, -, rfl⟩ := mem_zipWith_replicate hl
    simp only [regSrc, regsAt_dl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsrc
    rcases hs with h | h <;> rw [← hsrc.2] at h <;> cases h

/-! ### The numbers of the rectangle rule at `v δ 3^N` -/

/-- The rectangle rule at a nonbase physical word. -/
theorem Place.rule_at {v : Word} {one : Bool} {N : ℕ} (hw : Physical (donorWord v one N))
    (eps : ℕ) (heps : eps ≤ 1) : (rectData 1 v one N eps).RectRule := by
  have hc : IsChartWord 1 (donorWord v one N) := (isChartWord_one_iff _).2 hw
  exact (rectangleInduction _ hc).1.1 (not_isBase_of_chart_one hc) v one N rfl eps heps

/-- The numbers of `rectData` in terms of the fractions of the sources. -/
private theorem facts (v : Word) (one : Bool) (N eps : ℕ) :
    (rectData 1 v one N eps).r = 1 ∧ (rectData 1 v one N eps).q ≠ 0 ∧
      (rectData 1 v one N eps).a ≠ 0 ∧ (rectData 1 v one N eps).g ≠ 0 ∧
      (rectData 1 v one N eps).c ≠ 0 ∧ Even (rectData 1 v one N eps).f ∧
      (rectData 1 v one N eps).N = N ∧
      (rectData 1 v one N eps).a = (fracOdd v).num ∧
      (rectData 1 v one N eps).b =
        chartSign (donorWord v one N) * ((fracOdd v).den + (fracOdd v).num) ∧
      (rectData 1 v one N eps).g = (parentsAt (v ++ [Place.dl one])).even.num ∧
      (rectData 1 v one N eps).f = chartSign (donorWord v one N) *
        ((parentsAt (v ++ [Place.dl one])).even.den + (parentsAt (v ++ [Place.dl one])).even.num) ∧
      (rectData 1 v one N eps).c = (parentsAt (donorWord v one N)).even.num ∧
      (rectData 1 v one N eps).d = chartSign (donorWord v one N) *
        ((parentsAt (donorWord v one N)).even.den + (parentsAt (donorWord v one N)).even.num) := by
  have hz := odd_num_nonneg v
  have hq := even_num_pos v
  have hfe := (rectData_chart_one (v := v) (one := one) (N := N) (eps := eps)).2.1
  have hcq := tileNums_donorWord_q 1 v one N eps
  have hd := rectData_d_eq 1 v one N eps
  simp only [tileNums, chartPair, ↓reduceIte] at hcq hd
  have ha : (rectData 1 v one N eps).a = (parentsAt v).odd.num + (parentsAt v).even.num := by
    simp [RectData.a, rectData, chartPair]
  have hg : (rectData 1 v one N eps).g = (parentsAt (v ++ [Place.dl one])).even.num := by
    rw [Place.parentsAt_dl]
    cases one <;> simp [RectData.g, RectData.a, rectData, chartPair, Place.dl, Parents.step,
      Parents.current, Parents.combine] <;> ring
  have hc : (rectData 1 v one N eps).c = (rectData 1 v one N eps).g +
      2 * N * (rectData 1 v one N eps).a := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, hfe, rfl, ?_, ?_, hg, ?_, hcq.symm, hd⟩
  · simp only [rectData, chartPair, ↓reduceIte]; omega
  · omega
  · rw [hg, Place.parentsAt_dl]
    cases one <;> simp [Place.dl, Parents.step, Parents.current, Parents.combine] <;> omega
  · rw [hc, hg, ha]
    have : 0 ≤ 2 * (N : ℤ) * ((parentsAt v).odd.num + (parentsAt v).even.num) := by positivity
    rw [Place.parentsAt_dl]
    cases one <;> simp [Place.dl, Parents.step, Parents.current, Parents.combine] <;> omega
  · rw [ha]; simp [fracOdd, Parents.current, Parents.combine]
  · simp [RectData.b, rectData, chartPair, fracOdd, Parents.current, Parents.combine]; ring
  · rw [Place.parentsAt_dl]
    cases one <;> simp [RectData.f, rectData, chartPair, Place.dl, Parents.step, Parents.current,
      Parents.combine] <;> ring

private theorem even_W (x : Word) : Even ((parentsAt x).even.den + (parentsAt x).even.num) :=
  Int.even_iff.mpr (by have := even_parity' x; omega)

/-- The cells `(J, i)` whose image `(e J + m₀, i)` in the child's coordinates lies in the part
of the child are in the part of the tile `t` at `v δ 3^N`. -/
def Place.InChild (v : Word) (one : Bool) (N eps : ℕ) (t : TileType) (m0 : ℤ) : Prop :=
  ∀ J i, (chartSign (donorWord v one N) * J + m0, i) ∈ Place.childPart (rectData 1 v one N eps) →
    (J, i) ∈ physPart (donorWord v one N) t

private theorem hin_low {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m0 : ℤ}
    (heps : eps ≤ 1) (hin : Place.InChild v one N eps t m0) {P : SlopeGrid.Piece}
    (hP : P ∈ (rectData 1 v one N eps).lowerPieces) :
    ∀ J i, (chartSign (donorWord v one N) * J + m0, i) ∈ P.region →
      (J, i) ∈ physPart (donorWord v one N) t :=
  fun J i h => hin J i (Place.sub_low rfl (rectData_z_nonneg ..) (rectData_q_nonneg ..) heps hP _ h)

private theorem hin_opp {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m0 : ℤ}
    (heps : eps ≤ 1) (hin : Place.InChild v one N eps t m0) {P : SlopeGrid.Piece}
    (hP : P ∈ (rectData 1 v one N eps).lowerPieces) :
    ∀ J i, (2 * (rectData 1 v one N eps).a - (chartSign (donorWord v one N) * J + m0),
      (rectData 1 v one N eps).h - i) ∈ P.region → (J, i) ∈ physPart (donorWord v one N) t :=
  fun J i h => hin J i (Place.sub_opp rfl (rectData_z_nonneg ..) (rectData_q_nonneg ..) heps hP _ h)

/-- `P_k` at `v δ 3^N`. -/
theorem Place.wP {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m0 κ0 : ℤ}
    (hw : Physical (donorWord v one N)) (heps : eps ≤ 1)
    (hG : ∀ J i, physGrid (donorWord v one N) t J i =
      (rectData 1 v one N eps).childGrid (chartSign (donorWord v one N) * J + m0) i + κ0 * i)
    (hκ : Even κ0) (hin : Place.InChild v one N eps t m0)
    {k : ℕ} (hk : k ≤ N) {off aff : Site}
    (hm : let D := rectData 1 v one N eps
      let σ := chartSign (donorWord v one N)
      let W := (fracOdd v).den + (fracOdd v).num
      ((Place.rho σ (2 * W) + (D.f + 2 * k * D.b) + κ0 + 2 * 0 - σ * 0 -
          σ * (D.uP k + Place.sOff σ (2 * D.a) - m0),
        σ * 0 + σ * (D.uP k + Place.sOff σ (2 * D.a) - m0)) : Site) = off ∧
      (((0 : ℤ), 0 - σ * 0) : Site) = aff) :
    GridPlaced (donorWord v one N) t v .P off aff := by
  obtain ⟨hr, hq, ha, -, -, hfe, hN, haF, hb, -⟩ := facts v one N eps
  exact placed_P hr hq (by rw [hN]; exact hk) (Place.rule_at hw eps heps)
      (chartSign_eq_one_or _) hG
    hκ (by rw [physGrid_P, haF]) (by rw [physPart_P, haF]) hb hfe ha
    (hin_low heps hin (Place.mem_P (by rw [hN]; exact hk))) hm

/-- The opposite of `P_k` at `v δ 3^N`. -/
theorem Place.wPo {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m0 κ0 : ℤ}
    (hw : Physical (donorWord v one N)) (heps : eps ≤ 1)
    (hG : ∀ J i, physGrid (donorWord v one N) t J i =
      (rectData 1 v one N eps).childGrid (chartSign (donorWord v one N) * J + m0) i + κ0 * i)
    (hκ : Even κ0) (hin : Place.InChild v one N eps t m0)
    {k : ℕ} (hk : k ≤ N) {off aff : Site}
    (hm : let D := rectData 1 v one N eps
      let σ := chartSign (donorWord v one N)
      let W := (fracOdd v).den + (fracOdd v).num
      ((2 * (D.h - 0) + σ * (0 - D.ell) - σ * (2 * D.a - D.uP k - Place.sOff σ (2 * D.a) - m0) +
          1 - (Place.rho σ (2 * W) + (D.f + 2 * k * D.b) - 2 * D.b - κ0),
        σ * (2 * D.a - D.uP k - Place.sOff σ (2 * D.a) - m0) - 1 - σ * (0 - D.ell)) : Site) =
          off + physCentre v .P ∧
      ((-(D.h - 0), -((D.h - 0) + σ * (0 - D.ell))) : Site) = -aff - physSlope v .P) :
    GridPlaced (donorWord v one N) t v .P off aff := by
  obtain ⟨hr, hq, ha, -, -, hfe, hN, haF, hb, -⟩ := facts v one N eps
  exact placed_P_opp hr hq (by rw [hN]; exact hk) (Place.rule_at hw eps heps)
      (chartSign_eq_one_or _)
    hG hκ (by rw [physGrid_P, haF]) (by rw [physPart_P, haF]) hb hfe ha
    (hin_opp heps hin (Place.mem_P (by rw [hN]; exact hk))) hm

/-- `F_*` at `v δ 3^N`, with source the even register of `v δ`. -/
theorem Place.wF {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m0 κ0 : ℤ}
    (hw : Physical (donorWord v one N)) (heps : eps ≤ 1)
    (hG : ∀ J i, physGrid (donorWord v one N) t J i =
      (rectData 1 v one N eps).childGrid (chartSign (donorWord v one N) * J + m0) i + κ0 * i)
    (hκ : Even κ0) (hin : Place.InChild v one N eps t m0)
    {u : Word} (hu : (regsAt (v ++ [Place.dl one])).2 = some u) {off aff : Site}
    (hm : let D := rectData 1 v one N eps
      let σ := chartSign (donorWord v one N)
      let W := (parentsAt (v ++ [Place.dl one])).even.den +
        (parentsAt (v ++ [Place.dl one])).even.num
      ((Place.rho σ (1 * W) + 0 + κ0 + 2 * 0 - σ * 0 - σ * (0 + Place.sOff σ (1 * D.g) - m0),
        σ * 0 + σ * (0 + Place.sOff σ (1 * D.g) - m0)) : Site) = off ∧
      (((0 : ℤ), 0 - σ * 0) : Site) = aff) :
    GridPlaced (donorWord v one N) t u .Q off aff := by
  obtain ⟨hr, hq, -, hg, -, -, -, -, -, hgF, hf, -⟩ := facts v one N eps
  have hF : fracEven u = (parentsAt (v ++ [Place.dl one])).even :=
    (JointRot.parents_of_regs _).2 u hu
  exact placed_F hr hq hg (Place.rule_at hw eps heps) (chartSign_eq_one_or _) hG hκ
    (by rw [physGrid_Q, hF, hgF]) (by rw [physPart_Q, hF, hgF, one_mul]) hf (even_W _)
    (hin_low heps hin (Place.mem_F hg)) hm

/-- The opposite of `F_*` at `v δ 3^N`. -/
theorem Place.wFo {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m0 κ0 : ℤ}
    (hw : Physical (donorWord v one N)) (heps : eps ≤ 1)
    (hG : ∀ J i, physGrid (donorWord v one N) t J i =
      (rectData 1 v one N eps).childGrid (chartSign (donorWord v one N) * J + m0) i + κ0 * i)
    (hκ : Even κ0) (hin : Place.InChild v one N eps t m0)
    {u : Word} (hu : (regsAt (v ++ [Place.dl one])).2 = some u) {off aff : Site}
    (hm : let D := rectData 1 v one N eps
      let σ := chartSign (donorWord v one N)
      let F := (parentsAt (v ++ [Place.dl one])).even
      let W := F.den + F.num
      ((2 * (D.h - 0) + σ * (0 - D.ell) - σ * (2 * D.a - 0 - Place.sOff σ (1 * D.g) - m0) + 1 -
          (Place.rho σ (1 * W) + 0 - 2 * D.b - κ0),
        σ * (2 * D.a - 0 - Place.sOff σ (1 * D.g) - m0) - 1 - σ * (0 - D.ell)) : Site) =
          off + (F.num + 1, 2 * F.num + F.den - 1) ∧
      ((-(D.h - 0), -((D.h - 0) + σ * (0 - D.ell))) : Site) = -aff - (F.num, -F.den)) :
    GridPlaced (donorWord v one N) t u .Q off aff := by
  obtain ⟨hr, hq, -, hg, -, -, -, -, -, hgF, hf, -⟩ := facts v one N eps
  have hF : fracEven u = (parentsAt (v ++ [Place.dl one])).even :=
    (JointRot.parents_of_regs _).2 u hu
  refine placed_F_opp hr hq hg (Place.rule_at hw eps heps) (chartSign_eq_one_or _) hG hκ
    (by rw [physGrid_Q, hF, hgF]) (by rw [physPart_Q, hF, hgF, one_mul]) hf (even_W _)
    (hin_opp heps hin (Place.mem_F hg)) ?_
  rw [physCentre_Q, physSlope_Q, hF]
  exact hm

/-- `S_*` at `v δ 3^N`, with source the even register of `v δ 3^N`. -/
theorem Place.wS {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m0 κ0 : ℤ}
    (hw : Physical (donorWord v one N)) (heps : eps ≤ 1)
    (hG : ∀ J i, physGrid (donorWord v one N) t J i =
      (rectData 1 v one N eps).childGrid (chartSign (donorWord v one N) * J + m0) i + κ0 * i)
    (hκ : Even κ0) (hin : Place.InChild v one N eps t m0)
    {u : Word} (hu : (regsAt (donorWord v one N)).2 = some u) {off aff : Site}
    (hm : let D := rectData 1 v one N eps
      let σ := chartSign (donorWord v one N)
      let W := (parentsAt (donorWord v one N)).even.den + (parentsAt (donorWord v one N)).even.num
      ((Place.rho σ (1 * W) + 2 * D.b + κ0 + 2 * D.a - σ * D.b -
          σ * (2 * D.a + Place.sOff σ (1 * D.c) - m0),
        σ * D.b + σ * (2 * D.a + Place.sOff σ (1 * D.c) - m0)) : Site) = off ∧
      ((D.a, D.a - σ * D.b) : Site) = aff) :
    GridPlaced (donorWord v one N) t u .Q off aff := by
  obtain ⟨hr, -, -, -, hc, -, -, -, -, -, -, hcF, hd⟩ := facts v one N eps
  have hF : fracEven u = (parentsAt (donorWord v one N)).even :=
    (JointRot.parents_of_regs _).2 u hu
  exact placed_S hr (Place.rule_at hw eps heps) (chartSign_eq_one_or _) hG hκ
    (by rw [physGrid_Q, hF, hcF]) (by rw [physPart_Q, hF, hcF, one_mul]) hd (even_W _) hc
    (hin_low heps hin Place.mem_S) hm

/-- The opposite of `S_*` at `v δ 3^N`. -/
theorem Place.wSo {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m0 κ0 : ℤ}
    (hw : Physical (donorWord v one N)) (heps : eps ≤ 1)
    (hG : ∀ J i, physGrid (donorWord v one N) t J i =
      (rectData 1 v one N eps).childGrid (chartSign (donorWord v one N) * J + m0) i + κ0 * i)
    (hκ : Even κ0) (hin : Place.InChild v one N eps t m0)
    {u : Word} (hu : (regsAt (donorWord v one N)).2 = some u) {off aff : Site}
    (hm : let D := rectData 1 v one N eps
      let σ := chartSign (donorWord v one N)
      let F := (parentsAt (donorWord v one N)).even
      let W := F.den + F.num
      ((2 * (D.h - D.a) + σ * (D.b - D.ell) -
          σ * (2 * D.a - 2 * D.a - Place.sOff σ (1 * D.c) - m0) + 1 -
          (Place.rho σ (1 * W) + 2 * D.b - 2 * D.b - κ0),
        σ * (2 * D.a - 2 * D.a - Place.sOff σ (1 * D.c) - m0) - 1 - σ * (D.b - D.ell)) : Site) =
          off + (F.num + 1, 2 * F.num + F.den - 1) ∧
      ((-(D.h - D.a), -((D.h - D.a) + σ * (D.b - D.ell))) : Site) = -aff - (F.num, -F.den)) :
    GridPlaced (donorWord v one N) t u .Q off aff := by
  obtain ⟨hr, -, -, -, hc, -, -, -, -, -, -, hcF, hd⟩ := facts v one N eps
  have hF : fracEven u = (parentsAt (donorWord v one N)).even :=
    (JointRot.parents_of_regs _).2 u hu
  refine placed_S_opp hr (Place.rule_at hw eps heps) (chartSign_eq_one_or _) hG hκ
    (by rw [physGrid_Q, hF, hcF]) (by rw [physPart_Q, hF, hcF, one_mul]) hd (even_W _) hc
    (hin_opp heps hin Place.mem_S) ?_
  rw [physCentre_Q, physSlope_Q, hF]
  exact hm

end FLatticePaper.Section9.Ident
