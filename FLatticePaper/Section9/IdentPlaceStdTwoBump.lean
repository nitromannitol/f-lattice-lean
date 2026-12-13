import FLatticePaper.Section9.IdentPlaceStdTwoPieces

/-! # Placements in chart two with standard sources: the raised corners (Section 9.5, Lemma 9.7)

At `q = 0` (the words `v ∈ 3^*`) the rectangle rule of chart two raises a corner of `F_*`
(`δ = 1`) or of `P_0` (`δ = 2`). The source of that piece is then the base word `v`, and the
raised cell of the child is a raised corner of the source part (`PartVariant`). The statements
`Place.w2Fq`, …, `Place.w2Poq` place `F_*`, `P_k` and their opposites at every `v δ̃ 2^N`;
`Place.mem_oddLLeaves_std` lists the stems and the bridge of the odd L-corrections. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.Standard (swapW)

/-- A translation that reads the source with a unit increase at a corner of its base part,
inside the part of the tile. -/
private theorem gridPlaced_shiftB {w u : Word} {t t' : TileType} {off aff : Site}
    {n b α β K : ℤ} {c0 : ℤ × ℤ} (hα : Even α) (hbase : Standard.IsBase u)
    (hc0 : c0 ∈ baseCorners t')
    (h : ∀ c ∈ physPart u t', physGrid w t (c.1 + n) (c.2 + b) =
      Ident.bump c0 (physGrid u t') c.1 c.2 + α * c.2 + β * c.1 + K)
    (hin : ∀ c ∈ physPart u t', (c.1 + n, c.2 + b) ∈ physPart w t)
    (hm : ((α + 2 * b - β - n, β + n) : Site) = off ∧ ((b, b - β) : Site) = aff) :
    GridPlaced w t u t' off aff := by
  refine ⟨⟨false, n, b, α, β, K⟩, Ident.bump c0 (physGrid u t'), hα,
    Or.inr ⟨hbase, c0, hc0, rfl⟩, fun c hc => ⟨?_, ?_⟩, ?_⟩
  · simp only [Placement.cell, Bool.false_eq_true, ↓reduceIte]
    exact hin c hc
  · simp only [Placement.cell, Placement.grid, Bool.false_eq_true, ↓reduceIte, shiftGrid,
      add_sub_cancel_right]
    exact h c hc
  · simpa [Placement.Matches, Placement.vec, Placement.slope] using hm

/-- A reversal that reads the source with a unit increase at a corner of its base part,
inside the part of the tile. -/
private theorem gridPlaced_revB {w u : Word} {t t' : TileType} {off aff : Site}
    {n b α β K : ℤ} {c0 : ℤ × ℤ} (hα : Even α) (hbase : Standard.IsBase u)
    (hc0 : c0 ∈ baseCorners t')
    (h : ∀ c ∈ physPart u t', physGrid w t (n - c.1) (b - c.2) =
      Ident.bump c0 (physGrid u t') c.1 c.2 + α * c.2 + β * c.1 + K)
    (hin : ∀ c ∈ physPart u t', (n - c.1, b - c.2) ∈ physPart w t)
    (hm : ((2 * b + β - n + 1 - α, n - 1 - β) : Site) = off + physCentre u t' ∧
      ((-b, -(b + β)) : Site) = -aff - physSlope u t') :
    GridPlaced w t u t' off aff := by
  refine ⟨⟨true, n, b, α, β, K + α * b + β * n⟩, Ident.bump c0 (physGrid u t'), hα,
    Or.inr ⟨hbase, c0, hc0, rfl⟩, fun c hc => ⟨?_, ?_⟩, ?_⟩
  · simp only [Placement.cell, ↓reduceIte]
    exact hin c hc
  · simp only [Placement.cell, Placement.grid, ↓reduceIte, reverseGrid, sub_sub_cancel]
    rw [h c hc]
    ring
  · simpa [Placement.Matches, Placement.vec, Placement.slope] using hm

/-- `F_*` at `q = 0`, `δ = 1`: the raised corner of the child is a raised corner of the
source. -/
private theorem placed2_Fb {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m1 m0 κ1 κ0 K0 W : ℤ} (hr : D.r = 2) (hRule : D.RectRule) (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J I, physGrid w t J I = D.childGrid (m1 - I) (σ * J + m0) + κ1 * J + κ0 * I + K0)
    (hκ : Even κ0) (hP : Place.PartIn D w t σ m1 m0) {g' : ℤ} (hq0 : D.q = 0)
    (hone : D.one = true) (hg0 : D.g ≠ 0)
    (hg : D.g = 2 * g') (hg' : g' ≠ 0)
    (hsrc : physGrid u .P = stdGrid 1 g' W) (hpart : physPart u .P = Place.box (2 * g') g')
    (hf : -D.f = σ * W) (hbase : Standard.IsBase u) {c0 : ℤ × ℤ} (hc0 : c0 ∈ baseCorners .P)
    (hpt : ∀ c ∈ Place.box (2 * g') g', SlopeGrid.bump (D.ix D.g, D.g) (0 + g' - c.2)
      (σ * c.1 + Place.sOff σ (2 * g') + 0) = if (c.1, c.2) = c0 then 1 else 0)
    (hm : ((Place.rho σ (2 * W) - 0 + κ0) + 2 * (m1 - 0 - g') - (σ * (D.f + 0) + κ1) -
          σ * (Place.sOff σ (2 * g') + 0 - m0),
        (σ * (D.f + 0) + κ1) + σ * (Place.sOff σ (2 * g') + 0 - m0)) = off ∧
      ((m1 - 0 - g', (m1 - 0 - g') - (σ * (D.f + 0) + κ1)) : Site) = aff) :
    GridPlaced w t u .P off aff := by
  obtain ⟨U, hUl, hUs, hin⟩ := hP
  have hσ2 := Place.sq_of_sign2 hσ
  refine gridPlaced_shiftB (K := D.f * Place.sOff σ (2 * g') +
      κ1 * (σ * (Place.sOff σ (2 * g') + 0 - m0)) + κ0 * (m1 - 0 - g') + K0)
    (((Place.even_rho2 σ (even_two_mul W)).sub (⟨0, rfl⟩ : Even (0 : ℤ))).add hκ) hbase hc0
    (fun c hc => ?_) ?hin hm
  case hin =>
    intro c hc
    rw [hpart] at hc
    exact Place.in_low (Place.sq_of_sign2 hσ) hin (hUl _ (Place.mem_F hg0))
      (Place.reg_F2 hr hσ hg) c hc
  rw [hpart] at hc
  have key := Place.direct2
    (G := fun J I => physGrid w t J I - SlopeGrid.bump (D.ix D.g, D.g) (m1 - I) (σ * J + m0))
    (CG := fun j i => D.childGrid j i - SlopeGrid.bump (D.ix D.g, D.g) j i)
    (Xv := fun j i => stdGrid 2 D.g D.f (j - 0) (i - 0) + 0 * j + 0 * i + 0)
    (S := physGrid u .P) (m1 := m1) (m0 := m0) (κ1 := κ1) (κ0 := κ0) (K0 := K0) (x0 := 0)
    (y0 := 0) (pp := g') (β2 := D.f) (s1 := Place.sOff σ (2 * g')) (ρ := Place.rho σ (2 * W))
    (l1 := 0) (l2 := 0) (l0 := 0) (R := D.pieceF.region) hσ2 (fun J I => by rw [hG]; ring)
    (fun p hp => by
      rw [Place.rule_low hRule (Place.mem_F hg0) p hp]
      simp [RectData.pieceF, RectData.adjF, hq0, hone, hr])
    (fun p _ => rfl)
    (fun j i => by rw [hg]; exact Place.swap_std_P hg' j i)
    (fun c _ => by rw [hf, hsrc]; exact Place.std_side' hσ hg' (dvd_mul_right 2 W) c)
    (Place.reg_F2 hr hσ hg) c hc
  have e1 : m1 - (c.2 + (m1 - 0 - g')) = 0 + g' - c.2 := by ring
  have e2 : σ * (c.1 + σ * (Place.sOff σ (2 * g') + 0 - m0)) + m0 =
      σ * c.1 + Place.sOff σ (2 * g') + 0 := by
    linear_combination (Place.sOff σ (2 * g') + 0 - m0) * hσ2
  rw [e1, e2, hpt c hc] at key
  simp only [Ident.bump]
  linear_combination key

/-- The opposite of `F_*` at `q = 0`, `δ = 1`. -/
private theorem placed2_Fob {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m1 m0 κ1 κ0 K0 W : ℤ} (hr : D.r = 2) (hRule : D.RectRule) (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J I, physGrid w t J I = D.childGrid (m1 - I) (σ * J + m0) + κ1 * J + κ0 * I + K0)
    (hκ : Even κ0) (hP : Place.PartIn D w t σ m1 m0) {g' : ℤ} (hq0 : D.q = 0)
    (hone : D.one = true) (hg0 : D.g ≠ 0)
    (hg : D.g = 2 * g') (hg' : g' ≠ 0)
    (hsrc : physGrid u .P = stdGrid 1 g' W) (hpart : physPart u .P = Place.box (2 * g') g')
    (hf : -D.f = σ * W) (hbase : Standard.IsBase u) {c0 : ℤ × ℤ} (hc0 : c0 ∈ baseCorners .P)
    (hpt : ∀ c ∈ Place.box (2 * g') g', SlopeGrid.bump (D.ix D.g, D.g) (0 + g' - c.2)
      (σ * c.1 + Place.sOff σ (2 * g') + 0) = if (c.1, c.2) = c0 then 1 else 0)
    (hm : (2 * (g' + m1 + 0 - D.a) + (σ * (D.f + (0 - 2 * D.b)) - κ1) -
          σ * (D.h - m0 - 0 - Place.sOff σ (2 * g')) + 1 -
          (Place.rho σ (2 * W) - (0 - 2 * D.ell) - κ0),
        σ * (D.h - m0 - 0 - Place.sOff σ (2 * g')) - 1 - (σ * (D.f + (0 - 2 * D.b)) - κ1)) =
          off + physCentre u .P ∧
      ((-(g' + m1 + 0 - D.a), -((g' + m1 + 0 - D.a) + (σ * (D.f + (0 - 2 * D.b)) - κ1))) :
        Site) = -aff - physSlope u .P) :
    GridPlaced w t u .P off aff := by
  obtain ⟨U, hUl, hUs, hin⟩ := hP
  have hσ2 := Place.sq_of_sign2 hσ
  refine gridPlaced_revB (K := D.f * Place.sOff σ (2 * g') + (0 - 2 * D.ell) * (0 + g') +
      (0 - 2 * D.b) * (Place.sOff σ (2 * g') + 0) + 0 + (2 * D.a * D.ell + 1) +
      κ1 * (σ * (D.h - m0 - 0 - Place.sOff σ (2 * g'))) + κ0 * (g' + m1 + 0 - D.a) + K0)
    (((Place.even_rho2 σ (even_two_mul W)).sub
      (Even.sub (⟨0, rfl⟩ : Even (0 : ℤ)) (even_two_mul D.ell))).sub hκ) hbase hc0
    (fun c hc => ?_) ?hin hm
  case hin =>
    intro c hc
    rw [hpart] at hc
    exact Place.in_opp (Place.sq_of_sign2 hσ) hin (hUl _ (Place.mem_F hg0)) hUs
      (Place.reg_F2 hr hσ hg) c hc
  rw [hpart] at hc
  have key := Place.opp2
    (G := fun J I => physGrid w t J I -
      SlopeGrid.bump (D.ix D.g, D.g) (D.a - (m1 - I)) (D.h - (σ * J + m0)))
    (CG := fun j i => D.childGrid j i - SlopeGrid.bump (D.ix D.g, D.g) (D.a - j) (D.h - i))
    (Xv := fun j i => stdGrid 2 D.g D.f (j - 0) (i - 0) + 0 * j + 0 * i + 0)
    (S := physGrid u .P) (m1 := m1) (m0 := m0) (κ1 := κ1) (κ0 := κ0) (K0 := K0) (x0 := 0)
    (y0 := 0) (pp := g') (β2 := D.f) (s1 := Place.sOff σ (2 * g')) (ρ := Place.rho σ (2 * W))
    (l1 := 0) (l2 := 0) (l0 := 0) (R := D.pieceF.region) (A2 := D.a) (H := D.h)
    (ℓ := 2 * D.ell) (B2 := 2 * D.b) (C0 := 2 * D.a * D.ell + 1) hσ2
    (fun J I => by rw [hG]; ring)
    (fun p hp => by
      rw [Place.rule_opp2 hr hRule (Place.mem_F hg0) p hp]
      simp [RectData.pieceF, RectData.adjF, hq0, hone, hr]
      ring)
    (fun p _ => rfl)
    (fun j i => by rw [hg]; exact Place.swap_std_P hg' j i)
    (fun c _ => by rw [hf, hsrc]; exact Place.std_side' hσ hg' (dvd_mul_right 2 W) c)
    (Place.reg_F2 hr hσ hg) c hc
  have e1 : D.a - (m1 - (g' + m1 + 0 - D.a - c.2)) = 0 + g' - c.2 := by ring
  have e2 : D.h - (σ * (σ * (D.h - m0 - 0 - Place.sOff σ (2 * g')) - c.1) + m0) =
      σ * c.1 + Place.sOff σ (2 * g') + 0 := by
    linear_combination (-(D.h - m0 - 0 - Place.sOff σ (2 * g'))) * hσ2
  rw [e1, e2, hpt c hc] at key
  simp only [Ident.bump]
  linear_combination key

/-- `P_0` at `q = 0`, `δ = 2`: the raised corner of the child is a raised corner of the
source. -/
private theorem placed2_Pb {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m1 m0 κ1 κ0 K0 W : ℤ} (hr : D.r = 2) (hRule : D.RectRule) (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J I, physGrid w t J I = D.childGrid (m1 - I) (σ * J + m0) + κ1 * J + κ0 * I + K0)
    (hκ : Even κ0) (hP : Place.PartIn D w t σ m1 m0) {x0 : ℤ} {k : ℕ} (hk0 : k = 0)
    (hq0 : D.q = 0) (hone : D.one = false)
    (hx : 2 * x0 = D.uP k) (hx' : D.ix (D.uP k) = x0) (ha : D.a ≠ 0)
    (hsrc : physGrid u .Q = stdGrid 1 D.a W) (hpart : physPart u .Q = Place.box D.a D.a)
    (hb : -2 * D.b = σ * W) (hW : Even W) (hbase : Standard.IsBase u) {c0 : ℤ × ℤ}
    (hc0 : c0 ∈ baseCorners .Q)
    (hpt : ∀ c ∈ Place.box D.a D.a, SlopeGrid.bump (D.ix D.g, D.a) (x0 + D.a - c.2)
      (σ * c.1 + Place.sOff σ (1 * D.a) + 0) = if (c.1, c.2) = c0 then 1 else 0)
    (hm : ((Place.rho σ (1 * W) - 0 + κ0) + 2 * (m1 - x0 - D.a) -
          (σ * (2 * D.b + (D.f + 2 * k * D.b)) + κ1) - σ * (Place.sOff σ (1 * D.a) + 0 - m0),
        (σ * (2 * D.b + (D.f + 2 * k * D.b)) + κ1) + σ * (Place.sOff σ (1 * D.a) + 0 - m0)) = off ∧
      ((m1 - x0 - D.a, (m1 - x0 - D.a) - (σ * (2 * D.b + (D.f + 2 * k * D.b)) + κ1)) : Site) =
        aff) :
    GridPlaced w t u .Q off aff := by
  obtain ⟨U, hUl, hUs, hin⟩ := hP
  have hσ2 := Place.sq_of_sign2 hσ
  have hk : k ≤ D.N := by omega
  refine gridPlaced_shiftB (K := 2 * D.b * Place.sOff σ (1 * D.a) + 0 * (x0 + D.a) +
      (D.f + 2 * k * D.b) * (Place.sOff σ (1 * D.a) + 0) + 0 +
      κ1 * (σ * (Place.sOff σ (1 * D.a) + 0 - m0)) + κ0 * (m1 - x0 - D.a) + K0)
    (((Place.even_rho2 σ (by simpa using hW)).sub (⟨0, rfl⟩ : Even (0 : ℤ))).add hκ) hbase hc0
    (fun c hc => ?_) ?hin hm
  case hin =>
    intro c hc
    rw [hpart] at hc
    exact Place.in_low (Place.sq_of_sign2 hσ) hin (hUl _ (Place.mem_P hk))
      (Place.reg_P2 hr hσ k hx) c hc
  rw [hpart] at hc
  have key := Place.direct2
    (G := fun J I => physGrid w t J I - SlopeGrid.bump (D.ix D.g, D.a) (m1 - I) (σ * J + m0))
    (CG := fun j i => D.childGrid j i - SlopeGrid.bump (D.ix D.g, D.a) j i)
    (Xv := fun j i => stdGrid 2 D.a D.b (j - x0) (i - 0) + 0 * j + (D.f + 2 * k * D.b) * i + 0)
    (S := physGrid u .Q) (m1 := m1) (m0 := m0) (κ1 := κ1) (κ0 := κ0) (K0 := K0) (x0 := x0)
    (y0 := 0) (pp := D.a) (β2 := 2 * D.b) (s1 := Place.sOff σ (1 * D.a)) (ρ := Place.rho σ (1 * W))
    (l1 := 0) (l2 := D.f + 2 * k * D.b) (l0 := 0) (R := (D.pieceP k).region) hσ2
    (fun J I => by rw [hG]; ring)
    (fun p hp => by
      rw [Place.rule_low hRule (Place.mem_P hk) p hp]
      subst hk0
      simp [RectData.pieceP, RectData.adjP, hq0, hone, hr, hx'])
    (fun p _ => rfl)
    (fun j i => Place.swap_std_Q ha j i)
    (fun c _ => by rw [hb, hsrc]; exact Place.std_side' hσ ha (by simpa using hW.two_dvd) c)
    (Place.reg_P2 hr hσ k hx) c hc
  have e1 : m1 - (c.2 + (m1 - x0 - D.a)) = x0 + D.a - c.2 := by ring
  have e2 : σ * (c.1 + σ * (Place.sOff σ (1 * D.a) + 0 - m0)) + m0 =
      σ * c.1 + Place.sOff σ (1 * D.a) + 0 := by
    linear_combination (Place.sOff σ (1 * D.a) + 0 - m0) * hσ2
  rw [e1, e2, hpt c hc] at key
  simp only [Ident.bump]
  linear_combination key

/-- The opposite of `P_0` at `q = 0`, `δ = 2`. -/
private theorem placed2_Pob {D : RectData} {w u : Word} {t : TileType} {off aff : Site}
    {σ m1 m0 κ1 κ0 K0 W : ℤ} (hr : D.r = 2) (hRule : D.RectRule) (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ J I, physGrid w t J I = D.childGrid (m1 - I) (σ * J + m0) + κ1 * J + κ0 * I + K0)
    (hκ : Even κ0) (hP : Place.PartIn D w t σ m1 m0) {x0 : ℤ} {k : ℕ} (hk0 : k = 0)
    (hq0 : D.q = 0) (hone : D.one = false)
    (hx : 2 * x0 = D.uP k) (hx' : D.ix (D.uP k) = x0) (ha : D.a ≠ 0)
    (hsrc : physGrid u .Q = stdGrid 1 D.a W) (hpart : physPart u .Q = Place.box D.a D.a)
    (hb : -2 * D.b = σ * W) (hW : Even W) (hbase : Standard.IsBase u) {c0 : ℤ × ℤ}
    (hc0 : c0 ∈ baseCorners .Q)
    (hpt : ∀ c ∈ Place.box D.a D.a, SlopeGrid.bump (D.ix D.g, D.a) (x0 + D.a - c.2)
      (σ * c.1 + Place.sOff σ (1 * D.a) + 0) = if (c.1, c.2) = c0 then 1 else 0)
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
  have hσ2 := Place.sq_of_sign2 hσ
  have hk : k ≤ D.N := by omega
  refine gridPlaced_revB (K := 2 * D.b * Place.sOff σ (1 * D.a) +
      (0 - 2 * D.ell) * (x0 + D.a) +
      ((D.f + 2 * k * D.b) - 2 * D.b) * (Place.sOff σ (1 * D.a) + 0) + 0 + (2 * D.a * D.ell + 1) +
      κ1 * (σ * (D.h - m0 - 0 - Place.sOff σ (1 * D.a))) + κ0 * (D.a + m1 + x0 - D.a) + K0)
    (((Place.even_rho2 σ (by simpa using hW)).sub
      (Even.sub (⟨0, rfl⟩ : Even (0 : ℤ)) (even_two_mul D.ell))).sub hκ) hbase hc0
    (fun c hc => ?_) ?hin hm
  case hin =>
    intro c hc
    rw [hpart] at hc
    exact Place.in_opp (Place.sq_of_sign2 hσ) hin (hUl _ (Place.mem_P hk)) hUs
      (Place.reg_P2 hr hσ k hx) c hc
  rw [hpart] at hc
  have key := Place.opp2
    (G := fun J I => physGrid w t J I -
      SlopeGrid.bump (D.ix D.g, D.a) (D.a - (m1 - I)) (D.h - (σ * J + m0)))
    (CG := fun j i => D.childGrid j i - SlopeGrid.bump (D.ix D.g, D.a) (D.a - j) (D.h - i))
    (Xv := fun j i => stdGrid 2 D.a D.b (j - x0) (i - 0) + 0 * j + (D.f + 2 * k * D.b) * i + 0)
    (S := physGrid u .Q) (m1 := m1) (m0 := m0) (κ1 := κ1) (κ0 := κ0) (K0 := K0) (x0 := x0)
    (y0 := 0) (pp := D.a) (β2 := 2 * D.b) (s1 := Place.sOff σ (1 * D.a)) (ρ := Place.rho σ (1 * W))
    (l1 := 0) (l2 := D.f + 2 * k * D.b) (l0 := 0) (R := (D.pieceP k).region) (A2 := D.a)
    (H := D.h) (ℓ := 2 * D.ell) (B2 := 2 * D.b) (C0 := 2 * D.a * D.ell + 1) hσ2
    (fun J I => by rw [hG]; ring)
    (fun p hp => by
      rw [Place.rule_opp2 hr hRule (Place.mem_P hk) p hp]
      subst hk0
      simp [RectData.pieceP, RectData.adjP, hq0, hone, hr, hx']
      ring)
    (fun p _ => rfl)
    (fun j i => Place.swap_std_Q ha j i)
    (fun c _ => by rw [hb, hsrc]; exact Place.std_side' hσ ha (by simpa using hW.two_dvd) c)
    (Place.reg_P2 hr hσ k hx) c hc
  have e1 : D.a - (m1 - (D.a + m1 + x0 - D.a - c.2)) = x0 + D.a - c.2 := by ring
  have e2 : D.h - (σ * (σ * (D.h - m0 - 0 - Place.sOff σ (1 * D.a)) - c.1) + m0) =
      σ * c.1 + Place.sOff σ (1 * D.a) + 0 := by
    linear_combination (-(D.h - m0 - 0 - Place.sOff σ (1 * D.a))) * hσ2
  rw [e1, e2, hpt c hc] at key
  simp only [Ident.bump]
  linear_combination key


private theorem even_num_pos (v : Word) : 0 < (parentsAt v).even.num := by
  have hv := parentsAt_valid v
  have h1 := hv.even_bounds
  have h2 := hv.even_parity
  have h3 := hv.unit_det
  have h4 := hv.odd_bounds
  simp only [Fraction.InUnitInterval, Fraction.Even, Fraction.det] at *
  rcases h1 with ⟨_, h1, _⟩
  rcases lt_or_eq_of_le h1 with h | h
  · exact h
  · exfalso
    rw [← h] at h2 h3
    simp only [zero_mul, sub_zero, zero_add] at h2 h3
    rcases h3 with h3 | h3
    · have := Int.eq_one_or_neg_one_of_mul_eq_one' h3; omega
    · have : (parentsAt v).odd.num * (parentsAt v).even.den = -1 := h3
      have := Int.eq_one_or_neg_one_of_mul_eq_neg_one' this; omega

theorem Place.three_of_odd_zero {v : Word} (h : (parentsAt v).odd.num = 0) :
    ∀ x ∈ v, x = Digit.three := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v d ih =>
    rw [parentsAt_append_singleton] at h
    have hp := even_num_pos v
    have hn := (parentsAt_valid v).odd_bounds.2.1
    cases d with
    | one => simp [Parents.step, Parents.current, Parents.combine] at h; omega
    | two => simp [Parents.step, Parents.current, Parents.combine] at h; omega
    | three =>
      have := ih h
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact this x hx
      · rfl


/-! ### The words `3^k` -/

theorem Place.parents_three_rep (k : ℕ) :
    parentsAt (List.replicate k Digit.three) = ⟨⟨0, 1⟩, ⟨1, 2 * k + 1⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', parentsAt_append_singleton, ih]
    simp only [Parents.step, Parents.current, Parents.combine]
    congr 2 <;> push_cast <;> ring

theorem Place.parents_of_three {v : Word} (h : ∀ x ∈ v, x = Digit.three) :
    parentsAt v = ⟨⟨0, 1⟩, ⟨1, 2 * v.length + 1⟩⟩ := by
  conv_lhs => rw [List.eq_replicate_iff.2 ⟨rfl, h⟩]
  exact Place.parents_three_rep _

theorem Place.sign_three {v : Word} (h : ∀ x ∈ v, x = Digit.three) (one : Bool) (N : ℕ) :
    chartSign (Place.pw v one N) = if one then -1 else 1 := by
  have h0 : v.count Digit.one = 0 := List.count_eq_zero.2 (fun h1 => by cases h _ h1)
  rw [chartSign_eq_wordSign, wordSign, Place.pw, List.count_append, List.count_append, h0,
    List.count_replicate]
  cases one <;> simp [Place.dt]

/-! ### The pieces `F_*` and `P_k` at every `v δ̃ 2^N` -/

/-- `F_*` at `v δ̃ 2^N`, with the raised corner at `q = 0`. -/
theorem Place.w2Fq {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m1 m0 κ1 κ0 K0 : ℤ}
    (hw : Physical (Place.pw v one N)) (hb : ¬ Standard.IsBase (Place.pw v one N)) (heps : eps ≤ 1)
    (hG : ∀ J I, physGrid (Place.pw v one N) t J I =
      (rectData 2 (swapW v) one N eps).childGrid (m1 - I)
        (chartSign (Place.pw v one N) * J + m0) + κ1 * J + κ0 * I + K0) (hκ : Even κ0)
    (hP : Place.PartIn (rectData 2 (swapW v) one N eps) (Place.pw v one N) t
      (chartSign (Place.pw v one N)) m1 m0)
    {u : Word} (hu : (regsAt (v ++ [Place.dt one])).1 = some u) {off aff : Site}
    (hm : let D := rectData 2 (swapW v) one N eps
      let σ := chartSign (Place.pw v one N)
      let F := (parentsAt (v ++ [Place.dt one])).odd
      ((Place.rho σ (2 * (F.den + F.num)) - 0 + κ0) + 2 * (m1 - 0 - F.num) - (σ * (D.f + 0) + κ1) -
          σ * (Place.sOff σ (2 * F.num) + 0 - m0),
        (σ * (D.f + 0) + κ1) + σ * (Place.sOff σ (2 * F.num) + 0 - m0)) = off ∧
      ((m1 - 0 - F.num, (m1 - 0 - F.num) - (σ * (D.f + 0) + κ1)) : Site) = aff) :
    GridPlaced (Place.pw v one N) t u .P off aff := by
  by_cases hq : (parentsAt v).odd.num ≠ 0 ∨ one = false
  · exact Place.w2F hw hb heps hG hκ hP hu hq hm
  simp only [not_or, not_not, Bool.not_eq_false] at hq
  obtain ⟨h0, rfl⟩ := hq
  have h3 := Place.three_of_odd_zero h0
  obtain ⟨hg, hf⟩ := Place.g2_eq v true N eps
  obtain ⟨m2, -, -, hq2, -, -⟩ := Place.facts2 v true N eps
  have hF : fracOdd u = (parentsAt (v ++ [Place.dt true])).odd :=
    (JointRot.parents_of_regs _).1 u hu
  have hF1 : (parentsAt (v ++ [Place.dt true])).odd.num = 1 := by
    rw [Place.parentsAt_dt, Place.parents_of_three h3]
    simp [Place.dt, Parents.step, Parents.current, Parents.combine]
  have hu' : u = v := by
    rw [Place.regsAt_dt] at hu
    simpa using hu.symm
  have hσ := Place.sign_three h3 true N
  simp only [↓reduceIte] at hσ
  refine placed2_Fb rfl (Place.rule2 hw hb eps heps) (Place.sign2 v true N) hG hκ hP
    (by rw [hq2, h0]; ring) rfl (by rw [hg, hF1]; norm_num) hg (by rw [hF1]; norm_num)
    (by rw [Place.physGrid_P2, hF]) (by rw [Place.physPart_P2, hF]) hf
    (hu' ▸ Or.inr (Or.inl h3)) (c0 := (0, 0)) (by simp [baseCorners]) ?_ hm
  intro c hc
  rw [hF1] at hc
  simp only [Place.box, Set.mem_setOf_eq] at hc
  rw [hσ, hg, hF1]
  simp only [SlopeGrid.bump, Place.sOff, RectData.ix, rectData_r, Prod.mk.injEq]
  norm_num
  split_ifs <;> omega

/-- The opposite of `F_*` at `v δ̃ 2^N`, with the raised corner at `q = 0`. -/
theorem Place.w2Foq {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m1 m0 κ1 κ0 K0 : ℤ}
    (hw : Physical (Place.pw v one N)) (hb : ¬ Standard.IsBase (Place.pw v one N)) (heps : eps ≤ 1)
    (hG : ∀ J I, physGrid (Place.pw v one N) t J I =
      (rectData 2 (swapW v) one N eps).childGrid (m1 - I)
        (chartSign (Place.pw v one N) * J + m0) + κ1 * J + κ0 * I + K0) (hκ : Even κ0)
    (hP : Place.PartIn (rectData 2 (swapW v) one N eps) (Place.pw v one N) t
      (chartSign (Place.pw v one N)) m1 m0)
    {u : Word} (hu : (regsAt (v ++ [Place.dt one])).1 = some u) {off aff : Site}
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
  by_cases hq : (parentsAt v).odd.num ≠ 0 ∨ one = false
  · exact Place.w2Fo hw hb heps hG hκ hP hu hq hm
  simp only [not_or, not_not, Bool.not_eq_false] at hq
  obtain ⟨h0, rfl⟩ := hq
  have h3 := Place.three_of_odd_zero h0
  obtain ⟨hg, hf⟩ := Place.g2_eq v true N eps
  obtain ⟨m2, -, -, hq2, -, -⟩ := Place.facts2 v true N eps
  have hF : fracOdd u = (parentsAt (v ++ [Place.dt true])).odd :=
    (JointRot.parents_of_regs _).1 u hu
  have hF1 : (parentsAt (v ++ [Place.dt true])).odd.num = 1 := by
    rw [Place.parentsAt_dt, Place.parents_of_three h3]
    simp [Place.dt, Parents.step, Parents.current, Parents.combine]
  have hu' : u = v := by
    rw [Place.regsAt_dt] at hu
    simpa using hu.symm
  have hσ := Place.sign_three h3 true N
  simp only [↓reduceIte] at hσ
  refine placed2_Fob rfl (Place.rule2 hw hb eps heps) (Place.sign2 v true N) hG hκ hP
    (by rw [hq2, h0]; ring) rfl (by rw [hg, hF1]; norm_num) hg (by rw [hF1]; norm_num)
    (by rw [Place.physGrid_P2, hF]) (by rw [Place.physPart_P2, hF]) hf
    (hu' ▸ Or.inr (Or.inl h3)) (c0 := (0, 0)) (by simp [baseCorners]) ?_ ?_
  · intro c hc
    rw [hF1] at hc
    simp only [Place.box, Set.mem_setOf_eq] at hc
    rw [hσ, hg, hF1]
    simp only [SlopeGrid.bump, Place.sOff, RectData.ix, rectData_r, Prod.mk.injEq]
    norm_num
    split_ifs <;> omega
  · rw [Place.physCentre_P, Place.physSlope_P, hF]
    exact hm

/-- `P_k` at `v δ̃ 2^N`, with the raised corner at `q = 0`. -/
theorem Place.w2Pq {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m1 m0 κ1 κ0 K0 : ℤ}
    (hw : Physical (Place.pw v one N)) (hb : ¬ Standard.IsBase (Place.pw v one N)) (heps : eps ≤ 1)
    (hG : ∀ J I, physGrid (Place.pw v one N) t J I =
      (rectData 2 (swapW v) one N eps).childGrid (m1 - I)
        (chartSign (Place.pw v one N) * J + m0) + κ1 * J + κ0 * I + K0) (hκ : Even κ0)
    (hP : Place.PartIn (rectData 2 (swapW v) one N eps) (Place.pw v one N) t
      (chartSign (Place.pw v one N)) m1 m0)
    {k : ℕ} (hk : k ≤ N) {off aff : Site}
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
  by_cases hq : k ≠ 0 ∨ (parentsAt v).odd.num ≠ 0 ∨ one = true
  · exact Place.w2P hw hb heps hG hκ hP hq hk hm
  simp only [not_or, not_not, Bool.not_eq_true] at hq
  obtain ⟨rfl, h0, rfl⟩ := hq
  have h3 := Place.three_of_odd_zero h0
  obtain ⟨ha, hb2⟩ := Place.a2_eq v false N eps
  obtain ⟨hg, -⟩ := Place.g2_eq v false N eps
  obtain ⟨m2, -, -, hq2, -, -⟩ := Place.facts2 v false N eps
  obtain ⟨hx, hx'⟩ := Place.ix_uP2 (v := v) (one := false) (N := N) (eps := eps) 0
  have hE1 : (fracEven v).num = 1 := by
    rw [fracEven, Place.parents_of_three h3]
    simp [Parents.current, Parents.combine]
  have hF0 : (parentsAt (v ++ [Place.dt false])).odd.num = 0 := by
    rw [Place.parentsAt_dt, Place.parents_of_three h3]
    simp [Place.dt, Parents.step]
  have hσ := Place.sign_three h3 false N
  simp only [Bool.false_eq_true, ↓reduceIte] at hσ
  refine placed2_Pb rfl (Place.rule2 hw hb eps heps) (Place.sign2 v false N) hG hκ hP rfl
    (by rw [hq2, h0]; ring) rfl hx hx' (by rw [ha, hE1]; norm_num) (by rw [Place.physGrid_Q2, ha])
    (by rw [Place.physPart_Q2, ha]) hb2 (Place.even_W2 v) (Or.inr (Or.inl h3)) (c0 := (1, 1))
    (by simp [baseCorners]) ?_ hm
  intro c hc
  rw [ha, hE1] at hc
  simp only [Place.box, Set.mem_setOf_eq] at hc
  rw [hσ, ha, hE1, hg, hF0]
  simp only [SlopeGrid.bump, Place.sOff, RectData.ix, rectData_r, Prod.mk.injEq]
  norm_num
  split_ifs <;> omega

/-- The opposite of `P_k` at `v δ̃ 2^N`, with the raised corner at `q = 0`. -/
theorem Place.w2Poq {v : Word} {one : Bool} {N eps : ℕ} {t : TileType} {m1 m0 κ1 κ0 K0 : ℤ}
    (hw : Physical (Place.pw v one N)) (hb : ¬ Standard.IsBase (Place.pw v one N)) (heps : eps ≤ 1)
    (hG : ∀ J I, physGrid (Place.pw v one N) t J I =
      (rectData 2 (swapW v) one N eps).childGrid (m1 - I)
        (chartSign (Place.pw v one N) * J + m0) + κ1 * J + κ0 * I + K0) (hκ : Even κ0)
    (hP : Place.PartIn (rectData 2 (swapW v) one N eps) (Place.pw v one N) t
      (chartSign (Place.pw v one N)) m1 m0)
    {k : ℕ} (hk : k ≤ N) {off aff : Site}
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
  by_cases hq : k ≠ 0 ∨ (parentsAt v).odd.num ≠ 0 ∨ one = true
  · exact Place.w2Po hw hb heps hG hκ hP hq hk hm
  simp only [not_or, not_not, Bool.not_eq_true] at hq
  obtain ⟨rfl, h0, rfl⟩ := hq
  have h3 := Place.three_of_odd_zero h0
  obtain ⟨ha, hb2⟩ := Place.a2_eq v false N eps
  obtain ⟨hg, -⟩ := Place.g2_eq v false N eps
  obtain ⟨m2, -, -, hq2, -, -⟩ := Place.facts2 v false N eps
  obtain ⟨hx, hx'⟩ := Place.ix_uP2 (v := v) (one := false) (N := N) (eps := eps) 0
  have hE1 : (fracEven v).num = 1 := by
    rw [fracEven, Place.parents_of_three h3]
    simp [Parents.current, Parents.combine]
  have hF0 : (parentsAt (v ++ [Place.dt false])).odd.num = 0 := by
    rw [Place.parentsAt_dt, Place.parents_of_three h3]
    simp [Place.dt, Parents.step]
  have hσ := Place.sign_three h3 false N
  simp only [Bool.false_eq_true, ↓reduceIte] at hσ
  refine placed2_Pob rfl (Place.rule2 hw hb eps heps) (Place.sign2 v false N) hG hκ hP rfl
    (by rw [hq2, h0]; ring) rfl hx hx' (by rw [ha, hE1]; norm_num) (by rw [Place.physGrid_Q2, ha])
    (by rw [Place.physPart_Q2, ha]) hb2 (Place.even_W2 v) (Or.inr (Or.inl h3)) (c0 := (1, 1))
    (by simp [baseCorners]) ?_ ?_
  · intro c hc
    rw [ha, hE1] at hc
    simp only [Place.box, Set.mem_setOf_eq] at hc
    rw [hσ, ha, hE1, hg, hF0]
    simp only [SlopeGrid.bump, Place.sOff, RectData.ix, rectData_r, Prod.mk.injEq]
    norm_num
    split_ifs <;> omega
  · rw [Place.physCentre_Q2, Place.physSlope_Q2]
    exact hm

/-! ### The leaves of the odd L-corrections with standard sources -/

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

/-- The leaves of the odd L-correction `T^{L,±}(p_0)` at `v δ̃ 2^M` whose source is a standard:
the stems `Q` of `v` at `j K₁` (`j ≤ M`) and the bridge `P` at `M K₁ + K₂`. -/
theorem Place.mem_oddLLeaves_std {f : Word → JSlice} {v : Word} {one : Bool} {M : ℕ}
    {plus elong : Bool} {l : Leaf}
    (hl : l ∈ oddLLeaves f (Place.pw v one M) plus elong) {u : Word} {t' : TileType}
    (hsrc : l.src = some (u, t')) (hs : StdType t') :
    (∃ j : ℕ, j ≤ M ∧
      l.piece.off = oddLInitOff (Place.pw v one M) plus +
        altOff (v ++ [Place.dt one])
          ((j : ℤ) • (oddKCoeff (W1Odd (Place.pw v one M)) plus).1) ∧
      l.piece.aff = oddLInitAff (Place.pw v one M) plus +
        altAff (v ++ [Place.dt one])
          ((j : ℤ) • (oddKCoeff (W1Odd (Place.pw v one M)) plus).1) ∧
      u = v ∧ t' = .Q) ∨
    (l.piece.off = oddLInitOff (Place.pw v one M) plus +
        altOff (v ++ [Place.dt one]) ((M : ℤ) • (oddKCoeff (W1Odd (Place.pw v one M)) plus).1 +
          (oddKCoeff (W1Odd (Place.pw v one M)) plus).2.1) +
        LCorrections.oddBridgeShift
          (!(v ++ [Place.dt one]).isEmpty &&
            (v ++ [Place.dt one]).all (fun d => decide (d = Digit.three)))
          (W1Odd (Place.pw v one M)) plus ∧
      l.piece.aff = oddLInitAff (Place.pw v one M) plus +
        altAff (v ++ [Place.dt one]) ((M : ℤ) • (oddKCoeff (W1Odd (Place.pw v one M)) plus).1 +
          (oddKCoeff (W1Odd (Place.pw v one M)) plus).2.1) ∧
      (regsAt (v ++ [Place.dt one])).1 = some u ∧ t' = .P) := by
  have hQ : (regsAt (v ++ [Place.dt one])).2 = some v := by rw [Place.regsAt_dt]
  simp only [oddLLeaves, oddLPieces, oddLSrcs, Place.strip_pw, Place.trailing_pw] at hl
  rw [List.zipWith_append (by simp), List.zipWith_append (by simp)] at hl
  simp only [List.mem_append, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.mem_singleton] at hl
  rcases hl with (hl | hl) | hl
  · obtain ⟨p, hp, rfl⟩ := mem_zipWith_replicate hl
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    left
    simp only [regSrc, hQ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsrc
    exact ⟨j, by omega, rfl, rfl, hsrc.1.symm, hsrc.2.symm⟩
  · subst hl
    right
    simp only [regSrc] at hsrc
    obtain ⟨u', hu', hsrc'⟩ := Option.map_eq_some_iff.mp hsrc
    simp only [Prod.mk.injEq] at hsrc'
    exact ⟨rfl, rfl, by rw [hu', hsrc'.1], hsrc'.2.symm⟩
  · obtain ⟨p, -, rfl⟩ := mem_zipWith_replicate hl
    simp only [regSrc, hQ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsrc
    rcases hs with h | h <;> rw [← hsrc.2] at h <;> cases h

end FLatticePaper.Section9.Ident
