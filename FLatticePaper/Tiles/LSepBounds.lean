import FLatticePaper.Tiles.AltShiftGeom
import FLatticePaper.Tiles.AltBounds

/-! # Bounds of the t-coordinate on the tiles of an L-correction

The separations of the pieces of the L-corrections read one linear function, the coordinate `t_r = n_r x - d_r y` of the register
`r` of the stems and heads:
* on a standard tile `T(f)` (closed form `H_f`): `1 - T_f ≤ t_f ≤ d_f + n_f - 1` and `-d_f ≤ s_f ≤ μ_f T_f + 2 n_f + d_f`
  (`std_bounds`), and `T_f t_r = M t_f - e s_f` for any other fraction `r` (`cross`);
* on the alternate tiles: `t ≤ 2d` (the claim of `AltBounds`) and, by the half-turn, `t ≥ t(D̂) - 2d`, where
  `t(D̂) = d + n - T + 2` for the even alternate tile (`altEven_bounds`). -/

namespace FLatticePaper.Tiles.LSepBounds

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.SiteInduction (InH tCo sCo tOf aOf lOf)
open FLatticePaper.Tiles.SurgicalAltTiles (altOddTile altEvenTile)

theorem aOf_ge (f : Fraction) (hf : 1 ≤ f.num ∧ f.num + 1 ≤ f.den) (ev : Bool) : 1 ≤ aOf f ev := by
  unfold aOf; split_ifs
  · exact le_min (by omega) (by omega)
  · omega

theorem lOf_ge (f : Fraction) (hf : 0 ≤ f.num ∧ f.num ≤ f.den) (ev : Bool) : -f.den ≤ lOf f ev := by
  unfold lOf; split_ifs
  · omega
  · exact le_min (by omega) (by omega)

/-- The bounds of the closed form, uniform in the parity. -/
theorem std_bounds (f : Fraction) (hf : 1 ≤ f.num ∧ f.num + 1 ≤ f.den) (z : Site) (hz : InH f z) :
    1 - tOf f ≤ tCo f z ∧ tCo f z ≤ f.den + f.num - 1 ∧ -f.den ≤ sCo f z ∧
      sCo f z ≤ SiteInduction.muOf f * tOf f + 2 * f.num + f.den := by
  have ha := aOf_ge f hf (decide ((z.1 + z.2) % 2 = 0))
  have hl := lOf_ge f ⟨by omega, by omega⟩ (decide ((z.1 + z.2) % 2 = 0))
  obtain ⟨h1, h2, h3, h4⟩ := hz
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `T_f t_r = M t_f - e s_f`. -/
theorem cross (f r : Fraction) (z : Site) :
    tOf f * tCo r z = (f.den * r.den + f.den * r.num + r.den * f.num - f.num * r.num) * tCo f z -
      (f.num * r.den - r.num * f.den) * sCo f z := by
  simp only [tOf, tCo, sCo]; ring

/-- The centre of the even alternate tile has `t = d + n - T + 2`. -/
theorem tCo_centreEven (u : Word) :
    tCo (SiteInduction.curE u) (AltPieces.centreEven (phase u == 1) (parentsAt u).odd (parentsAt u).even) =
      (SiteInduction.curE u).den + (SiteInduction.curE u).num - tOf (SiteInduction.curE u) + 2 := by
  have hdet := H3Data.eps_det u
  simp only [SiteInduction.curE, Parents.current, Parents.combine, tCo, tOf, AltPieces.centreEven]
  rcases Bool.eq_false_or_eq_true (phase u == 1) with h | h
  · have hph : phase u = 1 := by simpa using h
    rw [if_pos hph] at hdet
    simp only [h, if_true]
    linear_combination (2 : ℤ) * hdet
  · have hph : ¬ phase u = 1 := by simpa using h
    rw [if_neg hph] at hdet
    simp only [h, Bool.false_eq_true, if_false]
    linear_combination (-2 : ℤ) * hdet

/-- **The t-coordinate on the even alternate tile.** -/
theorem altEven_bounds (u : Word) (z : Site) (hz : z ∈ altEvenTile AltRotStep.B u) :
    tCo (SiteInduction.curE u) z ≤ 2 * (SiteInduction.curE u).den ∧
      (SiteInduction.curE u).num - (SiteInduction.curE u).den - tOf (SiteInduction.curE u) + 2 ≤
        tCo (SiteInduction.curE u) z := by
  have c1 := ((AltBounds.claim_all u).2 z hz).1
  have hz' := (AltPieces.altEven_halfTurn u z).1 hz
  have c2 := ((AltBounds.claim_all u).2 _ hz').1
  have hc := tCo_centreEven u
  have e : tCo (SiteInduction.curE u) (AltPieces.centreEven (phase u == 1) (parentsAt u).odd (parentsAt u).even - z) =
      tCo (SiteInduction.curE u) (AltPieces.centreEven (phase u == 1) (parentsAt u).odd (parentsAt u).even) -
        tCo (SiteInduction.curE u) z := AltShiftGeom.tCo_sub _ _ _
  simp only [tCo] at c1 c2 e hc ⊢
  constructor <;> linarith

/-- **The t-coordinate on the odd alternate tile**, with the t-coordinate of its centre. -/
theorem altOdd_bounds (v : Word) (z : Site) (hz : z ∈ altOddTile AltRotStep.B v) :
    tCo (SiteInduction.curO v) z ≤ 2 * (SiteInduction.curO v).den ∧
      tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even) -
        2 * (SiteInduction.curO v).den ≤ tCo (SiteInduction.curO v) z := by
  have c1 := ((AltBounds.claim_all v).1 z hz).1
  have hz' := (AltPieces.altOdd_halfTurn v z).1 hz
  have c2 := ((AltBounds.claim_all v).1 _ hz').1
  have e : tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even - z) =
      tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even) -
        tCo (SiteInduction.curO v) z := AltShiftGeom.tCo_sub _ _ _
  simp only [tCo] at c1 c2 e ⊢
  constructor <;> linarith

/-- **The t-coordinate of another fraction on a standard tile**, scaled by `T_f`, for `e = ±1`. -/
theorem cross_bounds (f r : Fraction) (hf : 1 ≤ f.num ∧ f.num + 1 ≤ f.den) (hr : 0 ≤ r.num ∧ r.num ≤ r.den)
    (_he : f.num * r.den - r.num * f.den = 1 ∨ f.num * r.den - r.num * f.den = -1) (z : Site) (hz : InH f z) :
    (f.num * r.den - r.num * f.den = 1 →
      (f.den * r.den + f.den * r.num + r.den * f.num - f.num * r.num) * (1 - tOf f) -
          (SiteInduction.muOf f * tOf f + 2 * f.num + f.den) ≤ tOf f * tCo r z ∧
        tOf f * tCo r z ≤ (f.den * r.den + f.den * r.num + r.den * f.num - f.num * r.num) * (f.den + f.num - 1) + f.den) ∧
    (f.num * r.den - r.num * f.den = -1 →
      (f.den * r.den + f.den * r.num + r.den * f.num - f.num * r.num) * (1 - tOf f) - f.den ≤ tOf f * tCo r z ∧
        tOf f * tCo r z ≤ (f.den * r.den + f.den * r.num + r.den * f.num - f.num * r.num) * (f.den + f.num - 1) +
          (SiteInduction.muOf f * tOf f + 2 * f.num + f.den)) := by
  obtain ⟨b1, b2, b3, b4⟩ := std_bounds f hf z hz
  have hM : 0 ≤ f.den * r.den + f.den * r.num + r.den * f.num - f.num * r.num := by nlinarith
  have hc := cross f r z
  have m1 := mul_le_mul_of_nonneg_left b1 hM
  have m2 := mul_le_mul_of_nonneg_left b2 hM
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [h] at hc <;> constructor <;> nlinarith

end FLatticePaper.Tiles.LSepBounds
