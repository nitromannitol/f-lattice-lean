import FLatticePaper.Tiles.AltShiftGeom
import FLatticePaper.Tiles.AltPieces

/-! Agreement and separation of full alternate copy pairs. -/

namespace FLatticePaper.Tiles.WeakAltFullPairs

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase stateAt)
open SiteInduction

private theorem s_bounds (f : Fraction) (z : Site) (hN : 0 < f.num) (hD : f.num < f.den) (hz : InH f z) :
    -f.den ≤ sCo f z ∧ sCo f z ≤ FLatticePaper.Tiles.SiteInduction.muOf f * tOf f + 2 * (f.num + f.den) - f.den := by
  have hl : -f.den ≤ lOf f (decide ((z.1 + z.2) % 2 = 0)) := by
    unfold lOf
    split_ifs
    · omega
    · apply le_min <;> omega
  exact ⟨hl.trans hz.2.2.1, by linarith [hz.2.2.2]⟩

/-- The full copies of the even register aligned by the first vector cannot meet inside one alternate child. -/
theorem even_register_period_disjoint (w : Word) (hw : ¬ IsBase w) (x : Site)
    (hx : x ∈ (stateAt w).tEven)
    (hxv : x + (texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even) ∈ (stateAt w).tEven) : False := by
  let p := (parentsAt w).odd
  let q := (parentsAt w).even
  obtain ⟨hp, hpD, hq, hqD, -, hqEven, -⟩ := AltPieces.parents_facts hw
  change 0 < p.num at hp
  change p.num < p.den at hpD
  change 0 < q.num at hq
  change q.num < q.den at hqD
  have hqμ : FLatticePaper.Tiles.SiteInduction.muOf q = 1 := by
    change (q.num + q.den) % 2 = 0 at hqEven
    simp [FLatticePaper.Tiles.SiteInduction.muOf, hqEven]
  have h0 := s_bounds q x hq hqD ((AltGlueOdd.mem_tEven_iff hw x).1 hx)
  have h1 := s_bounds q _ hq hqD ((AltGlueOdd.mem_tEven_iff hw _).1 hxv)
  have hU : sCo q (texV1Even q) = tOf q := by
    simp only [sCo, texV1Even, tOf]
    ring
  have hA : 4 * (q.den + q.num) ≤ sCo q (texV1Odd p) := by
    simp only [sCo, texV1Odd]
    have hdp : 0 ≤ p.den - 2 := by omega
    have hqsum : 0 ≤ q.den + q.num := by omega
    have hqdiff : 0 ≤ q.den - q.num := by omega
    nlinarith [mul_nonneg hdp hqsum, mul_nonneg (show 0 ≤ p.num by omega) hqdiff]
  have hUpper := h1.2
  change sCo q (x + (texV1Odd p + texV1Even q)) ≤ FLatticePaper.Tiles.SiteInduction.muOf q * tOf q + 2 * (q.num + q.den) - q.den at hUpper
  rw [AltShiftGeom.sCo_add, AltShiftGeom.sCo_add, hU, hqμ, one_mul] at hUpper
  linarith [h0.1]

/-- The two full odd-register copies are disjoint at a nonbase even child after a final three. -/
theorem odd_register_copies_disjoint (u : Word) (hw : ¬ IsBase (u ++ [Digit.three])) (x : Site)
    (hx : x ∈ (stateAt (u ++ [Digit.three])).tOdd) :
    let w := u ++ [Digit.three]
    let B := texV2 (parentsAt w).odd
    let U := texV1Even (parentsAt w).even
    let V := texV2 (parentsAt w).even
    x + (B + V + U + U) ∉ (stateAt w).tOdd ∧
      x + (B + V - U - U) ∉ (stateAt w).tOdd := by
  let w := u ++ [Digit.three]
  let p := (parentsAt w).odd
  let q := (parentsAt w).even
  let B := texV2 p
  let U := texV1Even q
  let V := texV2 q
  obtain ⟨hp, hpD, hq, hqD, hpOdd, -, hdet⟩ := AltPieces.parents_facts hw
  change 0 < p.num at hp
  change p.num < p.den at hpD
  change 0 < q.num at hq
  change q.num < q.den at hqD
  have hpμ : FLatticePaper.Tiles.SiteInduction.muOf p = 2 := by
    change (p.num + p.den) % 2 = 1 at hpOdd
    simp [FLatticePaper.Tiles.SiteInduction.muOf, hpOdd]
  have hB : sCo p B = 0 := by
    simp only [B, sCo, texV2]
    ring
  have hV : sCo p V = -2 * (p.num * q.den - q.num * p.den) := by
    simp only [V, sCo, texV2]
    ring
  change p.num * q.den - q.num * p.den = (if phase w = 1 then 1 else -1) at hdet
  have hVbound : -2 ≤ sCo p V ∧ sCo p V ≤ 2 := by
    rw [hV, hdet]
    split_ifs <;> omega
  have hqN : q.num = 2 * p.num + (parentsAt u).even.num := by
    simp [p, q, w, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine]
  have hqD' : q.den = 2 * p.den + (parentsAt u).even.den := by
    simp [p, q, w, parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine]
  have hU : 2 * tOf p + (p.num + p.den) ≤ sCo p U := by
    have hn := (parentsAt_valid u).even_bounds
    unfold Fraction.InUnitInterval at hn
    have hd : 1 ≤ (parentsAt u).even.den := by omega
    have hsum : 0 ≤ p.den + p.num := by omega
    have hdif : 0 ≤ p.den - p.num := by omega
    simp only [U, sCo, texV1Even, tOf]
    rw [hqD', hqN]
    nlinarith [mul_nonneg hsum (show 0 ≤ (parentsAt u).even.den - 1 by omega),
      mul_nonneg hdif (show 0 ≤ (parentsAt u).even.num by omega)]
  have ht : 1 < tOf p := by
    unfold tOf
    nlinarith [mul_nonneg (show 0 ≤ p.den - 2 by omega) (show 0 ≤ p.den + 2 by omega),
      mul_nonneg (show 0 ≤ p.num by omega) (show 0 ≤ 2 * p.den - p.num by omega)]
  have h0 := s_bounds p x hp hpD ((AltGlueOdd.mem_tOdd_iff hw x).1 hx)
  change x + (B + V + U + U) ∉ (stateAt w).tOdd ∧ x + (B + V - U - U) ∉ (stateAt w).tOdd
  constructor
  · intro hz
    have h := (s_bounds p _ hp hpD ((AltGlueOdd.mem_tOdd_iff hw _).1 hz)).2
    rw [AltShiftGeom.sCo_add, AltShiftGeom.sCo_add, AltShiftGeom.sCo_add,
      AltShiftGeom.sCo_add, hB, hpμ] at h
    linarith [h0.1, hVbound.1]
  · intro hz
    have h := (s_bounds p _ hp hpD ((AltGlueOdd.mem_tOdd_iff hw _).1 hz)).1
    have h0' := h0.2
    rw [hpμ] at h0'
    rw [AltShiftGeom.sCo_add, AltShiftGeom.sCo_sub, AltShiftGeom.sCo_sub,
      AltShiftGeom.sCo_add, hB] at h
    linarith [h0', hVbound.2]

end FLatticePaper.Tiles.WeakAltFullPairs
