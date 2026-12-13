import FLatticePaper.Tiles.CorrectedDomains
import FLatticePaper.Tiles.AltPieces
import FLatticePaper.Tiles.SubEvenCopy

/-! # Strips of the standard and alternate tiles in the coordinate `[z, v_{p,2}]`

The proof of `lemma:corrected_standard_domain` describes each tile by two coordinates: a pseudo-square `T(a, B)` is cut out by
two-sided bounds on `[a, z']` and `[z', B]`, and an alternate tile is `K ∪ (K + B ± e u)` with `K` a pseudo-square. These are
`CorrectedCellsBands.Band` and `CorrectedAlternatePolygons.MixedAt`, the latter at every non-base word by
`CorrectedAlternateRecursion.all_words`. Here we read off the second coordinate `s = [z, b] = z₁ b₂ - z₂ b₁` for
`b = v_{p,2} = (n - d, n + d)`: on the standard tile `T(p)` and on the alternate odd tile `T̂(p)` of a non-base word with
current odd fraction `p = n/d`, `s` lies in an explicit interval (`std_s`, `alt_s`). The bounds are uniform in the parity of
the site, which costs at most `d + n` against the exact allowances of the bands. Two pieces whose intervals of `s` are apart
do not meet (`sep_s`). -/

namespace FLatticePaper.Tiles.AltStrips

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open FLatticePaper.Tiles.CorrectedCellsBands (cross Band allowances probe transverse oddSite)
open FLatticePaper.Tiles.LCorrecProps (altOddT)

/-- **The vertical tests of a band** with side `b = (n - d, n + d)`, `0 < n < d`, uniform in the parity of the site. -/
theorem band_s (a z : Site) (n d : ℤ) (hn : 0 < n) (hnd : n < d) (h : Band a (n - d, n + d) 0 0 z) :
    -d ≤ cross z (n - d, n + d) ∧ cross z (n - d, n + d) ≤ cross a (n - d, n + d) + d + n := by
  simp only [Band, allowances, probe, mulI, Nat.cast_zero, zero_mul, add_zero] at h
  obtain ⟨-, -, h3, h4⟩ := h
  generalize oddSite z = o at h3 h4
  cases o <;> simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] at h3 h4 <;>
    (try split_ifs at h3 h4) <;> simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h3 h4 ⊢ <;>
    constructor <;> nlinarith

/-- **The horizontal tests of a band** with first side `a`, `0 ≤ a₂ ≤ a₁`, uniform in the parity of the site:
`-(a₁ + a₂) ≤ [a, z] ≤ [a, b]`. -/
theorem band_lam (a b z : Site) (h0 : 0 ≤ a.2) (h1 : a.2 ≤ a.1) (h : Band a b 0 0 z) :
    -(a.1 + a.2) ≤ cross a z ∧ cross a z ≤ cross a b := by
  simp only [Band, allowances, probe, mulI, Nat.cast_zero, zero_mul, add_zero] at h
  obtain ⟨h3, h4, -, -⟩ := h
  generalize oddSite z = o at h3 h4
  cases o <;> simp only [if_true, if_false, Bool.false_eq_true] at h3 h4 <;>
    (try split_ifs at h3 h4) <;> simp only [cross, Prod.fst_add, Prod.snd_add] at h3 h4 ⊢ <;>
    constructor <;> nlinarith

/-- **The strip of the standard odd tile in `λ = [v_{p,1}, z]`**: `-2 (d + n) ≤ λ ≤ [v_{p,1}, v_{p,2}] = 2 T_p`. -/
theorem std_lam (U : Word) (z : Site) (hz : z ∈ oddTile U) :
    -(2 * (SiteInduction.curO U).den + 2 * (SiteInduction.curO U).num) ≤ cross (texV1Odd (SiteInduction.curO U)) z ∧
      cross (texV1Odd (SiteInduction.curO U)) z ≤
        cross (texV1Odd (SiteInduction.curO U)) (texV2 (SiteInduction.curO U)) := by
  obtain ⟨hn, hnd⟩ := SiteHullOdd.curO_pos_lt U
  rw [CorrectedCellsBands.odd_band] at hz
  have h := band_lam _ _ z (by simp only [texV1Odd]; omega) (by simp only [texV1Odd]; omega) hz
  simp only [texV1Odd] at h ⊢
  exact ⟨by linarith [h.1], h.2⟩

/-- **The bridge in `λ = [v_{p,1}, z]`** for a standard even tile `T(q)`: `λ = (d + n) (z₂ - z₁) + (d - n) (z₁ + z₂)` and the
box of `T(q)` (`AltPieces.inH_box`, `μ = 1`). -/
theorem even_box_lam (V : Word) (p : Fraction) (hp0 : 0 ≤ p.num) (hp1 : p.num ≤ p.den) (z : Site) (hz : z ∈ evenTile V) :
    (p.den + p.num) * (-((SiteInduction.curE V).den - (SiteInduction.curE V).num + 2)) + (p.den - p.num) * (-1) ≤
        cross (texV1Odd p) z ∧
      cross (texV1Odd p) z ≤ (p.den + p.num) * (2 * (SiteInduction.curE V).den) +
        (p.den - p.num) * ((SiteInduction.curE V).den + 3 * (SiteInduction.curE V).num + 1) := by
  obtain ⟨hn, hnd⟩ := SiteHullEven.curE_pos_lt V
  have hmu : SiteInduction.muOf (SiteInduction.curE V) = 1 :=
    H3Data.muOf_of_even _ (SiteHullEven.curE_even V)
  have hb := AltPieces.inH_box _ hn hnd z ((SubEvenCopy.mem_evenTile_iff V z).1 hz)
  rw [hmu] at hb
  obtain ⟨-, -, -, -, s1, s2, d1, d2⟩ := hb
  have e : cross (texV1Odd p) z = (p.den + p.num) * (z.2 - z.1) + (p.den - p.num) * (z.1 + z.2) := by
    simp only [cross, texV1Odd]; ring
  rw [e]
  have k1 : 0 ≤ p.den + p.num := by omega
  have k2 : 0 ≤ p.den - p.num := by omega
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show -((SiteInduction.curE V).den - (SiteInduction.curE V).num + 2) ≤ z.2 - z.1 by
      linarith) k1, mul_le_mul_of_nonneg_left (show (-1 : ℤ) ≤ z.1 + z.2 by linarith) k2]
  · nlinarith [mul_le_mul_of_nonneg_left (show z.2 - z.1 ≤ 2 * (SiteInduction.curE V).den by linarith) k1,
      mul_le_mul_of_nonneg_left (show z.1 + z.2 ≤ (SiteInduction.curE V).den + 3 * (SiteInduction.curE V).num + 1 by
        linarith) k2]

/-- The second lattice vector of the mediant `p + q` is the sum of those of `p` and `q`. -/
theorem texV2_add (p q : Fraction) : texV2 p + texV2 q = (p.num + q.num - (p.den + q.den), p.num + q.num + (p.den + q.den)) := by
  ext <;> simp [texV2] <;> ring

/-- **The strip of the standard odd tile** `T(p)`, `p = n/d`: `-d ≤ [z, v_{p,2}] ≤ 2 T_p + d + n`. -/
theorem std_s (U : Word) (z : Site) (hz : z ∈ oddTile U) :
    -(SiteInduction.curO U).den ≤ cross z (texV2 (SiteInduction.curO U)) ∧
      cross z (texV2 (SiteInduction.curO U)) ≤ cross (texV1Odd (SiteInduction.curO U)) (texV2 (SiteInduction.curO U)) +
        (SiteInduction.curO U).den + (SiteInduction.curO U).num := by
  obtain ⟨hn, hnd⟩ := SiteHullOdd.curO_pos_lt U
  rw [CorrectedCellsBands.odd_band] at hz
  exact band_s _ z _ _ hn hnd hz

/-- The current odd fraction `n/d` of a word. -/
abbrev nO (u : Word) : ℤ := (parentsAt u).odd.num + (parentsAt u).even.num
abbrev dO (u : Word) : ℤ := (parentsAt u).odd.den + (parentsAt u).even.den

/-- The side `b = v_{p,2}` of the current odd fraction `p`. -/
abbrev bO (u : Word) : Site := (nO u - dO u, nO u + dO u)

/-- The first side `a = v_{p₁,1} + v_{q₁,1}` and the gap `v_{p₁,2} + e v_{q₁,1}` of the two polygons of `T̂(p)`. -/
abbrev aAlt (u : Word) : Site := JointFamily.vP1 u + JointFamily.vQ1 u
abbrev gapAlt (u : Word) : Site :=
  JointFamily.vP2 u + (-(parentsAt u).odd.det (parentsAt u).even) • JointFamily.vQ1 u

theorem bO_eq (u : Word) : JointFamily.vP2 u + JointFamily.vQ2 u = bO u := by
  simp only [JointFamily.vP2, JointFamily.vQ2, texV2_add]

theorem nO_pos (u : Word) : 0 < nO u ∧ nO u < dO u := by
  have h := SiteHullOdd.curO_pos_lt u
  simp only [SiteInduction.curO, Parents.current, Parents.combine, one_mul] at h
  exact h

/-- **The strip of the alternate odd tile** of a non-base word: with `s = [z, b]`, `b = v_{p,2}`,
`-d + min 0 [g, b] ≤ s ≤ [a, b] + d + n + max 0 [g, b]`, `a` and the gap `g` those of the two polygons. -/
theorem alt_s (u : Word) (hu : ¬ IsBase u) (z : Site) (hz : z ∈ altOddT u) :
    -dO u + min 0 (cross (gapAlt u) (bO u)) ≤ cross z (bO u) ∧
      cross z (bO u) ≤ cross (aAlt u) (bO u) + dO u + nO u + max 0 (cross (gapAlt u) (bO u)) := by
  have hm := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first MixedOrientedCoverage.mixed u hu false z
  simp only [Bool.false_eq_true, if_false] at hm
  rw [hm, bO_eq] at hz
  obtain ⟨hn, hnd⟩ := nO_pos u
  have m1 := min_le_left (0 : ℤ) (cross (gapAlt u) (bO u))
  have m2 := min_le_right (0 : ℤ) (cross (gapAlt u) (bO u))
  have M1 := le_max_left (0 : ℤ) (cross (gapAlt u) (bO u))
  have M2 := le_max_right (0 : ℤ) (cross (gapAlt u) (bO u))
  rcases hz with hz | hz
  · obtain ⟨h1, h2⟩ := band_s _ z _ _ hn hnd hz
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := band_s _ _ _ _ hn hnd hz
    have e : cross (z - gapAlt u) (bO u) = cross z (bO u) - cross (gapAlt u) (bO u) := by
      simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [e] at h1 h2
    exact ⟨by linarith, by linarith⟩

/-- **Separation by the strip**: points of `S + u` and `T + v` with `s`-intervals apart do not coincide. -/
theorem sep_s {S T : Finset Site} (b : Site) (lo1 hi1 lo2 hi2 : ℤ) (h1 : ∀ z ∈ S, lo1 ≤ cross z b ∧ cross z b ≤ hi1)
    (h2 : ∀ z ∈ T, lo2 ≤ cross z b ∧ cross z b ≤ hi2) (x u v : Site) (hu : x - u ∈ S) (hv : x - v ∈ T)
    (hsep : hi2 < lo1 + cross (u - v) b ∨ hi1 + cross (u - v) b < lo2) : False := by
  obtain ⟨a1, a2⟩ := h1 _ hu
  obtain ⟨b1, b2⟩ := h2 _ hv
  have e1 : cross (x - u) b = cross (x - v) b - cross (u - v) b := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [e1] at a1 a2
  rcases hsep with h | h <;> linarith

/-- **Separation by `λ = [a, ·]`**, the first piece read through a positive multiple `m λ`. -/
theorem sep_lam {S T : Finset Site} (a : Site) (m lo1 hi1 lo2 hi2 : ℤ) (hm : 0 < m)
    (h1 : ∀ z ∈ S, lo1 ≤ m * cross a z ∧ m * cross a z ≤ hi1) (h2 : ∀ z ∈ T, lo2 ≤ cross a z ∧ cross a z ≤ hi2)
    (x u v : Site) (hu : x - u ∈ S) (hv : x - v ∈ T)
    (hsep : m * hi2 < lo1 + m * cross a (u - v) ∨ hi1 + m * cross a (u - v) < m * lo2) : False := by
  obtain ⟨a1, a2⟩ := h1 _ hu
  obtain ⟨b1, b2⟩ := h2 _ hv
  have e1 : cross a (x - u) = cross a (x - v) - cross a (u - v) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [e1] at a1 a2
  have k1 := mul_le_mul_of_nonneg_left b1 hm.le
  have k2 := mul_le_mul_of_nonneg_left b2 hm.le
  rcases hsep with h | h <;> nlinarith

end FLatticePaper.Tiles.AltStrips
