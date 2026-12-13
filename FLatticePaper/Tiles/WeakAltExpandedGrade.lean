import FLatticePaper.Tiles.StdPseudoAnchoredSets
import FLatticePaper.Tiles.SiteHullOdd
import FLatticePaper.Tiles.AltPieces

/-! Grade bounds for expanded alternate marks. -/

namespace FLatticePaper.Tiles.WeakAltExpandedGrade

open FLatticePaper.Farey FLatticePaper.Construction
open SiteStrings SiteInduction CeilWords SiteFwdCover SiteFwdLink

/-- The odd forward horizontal sites stay above both possible lower
thresholds for their cursor cells. -/
theorem odd_horizontal_lower (w : Word) (z : Site)
    (hz : z ∈ placedSites (hStringAt (hWordOf w false) 0)) :
    -max (2 * (curO w).den) (3 * (curO w).num + (curO w).den) < tCo (curO w) z := by
  let n := (curO w).num
  let d := (curO w).den
  obtain ⟨hn, hnd⟩ := SiteHullOdd.curO_pos_lt w
  change 0 < n at hn
  change n < d at hnd
  have hc := SiteHullOdd.cw_childP w
  obtain ⟨l, hl⟩ := SiteHullOdd.head_q_of_ceil _ _ _ hc (by omega) (by omega)
  rw [hl] at hc
  have hC := SiteHullOdd.cursorB_of_ceil _ n d hc
  have hmark := (StdPseudoAnchoredSets.placed_hStringAt_iff _ z).1 hz
  rw [hl] at hmark
  obtain ⟨k, hk, b, hb, rfl⟩ := (stringSites_fwd_iff_cons l z).1 hmark
  have he := (eps_bounds _ n d hC (k + 1) (by omega)).2
  push_cast at he
  have hd : 0 ≤ d := by omega
  have hmp : 2 * d ≤ max (2 * d) (3 * n + d) := le_max_left _ _
  have hmq : 3 * n + d ≤ max (2 * d) (3 * n + d) := le_max_right _ _
  change -max (2 * d) (3 * n + d) <
    n * (2 * (k : ℤ) + 1 - qPrefix (Letter.q :: l) (k + 1) + b.1) -
      d * (qPrefix (Letter.q :: l) (k + 1) - 1 + b.2)
  rcases hb with ⟨hp, hb0, -, -, hb2⟩ | ⟨-, -, hb0, -, -, hb2⟩ | ⟨-, -, -, hreg | htip | htip⟩
  · have hp' : (Letter.q :: l).getD k Letter.p ≠ Letter.q := by rw [hp]; decide
    have hstep := err_of_p _ n d k hk hp'
    have he' := (eps_bounds _ n d hC k hk.le).2
    nlinarith only [he', hstep, hmp, mul_nonneg hn.le hb0,
      mul_nonneg hd (show 0 ≤ 2 - b.2 by omega)]
  · nlinarith only [he, hmq, hn, mul_nonneg hn.le hb0, mul_nonneg hd (show 0 ≤ 1 - b.2 by omega)]
  · obtain ⟨hb0, -, -, hb2⟩ := hreg
    nlinarith only [he, hmq, hn, mul_nonneg hn.le hb0, mul_nonneg hd (show 0 ≤ 1 - b.2 by omega)]
  · rw [htip]
    nlinarith only [he, hmq]
  · rw [htip]
    nlinarith only [he, hmq, hn, hd]

/-- The horizontal grade in the rotated fraction is the grade on the
enlarged left side in the original register frame. -/
theorem expanded_left_grade (q : Fraction) (x : Site) (he : q.Even)
    (ht : -max (2 * q.rotate.den) (3 * q.rotate.num + q.rotate.den) < tCo q.rotate x) :
    sCo q (q.num + 1 - q.den + x.2, q.num + q.den - x.1) ≤
      max (5 * q.den - q.num) (3 * q.den + 3 * q.num) - 2 := by
  have hp : (q.den + q.num) % 2 = 0 := by
    unfold Fraction.Even at he
    omega
  have hsum : 2 * ((q.den + q.num) / 2) = q.den + q.num := by omega
  have hdiff : 2 * ((q.den - q.num) / 2) = q.den - q.num := by omega
  rw [Fraction.rotate_of_even he] at ht
  change -max (2 * ((q.den + q.num) / 2))
      (3 * ((q.den - q.num) / 2) + ((q.den + q.num) / 2)) <
    ((q.den - q.num) / 2) * x.1 - ((q.den + q.num) / 2) * x.2 at ht
  have hcoord :
      sCo q (q.num + 1 - q.den + x.2, q.num + q.den - x.1) =
        q.den + q.num - 2 * (((q.den - q.num) / 2) * x.1 - ((q.den + q.num) / 2) * x.2) := by
    simp only [sCo]
    linear_combination x.1 * hdiff - x.2 * hsum
  rw [hcoord]
  by_cases hb : 2 * ((q.den + q.num) / 2) ≤
      3 * ((q.den - q.num) / 2) + ((q.den + q.num) / 2)
  · rw [max_eq_right hb] at ht
    have hm := le_max_left (5 * q.den - q.num) (3 * q.den + 3 * q.num)
    omega
  · rw [max_eq_left (le_of_lt (lt_of_not_ge hb))] at ht
    have hm := le_max_right (5 * q.den - q.num) (3 * q.den + 3 * q.num)
    omega

/-- The sum of the two grades of an expanded vertical contact still
forces the odd parent to have denominator two. -/
theorem expanded_contact_small_parent (w : Word) (hw : ¬ Standard.IsBase w) (s t : ℤ)
    (hs : s ≤ max (5 * (parentsAt w).even.den - (parentsAt w).even.num)
      (3 * (parentsAt w).even.den + 3 * (parentsAt w).even.num) - 2)
    (ht : t ≤ max (5 * (parentsAt w).even.den - (parentsAt w).even.num)
      (3 * (parentsAt w).even.den + 3 * (parentsAt w).even.num) - 2)
    (hsum : s + t = sCo (parentsAt w).even (texV1Odd (parentsAt w).odd) +
      2 * (parentsAt w).even.num - 4) :
    (parentsAt w).odd.den = 2 := by
  let p := (parentsAt w).odd
  let q := (parentsAt w).even
  obtain ⟨hp, hpD, hq, hqD, hpar, -, -⟩ := AltPieces.parents_facts hw
  change 0 < p.num at hp
  change p.num < p.den at hpD
  change 0 < q.num at hq
  change q.num < q.den at hqD
  change (p.num + p.den) % 2 = 1 at hpar
  change p.den = 2
  by_contra htwo
  have hplus : 5 * q.den + 2 * q.num ≤ p.den * (q.den + q.num) +
      p.num * (q.den - q.num) + q.num := by
    by_cases h4 : 4 ≤ p.den
    · nlinarith only [hq, mul_nonneg (show 0 ≤ p.den - 4 by omega)
        (show 0 ≤ q.den + q.num by omega), mul_nonneg (show 0 ≤ p.num - 1 by omega)
        (show 0 ≤ q.den - q.num by omega)]
    · have hD : p.den = 3 := by omega
      have hn : p.num = 2 := by omega
      rw [hD, hn]
      ring_nf
      omega
  have hstrict : max (5 * q.den - q.num) (3 * q.den + 3 * q.num) < 5 * q.den + 2 * q.num := by
    apply max_lt <;> omega
  change s + t = sCo q (texV1Odd p) + 2 * q.num - 4 at hsum
  simp only [sCo, texV1Odd] at hsum
  nlinarith only [hs, ht, hsum, hplus, hstrict]

end FLatticePaper.Tiles.WeakAltExpandedGrade
