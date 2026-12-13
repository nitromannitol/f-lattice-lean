import FLatticePaper.Tiles.StdPseudoAnchoredSets
import FLatticePaper.Tiles.SiteHullEven
import FLatticePaper.Tiles.ReflectedCoverConverse

/-! Geometric bounds for alternate copy masks. -/

namespace FLatticePaper.Tiles.WeakAltMaskBounds

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open SiteStrings SiteInduction CeilWords SiteFwdCover SiteVertCover
open SiteFwdLink SiteVertLink SiteMarksCursor

/-- The bottom marks of an even standard tile lie in a strip of width at most twice the sum of its numerator and denominator below the origin. -/
theorem horizontal_grade_lower (w : Word) (z : Site)
    (hz : z ∈ placedSites (hStringAt (hWordOf w true) 0)) :
    -2 * ((curE w).num + (curE w).den) < tCo (curE w) z := by
  let n := (curE w).num
  let d := (curE w).den
  obtain ⟨hn, hnd⟩ := SiteHullEven.curE_pos_lt w
  obtain ⟨ℓ, hℓ⟩ := SiteHullEven.head_even w
  have hword := SiteHullEven.cw_childQ_even w
  rw [hℓ] at hword
  have hpar : (d + n) % 2 = 0 := by
    simpa [n, d, add_comm] using SiteHullEven.curE_num_add_den_even w
  have hC := SiteHullEven.cursorB_even _ n d hword hpar
  have hmark := (StdPseudoAnchoredSets.placed_hStringAt_iff _ z).1 hz
  rw [hℓ] at hmark
  obtain ⟨k, hk, b, hb, rfl⟩ := (stringSites_fwd_iff_cons ℓ z).1 hmark
  have he := (eps_bounds _ n d hC (k + 1) (by omega)).2
  push_cast at he
  change 0 < n at hn
  change n < d at hnd
  have hd : 0 ≤ d := by omega
  change -2 * (n + d) <
      n * (2 * (k : ℤ) + 1 - qPrefix (Letter.q :: ℓ) (k + 1) + b.1) -
      d * (qPrefix (Letter.q :: ℓ) (k + 1) - 1 + b.2)
  rcases hb with ⟨hp, hb0, -, -, hb2⟩ | ⟨-, -, hb0, -, -, hb2⟩ | ⟨-, -, -, hreg | htip | htip⟩
  · have hp' : (Letter.q :: ℓ).getD k Letter.p ≠ Letter.q := by rw [hp]; decide
    have hstep := err_of_p _ n d k hk hp'
    have he' := (eps_bounds _ n d hC k hk.le).2
    nlinarith only [he', hstep, hn, mul_nonneg hn.le hb0, mul_nonneg hd (show 0 ≤ 2 - b.2 by omega)]
  · nlinarith only [he, hnd, hn, mul_nonneg hn.le hb0, mul_nonneg hd (show 0 ≤ 1 - b.2 by omega)]
  · obtain ⟨hb0, -, -, hb2⟩ := hreg
    nlinarith only [he, hnd, hn, mul_nonneg hn.le hb0, mul_nonneg hd (show 0 ≤ 1 - b.2 by omega)]
  · rw [htip]
    nlinarith only [he, hnd]
  · rw [htip]
    nlinarith only [he, hnd, hn]

/-- The reversed vertical marks of an even standard tile have site coordinate at most four denominators minus two. -/
theorem left_grade_upper_sharp (w : Word) (z : Site)
    (hz : z ∈ placedSites (vRevStringAt (vWordOf w true).reverse 0)) :
    sCo (curE w) z ≤ 4 * (curE w).den - 2 := by
  let n := (curE w).num
  let d := (curE w).den
  obtain ⟨hn, hnd⟩ := SiteHullEven.curE_pos_lt w
  have hC := SiteHullEven.cw_vert_even w
  obtain ⟨ℓ, hℓ⟩ := SiteHullOdd.head_q_of_ceil _ _ _ hC (by omega) (by omega)
  rw [hℓ] at hC
  have hV := SiteHullOdd.cursorV_of_ceil _ n d hC
  have hm := (StdPseudoAnchoredSets.placed_vRevStringAt_iff _ z).1 hz
  rw [hℓ, List.mem_map] at hm
  obtain ⟨t, ht, rfl⟩ := hm
  obtain ⟨k, hk, b, hb, rfl⟩ := (stringSites_vert_iff_cons ℓ t).1 ht
  have he' := (vEps_bounds _ n d hV k hk.le).2
  have he : d * qPrefix (Letter.q :: ℓ) k - n * (k : ℤ) ≤ d - 1 := by omega
  change 0 < n at hn
  change n < d at hnd
  have hL : 0 ≤ d + n := by omega
  have hD : 0 ≤ d - n := by omega
  simp only [sCo, Prod.fst_zero, Prod.snd_zero]
  change (d + n) * (1 - (k : ℤ) + qPrefix (Letter.q :: ℓ) k + b.1 + 0 - 1) +
    (d - n) * ((k : ℤ) + qPrefix (Letter.q :: ℓ) (k + 1) + b.2 + 0 - 1) ≤ 4 * d - 2
  have hget := getD_eq_getElem_p (Letter.q :: ℓ) k hk
  rcases hb with ⟨hp, -, hb1, -, hb2⟩ | ⟨hq, -, hb1, -, hb2⟩
  · have hletter : (Letter.q :: ℓ)[k] ≠ Letter.q := by rw [← hget, hp]; decide
    rw [qPrefix_succ _ k hk, if_neg hletter]
    nlinarith only [he, mul_nonneg hL (show 0 ≤ 1 - b.1 by omega),
      mul_nonneg hD (show 0 ≤ 2 - b.2 by omega)]
  · have hletter : (Letter.q :: ℓ)[k] = Letter.q := by rw [← hget]; exact hq
    rw [qPrefix_succ _ k hk, if_pos hletter]
    nlinarith only [he, mul_nonneg hL (show 0 ≤ 1 - b.1 by omega),
      mul_nonneg hD (show 0 ≤ 1 - b.2 by omega)]

/-- A coarser bound for the reversed vertical marks. -/
theorem left_grade_upper (w : Word) (z : Site)
    (hz : z ∈ placedSites (vRevStringAt (vWordOf w true).reverse 0)) :
    sCo (curE w) z < 4 * (curE w).den :=
  lt_of_le_of_lt (left_grade_upper_sharp w z hz) (by omega)

end FLatticePaper.Tiles.WeakAltMaskBounds
