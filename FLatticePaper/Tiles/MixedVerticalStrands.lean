import FLatticePaper.Tiles.MixedStripStrands
import FLatticePaper.Tiles.SiteBoundaryCover

/-! # The strips of the vertical sides lie in the vertical strands

The strip of a vertical side of a standard tile (`MixedCompatGeneral.OS`, `ES` on `vPlus`, `vMinus`) is the image of the strip
of the horizontal side of the rotated tile of the swapped word. A site `y` of that rotated strip corresponds to the site
`P = v_{n/d,2} + 1 - i y` of the tile, with `s(P) = d + n - t'(y) < 2d`. Every site of the tile with `s < 2d` (both parities)
lies in the reversed vertical string, through the vertical cursor (`SiteVertCover`); this extends `SiteBoundaryCover.sv_hi_odd`,
whose odd sites stop at `s < d + n`, by the `p` tiles at offset `(0, 2)`. -/

namespace FLatticePaper.Tiles.MixedVerticalStrands

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak MixedOverlapStrings MixedCompatEdges
open MixedCompatGeneral MixedStripStrands CeilWords SiteVertCover
open FLatticePaper.Tiles.JointRot (swapW_swapW')

/-- The vertical cursor covers every site with `s < 2d` and `0 ≤ y − x ≤ 2d − 1` (and `d − n ≤ s` at `y − x = 2d − 1`). -/
theorem vband_wide (n d x y s a l : ℤ) (ℓ'' : BinaryWord) (hn : 0 < n) (hnd : n < d)
    (hM : 0 ≤ y - x ∧ y - x ≤ 2 * d - 1)
    (hV : CursorV (Letter.q :: ℓ'') n d) (hlen : ((Letter.q :: ℓ'').length : ℤ) = d)
    (hs : s = (d + n) * x + (d - n) * y)
    (hsite : ((x + y) % 2 = 1 → a = n ∧ l = min (d - n) (3 * n - d)) ∧
      ((x + y) % 2 = 0 → a = min (2 * n) (d - n) ∧ l = 0))
    (hH3 : l ≤ s) (hs2 : s < 2 * d) (hedge : y - x = 2 * d - 1 → d - n ≤ s) :
    (x + 1, y + 1) ∈ stringSites true true (Letter.q :: ℓ'') := by
  obtain ⟨hM0,hM1⟩ := hM
  have hd : 0 < d := by omega
  rcases (show (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 by omega) with hz|hz
  · exact vband_stringSites_ext n d x y 0 s a l ℓ'' hn hnd ⟨hM0,by omega⟩ hV hlen hs hsite hH3
      (fun h => absurd h (by omega)) (fun _ => hs2)
  · obtain ⟨-,hl⟩ := hsite.1 hz
    by_cases hsC : d - n ≤ s
    · obtain ⟨k,hk⟩ : ∃ k : ℕ, (k : ℤ) = (y - x - 1) / 2 := ⟨((y - x - 1) / 2).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hk2 : (2 * k : ℤ) = y - x - 1 := by omega
      have hx : x = y - 2 * k - 1 := by omega
      have hEs : 2 * (d * (y - k - 1) - n * k) = s - (d - n) := by
        rw [hs, hx]; ring
      have hkl : k < (Letter.q :: ℓ'').length := by omega
      have hsC2 : s - (d - n) < 2 * d := by omega
      have hB : qPrefix (Letter.q :: ℓ'') k = y - k - 1 := by
        apply qPrefix_eq_of_vErr (Letter.q :: ℓ'') n d hV hd k (by omega) (y - k - 1)
        · linarith [hEs, hsC]
        · linarith [hEs, hsC2]
      by_cases hElt : d * (y - k - 1) - n * k < n
      · exact mem_of_vcursor ℓ'' n d hV k hkl (y - k - 1) x y 0 1 hB
          (fun _ => ⟨by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num⟩)
          (fun h => absurd hElt (not_lt.mpr h))
      · exact mem_of_vcursor ℓ'' n d hV k hkl (y - k - 1) x y 0 2 hB
          (fun h => absurd h hElt)
          (fun _ => ⟨by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    · have hsC' : s < d - n := by omega
      have hs3 : 3 * n - d ≤ s := by omega
      have hne : y - x ≠ 2 * d - 1 := fun h => hsC (hedge h)
      obtain ⟨k,hk⟩ : ∃ k : ℕ, (k : ℤ) = (y - x + 1) / 2 := ⟨((y - x + 1) / 2).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hk2 : (2 * k : ℤ) = y - x + 1 := by omega
      have hx : x = y - 2 * k + 1 := by omega
      have hEs : 2 * (d * (y - k + 1) - n * k) = s + (d - n) := by
        rw [hs, hx]; ring
      have hkl : k < (Letter.q :: ℓ'').length := by omega
      have hB : qPrefix (Letter.q :: ℓ'') k = y - k + 1 := by
        apply qPrefix_eq_of_vErr (Letter.q :: ℓ'') n d hV hd k (by omega) (y - k + 1)
        · linarith [hEs, hs3]
        · linarith [hEs, hsC']
      exact mem_of_vcursor ℓ'' n d hV k hkl (y - k + 1) x y 0 0 hB
        (fun h => absurd h (not_lt.mpr (by linarith [hEs, hs3] : n ≤ d * (y - k + 1) - n * k)))
        (fun _ => ⟨by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num⟩)

/-- The first tile of a reversed vertical string contains `(2, 1)`. -/
theorem corner_mem (n d : ℤ) (ℓ'' : BinaryWord) (hn : 0 < n) (hV : CursorV (Letter.q :: ℓ'') n d) :
    ((2 : ℤ), (1 : ℤ)) ∈ stringSites true true (Letter.q :: ℓ'') :=
  mem_of_vcursor ℓ'' n d hV 0 (by simp) 0 1 0 1 0 (by simp [qPrefix])
    (fun _ => ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (fun h => absurd h (by omega))

/-- The rotation back from the even tile of the swapped word to the odd tile. -/
theorem unturn_odd (u : Word) (y : Site) (hy : y ∈ evenTile (swapW u)) : mulI y + (XO u - (0,1)) ∈ oddTile u := by
  have h : rot (evenTile (swapW u)) = shift (oddTile u) (-(XO u - ((0,1) : Site))) := by
    rw [(rot_standard_tiles (swapW u)).2, swapW_swapW', SiteHullOdd.curE_swapW,
      Fraction.rotate_of_odd (SiteHullOdd.curO_odd u)]
    congr 1
    ext <;> simp [tF,tV,curO,XO,fracOdd,texV1Odd] <;> ring
  have hm : mulI y ∈ rot (evenTile (swapW u)) := Standard.mem_rot.2 (by simpa [mulI] using hy)
  rw [h, Standard.mem_shift, sub_neg_eq_add] at hm
  exact hm

/-- The rotation back from the odd tile of the swapped word to the even tile. -/
theorem unturn_even (v : Word) (y : Site) (hy : y ∈ oddTile (swapW v)) : mulI y + (XE v - (0,1)) ∈ evenTile v := by
  have h : rot (oddTile (swapW v)) = shift (evenTile v) (-(XE v - ((0,1) : Site))) := by
    have hrot : (parentsAt (swapW v)).current .odd = (curE v).rotate := by
      rw [parentsAt_swapW]; exact ((parentsAt_valid v).rotate_current_even).symm
    rw [(rot_standard_tiles (swapW v)).1, swapW_swapW', hrot, Fraction.rotate_of_even (SiteHullEven.curE_even v)]
    have ev := SiteHullEven.curE_num_add_den_even v
    change ((fracEven v).num+(fracEven v).den)%2 = 0 at ev
    congr 1
    ext <;> simp [tF,tV,show curE v = fracEven v from rfl,XE,texV1Even] <;> omega
  have hm : mulI y ∈ rot (oddTile (swapW v)) := Standard.mem_rot.2 (by simpa [mulI] using hy)
  rw [h, Standard.mem_shift, sub_neg_eq_add] at hm
  exact hm

/-- A site of the strip of the horizontal side of the rotated even tile gives a site of the reversed vertical string of
the odd tile. -/
theorem vert_odd (u : Word) (y : Site) (hy : y ∈ evenTile (swapW u))
    (hg : -(fracEven (swapW u)).num < tCo (fracEven (swapW u)) y) :
    ((curO u).num - (curO u).den + 1 + y.2 + 1, (curO u).num + (curO u).den - y.1 + 1) ∈
      stringSites true true (vWordOf u false).reverse := by
  have hf : fracEven (swapW u) = ⟨(curO u).den - (curO u).num, (curO u).den + (curO u).num⟩ := by
    show (parentsAt (swapW u)).current .even = _
    rw [SiteHullOdd.curE_swapW, Fraction.rotate_of_odd (SiteHullOdd.curO_odd u)]
  have box := ClosedPathExcluded.site_box_even (swapW u) y hy
  rw [hf] at hg box
  dsimp only [tCo] at hg box
  have hP : ((curO u).num - (curO u).den + 1 + y.2, (curO u).num + (curO u).den - y.1) ∈ oddTile u := by
    have h2 := MarksIn.halfTurn_oddTile u _ (unturn_odd u y hy)
    rw [halfTurn_odd] at h2
    convert h2 using 1
    simp only [XO, texV1Odd, texV2, fracOdd, curO, mulI, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub]
    constructor <;> ring
  have hH := (SubOddCopy.mem_oddTile_iff u _).1 hP
  have hpos := SiteHullOdd.curO_pos_lt u
  obtain ⟨ℓ'',hℓ⟩ := SiteHullOdd.head_q_of_ceil _ _ _ (SiteHullOdd.cw_vert u) (by omega) (by omega)
  have hC := SiteHullOdd.cw_vert u
  rw [hℓ] at hC ⊢
  have hV := SiteHullOdd.cursorV_of_ceil _ _ _ hC
  obtain ⟨hz1,hz2,hz3,-⟩ := hH
  generalize curO u = f at *
  obtain ⟨n,d⟩ := f
  obtain ⟨y1,y2⟩ := y
  dsimp only at *
  have low : 0 ≤ y1 + y2 := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_left (show y1 + y2 ≤ -1 by omega) (show (0:ℤ) ≤ d - n by omega)
    have h2 := mul_nonneg (show (0:ℤ) ≤ 2 * d by omega) box.2.2.1
    nlinarith
  have high : y1 + y2 ≤ 2 * d := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_left box.2.1 (show (0:ℤ) ≤ 2 * d by omega)
    have h2 := mul_le_mul_of_nonneg_left (show 2 * d + 1 ≤ y1 + y2 by omega) (show (0:ℤ) ≤ d + n by omega)
    nlinarith
  have hs : sCo ⟨n,d⟩ (n - d + 1 + y2, n + d - y1) = (d + n) - ((d - n) * y1 - (d + n) * y2) := by
    simp only [sCo]; ring
  by_cases hc : y1 + y2 = 2 * d
  · have hy2 : y2 = d - n := by
      by_contra hne
      have h1 : d - n + 1 ≤ y2 := by omega
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℤ) ≤ 2 * d by omega)
      nlinarith
    have hy1 : y1 = d + n := by omega
    subst hy1 hy2
    have e : (n - d + 1 + (d - n) + 1, n + d - (d + n) + 1) = ((2 : ℤ), (1 : ℤ)) := by ext <;> ring
    rw [e]
    exact corner_mem n d ℓ'' hpos.1 hV
  · exact vband_wide n d _ _ (sCo ⟨n,d⟩ (n - d + 1 + y2, n + d - y1)) _ _ ℓ'' hpos.1 hpos.2 ⟨by omega, by omega⟩ hV hC.1
      rfl (SiteHullOdd.site_ab ⟨n,d⟩ (n - d + 1 + y2, n + d - y1)) hz3 (by rw [hs]; linarith)
      (fun h => by
        have h0 : y1 + y2 = 0 := by omega
        have h1 := mul_nonneg (show (0:ℤ) ≤ 2 * d by omega) box.2.2.1
        rw [hs]; nlinarith)

/-- A site of the strip of the horizontal side of the rotated odd tile gives a site of the reversed vertical string of the
even tile. -/
theorem vert_even (v : Word) (y : Site) (hy : y ∈ oddTile (swapW v))
    (hg : -(fracOdd (swapW v)).num < tCo (fracOdd (swapW v)) y) :
    ((curE v).num - (curE v).den + 1 + y.2 + 1, (curE v).num + (curE v).den - y.1 + 1) ∈
      stringSites true true (vWordOf v true).reverse := by
  have hf : fracOdd (swapW v) = ⟨((curE v).den - (curE v).num) / 2, ((curE v).den + (curE v).num) / 2⟩ := by
    show (parentsAt (swapW v)).current .odd = _
    rw [parentsAt_swapW, ← (parentsAt_valid v).rotate_current_even, Fraction.rotate_of_even (SiteHullEven.curE_even v)]
  have box := ClosedPathExcluded.site_box_odd (swapW v) y hy
  rw [hf] at hg box
  dsimp only [tCo] at hg box
  have hP : ((curE v).num - (curE v).den + 1 + y.2, (curE v).num + (curE v).den - y.1) ∈ evenTile v := by
    have h2 := MarksIn.halfTurn_evenTile v _ (unturn_even v y hy)
    rw [halfTurn_even] at h2
    convert h2 using 1
    simp only [XE, texV1Even, texV2, fracEven, curE, mulI, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub]
    constructor <;> ring
  have hH := (SubEvenCopy.mem_evenTile_iff v _).1 hP
  have hpos := SiteHullEven.curE_pos_lt v
  have hpar := SiteHullEven.curE_num_add_den_even v
  obtain ⟨ℓ'',hℓ⟩ := SiteHullOdd.head_q_of_ceil _ _ _ (SiteHullEven.cw_vert_even v) (by omega) (by omega)
  have hC := SiteHullEven.cw_vert_even v
  rw [hℓ] at hC ⊢
  have hV := SiteHullOdd.cursorV_of_ceil _ _ _ hC
  obtain ⟨hz1,hz2,hz3,-⟩ := hH
  generalize curE v = f at *
  obtain ⟨n,d⟩ := f
  obtain ⟨y1,y2⟩ := y
  dsimp only at *
  obtain ⟨p,hp⟩ : ∃ p : ℤ, d - n = 2 * p := ⟨(d - n) / 2, by omega⟩
  obtain ⟨q,hq⟩ : ∃ q : ℤ, d + n = 2 * q := ⟨(d + n) / 2, by omega⟩
  simp only [hp, hq, Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ) ≠ 0)] at hg box
  have low : 0 ≤ y1 + y2 := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_left (show y1 + y2 ≤ -1 by omega) (show (0:ℤ) ≤ p by omega)
    have h2 := mul_nonneg (show (0:ℤ) ≤ d by omega) box.2.2.1
    nlinarith
  have high : y1 + y2 ≤ 2 * d := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_left box.2.1 (show (0:ℤ) ≤ d by omega)
    have h2 := mul_le_mul_of_nonneg_left (show 2 * d + 1 ≤ y1 + y2 by omega) (show (0:ℤ) ≤ q by omega)
    have e2 : p * y1 = d * y1 - q * y1 := by rw [show d = p + q by omega]; ring
    linarith
  have hs : sCo ⟨n,d⟩ (n - d + 1 + y2, n + d - y1) = (d + n) - 2 * (p * y1 - q * y2) := by
    simp only [sCo]; linear_combination y2 * hq - y1 * hp
  by_cases hc : y1 + y2 = 2 * d
  · have hy2 : y2 = d - n := by
      by_contra hne
      have h1 : d - n + 1 ≤ y2 := by omega
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℤ) ≤ d by omega)
      nlinarith
    have hy1 : y1 = d + n := by omega
    subst hy1 hy2
    have e : (n - d + 1 + (d - n) + 1, n + d - (d + n) + 1) = ((2 : ℤ), (1 : ℤ)) := by ext <;> ring
    rw [e]
    exact corner_mem n d ℓ'' hpos.1 hV
  · exact vband_wide n d _ _ (sCo ⟨n,d⟩ (n - d + 1 + y2, n + d - y1)) _ _ ℓ'' hpos.1 hpos.2 ⟨by omega, by omega⟩ hV hC.1
      rfl (SiteHullOdd.site_ab ⟨n,d⟩ (n - d + 1 + y2, n + d - y1)) hz3 (by rw [hs]; linarith)
      (fun h => by
        have h0 : y1 + y2 = 0 := by omega
        have h1 := mul_nonneg (show (0:ℤ) ≤ d by omega) box.2.2.1
        rw [hs]; nlinarith)

private theorem part1_odd (u : Word) :
    strPart (oddTile u) (hWordOf u false) (vWordOf u false) 1 =
      (stringSites true true (vWordOf u false).reverse).map fun z => (z.1 - 1, z.2 - 1) := by
  simp [strPart, SiteLowLeft.lowLeft_oddTile]

private theorem part3_odd (u : Word) :
    strPart (oddTile u) (hWordOf u false) (vWordOf u false) 3 =
      ((stringSites true true (vWordOf u false).reverse).map fun z => (z.1 - 1, z.2 - 1)).map (halfTurn (oddTile u)) := by
  simp [strPart, SiteLowLeft.lowLeft_oddTile]

private theorem part1_even (v : Word) :
    strPart (evenTile v) (hWordOf v true) (vWordOf v true) 1 =
      (stringSites true true (vWordOf v true).reverse).map fun z => (z.1 - 1, z.2 - 1) := by
  simp [strPart, SiteLowLeft.lowLeft_evenTile]

private theorem part3_even (v : Word) :
    strPart (evenTile v) (hWordOf v true) (vWordOf v true) 3 =
      ((stringSites true true (vWordOf v true).reverse).map fun z => (z.1 - 1, z.2 - 1)).map (halfTurn (evenTile v)) := by
  simp [strPart, SiteLowLeft.lowLeft_evenTile]

/-- The strip of the negative vertical side of the odd tile lies in its reversed vertical string. -/
theorem strand1_odd (u : Word) (z : Site) (h : OS u .vMinus z) : z ∈ oddStr u 1 := by
  obtain ⟨y,⟨hy,hg⟩,he⟩ := h
  show z ∈ strPart (oddTile u) (hWordOf u false) (vWordOf u false) 1
  rw [part1_odd]
  refine List.mem_map.2 ⟨_,vert_odd u y hy hg,?_⟩
  have hz : z = XO u + texV2 (fracOdd u) + ((1,-1) : Site) - (mulI y + (XO u - (0,1))) := by rw [← he]; abel
  rw [hz]
  simp only [XO, texV1Odd, texV2, fracOdd, curO, mulI, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub]
  constructor <;> ring

/-- The strip of the positive vertical side of the odd tile lies in the half-turn of its reversed vertical string. -/
theorem strand3_odd (u : Word) (z : Site) (h : OS u .vPlus z) : z ∈ oddStr u 3 := by
  obtain ⟨y,⟨hy,hg⟩,he⟩ := h
  show z ∈ strPart (oddTile u) (hWordOf u false) (vWordOf u false) 3
  rw [part3_odd]
  refine List.mem_map.2 ⟨_,List.mem_map.2 ⟨_,vert_odd u y hy hg,rfl⟩,?_⟩
  rw [halfTurn_odd, he]
  simp only [XO, texV1Odd, texV2, fracOdd, curO, mulI, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub]
  constructor <;> ring

/-- The strip of the negative vertical side of the even tile lies in its reversed vertical string. -/
theorem strand1_even (v : Word) (z : Site) (h : ES v .vMinus z) : z ∈ evenStr v 1 := by
  obtain ⟨y,⟨hy,hg⟩,he⟩ := h
  show z ∈ strPart (evenTile v) (hWordOf v true) (vWordOf v true) 1
  rw [part1_even]
  refine List.mem_map.2 ⟨_,vert_even v y hy hg,?_⟩
  have hz : z = XE v + texV2 (fracEven v) + ((1,-1) : Site) - (mulI y + (XE v - (0,1))) := by rw [← he]; abel
  rw [hz]
  simp only [XE, texV1Even, texV2, fracEven, curE, mulI, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub]
  constructor <;> ring

/-- The strip of the positive vertical side of the even tile lies in the half-turn of its reversed vertical string. -/
theorem strand3_even (v : Word) (z : Site) (h : ES v .vPlus z) : z ∈ evenStr v 3 := by
  obtain ⟨y,⟨hy,hg⟩,he⟩ := h
  show z ∈ strPart (evenTile v) (hWordOf v true) (vWordOf v true) 3
  rw [part3_even]
  refine List.mem_map.2 ⟨_,List.mem_map.2 ⟨_,vert_even v y hy hg,rfl⟩,?_⟩
  rw [halfTurn_even, he]
  simp only [XE, texV1Even, texV2, fracEven, curE, mulI, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub]
  constructor <;> ring

end FLatticePaper.Tiles.MixedVerticalStrands
