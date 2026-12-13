import FLatticePaper.Tiles.PseudoSquareWords
import FLatticePaper.Tiles.ClosedWalkHorizontal
import FLatticePaper.Tiles.VerticalH2
import FLatticePaper.Tiles.HorizontalTop

/-! # Item (ii) of `lemma:common-extension-pseudo-square` for a general pseudo-square: the constancy on the interfaces

Let `T` be a site set whose cells have the boundary word `G(w_h) * G(w_v) * hat(rev G(w_h)) * hat(rev G(w_v))`, and let
`g` respect `(w_h, w_v)` on `T` (`RespectsAnchored`). With `v_1 = Σ G(w_h) + i` and `v_2 = Σ G(w_v) - 1`, the proof of
`lemma:common-extension-pseudo-square` makes the interfaces `(T, T + v_1)` and `(T, T - v_2)` stacked zero-one strings and
applies `lemma:stacked_zero_one_string`. Its Moreover clause is stated for almost palindromes, so `w_h` and `w_v` are taken to
be almost palindromes here; the statement of the lemma does not say so.

This file states the instances of the stacked strings for general words (`vlin_gen`, `hlin_gen`, the general forms of
`vlin_standard_vertical_of` and `hlin_standard_horizontal_of`, with the positions of the strings from `PseudoSquareWords`) and
the constancy of `g(z) - g(z - v) - a·z` on the overlap of `T` and its translate, given that the boundary vertices of the
overlap lie in the strings (`vertical_kappa_gen`, `horizontal_kappa_gen`). -/

namespace FLatticePaper.Tiles.PseudoSquareExtension

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
  FLatticePaper.Tiles.CellDerivation FLatticePaper.Tiles.OverlapStrings
open FLatticePaper.Tiles.SurgicalWeak (RespectsAnchored)
open FLatticePaper.Tiles.StandardClause (cellTileOf)
open FLatticePaper.Tiles.Standard (HasCornerCell)

/-! ### The vertical interface `(T, T + v_1)` -/

/-- The vertical instance of the stacked strings, for general words (`vlin_standard_vertical_of` with `T(n/d)` replaced by any
`T` on which `g` respects `(w_h, w_v)`). -/
theorem vlin_gen (wh wv : BinaryWord) (hhead : wh.head? = some Letter.q) (hlast : wh.getLast? = some Letter.p)
    (hvh : wv.head? = some Letter.p) (hvl : wv.getLast? = some Letter.q) (hAPv : IsAlmostPalindrome wv)
    (T : Finset GInt) (g : GInt → ℤ) (hR : RespectsAnchored T wh wv g) :
    ∃ (FA P M FB : PTFamily),
      (∀ k < FA.n, ∀ x ∈ FA.dom k, g x = FA.odo k x) ∧
      (∀ k < FB.n, ∀ x ∈ FB.dom k, g (x - almostV₁ (gH wh)) = FB.odo k x) ∧
      P.ts = FA.ts ∧ M.ts = FB.ts ∧ P.a 0 = M.a 0 ∧
      FA.ts = vStringAt wv (lastPosOf (hStringAt wh 0)) ∧
      FB.ts = vRevStringAt wv.reverse (almostV₁ (gH wh)) ∧
      FA.Respects Orientation.vertical false ∧ P.Respects Orientation.vertical false ∧
      FB.Respects Orientation.vertical true ∧ M.Respects Orientation.vertical true ∧
      WithinCommon P ∧ WithinCommon M ∧ CrossCommon P M ∧
      (∀ (α γ : GInt) (β δ : ℤ),
        (∀ k < P.n, ∀ x : GInt, FA.odo k x = P.odo k x + α.1 * x.1 + α.2 * x.2 + β) →
        (∀ j < M.n, ∀ x : GInt, FB.odo j x = M.odo j x + γ.1 * x.1 + γ.2 * x.2 + δ) →
        α = γ) := by
  obtain ⟨-, hA, -, hVr, hVf⟩ := id hR
  obtain ⟨FA, hFAts, hFA, hFAR⟩ := hVf
  obtain ⟨G, hGts, hGS, hGR⟩ := hVr
  obtain ⟨P0, M0, hP0ts, hM0ts, hP0R, hM0R, hW0P, hW0M, hC0, hPM0⟩ := verticalMoreover_proof wv hAPv hvh hvl
  obtain ⟨B, hB⟩ : ∃ B : GInt, B = lastPosOf (hStringAt wh 0) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : GInt, v = almostV₁ (gH wh) := ⟨_, rfl⟩
  have hBv : B = v + (-1, -1) := by
    rw [hB, hv]
    exact PseudoSquareWords.lastPos_hString wh hlast
  obtain ⟨P, hP⟩ : ∃ P : PTFamily, P = P0.translate B := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : PTFamily, M = M0.translate B := ⟨_, rfl⟩
  obtain ⟨FB, hFB⟩ : ∃ F : PTFamily, F = G.translate v := ⟨_, rfl⟩
  have hPts : P.ts = vStringAt wv B := by
    rw [hP]
    show P0.ts.map (fun p => (p.1, p.2 + B)) = _
    rw [hP0ts, zoForwardV_eq, ← vStringAt_add, zero_add]
  have htsP : P.ts = FA.ts := by
    rw [hPts, hFAts, hB]
  have hMts' : M.ts = vRevStringAt wv.reverse ((1, 1) + B) := by
    rw [hM]
    show M0.ts.map (fun p => (p.1, p.2 + B)) = _
    rw [hM0ts, zoReversedStackedV_eq, ← vRevStringAt_add]
  have hFBts : FB.ts = vRevStringAt wv.reverse v := by
    rw [hFB]
    show G.ts.map (fun p => (p.1, p.2 + v)) = _
    rw [hGts, ← vRevStringAt_add, zero_add]
  have hsh : (1, 1) + (v + (-1, -1)) = v := by
    apply Prod.ext
    · show (1 : ℤ) + (v.1 + -1) = v.1
      omega
    · show (1 : ℤ) + (v.2 + -1) = v.2
      omega
  have htsM : M.ts = FB.ts := by
    rw [hMts', hFBts, hBv, hsh]
  have hFB' : ∀ k < FB.n, ∀ x ∈ FB.dom k, g (x - v) = FB.odo k x := by
    intro k hk x hx
    have hkG : k < G.n := by
      rw [hFB, PTFamily.translate_n] at hk
      exact hk
    rw [hFB, PTFamily.translate_dom _ _ k hkG] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [hFB, PTFamily.translate_odo _ _ k hkG, add_sub_cancel_right]
    exact hGS k hkG y hy
  have hPM : P.a 0 = M.a 0 := by
    rw [hP, hM]
    exact hPM0
  have hBv' : lastPosOf (hStringAt wh 0) = v + (-1, -1) := by
    rw [← hB]
    exact hBv
  refine ⟨FA, P, M, FB, hFA, (by rw [← hv]; exact hFB'), htsP, htsM, hPM, hFAts, (by rw [hFBts, hv]), hFAR,
    (by rw [hP]; exact PTFamily.translate_respects _ _ _ _ hP0R),
    (by rw [hFB]; exact PTFamily.translate_respects _ _ _ _ hGR),
    (by rw [hM]; exact PTFamily.translate_respects _ _ _ _ hM0R),
    (by rw [hP]; exact PTFamily.translate_within _ _ hW0P),
    (by rw [hM]; exact PTFamily.translate_within _ _ hW0M),
    (by rw [hP, hM]; exact crossCommon_translate P0 M0 B hC0), ?_⟩
  intro α γ β δ hα hγ
  exact vlin_vertical g wh wv v hhead hlast hvh hvl hBv' hA FA P M FB hFA hFB' hFAts htsP htsM hFBts hPM α γ β δ hα hγ

/-- **The constancy on the vertical interface** `(T, T + v_1)`: given that the cells of `T` and of `T + v_1` are disjoint and
that the boundary vertices of the overlap lie in the vertical strings, `g(z) - g(z - v_1)` is constant on the overlap. -/
theorem vertical_kappa_gen (wh wv : BinaryWord) (hhead : wh.head? = some Letter.q) (hlast : wh.getLast? = some Letter.p)
    (hvh : wv.head? = some Letter.p) (hvl : wv.getLast? = some Letter.q) (hAPv : IsAlmostPalindrome wv)
    (T : Finset GInt) (g : GInt → ℤ) (hR : RespectsAnchored T wh wv g) (hcc : HasCornerCell T)
    (hdisj : ∀ s, s ∈ cellTileOf T → s - almostV₁ (gH wh) ∈ cellTileOf T → False)
    (H2X : ∀ z, BoundaryVertex (↑(cellTileOf T) : Set GInt) z → z - almostV₁ (gH wh) ∈ T →
      tileCovers (vStringAt wv (lastPosOf (hStringAt wh 0))) z)
    (H2Y : ∀ z, BoundaryVertex ({t : GInt | t - almostV₁ (gH wh) ∈ cellTileOf T} : Set GInt) z → z ∈ T →
      tileCovers (vRevStringAt wv.reverse (almostV₁ (gH wh))) z) :
    ∃ κ : ℤ, ∀ z : GInt, z ∈ (↑T : Set GInt) → z - almostV₁ (gH wh) ∈ (↑T : Set GInt) →
      g z - g (z - almostV₁ (gH wh)) = κ := by
  obtain ⟨FA, P, M, FB, hFAodo, hFB, htsP, htsM, hPM, hFAts, hFBts, hFAR, hPR, hFBR, hMR, hWP, hWM, hCr, hlin⟩ :=
    vlin_gen wh wv hhead hlast hvh hvl hAPv T g hR
  have hFB0 : ∀ k < FB.n, ∀ x ∈ FB.dom k,
      g (x - almostV₁ (gH wh)) + (0 : GInt).1 * x.1 + (0 : GInt).2 * x.2 = FB.odo k x := by
    intro k hk x hx
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
    exact hFB k hk x hx
  have hadjP : ∀ k, k + 1 < P.n → (∃ x, x ∈ P.dom k ∧ x ∈ P.dom (k + 1)) ∨
      ∃ x, x ∈ P.dom k ∧ ∃ y, y ∈ P.dom (k + 1) ∧ unitApart x y :=
    fun k hk => adj_vStringAt wv _ P (htsP.trans hFAts) k hk
  have hadjM : ∀ k, k + 1 < M.n → (∃ x, x ∈ M.dom k ∧ x ∈ M.dom (k + 1)) ∨
      ∃ x, x ∈ M.dom k ∧ ∃ y, y ∈ M.dom (k + 1) ∧ unitApart x y :=
    fun k hk => adj_vRevStringAt wv.reverse _ M (htsM.trans hFBts) k hk
  have hcov : ∀ z, (z ∈ (↑T : Set GInt) ∧ z - almostV₁ (gH wh) ∈ (↑T : Set GInt)) →
      (∃ k < FA.n, z ∈ FA.dom k) ∧ (∃ j < FB.n, z ∈ FB.dom j) := by
    intro z hz
    have hO := common_in_strings_of_translate hcc (almostV₁ (gH wh)) hdisj
      {z | ∃ k < FA.n, z ∈ FA.dom k} {z | ∃ j < FB.n, z ∈ FB.dom j}
      (fun z' hz' hz'' => (covers_iff_dom FA _ hFAts z').2 (H2X z' hz' hz''))
      (fun z' hz' hz'' => (covers_iff_dom FB _ hFBts z').2 (H2Y z' hz' hz''))
      z (Finset.mem_coe.1 hz.1) (Finset.mem_coe.1 hz.2)
    exact ⟨hO.1, hO.2⟩
  obtain ⟨κ, hκ⟩ := PTFamily.hkappa_of_families g (almostV₁ (gH wh)) 0
    (fun z => z ∈ (↑T : Set GInt) ∧ z - almostV₁ (gH wh) ∈ (↑T : Set GInt))
    FA P M FB Orientation.vertical false true hFAodo hFB0 htsP htsM hFAR hPR hFBR hMR hWP hWM hadjP hadjM
    hCr hcov hlin
  exact ⟨κ, fun z hz1 hz2 => by simpa using hκ z ⟨hz1, hz2⟩⟩

/-! ### The horizontal interface `(T, T - v_2)` -/

/-- The horizontal instance of the stacked strings, for general words (`hlin_standard_horizontal_of` with `T(n/d)` replaced by
any `T` on which `g` respects `(w_h, w_v)`, and `(n, d)` read from the vertical word: `d = |w_v|`, `n = #_q w_v`). -/
theorem hlin_gen (wh wv : BinaryWord) (hhead : wh.head? = some Letter.q) (hlast : wh.getLast? = some Letter.p)
    (hvh : wv.head? = some Letter.p) (hvl : wv.getLast? = some Letter.q) (hAPh : IsAlmostPalindrome wh)
    (T : Finset GInt) (g : GInt → ℤ) (hR : RespectsAnchored T wh wv g) (num den : ℤ)
    (hq : ((wv.count Letter.q : ℕ) : ℤ) = num) (hlenZ : ((wv.length : ℕ) : ℤ) = den) :
    ∃ (v a : GInt) (FA P M FB : PTFamily),
      v = (-(num - den), -(num + den)) ∧ a = (-num, den) ∧
      (∀ k < FA.n, ∀ x ∈ FA.dom k, g x = FA.odo k x) ∧
      (∀ k < FB.n, ∀ x ∈ FB.dom k, g (x - v) + a.1 * x.1 + a.2 * x.2 = FB.odo k x) ∧
      P.ts = FA.ts ∧ M.ts = FB.ts ∧
      FA.ts = hStringAt wh 0 ∧ P.ts = hStringAt wh (0, 0) ∧
      M.ts = hRevStringAt wh.reverse (1, -2) ∧
      FA.Respects Orientation.horizontal false ∧ FB.Respects Orientation.horizontal true ∧
      P.Respects Orientation.horizontal false ∧ M.Respects Orientation.horizontal true ∧
      WithinCommon P ∧ WithinCommon M ∧ CrossCommon P M ∧
      P.a 0 - M.a 0 = (0, -1) ∧
      (∀ (α γ : GInt) (β δ : ℤ),
        (∀ k < P.n, ∀ x : GInt, FA.odo k x = P.odo k x + α.1 * x.1 + α.2 * x.2 + β) →
        (∀ j < M.n, ∀ x : GInt, FB.odo j x = M.odo j x + γ.1 * x.1 + γ.2 * x.2 + δ) →
        α = γ) := by
  obtain ⟨-, hA, hC, hV, -⟩ := id hR
  have hCk := hC
  obtain ⟨FA, hFAts, hFA, hFAR⟩ := hA
  obtain ⟨G, hGts, hGS, hGR⟩ := hC
  obtain ⟨v, hv⟩ : ∃ v : GInt, v = (-(num - den), -(num + den)) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : GInt, a = (-num, den) := ⟨_, rfl⟩
  obtain ⟨P, M, hPts, hMts, hPR, hMR, hWP, hWM, hCr, hPa⟩ := horizontalMoreover_proof wh hAPh hhead hlast
  obtain ⟨FB, hFB⟩ : ∃ F : PTFamily, F = (G.translate v).affineAdd a 0 := ⟨_, rfl⟩
  have hFBn : FB.n = G.n := by
    rw [hFB, PTFamily.affineAdd_n, PTFamily.translate_n]
  have hFBdom : ∀ k, k < G.n → FB.dom k = (G.dom k).map (· + v) := by
    intro k hk
    rw [hFB, PTFamily.affineAdd_dom, PTFamily.translate_dom _ _ k hk]
  have hFBodo : ∀ k, k < G.n → ∀ x : GInt,
      FB.odo k x = G.odo k (x - v) + a.1 * x.1 + a.2 * x.2 + 0 := by
    intro k hk x
    rw [hFB, PTFamily.affineAdd_odo, PTFamily.translate_odo _ _ k hk]
  have hFBts : FB.ts = hRevStringAt wh.reverse (1, -2) := by
    have hpos : lastPosOf (vRevStringAt wv.reverse 0) = (1 + num - den, num + den - 2) := by
      rw [vRev_last_top wv hvh hvl, hq, hlenZ]
    have hsum : (1 + num - den, num + den - 2) + v = (1, -2) := by
      rw [hv]
      apply Prod.ext
      · simp only [Prod.fst_add]
        ring
      · simp only [Prod.snd_add]
        ring
    have e1 : FB.ts = G.ts.map (fun p => (p.1, p.2 + v)) := by
      rw [hFB]
      rfl
    rw [e1, hGts, hpos, ← hRevStringAt_add, hsum]
  have hFBR : FB.Respects Orientation.horizontal true := by
    rw [hFB]
    exact PTFamily.affineAdd_respects _ _ _ _ _ (PTFamily.translate_respects G _ _ v hGR)
  have hFB' : ∀ k < FB.n, ∀ x ∈ FB.dom k,
      g (x - v) + a.1 * x.1 + a.2 * x.2 = FB.odo k x := by
    intro k hk x hx
    have hkG : k < G.n := by rw [← hFBn]; exact hk
    rw [hFBdom k hkG] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [hFBodo k hkG, add_sub_cancel_right, hGS k hkG y hy]
    ring
  have htsP : P.ts = FA.ts := by
    rw [hPts, hFAts]
    exact zoForwardE_eq_hStringAt _
  have htsM : M.ts = FB.ts := by
    rw [hMts, zoReversedStackedE_eq, hFBts]
  have hne : wv ≠ [] := by
    intro h
    rw [h] at hvh
    simp at hvh
  obtain ⟨k, hk⟩ : ∃ k, wv.length = k + 1 :=
    ⟨wv.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩
  have hC3 : tileAffine g (cornerTiles wh wv 0).2.2.1 - tileAffine g (cornerTiles wh wv 0).2.1 =
      ((num : ℚ) - 1, 1 - (den : ℚ)) := by
    rw [corner_third wh wv k g hhead hlast hvh hvl hk ⟨FA, hFAts, hFA, hFAR⟩ hCk hV]
    have hq' : ((wv.count Letter.q : ℕ) : ℚ) = ((num : ℤ) : ℚ) := by exact_mod_cast hq
    have hkd : ((k : ℕ) : ℚ) = ((den : ℤ) : ℚ) - 1 := by
      have : ((k : ℤ) : ℚ) + 1 = ((den : ℤ) : ℚ) := by
        rw [← hlenZ, hk]
        push_cast
        ring
      push_cast at this ⊢
      linarith
    rw [hq', hkd]
    apply Prod.ext
    · simp
    · simp
  have hPts0 : P.ts = hStringAt wh (0, 0) := by
    rw [hPts]
    exact zoForwardE_eq_hStringAt _
  have hMts0 : M.ts = hRevStringAt wh.reverse (1, -2) := by
    rw [hMts]
    exact zoReversedStackedE_eq _
  refine ⟨v, a, FA, P, M, FB, hv, ha, hFA, hFB', htsP, htsM, hFAts, hPts0, hMts0, hFAR, hFBR, hPR, hMR, hWP, hWM,
    hCr, hPa, ?_⟩
  intro α γ β δ hα hγ
  exact hlin_horizontal g wh wv num den v a hhead hlast hvh hvl (by rw [hq]) (by rw [hlenZ]) hv ha FA P M FB hFA
    hFB' hPts htsP htsM hMts hFAR hFBR hPa hC3 α γ β δ hα hγ

/-- **The constancy on the horizontal interface** `(T, T - v_2)`, `v_2 = (n - d, n + d)`: given that the cells of `T` and of
`T - v_2` are disjoint and that the boundary vertices of the overlap lie in the horizontal strings,
`g(z) - g(z + v_2) - a·z` is constant on the overlap, with `a = (-n, d) = -a_{n/d,2}`. -/
theorem horizontal_kappa_gen (wh wv : BinaryWord) (hhead : wh.head? = some Letter.q)
    (hlast : wh.getLast? = some Letter.p) (hvh : wv.head? = some Letter.p) (hvl : wv.getLast? = some Letter.q)
    (hAPh : IsAlmostPalindrome wh) (T : Finset GInt) (g : GInt → ℤ) (hR : RespectsAnchored T wh wv g)
    (hcc : HasCornerCell T) (num den : ℤ) (hq : ((wv.count Letter.q : ℕ) : ℤ) = num)
    (hlenZ : ((wv.length : ℕ) : ℤ) = den)
    (hdisj : ∀ s, s ∈ cellTileOf T → s - (-(num - den), -(num + den)) ∈ cellTileOf T → False)
    (H2X : ∀ z, BoundaryVertex (↑(cellTileOf T) : Set GInt) z → z - (-(num - den), -(num + den)) ∈ T →
      tileCovers (hStringAt wh 0) z)
    (H2Y : ∀ z, BoundaryVertex ({t : GInt | t - (-(num - den), -(num + den)) ∈ cellTileOf T} : Set GInt) z → z ∈ T →
      tileCovers (hRevStringAt wh.reverse (1, -2)) z) :
    ∃ κ : ℤ, ∀ z : GInt, z ∈ (↑T : Set GInt) → z - (-(num - den), -(num + den)) ∈ (↑T : Set GInt) →
      g z - g (z - (-(num - den), -(num + den))) - (-num * z.1 + den * z.2) = κ := by
  obtain ⟨v, a, FA, P, M, FB, hv, ha, hFAodo, hFB, htsP, htsM, hFAts, hPts, hMts, hFAR, hFBR, hPR, hMR,
    hWP, hWM, hCr, hPa, hlin⟩ := hlin_gen wh wv hhead hlast hvh hvl hAPh T g hR num den hq hlenZ
  subst hv
  subst ha
  have hFBts : FB.ts = hRevStringAt wh.reverse (1, -2) := by
    rw [← htsM]
    exact hMts
  have hcov : ∀ z, (z ∈ (↑T : Set GInt) ∧ z - (-(num - den), -(num + den)) ∈ (↑T : Set GInt)) →
      (∃ k < FA.n, z ∈ FA.dom k) ∧ (∃ j < FB.n, z ∈ FB.dom j) := by
    intro z hz
    have hO := common_in_strings_of_translate hcc (-(num - den), -(num + den)) hdisj
      {z | ∃ k < FA.n, z ∈ FA.dom k} {z | ∃ j < FB.n, z ∈ FB.dom j}
      (fun z' hz' hz'' => (covers_iff_dom FA _ hFAts z').2 (H2X z' hz' hz''))
      (fun z' hz' hz'' => (covers_iff_dom FB _ hFBts z').2 (H2Y z' hz' hz''))
      z (Finset.mem_coe.1 hz.1) (Finset.mem_coe.1 hz.2)
    exact ⟨hO.1, hO.2⟩
  have hadjP : ∀ k, k + 1 < P.n → (∃ x, x ∈ P.dom k ∧ x ∈ P.dom (k + 1)) ∨
      ∃ x, x ∈ P.dom k ∧ ∃ y, y ∈ P.dom (k + 1) ∧ unitApart x y :=
    fun k hk => adj_hStringAt wh (0, 0) P hPts k hk
  have hadjM : ∀ k, k + 1 < M.n → (∃ x, x ∈ M.dom k ∧ x ∈ M.dom (k + 1)) ∨
      ∃ x, x ∈ M.dom k ∧ ∃ y, y ∈ M.dom (k + 1) ∧ unitApart x y :=
    fun k hk => adj_hRevStringAt wh.reverse (1, -2) M hMts k hk
  obtain ⟨κ, hκ⟩ := PTFamily.hkappa_of_families g (-(num - den), -(num + den)) (-num, den)
    (fun z => z ∈ (↑T : Set GInt) ∧ z - (-(num - den), -(num + den)) ∈ (↑T : Set GInt))
    FA P M FB Orientation.horizontal false true hFAodo hFB htsP htsM hFAR hPR hFBR hMR hWP hWM hadjP hadjM
    hCr hcov hlin
  exact ⟨κ, fun z hz1 hz2 => hκ z ⟨hz1, hz2⟩⟩

/-! ### The covering of the overlaps by the strings

The common points of `T` and a translate lie on one side of the boundary walk of `T` (`OverlapSides`, for any cell tile with
an admissible boundary word), and each side is covered by a string: the bottom by the forward horizontal string, the top by
the reversed one, the right side by the forward vertical string and the left side by the reversed one. -/

open FLatticePaper.Tiles.OverlapSides (corner_of_hcc mem_of_boundaryVertex mem_sub_of_boundaryVertex mem_walk_of_sub)

theorem lastPos_vString (wv : BinaryWord) (c : GInt) (hne : wv ≠ []) :
    lastPosOf (vStringAt wv c) = c + (wv.tail.map vOffset).sum := by
  unfold lastPosOf vStringAt
  refine PseudoSquareWords.lastPos_zip_scanl _ _ _ ?_
  cases wv with
  | nil => exact absurd rfl hne
  | cons l ls => simp

theorem sum_eq_almostV2 (w : F2Word) : F2Word.sum w = almostV₂ w + (1, 0) := by
  unfold almostV₂ gOne
  abel

/-- The centre identity: the last tile of the forward vertical string, shifted by `1 + i`, is the opposite corner
`Σ G(w_h) + Σ G(w_v)` of the boundary walk. -/
theorem centre_gen (wh wv : BinaryWord) (hl : wh.getLast? = some Letter.p) (hvh : wv.head? = some Letter.p)
    (hvl : wv.getLast? = some Letter.q) :
    lastPosOf (vStringAt wv (lastPosOf (hStringAt wh 0))) + ReflectedCover.shR Letter.q =
      F2Word.sum (gH wh) + F2Word.sum (gV wv) := by
  have h2 := PseudoSquareWords.almostV2_gV wv hvh hvl
  rw [sum_eq_almostV2 (gV wv), h2]
  obtain ⟨t, rfl⟩ : ∃ t, wv = Letter.p :: t := by
    cases wv with
    | nil => simp at hvh
    | cons l ls => simp at hvh; exact ⟨ls, by rw [hvh]⟩
  rw [lastPos_vString _ _ (by simp), PseudoSquareWords.lastPos_hString wh hl, List.tail_cons,
    PseudoSquareWords.sum_vOffset]
  have hcp := PseudoSquareWords.count_pq t
  unfold almostV₁ gI ReflectedCover.shR
  simp only [List.count_cons, List.length_cons]
  ext <;> simp <;> omega

/-- The right side of the boundary walk is covered by the forward vertical string. -/
theorem right_covered (wh wv : BinaryWord) (hl : wh.getLast? = some Letter.p) (hvh : wv.head? = some Letter.p)
    (hvl : wv.getLast? = some Letter.q) :
    ∀ z ∈ F2Word.walk (F2Word.sum (gH wh)) (gV wv), tileCovers (vStringAt wv (lastPosOf (hStringAt wh 0))) z := by
  intro z hz
  have hd : (flipW wv).head? = some Letter.q := by
    cases wv with
    | nil => simp at hvh
    | cons l ls => simp at hvh; rw [hvh]; rfl
  have hl' : (flipW wv).getLast? = some Letter.p := PseudoSquareWords.getLast_flip wv hvl
  have hlp : lastPosOf (hStringAt wh 0) = F2Word.sum (gH wh) - ((1 : ℤ), (0 : ℤ)) := by
    rw [PseudoSquareWords.lastPos_hString wh hl]
    unfold almostV₁ gI
    ext <;> simp [sub_eq_add_neg]
  unfold gV at hz
  rw [VerticalCover.gH_mulI] at hz
  rw [← flipW_flipW wv, hlp]
  have hz' : z ∈ F2Word.walk ((F2Word.sum (gH wh) - ((1 : ℤ), (0 : ℤ))) + ((1 : ℤ), (0 : ℤ)))
      (VerticalCover.chainMV (tileSeqAux none (flipW wv)) ++ [Unit4.i]) := by
    rw [sub_add_cancel]
    exact hz
  exact VerticalCover.core_cover _ hd hl' _ z hz'

/-- `H2X` on the horizontal interface: a boundary vertex of the cells of `T` that lies in `T - v_2` lies on the bottom side
and is covered by the forward horizontal string. -/
theorem H2X_h (T : Finset GInt) (wh wv : BinaryWord)
    (hB : IsBoundaryWordAt (cellTileOf T) (0, 0) (boundaryWordOf (gH wh) (gV wv)))
    (hA1 : Admissible (gH wh)) (hA2 : Admissible ((gV wv).map Unit4.mulNegI)) (hcc : HasCornerCell T)
    (hl : wh.getLast? = some Letter.p) :
    ∀ z, BoundaryVertex (↑(cellTileOf T) : Set GInt) z → z - (-almostV₂ (gV wv)) ∈ T →
      tileCovers (hStringAt wh 0) z := by
  intro z hz hzv
  have hw := OverlapSides.bottom_of_overlap hB hA1 hA2 z (corner_of_hcc hcc (mem_of_boundaryVertex hz))
    (corner_of_hcc hcc hzv)
  exact (StringCover.covers_iff_stringSites wh z).2 (HBottom.gH_walk_mem wh hl z hw)

/-- `H2Y` on the horizontal interface: a boundary vertex of the cells of `T - v_2` that lies in `T` is the translate of a
point of the top side and is covered by the reversed horizontal string. -/
theorem H2Y_h (T : Finset GInt) (wh wv : BinaryWord)
    (hB : IsBoundaryWordAt (cellTileOf T) (0, 0) (boundaryWordOf (gH wh) (gV wv)))
    (hA1 : Admissible (gH wh)) (hA2 : Admissible ((gV wv).map Unit4.mulNegI)) (hcc : HasCornerCell T)
    (hl : wh.getLast? = some Letter.p) :
    ∀ z, BoundaryVertex ({t : GInt | t - (-almostV₂ (gV wv)) ∈ cellTileOf T} : Set GInt) z → z ∈ T →
      tileCovers (hRevStringAt wh.reverse (1, -2)) z := by
  intro z hz hzP
  have hz' := mem_sub_of_boundaryVertex hz
  have hb := OverlapSides.top_of_overlap hB hA1 hA2 (z - (-almostV₂ (gV wv))) (corner_of_hcc hcc hz')
    (corner_of_hcc hcc (by rwa [sub_add_cancel]))
  have hcov := (StringCover.covers_iff_stringSites wh _).2 (HBottom.gH_walk_mem wh hl _ hb)
  have hc := ReflectedCover.cover_reflect wh Letter.p none (1, -2) _ hl hcov
  have key : ((1 : ℤ), (-2 : ℤ)) + lastPosOf (hStringAt wh 0) + ReflectedCover.shR Letter.p -
      (F2Word.sum (gH wh) + F2Word.sum (gV wv) - (z - (-almostV₂ (gV wv)))) = z := by
    rw [PseudoSquareWords.lastPos_hString wh hl, sum_eq_almostV2 (gV wv)]
    unfold almostV₁ gI ReflectedCover.shR
    ext <;> simp
    all_goals ring
  rw [← key]
  exact hc

/-- `H2X` on the vertical interface: a boundary vertex of the cells of `T` that lies in `T + v_1` lies on the right side and is
covered by the forward vertical string. -/
theorem H2X_v (T : Finset GInt) (wh wv : BinaryWord)
    (hB : IsBoundaryWordAt (cellTileOf T) (0, 0) (boundaryWordOf (gH wh) (gV wv)))
    (hA1 : Admissible (gH wh)) (hA2 : Admissible ((gV wv).map Unit4.mulNegI)) (hcc : HasCornerCell T)
    (hl : wh.getLast? = some Letter.p) (hvh : wv.head? = some Letter.p) (hvl : wv.getLast? = some Letter.q) :
    ∀ z, BoundaryVertex (↑(cellTileOf T) : Set GInt) z → z - almostV₁ (gH wh) ∈ T →
      tileCovers (vStringAt wv (lastPosOf (hStringAt wh 0))) z := by
  intro z hz hzv
  exact right_covered wh wv hl hvh hvl z (mem_walk_of_sub _ z _ (OverlapSides.right_of_overlap hB hA1 hA2 z
    (corner_of_hcc hcc (mem_of_boundaryVertex hz)) (corner_of_hcc hcc hzv)))

/-- `H2Y` on the vertical interface: a boundary vertex of the cells of `T + v_1` that lies in `T` is the translate of a point
of the left side and is covered by the reversed vertical string. -/
theorem H2Y_v (T : Finset GInt) (wh wv : BinaryWord)
    (hB : IsBoundaryWordAt (cellTileOf T) (0, 0) (boundaryWordOf (gH wh) (gV wv)))
    (hA1 : Admissible (gH wh)) (hA2 : Admissible ((gV wv).map Unit4.mulNegI)) (hcc : HasCornerCell T)
    (hl : wh.getLast? = some Letter.p) (hvh : wv.head? = some Letter.p) (hvl : wv.getLast? = some Letter.q) :
    ∀ z, BoundaryVertex ({t : GInt | t - almostV₁ (gH wh) ∈ cellTileOf T} : Set GInt) z → z ∈ T →
      tileCovers (vRevStringAt wv.reverse (almostV₁ (gH wh))) z := by
  intro z hz hzP
  have hz' : z - almostV₁ (gH wh) ∈ T := mem_sub_of_boundaryVertex hz
  have hu := OverlapSides.left_of_overlap hB hA1 hA2 (z - almostV₁ (gH wh)) (corner_of_hcc hcc hz')
    (corner_of_hcc hcc (by rwa [sub_add_cancel]))
  have hp : F2Word.sum (gH wh) + (F2Word.sum (gV wv) - (z - almostV₁ (gH wh))) ∈
      F2Word.walk (F2Word.sum (gH wh)) (gV wv) := by
    rw [WalkDecomp.walk_translate]
    exact List.mem_map.2 ⟨_, hu, rfl⟩
  have hcov := right_covered wh wv hl hvh hvl _ hp
  have hR := VerticalReflect.vert_cover_reflect wv Letter.q _ (almostV₁ (gH wh)) _ hvl hcov
  have key : almostV₁ (gH wh) + lastPosOf (vStringAt wv (lastPosOf (hStringAt wh 0))) + ReflectedCover.shR Letter.q -
      (F2Word.sum (gH wh) + (F2Word.sum (gV wv) - (z - almostV₁ (gH wh)))) = z := by
    rw [show almostV₁ (gH wh) + lastPosOf (vStringAt wv (lastPosOf (hStringAt wh 0))) + ReflectedCover.shR Letter.q -
        (F2Word.sum (gH wh) + (F2Word.sum (gV wv) - (z - almostV₁ (gH wh)))) =
        almostV₁ (gH wh) + (lastPosOf (vStringAt wv (lastPosOf (hStringAt wh 0))) + ReflectedCover.shR Letter.q) -
        (F2Word.sum (gH wh) + (F2Word.sum (gV wv) - (z - almostV₁ (gH wh)))) by abel, centre_gen wh wv hl hvh hvl]
    abel
  rw [key] at hR
  exact hR

end FLatticePaper.Tiles.PseudoSquareExtension
