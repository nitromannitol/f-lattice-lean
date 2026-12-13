import FLatticePaper.Tiles.LOppAltZeroTwoEvenProjection

/-! # Horizontal tests for the adjacent even donor

The horizontal probes of the parent and the shifted odd band can be
compared using the unit determinant and the parity of the even parent.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoHorizontal

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedCellsBands CorrectedHeadHeights SiteStrings
open LOppAltZeroTwoEvenProjection LOppAltZeroTwoShiftedBand LOppAltZeroTwoAdjacentPlain
open LOppAltZeroTwoSecondSupport

set_option maxHeartbeats 400000 in
/-- The horizontal probes of adjacent axes have the same determinant
against the even axis, including at its one-third threshold. -/
theorem probe_determinant_eq (a b c d : ℤ) (odd : Bool)
    (ha : 5 ≤ a) (hc : 3 ≤ c) (hpar : (c + d) % 2 = 0)
    (hlo : -2 ≤ a * d - b * c) (hhi : a * d - b * c ≤ 2)
    (_hne : a * d - b * c ≠ 0) :
    cross (c, d) (probe (a, b) odd) = cross (c, d) (probe (c, d) odd) := by
  by_cases heq : c = 3 * d
  · cases ho : odd <;> by_cases hA : 3 * b ≤ a <;>
      simp [probe, hA, heq, cross]
    all_goals ring
  have heven : (c - 3 * d) % 2 = 0 := by omega
  have hgap : c - 3 * d ≠ 0 := by omega
  have haxis : a ≠ 3 * b := by
    intro hA
    have hsign : c - 3 * d ≤ -2 ∨ 2 ≤ c - 3 * d := by omega
    rcases hsign with hsign | hsign
    · have hmul := mul_nonneg (show 0 ≤ 3 * d - c - 2 by omega) (show 0 ≤ a by omega)
      nlinarith
    · have hmul := mul_nonneg (show 0 ≤ c - 3 * d - 2 by omega) (show 0 ≤ a by omega)
      nlinarith
  cases ho : odd
  · by_cases hA : 3 * b ≤ a
    · by_cases hC : 3 * d ≤ c
      · simp [probe, hA, hC]
      · have h₁ := mul_nonneg (show 0 ≤ 3 * d - c - 2 by omega) (show 0 ≤ a by omega)
        have h₂ := mul_nonneg (show 0 ≤ a - 3 * b - 1 by omega) (show 0 ≤ c by omega)
        nlinarith
    · by_cases hC : 3 * d ≤ c
      · have h₁ := mul_nonneg (show 0 ≤ c - 3 * d - 2 by omega) (show 0 ≤ a by omega)
        have h₂ := mul_nonneg (show 0 ≤ 3 * b - a - 1 by omega) (show 0 ≤ c by omega)
        nlinarith
      · simp [probe, hA, hC]
  · simp [probe]

/-- Adding a horizontal probe makes the coordinate sum even. -/
theorem probe_add_even (a s : Site) :
    ((s + probe a (oddSite s)).1 + (s + probe a (oddSite s)).2) % 2 = 0 := by
  cases ho : oddSite s
  · have hs : (s.1 + s.2) % 2 = 0 := by
      simp only [oddSite, decide_eq_false_iff_not] at ho
      omega
    by_cases h : 3 * a.2 ≤ a.1 <;>
      simp [probe, h, Prod.fst_add, Prod.snd_add] <;> omega
  · have hs : (s.1 + s.2) % 2 = 1 := by
      simp only [oddSite, decide_eq_true_eq] at ho
      exact ho
    (simp [probe, Prod.fst_add, Prod.snd_add]; omega)

/-- The first coordinate of any horizontal probe is between `-2` and `1`. -/
theorem probe_first_bounds (a : Site) (odd : Bool) :
    -2 ≤ (probe a odd).1 ∧ (probe a odd).1 ≤ 1 := by
  cases ho : odd <;> by_cases h : 3 * a.2 ≤ a.1 <;>
    simp [probe, h]

/-- An even parent in a unit-determinant pair has odd numerator and
denominator. -/
theorem even_parent_odd_coordinates (m N l k : ℤ) (odd : Bool)
    (hpar : (k + l) % 2 = 0)
    (hdet : l * N - k * m = if odd then 1 else -1) :
    l % 2 = 1 ∧ k % 2 = 1 := by
  have hl : l % 2 = 1 := by
    by_contra h
    have hl₀ : l % 2 = 0 := by omega
    have hk₀ : k % 2 = 0 := by omega
    have hmod : (l * N - k * m) % 2 = 0 := by
      simp only [Int.sub_emod, Int.mul_emod, hl₀, hk₀, zero_mul, sub_zero, Int.zero_emod]
    cases ho : odd <;> simp [ho] at hdet <;> rw [hdet] at hmod <;> norm_num at hmod
  exact ⟨hl, by omega⟩

/-- If both coordinates of the even axis are odd, its determinant against
a site of even coordinate sum is even. -/
theorem cross_even_of_even_site (l k : ℤ) (p : Site)
    (hl : l % 2 = 1) (hk : k % 2 = 1) (hp : (p.1 + p.2) % 2 = 0) :
    cross (l, k) p % 2 = 0 := by
  have h₁ : (l * p.2) % 2 = p.2 % 2 := by rw [Int.mul_emod, hl, one_mul, Int.emod_emod]
  have h₂ : (k * p.1) % 2 = p.1 % 2 := by rw [Int.mul_emod, hk, one_mul, Int.emod_emod]
  change (l * p.2 - k * p.1) % 2 = 0
  rw [Int.sub_emod, h₁, h₂]
  omega

/-- A determinant with even parity and margin strictly greater than minus
twice a positive scale is nonnegative. -/
theorem nonnegative_of_even_projection (scale factor value error : ℤ)
    (hs : 0 < scale) (hf : 0 ≤ factor) (he : -2 * scale < error)
    (hproj : factor ≤ scale * value - error) (hpar : value % 2 = 0) :
    0 ≤ value := by
  by_contra h
  have hvalue : value ≤ -2 := by omega
  have hmul := mul_le_mul_of_nonneg_left hvalue (show 0 ≤ scale by omega)
  nlinarith

private theorem oddSite_add_even (x y : Site) (hy : (y.1 + y.2) % 2 = 0) :
    oddSite (x + y) = oddSite x := by
  simp only [oddSite, Prod.fst_add, Prod.snd_add]
  have h : (x.1 + y.1 + (x.2 + y.2)) % 2 = (x.1 + x.2) % 2 := by omega
  simp only [h]

set_option maxHeartbeats 400000 in
/-- The two horizontal determinant tests and the projected transverse
interval give membership of both first-period points in the even band. -/
theorem even_band_pair_of_tests (l k : ℤ) (s : Site)
    (hpar : (l + k) % 2 = 0)
    (hM : 0 ≤ cross (l, k) (k - l, k + l))
    (hlo : 0 ≤ cross (l, k) (s + probe (l, k) (oddSite s)))
    (hhi : 0 ≤ cross (l, k)
      ((k - l, k + l) + ((1, -1) : Site) + probe (l, k) (oddSite s) - s))
    (htrans : transverseAllowance l k (oddSite s) ≤ cross s (k - l, k + l) ∧
      cross s (k - l, k + l) ≤ 2 * k - transverseAllowance l k (oddSite s)) :
    Band (l, k) (k - l, k + l) 0 0 s ∧
      Band (l, k) (k - l, k + l) 0 0 (s + (l, k)) := by
  let U : Site := (l, k)
  let V : Site := (k - l, k + l)
  let r := probe U (oddSite s)
  have hsU : oddSite (s + U) = oddSite s := by
    apply oddSite_add_even
    simpa [U, add_comm] using hpar
  have hQ : cross U (s + U) = cross U s := by (simp [cross]; ring)
  have hL : cross (s + U) V = cross s V + cross U V := by (simp [cross]; ring)
  have hQL : (allowances U V (oddSite s)).1 ≤ cross U s := by
    change -cross U r ≤ cross U s
    have e : cross U (s + r) = cross U s + cross U r := by (simp [cross]; ring)
    change 0 ≤ cross U (s + r) at hlo
    linarith
  have hQU : cross U s ≤ (allowances U V (oddSite s)).2.1 := by
    change cross U s ≤ cross U (V + ((1, -1) : Site) + r)
    have e : cross U (V + ((1, -1) : Site) + r - s) =
        cross U (V + ((1, -1) : Site) + r) - cross U s := by (simp [cross]; ring)
    change 0 ≤ cross U (V + ((1, -1) : Site) + r - s) at hhi
    linarith
  have hT := transverse_allowances U l k (oddSite s)
  change (allowances U V (oddSite s)).2.2.1 = transverseAllowance l k (oddSite s) ∧
    (allowances U V (oddSite s)).2.2.2 =
      cross U V + 2 * k - transverseAllowance l k (oddSite s) at hT
  change 0 ≤ cross U V at hM
  change transverseAllowance l k (oddSite s) ≤ cross s V ∧
    cross s V ≤ 2 * k - transverseAllowance l k (oddSite s) at htrans
  change Band U V 0 0 s ∧ Band U V 0 0 (s + U)
  constructor
  · unfold Band
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine ⟨hQL, hQU, ?_, ?_⟩
    · rw [hT.1]; exact htrans.1
    · rw [hT.2]; linarith [htrans.2]
  · unfold Band
    simp only [Nat.cast_zero, zero_mul, add_zero, hsU, hQ, hL]
    refine ⟨hQL, hQU, ?_, ?_⟩
    · rw [hT.1]; linarith [htrans.1]
    · rw [hT.2]; linarith [htrans.2]

/-- Doubling an axis does not change its horizontal probe. -/
theorem probe_double (m N : ℤ) (odd : Bool) :
    probe (2 * m, 2 * N) odd = probe (m, N) odd := by
  cases ho : odd
  · by_cases h : 3 * N ≤ m
    · have h' : 3 * (2 * N) ≤ 2 * m := by omega
      simp [probe, h, h']
    · have h' : ¬ 3 * (2 * N) ≤ 2 * m := by omega
      simp [probe, h, h']
  · simp [probe]

set_option maxHeartbeats 400000 in
/-- The two odd-band tests project to both horizontal tests for the
adjacent even-parent band. -/
theorem projected_even_horizontal (m N l k : ℤ) (odd : Bool) (s : Site)
    (hm : l + 2 ≤ m) (hl : 3 ≤ l) (hk : 1 ≤ k) (_hkl : k < l)
    (hNk : k + 1 ≤ N) (hNm : N < m) (hpar : (k + l) % 2 = 0)
    (hdet : l * N - k * m = if odd then 1 else -1)
    (hbox₁ : k - l + 1 ≤ s.1) (hbox₂ : s.1 ≤ m - l - N + k) :
    let A : Site := (2 * m, 2 * N)
    let B : Site := (N - m, N + m)
    let U : Site := (l, k)
    let V : Site := (k - l, k + l)
    let W := A - U
    let Y : Site := (N - k - (m - l), N - k + (m - l))
    Band A B 0 0 (s + Y) → Band W B 0 0 (if odd then s else s + W) →
      0 ≤ cross U (s + probe U (oddSite s)) ∧
      0 ≤ cross U (V + ((1, -1) : Site) + probe U (oddSite s) - s) := by
  dsimp only
  let A : Site := (2 * m, 2 * N)
  let B : Site := (N - m, N + m)
  let U : Site := (l, k)
  let V : Site := (k - l, k + l)
  let W := A - U
  let Y : Site := (N - k - (m - l), N - k + (m - l))
  let P : Site := (m, N)
  let rU := probe U (oddSite s)
  let rW := probe W (oddSite s)
  let rP := probe P (oddSite s)
  let z := V + ((1, -1) : Site) + rP - s
  intro hy hw
  obtain ⟨hlodd, hkodd⟩ := even_parent_odd_coordinates m N l k odd hpar hdet
  have hY : (Y.1 + Y.2) % 2 = 0 := by simp [Y]; omega
  have hW : (W.1 + W.2) % 2 = 0 := by simp [W, A, U]; omega
  have hpY := oddSite_add_even s Y hY
  have hpW := oddSite_add_even s W hW
  have hcrossW : cross W (s + W) = cross W s := by (simp [cross]; ring)
  have hWlower : -cross W rW ≤ cross W s := by
    cases ho : odd
    · simp only [ho, Bool.false_eq_true, if_false] at hw
      obtain ⟨h, _, _, _⟩ := hw
      change -cross W (probe W (oddSite (s + W))) ≤ cross W (s + W) at h
      rw [hpW, hcrossW] at h
      exact h
    · simp only [ho, if_true] at hw
      obtain ⟨h, _, _, _⟩ := hw
      exact h
  have hWtest : 0 ≤ cross W (s + rW) := by
    have e : cross W (s + rW) = cross W s + cross W rW := by (simp [cross]; ring)
    linarith
  have hdetW : (2 * m - l) * k - (2 * N - k) * l =
      -2 * (if odd then (1 : ℤ) else -1) := by rw [← hdet]; ring
  have hdetP : m * k - N * l = -(if odd then (1 : ℤ) else -1) := by rw [← hdet]; ring
  have hRW : cross U rW = cross U rU := by
    have h := probe_determinant_eq (2 * m - l) (2 * N - k) l k (oddSite s)
      (by omega) hl (by omega) (by cases odd <;> simp at hdetW ⊢ <;> nlinarith [hdetW])
      (by cases odd <;> simp at hdetW ⊢ <;> nlinarith [hdetW])
      (by cases odd <;> simp at hdetW ⊢ <;> nlinarith [hdetW])
    simpa [U, W, A, rW, rU] using h
  have hRP : cross U rP = cross U rU := by
    have h := probe_determinant_eq m N l k (oddSite s)
      (by omega) hl (by omega) (by cases odd <;> simp at hdetP ⊢ <;> nlinarith [hdetP])
      (by cases odd <;> simp at hdetP ⊢ <;> nlinarith [hdetP])
      (by cases odd <;> simp at hdetP ⊢ <;> nlinarith [hdetP])
    simpa [U, P, rP, rU] using h
  have hRWbox := probe_first_bounds W (oddSite s)
  change -2 ≤ rW.1 ∧ rW.1 ≤ 1 at hRWbox
  have hWerror : -2 * (2 * m - l) <
      2 * (if odd then (1 : ℤ) else -1) * (s + rW).1 := by
    simp only [Prod.fst_add]
    cases ho : odd <;> simp <;> omega
  have hWprojection : (2 * m - l) * cross U (s + rW) =
      l * cross W (s + rW) +
        2 * (if odd then (1 : ℤ) else -1) * (s + rW).1 := by
    rw [← hdet]
    (simp [cross, U, W, A]; ring)
  have hWeven : cross U (s + rW) % 2 = 0 := by
    apply cross_even_of_even_site l k (s + rW) hlodd hkodd
    exact probe_add_even W s
  have hWfactor : 0 ≤ l * cross W (s + rW) := mul_nonneg (by omega) hWtest
  have hWnonneg : 0 ≤ cross U (s + rW) := by
    apply nonnegative_of_even_projection (2 * m - l) (l * cross W (s + rW)) _
      (2 * (if odd then (1 : ℤ) else -1) * (s + rW).1) (by omega) hWfactor hWerror
    · linarith [hWprojection]
    · exact hWeven
  have hlo : 0 ≤ cross U (s + rU) := by
    have e : cross U (s + rW) = cross U (s + rU) := by
      simp only [cross, Prod.fst_add, Prod.snd_add] at hRW ⊢
      linear_combination hRW
    rwa [e] at hWnonneg
  have hPtest : 0 ≤ cross P z := by
    obtain ⟨_, h, _, _⟩ := hy
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    change cross A (s + Y) ≤ cross A (B + ((1, -1) : Site) + probe A (oddSite (s + Y))) at h
    rw [hpY] at h
    have hp : probe A (oddSite s) = rP := by
      simpa [A, P, rP] using probe_double m N (oddSite s)
    rw [hp] at h
    have e : cross A (B + ((1, -1) : Site) + rP) - cross A (s + Y) =
        2 * cross P z := by (simp [cross, A, B, Y, P, V, z]; ring)
    linarith only [h, e]
  have hRPbox := probe_first_bounds P (oddSite s)
  change -2 ≤ rP.1 ∧ rP.1 ≤ 1 at hRPbox
  have hPerror : -2 * m < (if odd then (1 : ℤ) else -1) * z.1 := by
    change -2 * m < (if odd then (1 : ℤ) else -1) * (k - l + 1 + rP.1 - s.1)
    cases ho : odd <;> simp <;> omega
  have hPprojection : m * cross U z = l * cross P z +
      (if odd then (1 : ℤ) else -1) * z.1 := by
    rw [← hdet]
    (simp [cross, U, P]; ring)
  have hZpar : (z.1 + z.2) % 2 = 0 := by
    have h := probe_add_even P s
    change ((s + rP).1 + (s + rP).2) % 2 = 0 at h
    simp only [z, V, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h ⊢
    omega
  have hPeven : cross U z % 2 = 0 := cross_even_of_even_site l k z hlodd hkodd hZpar
  have hPfactor : 0 ≤ l * cross P z := mul_nonneg (by omega) hPtest
  have hPnonneg : 0 ≤ cross U z := by
    apply nonnegative_of_even_projection m (l * cross P z) _
      ((if odd then (1 : ℤ) else -1) * z.1) (by omega) hPfactor hPerror
    · linarith [hPprojection]
    · exact hPeven
  have hhi : 0 ≤ cross U (V + ((1, -1) : Site) + rU - s) := by
    have e : cross U z = cross U (V + ((1, -1) : Site) + rU - s) := by
      simp only [z, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hRP ⊢
      linear_combination hRP
    rwa [e] at hPnonneg
  exact ⟨hlo, hhi⟩

set_option maxHeartbeats 400000 in
/-- The shifted odd overlap is contained in both even-parent bands. -/
theorem projected_even_band_pair (m N l k : ℤ) (odd : Bool) (s : Site)
    (hm : l + 2 ≤ m) (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    (hNk : k + 1 ≤ N) (hNm : N < m) (hpar : (k + l) % 2 = 0)
    (hdet : l * N - k * m = if odd then 1 else -1)
    (hbox₁ : k - l + 1 ≤ s.1) (hbox₂ : s.1 ≤ m - l - N + k)
    (hbox₃ : 1 - 2 * l ≤ s.1 - s.2) (hbox₄ : s.1 - s.2 ≤ 2 * (m - l)) :
    let A : Site := (2 * m, 2 * N)
    let B : Site := (N - m, N + m)
    let U : Site := (l, k)
    let W := A - U
    let Y : Site := (N - k - (m - l), N - k + (m - l))
    Band A B 0 0 (s + Y) → Band A B 0 0 (s + Y + A) →
      Band W B 0 0 (if odd then s else s + W) →
      Band U (k - l, k + l) 0 0 s ∧ Band U (k - l, k + l) 0 0 (s + U) := by
  dsimp only
  intro hy hyA hw
  have ht := projected_even_transverse m N l k odd s (by omega) hl (by omega) hpar hdet
    hbox₃ hbox₄ hy hyA hw
  have hh := projected_even_horizontal m N l k odd s hm hl hk hkl hNk hNm hpar hdet
    hbox₁ hbox₂ hy hw
  have hM : 0 ≤ cross (l, k) (k - l, k + l) := by
    have h₁ := mul_nonneg (show 0 ≤ l - k by omega) (show 0 ≤ l + k by omega)
    have h₂ := mul_nonneg (show 0 ≤ l by omega) (show 0 ≤ k by omega)
    simp only [cross]
    nlinarith
  exact even_band_pair_of_tests l k s (by omega) hM hh.1 hh.2 ht

set_option maxHeartbeats 400000 in
/-- The shifted overlap belongs to the selected even register at both
ends of its first period. -/
theorem shifted_overlap_even_register (v q : Word) (hv : ¬ IsBase v)
    (hq : (regsAt v).2 = some q) (x : Site) (hx : x ∈ altOddT v) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let U := vQ1 v
    let Y := vP2 v
    let x₀ := x - (Y + if W1Odd v then -U else U)
    let s := if W1Odd v then x₀ else x₀ - (A - U)
    x + (if W1Odd v then A + U else -A) ∈ oddTile v →
      s ∈ evenTile q ∧ s + U ∈ evenTile q := by
  dsimp only
  let u := v ++ [Digit.two]
  let A := vP1 u
  let B := vP2 u
  let U := vQ1 v
  let V := vQ2 v
  let Y := vP2 v
  let x₀ := x - (Y + if W1Odd v then -U else U)
  let s := if W1Odd v then x₀ else x₀ - (A - U)
  let m := ((parentsAt v).current .odd).den
  let N := ((parentsAt v).current .odd).num
  let l := (parentsAt v).even.den
  let k := (parentsAt v).even.num
  intro ht
  have hs := shifted_period_support v hv x hx ht
  have hbox := shifted_overlap_box v hv x hx ht
  have hproper := SiteScope.proper_of_not_base v hv
  have hpar := (parentsAt_valid v).even_parity
  change (k + l) % 2 = 0 at hpar
  have hm : m = (parentsAt v).odd.den + l := by
    simp [m, l, Parents.current, Parents.combine]
  have hN : N = (parentsAt v).odd.num + k := by
    simp [N, k, Parents.current, Parents.combine]
  have hk : 1 ≤ k := by have h := hproper.2.2.1; omega
  have hkl : k < l := hproper.2.2.2
  have hl : 3 ≤ l := by omega
  have hml : l + 2 ≤ m := by rw [hm]; omega
  have hNk : k + 1 ≤ N := by rw [hN]; omega
  have hNm : N < m := by rw [hm, hN]; omega
  have hsign := AltParentSharedSites.phase_at v
  have hdet : l * N - k * m = if W1Odd v then 1 else -1 := by
    dsimp [l, k, N, m, Parents.current, Parents.combine, Fraction.det] at hsign ⊢
    cases ho : W1Odd v <;> simp [ho] at hsign ⊢ <;> nlinarith [hsign]
  have hA : A = (2 * m, 2 * N) := by
    ext <;> simp [A, u, m, N, vP1, parentsAt_append_singleton, Parents.step, texV1Odd]
  have hB : B = (N - m, N + m) := by
    ext <;> simp [B, u, m, N, vP2, parentsAt_append_singleton, Parents.step, texV2]
  have hU : U = (l, k) := by ext <;> simp [U, l, k, vQ1, texV1Even]
  have hV : V = (k - l, k + l) := by ext <;> simp [V, l, k, vQ2, texV2]
  have hY : Y = (N - k - (m - l), N - k + (m - l)) := by
    rw [hm, hN]
    ext <;> simp [Y, vP2, texV2]
  have hy : Band A B 0 0 (s + Y) := by
    have h := (odd_band v (s + Y)).1 hs.2.1
    simpa [A, B, u, vP1, vP2, SiteInduction.curO,
      parentsAt_append_singleton, Parents.step, texV1Odd, texV2] using h
  have hyA : Band A B 0 0 (s + Y + A) := by
    have h := (odd_band v (s + Y + A)).1 hs.2.2
    simpa [A, B, u, vP1, vP2, SiteInduction.curO,
      parentsAt_append_singleton, Parents.step, texV1Odd, texV2] using h
  have he : (if W1Odd v then s else s + (A - U)) = x₀ := by
    cases ho : W1Odd v <;> simp [s, ho]
  have hw : Band (A - U) B 0 0 (if W1Odd v then s else s + (A - U)) := by
    rw [he]
    exact hs.1
  have hbox₂ : s.1 ≤ m - l - N + k := by
    have h := hbox.2.1
    change s.1 ≤ (parentsAt v).odd.den - (parentsAt v).odd.num at h
    rw [hm, hN]
    omega
  have hbox₄ : s.1 - s.2 ≤ 2 * (m - l) := by rw [hm]; simpa using hbox.2.2.2
  have h := projected_even_band_pair m N l k (W1Odd v) s hml hl hk hkl hNk hNm hpar hdet
    hbox.1 hbox₂ hbox.2.2.1 hbox₄
  rw [← hA, ← hB, ← hU, ← hV, ← hY] at h
  have hbands := h hy hyA hw
  have hparent := (JointRot.parents_of_regs v).2 q hq
  have heU : texV1Even (SiteInduction.curE q) = U := by
    change texV1Even ((parentsAt q).current .even) = vQ1 v
    rw [hparent]
    rfl
  have heV : texV2 (SiteInduction.curE q) = V := by
    change texV2 ((parentsAt q).current .even) = vQ2 v
    rw [hparent]
    rfl
  exact ⟨(even_band q s).2 (by simpa [heU, heV] using hbands.1),
    (even_band q (s + U)).2 (by simpa [heU, heV] using hbands.2)⟩

/-- Both adjacent plain donor coordinates of the actual added-head and
second-entry overlap belong to the selected even register. -/
theorem second_entry_plain_support (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v)
    (hq : (regsAt v).2 = some q) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
    ∀ z ∈ H.placed, z - C ∈ P₂.placed →
      let t := z - (C + q0Off u .p1DMinus)
      let r := signedPoint v t - plainOffset v
      r ∈ (f q).tEven.dom ∧
        (if W1Odd v then r + vQ1 v else r - vQ1 v) ∈ (f q).tEven.dom := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let H := head D f u true true 1
  have hvl : v.length < n := lt_trans (by simp) hlen
  have hql : q.length < n := lt_trans (JointInduction.regsAt_lt v q (Or.inr hq)) hvl
  have hdom : (f q).tEven.dom = evenTile q := by
    rw [(WeakStepAssembly.slice_domains D f q (hg q hql).1).2, hS]
    rfl
  obtain ⟨_, _, tile, _⟩ := (hg v hvl).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, halt, _⟩ := tile
  have halt' : (f v).aOdd.dom = altOddT v := halt.trans (hB v).1
  have hodo : H.odo = (f v).aOdd := by
    change (head D f u false true 0).odo = (f v).aOdd
    exact CorrectedLQOppTwo.head_odo D f v true
  have hoff := second_entry_offset D f v
  change H.off - (C + q0Off u .p1DMinus) =
    (if W1Odd v then vP1 u + vQ1 u else -vP1 u) at hoff
  have hU : vQ1 u = vQ1 v := by
    simp [u, vQ1, parentsAt_append_singleton, Parents.step]
  intro z hz hp
  have hx : z - H.off ∈ altOddT v := by
    have h := JointRot.mem_placed.mp hz
    rwa [hodo, halt'] at h
  have ht := (second_entry_retained_support D hS hB f v hv n hg hlen z hz hp).1
  have he : z - (C + q0Off u .p1DMinus) =
      (z - H.off) + (if W1Odd v then vP1 u + vQ1 v else -vP1 u) := by
    rw [← hU, ← hoff]
    abel
  have ht' : (z - H.off) + (if W1Odd v then vP1 u + vQ1 v else -vP1 u) ∈ oddTile v := by
    rw [← he]
    exact ht
  have hs := shifted_overlap_even_register v q hv hq (z - H.off) hx ht'
  have hd := shifted_donor_memberships f v q (z - H.off)
    (by rw [hdom]; exact hs.1) (by rw [hdom]; exact hs.2)
  rw [← he] at hd
  exact hd

/-- The corrected odd donor reads the selected plain even register on the
actual overlap, and the translated fourth entry has the same register value. -/
theorem second_entry_plain_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v q : Word)
    (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
    ∃ c k : ℤ, ∀ z ∈ H.placed, z - C ∈ P₂.placed →
      let t := z - (C + q0Off u .p1DMinus)
      let r := signedPoint v t - plainOffset v
      let r' := if W1Odd v then r + vQ1 v else r - vQ1 v
      r ∈ (f q).tEven.dom ∧ r' ∈ (f q).tEven.dom ∧
      ((f v).lOdd true false).val t =
        (f q).tEven.val r + dotS (aP2 v) (signedPoint v t) + k + c ∧
      (f q).tEven.val r' = (f q).tEven.val r ∧
      (z - vP2 u) - C ∈
        (stdPiece (f q).tEven (q0Off u .q1Plus) (q0Aff u .q1Plus)).placed := by
  dsimp only
  obtain ⟨c, k, hc⟩ := second_entry_plain_reduction D hS hA hB hlS f v q hv hq hg
  refine ⟨c, k, ?_⟩
  intro z hz hp
  have hs := second_entry_plain_support D hS hB f v q hv hq _ hg (by simp) z hz hp
  have hv' := hc z hz hp
  exact ⟨hs.1, hs.2, hv'.1 hs.1, hv'.2.1 hs.1 hs.2, hv'.2.2.mpr hs.2⟩

end FLatticePaper.Tiles.LOppAltZeroTwoHorizontal
