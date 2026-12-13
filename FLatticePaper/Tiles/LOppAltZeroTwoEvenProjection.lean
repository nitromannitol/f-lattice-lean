import FLatticePaper.Tiles.LOppAltZeroTwoShiftedBand

/-! # Projection from the odd boundary to the even register

The left odd boundary provides a coordinate box for the shifted overlap.
The determinant identities relate the odd and even band tests.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoEvenProjection

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedCellsBands CorrectedHeadHeights SiteStrings StandardBoundary
open LOppAltZeroTwoShiftedBand

/-- The two endpoints of a horizontal-period overlap bound the left point
by the box of the reflected vertical boundary walk. -/
theorem odd_left_overlap_box (v : Word) (y : Site) (hy : y ∈ oddTile v)
    (hyA : y + texV1Odd (StandardClause.fracOdd v) ∈ oddTile v) :
    let p := SiteInduction.curO v
    p.num - p.den + 1 ≤ y.1 ∧ y.1 ≤ 0 ∧
      1 - 2 * p.den ≤ y.1 - y.2 ∧ y.1 - y.2 ≤ 0 := by
  dsimp only
  have hletters := OverlapSides.letters_w2 (StandardBoundary.admissible_oddStandard v).2
  have hcnt : (F2Word.sum (oddRight v)).2 = cntI (oddRight v) :=
    sum_snd _ (fun x hx => by rcases hletters x hx with h | h <;> simp [h])
  have hsum := H3Data.sum_oddRight_eq v
  have hw := OverlapSides.odd_left_of_overlap v y hy hyA
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    CellExtremes.walk_range_i_neg (oddRight v) hletters 0 _ hw
  rw [← hcnt] at h₄
  simp only [hsum, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,
    zero_add] at h₁ h₂ h₃ h₄
  omega

/-- The coordinate box after subtracting the old odd parent's transverse
period, written in denominator-numerator coordinates. -/
theorem shifted_coordinate_box (d n l k : ℤ) (s : Site)
    (hy₁ : n + k - (d + l) + 1 ≤ (s + (n - d, n + d)).1)
    (hy₂ : (s + (n - d, n + d)).1 ≤ 0)
    (hy₃ : 1 - 2 * (d + l) ≤
      (s + (n - d, n + d)).1 - (s + (n - d, n + d)).2)
    (hy₄ : (s + (n - d, n + d)).1 - (s + (n - d, n + d)).2 ≤ 0) :
    k - l + 1 ≤ s.1 ∧ s.1 ≤ d - n ∧
      1 - 2 * l ≤ s.1 - s.2 ∧ s.1 - s.2 ≤ 2 * d := by
  simp only [Prod.fst_add, Prod.snd_add] at hy₁ hy₂ hy₃ hy₄
  omega

/-- The shifted point of an actual alternate-head overlap satisfies the
left-boundary coordinate box in the two parent fractions. -/
theorem shifted_overlap_box (v : Word) (hv : ¬ IsBase v) (x : Site)
    (hx : x ∈ altOddT v) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let U := vQ1 v
    let Y := vP2 v
    let x₀ := x - (Y + if W1Odd v then -U else U)
    let s := if W1Odd v then x₀ else x₀ - (A - U)
    let d := (parentsAt v).odd.den
    let n := (parentsAt v).odd.num
    let l := (parentsAt v).even.den
    let k := (parentsAt v).even.num
    x + (if W1Odd v then A + U else -A) ∈ oddTile v →
      k - l + 1 ≤ s.1 ∧ s.1 ≤ d - n ∧
        1 - 2 * l ≤ s.1 - s.2 ∧ s.1 - s.2 ≤ 2 * d := by
  dsimp only
  let u := v ++ [Digit.two]
  let A := vP1 u
  let U := vQ1 v
  let Y := vP2 v
  let x₀ := x - (Y + if W1Odd v then -U else U)
  let s := if W1Odd v then x₀ else x₀ - (A - U)
  let d := (parentsAt v).odd.den
  let n := (parentsAt v).odd.num
  let l := (parentsAt v).even.den
  let k := (parentsAt v).even.num
  intro ht
  have hs := shifted_period_support v hv x hx ht
  have hyA : s + Y + texV1Odd (StandardClause.fracOdd v) ∈ oddTile v := by
    rw [(ConnectedAltL.fracOdd_snoc_two v).1]
    exact hs.2.2
  have hb := odd_left_overlap_box v (s + Y) hs.2.1 hyA
  have hnum : (SiteInduction.curO v).num = n + k := by
    simp [n, k, SiteInduction.curO, Parents.current, Parents.combine]
  have hden : (SiteInduction.curO v).den = d + l := by
    simp [d, l, SiteInduction.curO, Parents.current, Parents.combine]
  have hY : Y = (n - d, n + d) := by simp [Y, n, d, vP2, texV2]
  dsimp only at hb
  rw [hnum, hden, hY] at hb
  exact shifted_coordinate_box d n l k s hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

/-- The exact projection of a transverse determinant from the odd axis
to the even-parent axis. -/
theorem transverse_projection (d n l k : ℤ) (s : Site) :
    (d + l) * cross s (k - l, k + l) =
      l * cross s (n + k - (d + l), n + k + (d + l)) -
        (l * n - k * d) * (s.1 - s.2) := by
  simp only [cross]
  ring

/-- The odd and even horizontal determinants differ by the Farey
determinant times the first coordinate. -/
theorem horizontal_projection (d n l k : ℤ) (s : Site) :
    (d + l) * cross (l, k) s =
      l * cross (d + l, n + k) s + (l * n - k * d) * s.1 := by
  simp only [cross]
  ring

/-- The shifted-band horizontal determinant gives the second projection
of the even horizontal test. -/
theorem shifted_horizontal_projection (d n l k : ℤ) (s : Site) :
    (2 * (d + l) - l) * cross (l, k) s =
      l * cross (2 * (d + l) - l, 2 * (n + k) - k) s +
        2 * (l * n - k * d) * s.1 := by
  simp only [cross]
  ring

/-- The old odd transverse period has twice the Farey determinant against
the new odd transverse period. -/
theorem parent_transverse_determinant (d n l k : ℤ) :
    cross (n - d, n + d) (n + k - (d + l), n + k + (d + l)) =
      2 * (l * n - k * d) := by
  simp only [cross]
  ring

/-- The lower transverse allowance for a vector of the form
`(n - d, n + d)` at a point of the given parity. -/
def transverseAllowance (d n : ℤ) (odd : Bool) : ℤ :=
  if odd then (if d ≤ 2 * n then d - n else 3 * n - d) else 0

/-- The two transverse allowances in a band have a common lower term. -/
theorem transverse_allowances (a : Site) (d n : ℤ) (odd : Bool) :
    (allowances a (n - d, n + d) odd).2.2.1 = transverseAllowance d n odd ∧
      (allowances a (n - d, n + d) odd).2.2.2 =
        cross a (n - d, n + d) + 2 * n - transverseAllowance d n odd := by
  cases odd
  · constructor <;> simp [allowances, probe, cross, mulI, transverseAllowance]
    all_goals ring
  · by_cases h : d ≤ 2 * n
    · have h' : 3 * (d - n) ≤ n + d := by omega
      constructor <;> simp [allowances, probe, cross, mulI, transverseAllowance, h, h']
      all_goals ring
    · have h' : ¬ 3 * (d - n) ≤ n + d := by omega
      constructor <;> simp [allowances, probe, cross, mulI, transverseAllowance, h, h'] <;> ring

/-- The transverse part of a band, expressed using its lower allowance. -/
theorem band_transverse_interval (a : Site) (d n : ℤ) (x : Site)
    (hx : Band a (n - d, n + d) 0 0 x) :
    transverseAllowance d n (oddSite x) ≤ cross x (n - d, n + d) ∧
      cross x (n - d, n + d) ≤
        cross a (n - d, n + d) + 2 * n - transverseAllowance d n (oddSite x) := by
  obtain ⟨_, _, hlo, hhi⟩ := hx
  simp only [Nat.cast_zero, zero_mul, add_zero] at hhi
  rw [(transverse_allowances a d n (oddSite x)).1] at hlo
  rw [(transverse_allowances a d n (oddSite x)).2] at hhi
  exact ⟨hlo, hhi⟩

set_option maxHeartbeats 400000 in
/-- Adjacent Farey fractions have transverse allowances whose projection
error is at most three. -/
theorem transverse_allowance_error (m N l k : ℤ) (odd : Bool)
    (hm : 3 ≤ m) (hl : 3 ≤ l)
    (hdet : l * N - k * m = 1 ∨ l * N - k * m = -1) :
    -3 ≤ l * transverseAllowance m N odd - m * transverseAllowance l k odd ∧
      l * transverseAllowance m N odd - m * transverseAllowance l k odd ≤ 3 := by
  cases ho : odd
  · simp [transverseAllowance]
  · by_cases hm' : m ≤ 2 * N
    · by_cases hl' : l ≤ 2 * k
      · simp only [transverseAllowance, if_true, hm', hl']
        rcases hdet with hdet | hdet <;> constructor <;> nlinarith
      · have h₁ := mul_nonneg (show 0 ≤ l - 2 * k - 1 by omega) (show 0 ≤ m by omega)
        have h₂ := mul_nonneg (show 0 ≤ 2 * N - m by omega) (show 0 ≤ l by omega)
        rcases hdet with hdet | hdet <;> nlinarith
    · by_cases hl' : l ≤ 2 * k
      · have h₁ := mul_nonneg (show 0 ≤ m - 2 * N - 1 by omega) (show 0 ≤ l by omega)
        have h₂ := mul_nonneg (show 0 ≤ 2 * k - l by omega) (show 0 ≤ m by omega)
        rcases hdet with hdet | hdet <;> nlinarith
      · simp only [transverseAllowance, if_true, hm', hl', if_false]
        rcases hdet with hdet | hdet <;> constructor <;> nlinarith

set_option maxHeartbeats 400000 in
/-- Integer parity closes the two transverse inequalities after projecting
the shifted odd-band overlap onto the even-parent axis. -/
theorem transverse_interval_of_projection (m N d l k δ c L h db dv : ℤ)
    (hm : 0 < m) (hl : 3 ≤ l) (hml : l ≤ m) (hmd : m = d + l)
    (hδ : δ = 1 ∨ δ = -1) (hdet : l * N - k * m = δ)
    (hbox₁ : 1 - 2 * l ≤ h) (hbox₂ : h ≤ 2 * d)
    (herr₁ : -3 ≤ l * db - m * dv) (herr₂ : l * db - m * dv ≤ 3)
    (hlo : if δ = 1 then db ≤ c else db + 2 ≤ c)
    (hhi : if δ = 1 then c ≤ 2 * N - db - 2 else c ≤ 2 * N - db)
    (hprojection : m * L = l * c - δ * h)
    (hL : L % 2 = 0) (hdv : dv % 2 = 0) :
    dv ≤ L ∧ L ≤ 2 * k - dv := by
  have _ := herr₂
  have hlo' : l * (if δ = 1 then db else db + 2) ≤ l * c := by
    cases hδ with
    | inl hδ =>
      simp only [hδ, if_true] at hlo ⊢
      exact mul_le_mul_of_nonneg_left hlo (by omega)
    | inr hδ =>
      simp only [hδ, show (-1 : ℤ) ≠ 1 by decide, if_false] at hlo ⊢
      exact mul_le_mul_of_nonneg_left hlo (by omega)
  have hhi' : l * c ≤ l * (if δ = 1 then 2 * N - db - 2 else 2 * N - db) := by
    cases hδ with
    | inl hδ =>
      simp only [hδ, if_true] at hhi ⊢
      exact mul_le_mul_of_nonneg_left hhi (by omega)
    | inr hδ =>
      simp only [hδ, show (-1 : ℤ) ≠ 1 by decide, if_false] at hhi ⊢
      exact mul_le_mul_of_nonneg_left hhi (by omega)
  constructor
  · by_contra hbad
    have hL' : L ≤ dv - 2 := by omega
    have hmul := mul_le_mul_of_nonneg_left hL' (show 0 ≤ m by omega)
    rcases hδ with hδ | hδ
    · simp only [hδ, if_true] at hlo' hhi'
      rw [hδ] at hdet hprojection
      nlinarith
    · simp only [hδ, show (-1 : ℤ) ≠ 1 by decide, if_false] at hlo' hhi'
      rw [hδ] at hdet hprojection
      nlinarith
  · by_contra hbad
    have hL' : 2 * k - dv + 2 ≤ L := by omega
    have hmul := mul_le_mul_of_nonneg_left hL' (show 0 ≤ m by omega)
    rcases hδ with hδ | hδ
    · simp only [hδ, if_true] at hlo' hhi'
      rw [hδ] at hdet hprojection
      nlinarith
    · simp only [hδ, show (-1 : ℤ) ≠ 1 by decide, if_false] at hlo' hhi'
      rw [hδ] at hdet hprojection
      nlinarith

private theorem oddSite_add_even (x y : Site) (hy : (y.1 + y.2) % 2 = 0) :
    oddSite (x + y) = oddSite x := by
  simp only [oddSite, Prod.fst_add, Prod.snd_add]
  have h : (x.1 + y.1 + (x.2 + y.2)) % 2 = (x.1 + x.2) % 2 := by omega
  simp only [h]

set_option maxHeartbeats 400000 in
/-- The shifted odd overlap supplies the exact transverse interval for
both even-parent copies. -/
theorem projected_even_transverse (m N l k : ℤ) (odd : Bool) (s : Site)
    (hm : 0 < m) (hl : 3 ≤ l) (hml : l ≤ m)
    (hpar : (k + l) % 2 = 0)
    (hdet : l * N - k * m = if odd then 1 else -1)
    (hbox₁ : 1 - 2 * l ≤ s.1 - s.2)
    (hbox₂ : s.1 - s.2 ≤ 2 * (m - l)) :
    let A : Site := (2 * m, 2 * N)
    let B : Site := (N - m, N + m)
    let U : Site := (l, k)
    let V : Site := (k - l, k + l)
    let W := A - U
    let Y : Site := (N - k - (m - l), N - k + (m - l))
    Band A B 0 0 (s + Y) → Band A B 0 0 (s + Y + A) →
      Band W B 0 0 (if odd then s else s + W) →
      transverseAllowance l k (oddSite s) ≤ cross s V ∧
        cross s V ≤ 2 * k - transverseAllowance l k (oddSite s) := by
  dsimp only
  let A : Site := (2 * m, 2 * N)
  let B : Site := (N - m, N + m)
  let U : Site := (l, k)
  let V : Site := (k - l, k + l)
  let W := A - U
  let Y : Site := (N - k - (m - l), N - k + (m - l))
  intro hy hyA hw
  have hY : (Y.1 + Y.2) % 2 = 0 := by simp [Y]; omega
  have hA : (A.1 + A.2) % 2 = 0 := by simp [A]
  have hW : (W.1 + W.2) % 2 = 0 := by simp [W, A, U]; omega
  have hpY := oddSite_add_even s Y hY
  have hpYA : oddSite (s + Y + A) = oddSite s :=
    (oddSite_add_even (s + Y) A hA).trans hpY
  have hpW := oddSite_add_even s W hW
  have hy' := band_transverse_interval A m N (s + Y) hy
  have hyA' := band_transverse_interval A m N (s + Y + A) hyA
  rw [hpY] at hy'
  rw [hpYA] at hyA'
  have hw' := band_transverse_interval W m N (if odd then s else s + W) hw
  have hcrossY : cross (s + Y) B = cross s B + 2 * (l * N - k * m) := by
    simp [cross, Y, B]; ring
  have hcrossYA : cross (s + Y + A) B =
      cross s B + 2 * (l * N - k * m) + cross A B := by
    simp [cross, Y, B, A]; ring
  have hcrossW : cross (s + W) B = cross s B + cross W B := by
    simp [cross]; ring
  change _ ≤ cross (s + Y) B ∧ _ at hy'
  change _ ≤ cross (s + Y + A) B ∧ _ at hyA'
  change _ ≤ cross (if odd then s else s + W) B ∧ _ at hw'
  rw [hcrossY] at hy'
  rw [hcrossYA] at hyA'
  have hlo : if (if odd then (1 : ℤ) else -1) = 1 then
      transverseAllowance m N (oddSite s) ≤ cross s B else
      transverseAllowance m N (oddSite s) + 2 ≤ cross s B := by
    cases ho : odd
    · simp [ho] at hdet ⊢
      nlinarith [hy'.1]
    · simp [ho] at hw' ⊢
      exact hw'.1
  have hhi : if (if odd then (1 : ℤ) else -1) = 1 then
      cross s B ≤ 2 * N - transverseAllowance m N (oddSite s) - 2 else
      cross s B ≤ 2 * N - transverseAllowance m N (oddSite s) := by
    cases ho : odd
    · simp [ho] at hw' ⊢
      rw [hpW, hcrossW] at hw'
      nlinarith [hw'.2]
    · simp [ho] at hdet ⊢
      nlinarith [hyA'.2]
  have hparV : (k - l) % 2 = 0 := by omega
  have hL : cross s V % 2 = 0 := by
    simp only [V, cross, Int.sub_emod, Int.mul_emod,
      hpar, hparV, mul_zero, Int.zero_emod, sub_zero]
  have hdv : transverseAllowance l k (oddSite s) % 2 = 0 := by
    cases ho : oddSite s <;> by_cases h : l ≤ 2 * k <;>
      simp [transverseAllowance, h] <;> omega
  have herror := transverse_allowance_error m N l k (oddSite s) (by omega) hl (by
    cases ho : odd <;> simp [ho] at hdet <;> omega)
  have hprojection : m * cross s V =
      l * cross s B - (l * N - k * m) * (s.1 - s.2) := by
    simp [cross, V, B]; ring
  rw [hdet] at hprojection
  exact transverse_interval_of_projection m N (m - l) l k (if odd then 1 else -1)
    (cross s B) (cross s V) (s.1 - s.2)
    (transverseAllowance m N (oddSite s)) (transverseAllowance l k (oddSite s))
    hm hl hml (by omega) (by cases odd <;> simp) hdet hbox₁ hbox₂ herror.1 herror.2
    hlo hhi hprojection hL hdv

set_option maxHeartbeats 400000 in
/-- On an actual alternate-head overlap, the lower even-donor coordinate
satisfies both transverse tests for itself and its first-period translate. -/
theorem shifted_overlap_even_transverse (v : Word) (hv : ¬ IsBase v) (x : Site)
    (hx : x ∈ altOddT v) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let U := vQ1 v
    let Y := vP2 v
    let x₀ := x - (Y + if W1Odd v then -U else U)
    let s := if W1Odd v then x₀ else x₀ - (A - U)
    let l := (parentsAt v).even.den
    let k := (parentsAt v).even.num
    x + (if W1Odd v then A + U else -A) ∈ oddTile v →
      transverseAllowance l k (oddSite s) ≤ cross s (vQ2 v) ∧
        cross s (vQ2 v) ≤ 2 * k - transverseAllowance l k (oddSite s) := by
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
  have hl : 3 ≤ l := by
    have h₁ : 0 < k := hproper.2.2.1
    have h₂ : k < l := hproper.2.2.2
    omega
  have hmpos : 0 < m := by rw [hm]; omega
  have hml : l ≤ m := by rw [hm]; omega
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
  have hbox₂ : s.1 - s.2 ≤ 2 * (m - l) := by rw [hm]; simpa using hbox.2.2.2
  have h := projected_even_transverse m N l k (W1Odd v) s hmpos hl hml hpar hdet
    hbox.2.2.1 hbox₂
  rw [← hA, ← hB, ← hU, ← hV, ← hY] at h
  exact h hy hyA hw

end FLatticePaper.Tiles.LOppAltZeroTwoEvenProjection
