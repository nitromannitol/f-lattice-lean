import FLatticePaper.Section9.SlopeGrid.Defs
import FLatticePaper.Plane.Induction.ChildFrame
import FLatticePaper.Tiles.ZeroOneGeneral
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-! # Translation and reversal rules on the slope grid

Moving the grid function `U` by `(n, b)` in `(j, i)` and adding an affine function changes the
function `D` by an affine function, hence the two extrema `m_s`, `W` by a reindexing plus an
affine function, and the plane field `f` by a translation plus an affine function. In the
paper's notation `P = (D*, n*)`, `V = (b* - E*, b* + E*)`, the translation moves `f` by `P + V`
with gradient `H₀V`, and the reversal maps `z` to `P + V + (1, -1) - z` with gradient `-H₀V`.
Only the existence of the two extrema is used. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

/-! ### Arithmetic helpers -/

private theorem two_mul_tri (y : ℤ) : 2 * (y * (y - 1) / 2) = y * (y - 1) :=
  Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self y)

private theorem two_mul_tri' (y : ℤ) : 2 * (y * (y + 1) / 2) = y * (y + 1) :=
  Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self y)

private theorem half_add (q r : ℤ) : (q + 2 * r) / 2 = q / 2 + r :=
  Int.add_mul_ediv_left q r two_ne_zero

/-- `C(j + n, 2) = C(j, 2) + n j + C(n, 2)`. -/
private theorem tri_add (y c : ℤ) :
    (y + c) * (y + c - 1) / 2 = y * (y - 1) / 2 + (c * y + c * (c - 1) / 2) := by
  have e : (y + c) * (y + c - 1) = y * (y - 1) + 2 * (c * y + c * (c - 1) / 2) := by
    linear_combination (-1 : ℤ) * two_mul_tri c
  rw [e, half_add]

/-- `C(n - j, 2) = C(j, 2) + (1 - n) j + C(n, 2)`. -/
private theorem tri_rev (y c : ℤ) :
    (c - y) * (c - y - 1) / 2 = y * (y - 1) / 2 + ((1 - c) * y + c * (c - 1) / 2) := by
  have e : (c - y) * (c - y - 1) = y * (y - 1) + 2 * ((1 - c) * y + c * (c - 1) / 2) := by
    linear_combination (-1 : ℤ) * two_mul_tri c
  rw [e, half_add]

/-- `C(y + c + 1, 2) = C(y + 1, 2) + c y + C(c + 1, 2)`. -/
private theorem tri_succ_add (y c : ℤ) :
    (y + c) * (y + c + 1) / 2 = y * (y + 1) / 2 + (c * y + c * (c + 1) / 2) := by
  have e : (y + c) * (y + c + 1) = y * (y + 1) + 2 * (c * y + c * (c + 1) / 2) := by
    linear_combination (-1 : ℤ) * two_mul_tri' c
  rw [e, half_add]

/-- `C(c - y + 1, 2) = C(y + 1, 2) - (c + 1) y + C(c + 1, 2)`. -/
private theorem tri_succ_rev (y c : ℤ) :
    (c - y) * (c - y + 1) / 2 = y * (y + 1) / 2 + (-(c + 1) * y + c * (c + 1) / 2) := by
  have e : (c - y) * (c - y + 1) = y * (y + 1) + 2 * (-(c + 1) * y + c * (c + 1) / 2) := by
    linear_combination (-1 : ℤ) * two_mul_tri' c
  rw [e, half_add]

/-! ### Reindexed extrema -/

/-- A range reindexed by a bijection and moved by a constant is the image under the shift. -/
private theorem range_reindex (f g : ℤ → ℤ) (e : ℤ ≃ ℤ) (c : ℤ)
    (h : ∀ i, g (e i) = f i + c) : Set.range g = (· + c) '' Set.range f := by
  rw [← e.surjective.range_comp g, ← Set.range_comp]
  congr 1
  funext i
  exact h i

private theorem sInf_image_add {S : Set ℤ} (hne : S.Nonempty) (hb : BddBelow S) (c : ℤ) :
    sInf ((· + c) '' S) = sInf S + c :=
  (OrderIso.map_csInf' (OrderIso.addRight c) hne hb).symm

private theorem sSup_image_add {S : Set ℤ} (hne : S.Nonempty) (hb : BddAbove S) (c : ℤ) :
    sSup ((· + c) '' S) = sSup S + c :=
  (OrderIso.map_csSup' (OrderIso.addRight c) hne hb).symm

private theorem bddBelow_image_add {S : Set ℤ} (hb : BddBelow S) (c : ℤ) :
    BddBelow ((· + c) '' S) :=
  (monotone_id.add_const c).map_bddBelow hb

private theorem bddAbove_image_add {S : Set ℤ} (hb : BddAbove S) (c : ℤ) :
    BddAbove ((· + c) '' S) :=
  (monotone_id.add_const c).map_bddAbove hb

/-! ### From `W` to `F` and `f` -/

/-- If `W` of the new grid at `(x, y) + S` is `W` of the old one plus an affine function and `S`
has even coordinate sum, then `F` transforms in the same way: parity of sites and the ceiling
of the mean are preserved. -/
private theorem Ffun_transfer {U U' : ℤ → ℤ → ℤ} (S : Site) (p q c : ℤ)
    (hW : ∀ x y, Wfun U' (x + S.1) (y + S.2) = Wfun U x y + p * x + q * y + c)
    (hS : (S.1 + S.2) % 2 = 0) (z : Site) :
    Ffun U' (z + S) = Ffun U z + p * z.1 + q * z.2 + c := by
  have hE : EvenSite (z + S) ↔ EvenSite z := by
    simp only [EvenSite, Prod.fst_add, Prod.snd_add]; omega
  unfold Ffun
  simp only [hE, Prod.fst_add, Prod.snd_add]
  split_ifs
  · rw [show z.1 + S.1 - 1 = z.1 - 1 + S.1 by ring, show z.1 + S.1 + 1 = z.1 + 1 + S.1 by ring,
      hW, hW]
    rw [show Wfun U (z.1 - 1) z.2 + p * (z.1 - 1) + q * z.2 + c +
        (Wfun U (z.1 + 1) z.2 + p * (z.1 + 1) + q * z.2 + c) + 1 =
        Wfun U (z.1 - 1) z.2 + Wfun U (z.1 + 1) z.2 + 1 + 2 * (p * z.1 + q * z.2 + c) by ring,
      half_add]
    ring
  · rw [hW]

/-- The reversed form of `Ffun_transfer`, through `Q - z`. -/
private theorem Ffun_transfer_rev {U U' : ℤ → ℤ → ℤ} (Q : Site) (p q c : ℤ)
    (hW : ∀ x y, Wfun U' (Q.1 - x) (Q.2 - y) = Wfun U x y + p * x + q * y + c)
    (hQ : (Q.1 + Q.2) % 2 = 0) (z : Site) :
    Ffun U' (Q - z) = Ffun U z + p * z.1 + q * z.2 + c := by
  have hE : EvenSite (Q - z) ↔ EvenSite z := by
    simp only [EvenSite, Prod.fst_sub, Prod.snd_sub]; omega
  unfold Ffun
  simp only [hE, Prod.fst_sub, Prod.snd_sub]
  split_ifs
  · rw [show Q.1 - z.1 - 1 = Q.1 - (z.1 + 1) by ring, show Q.1 - z.1 + 1 = Q.1 - (z.1 - 1) by ring,
      hW, hW]
    rw [show Wfun U (z.1 + 1) z.2 + p * (z.1 + 1) + q * z.2 + c +
        (Wfun U (z.1 - 1) z.2 + p * (z.1 - 1) + q * z.2 + c) + 1 =
        Wfun U (z.1 - 1) z.2 + Wfun U (z.1 + 1) z.2 + 1 + 2 * (p * z.1 + q * z.2 + c) by ring,
      half_add]
    ring
  · rw [hW]

/-! ### Translation -/

section Shift

variable (U : ℤ → ℤ → ℤ) (n b α β K : ℤ)

/-- Under translation, `D` gains `(α + 2b) i + (β + n) j + K + b² + C(n, 2)`. -/
theorem Dfun_shiftGrid (i j : ℤ) :
    Dfun (shiftGrid U n b α β K) (i + b) (j + n) =
      Dfun U i j + (α + 2 * b) * i + (β + n) * j + (K + b ^ 2 + n * (n - 1) / 2) := by
  unfold Dfun shiftGrid
  rw [tri_add]
  simp only [add_sub_cancel_right]
  ring

/-- Translation moves the mixed differences of `D`. -/
theorem mixed_shiftGrid (i j : ℤ) :
    mixed (shiftGrid U n b α β K) (i + b) (j + n) = mixed U i j := by
  unfold mixed
  rw [show i + b + 1 = i + 1 + b by ring, show j + n + 1 = j + 1 + n by ring]
  simp only [Dfun_shiftGrid]
  ring

theorem colMinSet_shiftGrid (s x : ℤ) :
    colMinSet (shiftGrid U n b α β K) (s + b + n) x =
      (· + (b * x - (β + n) * s - (K + b ^ 2 + n * (n - 1) / 2))) ''
        colMinSet U s (x - (α + 2 * b - β - n)) := by
  refine range_reindex _ _ (Equiv.addRight b) _ fun i => ?_
  show (i + b) * x - Dfun (shiftGrid U n b α β K) (i + b) (s + b + n - (i + b)) = _
  rw [show s + b + n - (i + b) = s - i + n by ring, Dfun_shiftGrid]
  ring

/-- Under translation, `m'_{s + b + n}(x) = m_s(x - S₁) + b x - (β + n) s - K - b² - C(n, 2)`
with `S₁ = α + 2b - β - n`. -/
theorem colMin_shiftGrid (h : ExtremaExist U) (s x : ℤ) :
    colMin (shiftGrid U n b α β K) (s + b + n) x =
      colMin U s (x - (α + 2 * b - β - n)) +
        (b * x - (β + n) * s - (K + b ^ 2 + n * (n - 1) / 2)) := by
  unfold colMin
  rw [colMinSet_shiftGrid, sInf_image_add (S := colMinSet U _ _) (Set.range_nonempty _) (h.1 _ _)]

theorem wSet_shiftGrid (h : ExtremaExist U) (x y : ℤ) :
    wSet (shiftGrid U n b α β K) x y =
      (· + (b * x + (b + n) * y - (K + b ^ 2 + n * (n - 1) / 2))) ''
        wSet U (x - (α + 2 * b - β - n)) (y - (β + n)) := by
  refine range_reindex _ _ (Equiv.addRight (b + n)) _ fun s => ?_
  show colMin (shiftGrid U n b α β K) (s + (b + n)) x + (s + (b + n)) * y = _
  rw [← add_assoc, colMin_shiftGrid U n b α β K h]
  ring

/-- Under translation, `W'(x, y) = W(x - S₁, y - S₂) + b x + (b + n) y - K - b² - C(n, 2)`
with `S = (α + 2b - β - n, β + n)`. -/
theorem Wfun_shiftGrid (h : ExtremaExist U) (x y : ℤ) :
    Wfun (shiftGrid U n b α β K) x y =
      Wfun U (x - (α + 2 * b - β - n)) (y - (β + n)) +
        (b * x + (b + n) * y - (K + b ^ 2 + n * (n - 1) / 2)) := by
  unfold Wfun
  rw [wSet_shiftGrid U n b α β K h,
    sSup_image_add (S := wSet U _ _) (Set.range_nonempty _) (h.2 _ _)]

/-- Translation keeps the two extrema. -/
theorem extremaExist_shiftGrid (h : ExtremaExist U) :
    ExtremaExist (shiftGrid U n b α β K) := by
  refine ⟨fun s' x => ?_, fun x y => ?_⟩
  · obtain ⟨s, rfl⟩ : ∃ s, s' = s + b + n := ⟨s' - b - n, by ring⟩
    rw [colMinSet_shiftGrid]
    exact bddBelow_image_add (h.1 _ _) _
  · rw [wSet_shiftGrid U n b α β K h]
    exact bddAbove_image_add (h.2 _ _) _

/-- Translation of `F` by `S = (α + 2b - β - n, β + n)`, with gradient `(b, b + n)`. -/
theorem Ffun_shiftGrid (h : ExtremaExist U) (hα : Even α) (z : Site) :
    Ffun (shiftGrid U n b α β K) (z + (α + 2 * b - β - n, β + n)) =
      Ffun U z + b * z.1 + (b + n) * z.2 + (b * α + b ^ 2 + n * β + n * (n + 1) / 2 - K) := by
  obtain ⟨k, hk⟩ := hα
  refine Ffun_transfer _ b (b + n) _ (fun x y => ?_) (by simp only; omega) z
  rw [Wfun_shiftGrid U n b α β K h]
  simp only [add_sub_cancel_right]
  have h1 := two_mul_tri n
  have h2 := two_mul_tri' n
  linarith

/-- Translation of the plane field by `S = (α + 2b - β - n, β + n)`, with gradient
`(b, b - β)`. -/
theorem invField_shiftGrid (h : ExtremaExist U) (hα : Even α) (z : Site) :
    invField (shiftGrid U n b α β K) (z + (α + 2 * b - β - n, β + n)) =
      invField U z + b * z.1 + (b - β) * z.2 + (b * α + b ^ 2 - β * (β + 1) / 2 - K) := by
  unfold invField
  rw [Ffun_shiftGrid U n b α β K h hα, Prod.snd_add, tri_succ_add]
  have h1 := two_mul_tri' n
  have h2 := two_mul_tri' β
  have h3 := two_mul_tri' (β + n)
  linarith

end Shift

/-! ### Reversal -/

section Reverse

variable (U : ℤ → ℤ → ℤ) (n b α β K : ℤ)

/-- Under reversal, `D` gains `(α - 2b) i + (β - n + 1) j + b² + C(n, 2) - α b - β n + K`. -/
theorem Dfun_reverseGrid (i j : ℤ) :
    Dfun (reverseGrid U n b α β K) (b - i) (n - j) =
      Dfun U i j + (α - 2 * b) * i + (β - n + 1) * j +
        (b ^ 2 + n * (n - 1) / 2 - α * b - β * n + K) := by
  unfold Dfun reverseGrid
  rw [tri_rev]
  simp only [sub_sub_cancel]
  ring

private theorem mixed_reverseGrid_aux (p q : ℤ) :
    mixed (reverseGrid U n b α β K) (b - p - 1) (n - q - 1) = mixed U p q := by
  unfold mixed
  simp only [sub_add_cancel]
  rw [show b - p - 1 = b - (p + 1) by ring, show n - q - 1 = n - (q + 1) by ring]
  simp only [Dfun_reverseGrid]
  ring

/-- Reversal reflects the mixed differences of `D`. -/
theorem mixed_reverseGrid (i j : ℤ) :
    mixed (reverseGrid U n b α β K) i j = mixed U (b - i - 1) (n - j - 1) := by
  have := mixed_reverseGrid_aux U n b α β K (b - i - 1) (n - j - 1)
  rwa [show b - (b - i - 1) - 1 = i by ring, show n - (n - j - 1) - 1 = j by ring] at this

theorem colMinSet_reverseGrid (s x : ℤ) :
    colMinSet (reverseGrid U n b α β K) (b + n - s) x =
      (· + (b * x - (β - n + 1) * s - (b ^ 2 + n * (n - 1) / 2 - α * b - β * n + K))) ''
        colMinSet U s (2 * b + β - n + 1 - α - x) := by
  refine range_reindex _ _ (Equiv.subLeft b) _ fun i => ?_
  show (b - i) * x - Dfun (reverseGrid U n b α β K) (b - i) (b + n - s - (b - i)) = _
  rw [show b + n - s - (b - i) = n - (s - i) by ring, Dfun_reverseGrid]
  ring

/-- Under reversal, `m'_{b + n - s}(x) = m_s(Q₁ - x) + b x - (β - n + 1) s - c` with
`Q₁ = 2b + β - n + 1 - α` and `c = b² + C(n, 2) - α b - β n + K`. -/
theorem colMin_reverseGrid (h : ExtremaExist U) (s x : ℤ) :
    colMin (reverseGrid U n b α β K) (b + n - s) x =
      colMin U s (2 * b + β - n + 1 - α - x) +
        (b * x - (β - n + 1) * s - (b ^ 2 + n * (n - 1) / 2 - α * b - β * n + K)) := by
  unfold colMin
  rw [colMinSet_reverseGrid, sInf_image_add (S := colMinSet U _ _) (Set.range_nonempty _) (h.1 _ _)]

theorem wSet_reverseGrid (h : ExtremaExist U) (x y : ℤ) :
    wSet (reverseGrid U n b α β K) x y =
      (· + (b * x + (b + n) * y - (b ^ 2 + n * (n - 1) / 2 - α * b - β * n + K))) ''
        wSet U (2 * b + β - n + 1 - α - x) (n - 1 - β - y) := by
  refine range_reindex _ _ (Equiv.subLeft (b + n)) _ fun s => ?_
  show colMin (reverseGrid U n b α β K) (b + n - s) x + (b + n - s) * y = _
  rw [colMin_reverseGrid U n b α β K h]
  ring

/-- Under reversal, `W'(x, y) = W(Q₁ - x, Q₂ - y) + b x + (b + n) y - c` with
`Q = (2b + β - n + 1 - α, n - 1 - β)` and `c = b² + C(n, 2) - α b - β n + K`. -/
theorem Wfun_reverseGrid (h : ExtremaExist U) (x y : ℤ) :
    Wfun (reverseGrid U n b α β K) x y =
      Wfun U (2 * b + β - n + 1 - α - x) (n - 1 - β - y) +
        (b * x + (b + n) * y - (b ^ 2 + n * (n - 1) / 2 - α * b - β * n + K)) := by
  unfold Wfun
  rw [wSet_reverseGrid U n b α β K h,
    sSup_image_add (S := wSet U _ _) (Set.range_nonempty _) (h.2 _ _)]

/-- Reversal keeps the two extrema. -/
theorem extremaExist_reverseGrid (h : ExtremaExist U) :
    ExtremaExist (reverseGrid U n b α β K) := by
  refine ⟨fun s' x => ?_, fun x y => ?_⟩
  · obtain ⟨s, rfl⟩ : ∃ s, s' = b + n - s := ⟨b + n - s', by ring⟩
    rw [colMinSet_reverseGrid]
    exact bddBelow_image_add (h.1 _ _) _
  · rw [wSet_reverseGrid U n b α β K h]
    exact bddAbove_image_add (h.2 _ _) _

/-- Reversal of `F` through `Q = (2b + β - n + 1 - α, n - 1 - β)`, with gradient
`-(b, b + n)`. -/
theorem Ffun_reverseGrid (h : ExtremaExist U) (hα : Even α) (z : Site) :
    Ffun (reverseGrid U n b α β K) ((2 * b + β - n + 1 - α, n - 1 - β) - z) =
      Ffun U z - b * z.1 - (b + n) * z.2 + (b ^ 2 + n * (n - 1) / 2 - K) := by
  obtain ⟨k, hk⟩ := hα
  have := Ffun_transfer_rev (U := U) (U' := reverseGrid U n b α β K)
    (2 * b + β - n + 1 - α, n - 1 - β) (-b) (-(b + n)) (b ^ 2 + n * (n - 1) / 2 - K)
    (fun x y => ?_) (by simp only; omega) z
  · rw [this]; ring
  rw [Wfun_reverseGrid U n b α β K h]
  simp only [sub_sub_cancel]
  have h1 := two_mul_tri n
  linarith

/-- Reversal of the plane field through `Q = (2b + β - n + 1 - α, n - 1 - β)`, with gradient
`-(b, b + β)`. -/
theorem invField_reverseGrid (h : ExtremaExist U) (hα : Even α) (z : Site) :
    invField (reverseGrid U n b α β K) ((2 * b + β - n + 1 - α, n - 1 - β) - z) =
      invField U z - b * z.1 - (b + β) * z.2 +
        (b ^ 2 + n * (n - 1) / 2 - (n - 1 - β) * (n - β) / 2 - K) := by
  unfold invField
  rw [Ffun_reverseGrid U n b α β K h hα, Prod.snd_sub, tri_succ_rev]
  rw [show n - 1 - β + 1 = n - β by ring]
  ring

end Reverse

/-! ### The paper's form -/

/-- `H₀ v = ((v₁ + v₂) / 2, (v₁ - v₂) / 2)`: the matrix `H₀ = ½ [[1, 1], [1, -1]]` on vectors
of even coordinate sum. -/
def hZero (v : Site) : Site := ((v.1 + v.2) / 2, (v.1 - v.2) / 2)

private theorem hZero_V (b E : ℤ) : hZero (b - E, b + E) = (b, -E) := by
  unfold hZero
  ext <;> simp only <;> omega

private theorem harmonicGrid_V (b E : ℤ) :
    Induction.harmonicGrid (b - E, b + E) = b ^ 2 - (E + b) * (E + b + 1) / 2 := by
  have h4 := Induction.harmonicGrid_exact (b - E, b + E)
  have hp : (b - E + (b + E)) % 2 = 0 := by omega
  simp only [hp] at h4
  have h2 := two_mul_tri' (E + b)
  linarith

/-- The translation rule in the paper's form: with `P = (D*, n)`, `V = (b - E*, b + E*)`,
`w = D* + n` even and `v = E* + b`, moving `(j, i)` by `(n, b)` and adding `w i + v j + K`
gives `f'(P + V + z) = f(z) + (H₀V)ᵗz + b w - h₀(V) - K`, where `-h₀` is the harmonic grid
field. -/
theorem invField_place (U : ℤ → ℤ → ℤ) (h : ExtremaExist U) (Dst Est n b K : ℤ)
    (hw : Even (Dst + n)) (z : Site) :
    invField (shiftGrid U n b (Dst + n) (Est + b) K) ((Dst, n) + (b - Est, b + Est) + z) =
      invField U z + Tiles.dotS (hZero (b - Est, b + Est)) z +
        (b * (Dst + n) + Induction.harmonicGrid (b - Est, b + Est) - K) := by
  have e := invField_shiftGrid U n b (Dst + n) (Est + b) K h hw z
  rw [show (Dst, n) + (b - Est, b + Est) + z = z + (Dst + n + 2 * b - (Est + b) - n, Est + b + n)
    by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring, e, hZero_V, harmonicGrid_V]
  unfold Tiles.dotS
  ring

/-- The reversal rule in the paper's form: with `P = (D*, n)`, `V = (b - E*, b + E*)`,
`w = D* + n` even and `v = E* + b`, moving `(j, i)` to `(n - j, b - i)` and adding
`-w i - v j + K` in the old coordinates (that is, `reverseGrid` with `α = -w`, `β = -v`) gives
`f'(P + V + (1, -1) - z) = f(z) - (H₀V)ᵗz + const`. -/
theorem invField_reverse_place (U : ℤ → ℤ → ℤ) (h : ExtremaExist U) (Dst Est n b K : ℤ)
    (hw : Even (Dst + n)) (z : Site) :
    invField (reverseGrid U n b (-(Dst + n)) (-(Est + b)) K)
        ((Dst, n) + (b - Est, b + Est) + (1, -1) - z) =
      invField U z - Tiles.dotS (hZero (b - Est, b + Est)) z +
        (b ^ 2 + n * (n - 1) / 2 - (n - 1 + (Est + b)) * (n + (Est + b)) / 2 - K) := by
  have e := invField_reverseGrid U n b (-(Dst + n)) (-(Est + b)) K h hw.neg z
  rw [show (Dst, n) + (b - Est, b + Est) + (1, -1) =
      ((2 * b + -(Est + b) - n + 1 - -(Dst + n), n - 1 - -(Est + b)) : Site)
    by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring, e, hZero_V]
  unfold Tiles.dotS
  rw [show n - 1 - -(Est + b) = n - 1 + (Est + b) by ring,
    show n - -(Est + b) = n + (Est + b) by ring]
  ring

end FLatticePaper.Section9.SlopeGrid
