import FLatticePaper.Section9.IdentStatements
import FLatticePaper.Section9.SlopeGrid.Square

/-! # Base readings of the alternate tiles: the grid side (fl-a 824–850)

Lemma "Base readings" for the alternate tile types read on an arbitrary ambient grid with the
rows (bases) of `H` or `J`: the right square of `H` (`α = 1`) with the site `(2, m)`, the first
square of `J`, and the reversals through the centres of the bases. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily

/-! ### Reversal of an ambient grid -/

private theorem gridRules_reverse {L : Profile} {U : ℤ → ℤ → ℤ} (hU : GridRules 1 2 L U)
    {n c α β K : ℤ} (hα : (2 : ℤ) ∣ α) :
    GridRules 1 2 (L.reverse n c α β K) (reverseGrid U n c α β K) := by
  have hβ : ((1 : ℕ) : ℤ) ∣ β := one_dvd β
  have hα' : ((2 : ℕ) : ℤ) ∣ α := by exact_mod_cast hα
  obtain ⟨⟨hh, hv⟩, hs⟩ := hU
  refine ⟨⟨fun j i => ?_, fun j i => ?_⟩, fun j i => ?_⟩
  · have := hh (n - j - 1) (c - i)
    rw [hslope_reverse, aFloor_add_int (dvd_neg.2 hβ), aCeil_add_int (dvd_neg.2 hβ),
      aFloor_neg, aCeil_neg]
    simp only [reverseGrid, show n - (j + 1) = n - j - 1 by ring,
      show n - j - 1 + 1 = n - j by ring] at this ⊢
    constructor <;> linarith
  · have := hv (n - j) (c - i - 1)
    rw [vslope_reverse, aFloor_add_int (dvd_neg.2 hα'), aCeil_add_int (dvd_neg.2 hα'),
      aFloor_neg, aCeil_neg]
    simp only [reverseGrid, show c - (i + 1) = c - i - 1 by ring,
      show c - i - 1 + 1 = c - i by ring] at this ⊢
    constructor <;> linarith
  · simp only [reverseGrid, show n - (j + 1) = n - j - 1 by ring,
      show n - (j - 1) = n - j + 1 by ring, show c - (i + 1) = c - i - 1 by ring,
      show c - (i - 1) = c - i + 1 by ring]
    rcases hs (n - j) (c - i) with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
    · obtain ⟨s, rfl⟩ := hβ
      exact Or.inl ⟨-k - s, by push_cast at *; linarith, by push_cast at *; linarith⟩
    · obtain ⟨s, rfl⟩ := hα'
      exact Or.inr ⟨-k - s, by push_cast at *; linarith, by push_cast at *; linarith⟩

/-- Reversal with an even `α` keeps a grid ambient. -/
private theorem ambient_reverse {U : ℤ → ℤ → ℤ} (hU : Ambient U) (n c α β K : ℤ)
    (hα : (2 : ℤ) ∣ α) : Ambient (reverseGrid U n c α β K) := by
  obtain ⟨⟨L, hL⟩, hC⟩ := hU
  refine ⟨⟨_, gridRules_reverse hL hα⟩, fun i j => ?_⟩
  rw [mixed_reverseGrid]
  exact hC _ _

/-- The extrema defining the inverse exist on an ambient grid. -/
theorem Base.extrema_of_ambient {U : ℤ → ℤ → ℤ} (hU : Ambient U) : ExtremaExist U := by
  obtain ⟨⟨L, hL⟩, hC⟩ := hU
  exact extremaExist_of_mixed hL hC

/-- The left ends of the active intervals decrease strictly along an antidiagonal. -/
private theorem lEnd_anti {L : Profile} {U : ℤ → ℤ → ℤ} (hU : GridRules 1 2 L U)
    (hC : ∀ i j, 3 ≤ mixed U i j) (s a b : ℤ) (h : a ≤ b) :
    lEnd U b (s - b) + (b - a) ≤ lEnd U a (s - a) := by
  induction b, h using Int.leInduction with
  | base => omega
  | succ n _ ih =>
    have := lEnd_antidiag hU hC (n + 1) (s - (n + 1))
    rw [show n + 1 - 1 = n by ring, show s - (n + 1) + 1 = s - n by ring] at this
    omega

/-! ### The rows of `H`, the right square and the reflection -/

/-- The rows (bases) of `H` with corner increases `A` (lower left) and `B` (upper right):
`(A, 0, 0)` and `(1 - m, 1, 1 + m + B)`. -/
def Base.HRows (U : ℤ → ℤ → ℤ) (m A B : ℤ) : Prop :=
  U (-1) 0 = A ∧ U 0 0 = 0 ∧ U 1 0 = 0 ∧ U (-1) 1 = 1 - m ∧ U 0 1 = 1 ∧ U 1 1 = 1 + m + B

/-- Reversing an ambient grid with the rows of `H` through the centre of the base restores the
rows with the corner changes exchanged; the reflection vector is `(5 - m, m - 1)` and the
increment of `F` is `2 - T`. -/
private theorem reflH {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m A B : ℤ} (h : Base.HRows U m A B) :
    ∃ V : ℤ → ℤ → ℤ, Ambient V ∧ Base.HRows V m B A ∧
      ∀ z : Site, Ffun U ((5 - m, m - 1) - z) = Ffun V z - z.1 - z.2 + 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hα : (2 : ℤ) ∣ -2 := ⟨-1, by ring⟩
  refine ⟨reverseGrid U 0 1 (-2) (-m) (-1), ambient_reverse hU _ _ _ _ _ hα, ?_, ?_⟩
  · unfold Base.HRows
    simp only [reverseGrid, show (0 : ℤ) - -1 = 1 by norm_num, show (0 : ℤ) - 0 = 0 by norm_num,
      show (0 : ℤ) - 1 = -1 by norm_num, show (1 : ℤ) - 0 = 1 by norm_num,
      show (1 : ℤ) - 1 = 0 by norm_num]
    rw [h1, h2, h3, h4, h5, h6]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  · intro z
    have hV := Base.extrema_of_ambient (ambient_reverse hU 0 1 (-2) (-m) (-1) hα)
    have e := Ffun_reverseGrid (reverseGrid U 0 1 (-2) (-m) (-1)) 0 1 (-2) (-m) (-1) hV
      ⟨-1, by ring⟩ z
    have hinv : reverseGrid (reverseGrid U 0 1 (-2) (-m) (-1)) 0 1 (-2) (-m) (-1) = U := by
      funext j i
      simp only [reverseGrid, sub_sub_cancel]
      ring
    rw [hinv] at e
    have hQ : ((2 * 1 + -m - 0 + 1 - -2, 0 - 1 - -m) : Site) = (5 - m, m - 1) := by
      ext <;> simp only <;> ring
    rw [hQ] at e
    rw [e]
    norm_num

/-- The range of the right square of `H` (`α = 1`): `F = min(T - 2, y)` there. -/
def Base.hRange (m x y : ℤ) : Prop :=
  4 - m ≤ x ∧ x ≤ m - 1 ∧ 0 ≤ y ∧ y ≤ m ∧ 3 ≤ x + y ∧ (x + y ≤ m + 1 ∨ (x = 2 ∧ y = m))

/-- The right square of `H` (Lemma "One square" with `α = 1`): `F = min(T - 2, y)` on
`4 - m ≤ x ≤ m - 1`, `0 ≤ y ≤ m`, `3 ≤ T ≤ m + 1`, and at `(2, m)`, where both indices
minimize at `X = 1` and an increase is impossible. -/
private theorem halfH {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m A B : ℤ} (hm : 4 ≤ m)
    (hev : m % 2 = 0) (hB : B = 0 ∨ B = 1) (h : Base.HRows U m A B) (x y : ℤ)
    (hr : Base.hRange m x y) : Ffun U (x, y) = min (x + y - 2) y := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
  obtain ⟨⟨L, hL⟩, hC⟩ := hU
  obtain ⟨-, h00, h10, -, h01, h11⟩ := h
  have h11' : U 1 1 = m + 1 + B := by rw [h11]; ring
  have hA0 : (0 : ℤ) = 0 ∨ (0 : ℤ) = 1 := Or.inl rfl
  have sW := square_W hL hC hA0 hB h00 h10 h01 h11'
  have e2 : x + y - 1 - 1 = x + y - 2 := by ring
  by_cases he : EvenSite (x, y)
  · rcases h6 with hT | ⟨rfl, hy⟩
    · have := square_F hL hC (by omega : 3 ≤ m) hA0 hB h00 h10 h01 h11' x y (by omega)
        (by omega) h3 (by omega) he (by omega) (by omega)
      rw [this, e2]
    · have hy' := hy.symm
      subst hy'
      have hW : Wfun U 2 m = m := by
        rw [sW 2 m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        omega
      rw [show (2 : ℤ) + m - 2 = m by ring, min_self]
      rcases hB with rfl | rfl
      · have lo := Wfun_le_Ffun hL hC 2 m
        have hi := Ffun_le_Wfun_add_one hL hC 2 m
        by_contra hne
        have Base.hF : Ffun U (2, m) = Wfun U 2 m + 1 := by omega
        obtain ⟨hE, hI⟩ := (Ffun_eq_add_one_iff hL hC 2 m).1 Base.hF
        obtain ⟨i, j, -, -, hy, -, a1, a2, -, -, -, -, -, -, g1, -⟩ := hinc_gap hL hC hE hI
        obtain ⟨-, y0, y1⟩ := square_right hL hC hA0 (Or.inl rfl) h00 h10 h01 h11'
          (x := 2) (by omega) (by omega)
        have l01 := (square_lEnd hL hC h00 h10 h01 h11').2.2.2.2.1
        have hs : i + j = 1 := by
          rcases lt_trichotomy (i + j) 1 with hlt | heq | hgt
          · have := Ythr_mono hL hC 2 (show i + j ≤ 0 by omega)
            omega
          · exact heq
          · have := Ythr_mono hL hC 2 (show (1 : ℤ) ≤ i + j - 1 by omega)
            omega
        obtain rfl : j = 1 - i := by omega
        rcases le_or_gt 1 i with hi1 | hi1
        · have := lEnd_anti hL hC 1 0 (i - 1) (by omega)
          rw [show 1 - (i - 1) = 1 - i + 1 by ring] at this
          norm_num at this a2
          omega
        · have := lEnd_anti hL hC 1 i 0 (by omega)
          norm_num at this a1
          omega
      · have := square_F hL hC (by omega : 3 ≤ m) hA0 (Or.inr rfl) h00 h10 h01 h11' 2 m
          (by omega) (by omega) (by omega) (by omega) he (by omega) (by omega)
        rw [this]
        omega
  · rw [Ffun_of_not_even he, sW x y (by omega) (by omega) h3 (by omega) (by omega)
      (by omega), e2]

/-- The value of `F` on the tile of `H` given by Lemma "Base readings" (`m` even). -/
def Base.hF (m x y : ℤ) : ℤ :=
  if 3 ≤ x + y then min (x + y - 2) y
  else if x + y = 2 then (if x = 2 ∨ x = 3 - m then 0 else 1)
  else min (2 - (x + y)) (m - 1 - y) + (x + y) - 2

/-- The sites where Lemma "Base readings" reads `H`: the range of the right square, the
diagonal `T = 2`, and the half-turn of the range. -/
def Base.hDom (m x y : ℤ) : Prop :=
  Base.hRange m x y ∨ (x + y = 2 ∧ 3 - m ≤ x ∧ x ≤ 2) ∨ Base.hRange m (5 - m - x) (m - 1 - y)

/-- Lemma "Base readings" for `H`: on every ambient grid with the rows of `H` (corner increases
allowed), `F = Base.hF` on `Base.hDom`. -/
theorem Base.coreH {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m A B : ℤ} (hm : 4 ≤ m)
    (hev : m % 2 = 0) (hA : A = 0 ∨ A = 1) (hB : B = 0 ∨ B = 1) (h : Base.HRows U m A B)
    (x y : ℤ) (hd : Base.hDom m x y) : Ffun U (x, y) = Base.hF m x y := by
  obtain ⟨V, hV, hVr, hrefl⟩ := reflH hU h
  have back : ∀ x y : ℤ, Ffun U (x, y) =
      Ffun V (5 - m - x, m - 1 - y) - (5 - m - x) - (m - 1 - y) + 2 := by
    intro x y
    have := hrefl (5 - m - x, m - 1 - y)
    rw [show ((5 - m, m - 1) : Site) - (5 - m - x, m - 1 - y) = (x, y) by
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring] at this
    exact this
  unfold Base.hF
  rcases hd with r | ⟨hT, h1, h2⟩ | r
  · rw [if_pos r.2.2.2.2.1, halfH hU hm hev hB h x y r]
  · rw [if_neg (by omega), if_pos hT]
    have he : EvenSite (x, y) := by unfold EvenSite; simp only; omega
    rw [Ffun_of_even he]
    have hl : Wfun U (x - 1) y = Ffun U (x - 1, y) := by
      rw [Ffun_of_not_even (by unfold EvenSite; simp only; omega)]
    have hr : Wfun U (x + 1) y = Ffun U (x + 1, y) := by
      rw [Ffun_of_not_even (by unfold EvenSite; simp only; omega)]
    rw [hl, hr, back (x - 1) y,
      halfH hV hm hev hA hVr (5 - m - (x - 1)) (m - 1 - y)
        ⟨by omega, by omega, by omega, by omega, by omega, Or.inl (by omega)⟩,
      halfH hU hm hev hB h (x + 1) y
        ⟨by omega, by omega, by omega, by omega, by omega, Or.inl (by omega)⟩]
    split_ifs <;> omega
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := r
    rw [if_neg (by omega), if_neg (by omega), back,
      halfH hV hm hev hA hVr _ _ ⟨r1, r2, r3, r4, r5, r6⟩]
    rw [show 5 - m - x + (m - 1 - y) - 2 = 2 - (x + y) by ring]
    ring

/-! ### The rows of `J`, the first square and the reflection -/

/-- The rows (bases) of `J`: `(0, 0, 1)` and `(0, m, 2m + 1)`. -/
def Base.JRows (U : ℤ → ℤ → ℤ) (m : ℤ) : Prop :=
  U 0 0 = 0 ∧ U 1 0 = 0 ∧ U 2 0 = 1 ∧ U 0 1 = 0 ∧ U 1 1 = m ∧ U 2 1 = 2 * m + 1

/-- Reversing an ambient grid with the rows of `J` through the centre of the base restores the
rows; the reflection vector is `(m, m + 2)` and the increment of `F` is `2m + 3 - T - 2y`. -/
private theorem reflJ {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m : ℤ} (h : Base.JRows U m) :
    ∃ V : ℤ → ℤ → ℤ, Ambient V ∧ Base.JRows V m ∧
      ∀ z : Site, Ffun U ((m, m + 2) - z) = Ffun V z - z.1 - 3 * z.2 + (2 * m + 3) := by
  obtain ⟨h00, h10, h20, h01, h11, h21⟩ := h
  have hα : (2 : ℤ) ∣ -2 * m := ⟨-m, by ring⟩
  refine ⟨reverseGrid U 2 1 (-2 * m) (-m - 1) (-2 * m - 1), ambient_reverse hU _ _ _ _ _ hα,
    ?_, ?_⟩
  · unfold Base.JRows
    simp only [reverseGrid, show (2 : ℤ) - 0 = 2 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num,
      show (2 : ℤ) - 2 = 0 by norm_num, show (1 : ℤ) - 0 = 1 by norm_num,
      show (1 : ℤ) - 1 = 0 by norm_num]
    rw [h00, h10, h20, h01, h11, h21]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  · intro z
    have hV := Base.extrema_of_ambient (ambient_reverse hU 2 1 (-2 * m) (-m - 1) (-2 * m - 1) hα)
    have e := Ffun_reverseGrid (reverseGrid U 2 1 (-2 * m) (-m - 1) (-2 * m - 1)) 2 1 (-2 * m)
      (-m - 1) (-2 * m - 1) hV ⟨-m, by ring⟩ z
    have hinv : reverseGrid (reverseGrid U 2 1 (-2 * m) (-m - 1) (-2 * m - 1)) 2 1 (-2 * m)
        (-m - 1) (-2 * m - 1) = U := by
      funext j i
      simp only [reverseGrid, sub_sub_cancel]
      ring
    rw [hinv] at e
    have hQ : ((2 * 1 + (-m - 1) - 2 + 1 - -2 * m, 2 - 1 - (-m - 1)) : Site) = (m, m + 2) := by
      ext <;> simp only <;> ring
    rw [hQ] at e
    rw [e]
    norm_num
    ring

/-- The first half of `J` (Lemma "One square" with `α = 0`): `F(0,0) = 0` and
`F = min(T - 1, y)` on `3 - m ≤ x ≤ m - 1`, `0 ≤ y ≤ m`, `1 ≤ T ≤ m`. -/
private theorem halfJ {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m : ℤ} (hm : 3 ≤ m) (h : Base.JRows U m) :
    Ffun U (0, 0) = 0 ∧
    ∀ x y : ℤ, 3 - m ≤ x → x ≤ m - 1 → 0 ≤ y → y ≤ m → 1 ≤ x + y → x + y ≤ m →
      Ffun U (x, y) = min (x + y - 1) y := by
  obtain ⟨h00, h10, -, h01, h11, -⟩ := h
  obtain ⟨⟨L, hL⟩, hC⟩ := hU
  have hA0 : (0 : ℤ) = 0 ∨ (0 : ℤ) = 1 := Or.inl rfl
  have h11' : U 1 1 = m + 0 + 0 := by rw [h11]; ring
  refine ⟨square_origin hL hC hm hA0 hA0 h00 h10 h01 h11' rfl, ?_⟩
  intro x y h1 h2 h3 h4 h5 h6
  by_cases he : EvenSite (x, y)
  · have := square_F hL hC hm hA0 hA0 h00 h10 h01 h11' x y (by omega) (by omega) h3 (by omega)
      he (by unfold EvenSite at he; simp only at he; omega) (by omega)
    simpa using this
  · rw [Ffun_of_not_even he]
    have := square_W hL hC hA0 hA0 h00 h10 h01 h11' x y (by omega) (by omega) h3 (by omega)
      (by omega) (by omega)
    simpa using this

/-- The value of `F` on the first half of `J`. -/
def Base.jHalfF (x y : ℤ) : ℤ := if x = 0 ∧ y = 0 then 0 else min (x + y - 1) y

/-- The first half of `J`: the origin and the range of the first square with `T ≤ m`. -/
def Base.jHalf (m x y : ℤ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (3 - m ≤ x ∧ x ≤ m - 1 ∧ 0 ≤ y ∧ y ≤ m ∧ 1 ≤ x + y ∧ x + y ≤ m)

/-- The value of `F` on the tile of `J` given by Lemma "Base readings" (`m` odd). -/
def Base.jF (m x y : ℤ) : ℤ :=
  if x + y ≤ m then Base.jHalfF x y
  else if x + y = m + 1 then y + (if 1 < x ∧ x < m - 1 then 1 else 0)
  else Base.jHalfF (m - x) (m + 2 - y) + x + 3 * y - 2 * m - 3

/-- The sites where Lemma "Base readings" reads `J`: the first half, the middle diagonal
`T = m + 1`, and the half-turn of the first half. -/
def Base.jDom (m x y : ℤ) : Prop :=
  Base.jHalf m x y ∨ (x + y = m + 1 ∧ 1 ≤ x ∧ x ≤ m - 1) ∨ Base.jHalf m (m - x) (m + 2 - y)

private theorem halfJ' {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m : ℤ} (hm : 3 ≤ m) (h : Base.JRows U m)
    (x y : ℤ) (hd : Base.jHalf m x y) : Ffun U (x, y) = Base.jHalfF x y := by
  obtain ⟨o, s⟩ := halfJ hU hm h
  unfold Base.jHalfF
  rcases hd with ⟨rfl, rfl⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
  · rw [if_pos ⟨rfl, rfl⟩, o]
  · rw [if_neg (by omega), s x y a1 a2 a3 a4 a5 a6]

/-- Lemma "Base readings" for `J`: on every ambient grid with the rows of `J`, `F = Base.jF` on
`Base.jDom`. -/
theorem Base.coreJ {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m : ℤ} (hm : 3 ≤ m)
    (hodd : m % 2 = 1) (h : Base.JRows U m) (x y : ℤ) (hd : Base.jDom m x y) :
    Ffun U (x, y) = Base.jF m x y := by
  obtain ⟨V, hV, hVr, hrefl⟩ := reflJ hU h
  have back : ∀ x y : ℤ, Ffun U (x, y) =
      Ffun V (m - x, m + 2 - y) - (m - x) - 3 * (m + 2 - y) + (2 * m + 3) := by
    intro x y
    have := hrefl (m - x, m + 2 - y)
    rw [show ((m, m + 2) : Site) - (m - x, m + 2 - y) = (x, y) by
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring] at this
    exact this
  obtain ⟨-, s⟩ := halfJ hU hm h
  obtain ⟨-, s'⟩ := halfJ hV hm hVr
  unfold Base.jF
  rcases hd with r | ⟨hT, h1, h2⟩ | r
  · have hT : x + y ≤ m := by unfold Base.jHalf at r; omega
    rw [if_pos hT, halfJ' hU hm h x y r]
  · rw [if_neg (by omega), if_pos hT]
    have he : EvenSite (x, y) := by unfold EvenSite; simp only; omega
    rw [Ffun_of_even he]
    have hl : Wfun U (x - 1) y = Ffun U (x - 1, y) := by
      rw [Ffun_of_not_even (by unfold EvenSite; simp only; omega)]
    have hr : Wfun U (x + 1) y = Ffun U (x + 1, y) := by
      rw [Ffun_of_not_even (by unfold EvenSite; simp only; omega)]
    rw [hl, hr, s (x - 1) y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      back (x + 1) y, s' (m - (x + 1)) (m + 2 - y) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]
    split_ifs with hi <;> omega
  · have hT : m + 2 ≤ x + y := by unfold Base.jHalf at r; omega
    rw [if_neg (by omega), if_neg (by omega), back, halfJ' hV hm hVr _ _ r]
    ring

end FLatticePaper.Section9.Ident
