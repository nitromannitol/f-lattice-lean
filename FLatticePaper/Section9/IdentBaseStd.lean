import FLatticePaper.Section9.IdentStatements
import FLatticePaper.Section9.SlopeGrid.Square

/-! # Base readings of the standard tiles (fl-a 799–823)

Lemma "Base readings" and the base case of the identification for the standard tile types `P`
and `Q` at the base words `3^k`. -/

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

private theorem extrema_of_ambient {U : ℤ → ℤ → ℤ} (hU : Ambient U) : ExtremaExist U := by
  obtain ⟨⟨L, hL⟩, hC⟩ := hU
  exact extremaExist_of_mixed hL hC

/-! ### The first square -/

/-- Lemma "One square" with `α = 0`, read on the range with `n = m`: `F = min(T - 1, y)` at the
odd sites and at the even sites with `T ≤ m`, and `F(0,0) = 0`. -/
private theorem firstSquare {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m A B : ℤ} (hm : 3 ≤ m)
    (hA : A = 0 ∨ A = 1) (hB : B = 0 ∨ B = 1) (h00 : U 0 0 = A) (h10 : U 1 0 = 0)
    (h01 : U 0 1 = 0) (h11 : U 1 1 = m + B) :
    Ffun U (0, 0) = 0 ∧
    ∀ x y : ℤ, 3 - m ≤ x → x ≤ m - 1 → 0 ≤ y → y ≤ m → 1 ≤ x + y → x + y ≤ m + 1 →
      (x + y ≤ m ∨ ¬ EvenSite (x, y)) → Ffun U (x, y) = min (x + y - 1) y := by
  obtain ⟨⟨L, hL⟩, hC⟩ := hU
  have h11' : U 1 1 = m + 0 + B := by rw [h11]; ring
  refine ⟨square_origin hL hC hm hA hB h00 h10 h01 h11' rfl, ?_⟩
  intro x y h1 h2 h3 h4 h5 h6 h7
  by_cases he : EvenSite (x, y)
  · have hT : x + y ≤ m := h7.resolve_right (not_not.2 he)
    have := square_F hL hC hm hA hB h00 h10 h01 h11' x y (by omega) (by omega) h3 (by omega) he
      (by unfold EvenSite at he; simp only at he; omega) (by omega)
    simpa using this
  · rw [Ffun_of_not_even he]
    have := square_W hL hC hA hB h00 h10 h01 h11' x y (by omega) (by omega) h3 (by omega)
      (by omega) (by omega)
    simpa using this

/-! ### The rows of `P` and the reflection -/

/-- The rows (bases) of `P` with corner increases `A` (lower left) and `B` (upper right):
`(A, 0, 0)` and `(0, m, 2m + B)`. -/
private def PRows (U : ℤ → ℤ → ℤ) (m A B : ℤ) : Prop :=
  U 0 0 = A ∧ U 1 0 = 0 ∧ U 2 0 = 0 ∧ U 0 1 = 0 ∧ U 1 1 = m ∧ U 2 1 = 2 * m + B

/-- Reversing an ambient grid with the rows of `P` through the centre of the base restores the
rows with the corner changes exchanged; the reflection vector is `(m + 1, m + 1)` and the
increment of `F` is `2m + 2 - T - 2y`. -/
private theorem reflP {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m A B : ℤ} (h : PRows U m A B) :
    ∃ V : ℤ → ℤ → ℤ, Ambient V ∧ PRows V m B A ∧
      ∀ z : Site, Ffun U ((m + 1, m + 1) - z) = Ffun V z - z.1 - 3 * z.2 + (2 * m + 2) := by
  obtain ⟨h00, h10, h20, h01, h11, h21⟩ := h
  have hα : (2 : ℤ) ∣ -2 * m := ⟨-m, by ring⟩
  refine ⟨reverseGrid U 2 1 (-2 * m) (-m) (-2 * m), ambient_reverse hU _ _ _ _ _ hα, ?_, ?_⟩
  · unfold PRows
    simp only [reverseGrid, show (2 : ℤ) - 0 = 2 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num,
      show (2 : ℤ) - 2 = 0 by norm_num, show (1 : ℤ) - 0 = 1 by norm_num,
      show (1 : ℤ) - 1 = 0 by norm_num]
    rw [h00, h10, h20, h01, h11, h21]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  · intro z
    have hV := extrema_of_ambient (ambient_reverse hU 2 1 (-2 * m) (-m) (-2 * m) hα)
    have e := Ffun_reverseGrid (reverseGrid U 2 1 (-2 * m) (-m) (-2 * m)) 2 1 (-2 * m) (-m)
      (-2 * m) hV ⟨-m, by ring⟩ z
    have hinv : reverseGrid (reverseGrid U 2 1 (-2 * m) (-m) (-2 * m)) 2 1 (-2 * m) (-m)
        (-2 * m) = U := by
      funext j i
      simp only [reverseGrid, sub_sub_cancel]
      ring
    rw [hinv] at e
    have hQ : ((2 * 1 + -m - 2 + 1 - -2 * m, 2 - 1 - -m) : Site) = (m + 1, m + 1) := by
      ext <;> simp only <;> ring
    rw [hQ] at e
    rw [e]
    norm_num
    ring

/-- The first half of `P`: `F(0,0) = 0` and `F = min(T - 1, y)` on `3 - m ≤ x ≤ m - 1`,
`0 ≤ y ≤ m`, `1 ≤ T ≤ m`. -/
private theorem halfP {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m A B : ℤ} (hm : 3 ≤ m)
    (hA : A = 0 ∨ A = 1) (h : PRows U m A B) :
    Ffun U (0, 0) = 0 ∧
    ∀ x y : ℤ, 3 - m ≤ x → x ≤ m - 1 → 0 ≤ y → y ≤ m → 1 ≤ x + y → x + y ≤ m →
      Ffun U (x, y) = min (x + y - 1) y := by
  obtain ⟨h00, h10, -, h01, h11, -⟩ := h
  obtain ⟨o, s⟩ := firstSquare hU hm hA (Or.inl rfl) h00 h10 h01 (by rw [h11]; ring)
  exact ⟨o, fun x y h1 h2 h3 h4 h5 h6 => s x y h1 h2 h3 h4 h5 (by omega) (Or.inl h6)⟩

/-- The value of `F` on the tile of `P` given by Lemma "Base readings" (`m` odd). -/
private def pF (m x y : ℤ) : ℤ :=
  if x + y ≤ m then (if x = 0 ∧ y = 0 then 0 else min (x + y - 1) y)
  else if x + y = m + 1 then y + (if 1 < x ∧ x < m then 1 else 0)
  else (if x = m + 1 ∧ y = m + 1 then 0 else min (2 * m + 2 - x - y - 1) (m + 1 - y)) -
    (m + 1 - x) - 3 * (m + 1 - y) + (2 * m + 2)

/-- The sites where Lemma "Base readings" reads `P`: the origin, the first half, the middle
diagonal `T = m + 1`, and the half-turns of the first two. -/
private def pDom (m x y : ℤ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (3 - m ≤ x ∧ x ≤ m - 1 ∧ 0 ≤ y ∧ y ≤ m ∧ 1 ≤ x + y ∧ x + y ≤ m) ∨
    (x + y = m + 1 ∧ 1 ≤ x ∧ x ≤ m) ∨ (x = m + 1 ∧ y = m + 1) ∨
    (3 - m ≤ m + 1 - x ∧ m + 1 - x ≤ m - 1 ∧ 0 ≤ m + 1 - y ∧ m + 1 - y ≤ m ∧
      1 ≤ (m + 1 - x) + (m + 1 - y) ∧ (m + 1 - x) + (m + 1 - y) ≤ m)

/-- Lemma "Base readings" for `P`: on every ambient grid with the rows of `P` (corner increases
allowed), `F = pF` on `pDom`. -/
private theorem coreP {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m A B : ℤ} (hm : 3 ≤ m)
    (hodd : m % 2 = 1) (hA : A = 0 ∨ A = 1) (hB : B = 0 ∨ B = 1) (h : PRows U m A B)
    (x y : ℤ) (hd : pDom m x y) : Ffun U (x, y) = pF m x y := by
  obtain ⟨V, hV, hVr, hrefl⟩ := reflP hU h
  obtain ⟨o, s⟩ := halfP hU hm hA h
  obtain ⟨o', s'⟩ := halfP hV hm hB hVr
  -- the second half through the reflection
  have back : ∀ x y : ℤ, Ffun U (x, y) =
      Ffun V (m + 1 - x, m + 1 - y) - (m + 1 - x) - 3 * (m + 1 - y) + (2 * m + 2) := by
    intro x y
    have := hrefl (m + 1 - x, m + 1 - y)
    rw [show ((m + 1, m + 1) : Site) - (m + 1 - x, m + 1 - y) = (x, y) by
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring] at this
    exact this
  unfold pF
  rcases hd with ⟨rfl, rfl⟩ | h1 | ⟨hT, hx1, hx2⟩ | ⟨rfl, rfl⟩ | h2
  · rw [o, if_pos (by omega), if_pos ⟨rfl, rfl⟩]
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
    rw [if_pos a6, if_neg (by omega), s x y a1 a2 a3 a4 a5 a6]
  · rw [if_neg (by omega), if_pos hT]
    have he : EvenSite (x, y) := by unfold EvenSite; simp only; omega
    rw [Ffun_of_even he]
    have hl : Wfun U (x - 1) y = Ffun U (x - 1, y) := by
      rw [Ffun_of_not_even (by unfold EvenSite; simp only; omega)]
    have hr : Wfun U (x + 1) y = Ffun U (x + 1, y) := by
      rw [Ffun_of_not_even (by unfold EvenSite; simp only; omega)]
    rw [hl, hr, s (x - 1) y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      back (x + 1) y, s' (m + 1 - (x + 1)) (m + 1 - y) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]
    split_ifs with hi <;> omega
  · rw [if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, rfl⟩, back, sub_self, sub_self, o']
    ring
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), back,
      s' _ _ a1 a2 a3 a4 a5 a6]
    congr 3
    rw [show m + 1 - x + (m + 1 - y) - 1 = 2 * m + 2 - x - y - 1 by ring]

/-! ### The rows of `Q` and the reflection -/

/-- The rows (bases) of `Q` with corner increases `A` (lower left) and `B` (upper right):
`(A, 0)` and `(0, m + B)`. -/
private def QRows (U : ℤ → ℤ → ℤ) (m A B : ℤ) : Prop :=
  U 0 0 = A ∧ U 1 0 = 0 ∧ U 0 1 = 0 ∧ U 1 1 = m + B

/-- Reversing an ambient grid with the rows of `Q` (`m` even) through the centre of the base
restores the rows with the corner changes exchanged; the reflection vector is `(2, m)` and the
increment of `F` is `m + 1 - T - y`. -/
private theorem reflQ {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m A B : ℤ} (hm : m % 2 = 0)
    (h : QRows U m A B) :
    ∃ V : ℤ → ℤ → ℤ, Ambient V ∧ QRows V m B A ∧
      ∀ z : Site, Ffun U ((2, m) - z) = Ffun V z - z.1 - 2 * z.2 + (m + 1) := by
  obtain ⟨h00, h10, h01, h11⟩ := h
  have hα : (2 : ℤ) ∣ -m := ⟨-(m / 2), by omega⟩
  refine ⟨reverseGrid U 1 1 (-m) (-m) (-m), ambient_reverse hU _ _ _ _ _ hα, ?_, ?_⟩
  · unfold QRows
    simp only [reverseGrid, show (1 : ℤ) - 0 = 1 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num]
    rw [h00, h10, h01, h11]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro z
    have hV := extrema_of_ambient (ambient_reverse hU 1 1 (-m) (-m) (-m) hα)
    have e := Ffun_reverseGrid (reverseGrid U 1 1 (-m) (-m) (-m)) 1 1 (-m) (-m) (-m) hV
      (by obtain ⟨c, hc⟩ := hα; exact ⟨c, by omega⟩) z
    have hinv : reverseGrid (reverseGrid U 1 1 (-m) (-m) (-m)) 1 1 (-m) (-m) (-m) = U := by
      funext j i
      simp only [reverseGrid, sub_sub_cancel]
      ring
    rw [hinv] at e
    have hQ : ((2 * 1 + -m - 1 + 1 - -m, 1 - 1 - -m) : Site) = (2, m) := by
      ext <;> simp only <;> ring
    rw [hQ] at e
    rw [e]
    norm_num
    ring

/-- The value of `F` on the tile of `Q` given by Lemma "Base readings" (`m` even). -/
private def qF (m x y : ℤ) : ℤ :=
  if x = 2 ∧ y = m then m + 1 else if x = 0 ∧ y = 0 then 0 else min (x + y - 1) y

/-- The sites where Lemma "Base readings" reads `Q`: the origin, its half-turn `(2, m)`, and the
range of Lemma "One square". -/
private def qDom (m x y : ℤ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = m) ∨
    (3 - m ≤ x ∧ x ≤ m - 1 ∧ 0 ≤ y ∧ y ≤ m ∧ 1 ≤ x + y ∧ x + y ≤ m + 1)

/-- Lemma "Base readings" for `Q`: on every ambient grid with the rows of `Q` (corner increases
allowed), `F = qF` on `qDom`. -/
private theorem coreQ {U : ℤ → ℤ → ℤ} (hU : Ambient U) {m A B : ℤ} (hm : 3 ≤ m)
    (hev : m % 2 = 0) (hA : A = 0 ∨ A = 1) (hB : B = 0 ∨ B = 1) (h : QRows U m A B)
    (x y : ℤ) (hd : qDom m x y) : Ffun U (x, y) = qF m x y := by
  obtain ⟨V, hV, hVr, hrefl⟩ := reflQ hU hev h
  obtain ⟨h00, h10, h01, h11⟩ := h
  obtain ⟨o, s⟩ := firstSquare hU hm hA hB h00 h10 h01 h11
  obtain ⟨o', -⟩ := firstSquare hV hm hB hA hVr.1 hVr.2.1 hVr.2.2.1 hVr.2.2.2
  unfold qF
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
  · rw [o, if_neg (by omega), if_pos ⟨rfl, rfl⟩]
  · rw [if_pos ⟨rfl, rfl⟩]
    have := hrefl (0, 0)
    simp only [Prod.mk_sub_mk, sub_zero, o'] at this
    rw [this]; ring
  · rw [if_neg (by omega), if_neg (by omega)]
    exact s x y a1 a2 a3 a4 a5 a6 (by
      by_cases hT : x + y ≤ m
      · exact Or.inl hT
      · right; unfold EvenSite; simp only; omega)

/-! ### The numbers, parts and grids at `3^k` -/

private theorem parents_threes (k : ℕ) :
    parentsAt (List.replicate k Digit.three) = ⟨⟨0, 1⟩, ⟨1, 2 * k + 1⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', parentsAt_append_singleton, ih]
    simp [Parents.step, Parents.current, Parents.combine]; ring

private theorem tileNums_threes (k : ℕ) :
    tileNums 1 (List.replicate k Digit.three) = ⟨0, 1, 1, 2 * k + 2, 1⟩ := by
  simp only [tileNums, chartPair, chartSign, parents_threes, Fraction.det, if_true]
  congr 1; ring

private theorem mem_physPart_P (k : ℕ) (p : ℤ × ℤ) :
    p ∈ physPart (List.replicate k Digit.three) .P ↔
      0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp [physPart, tileNums_threes, normPart, partRegionP, xyBox, TileNums.a]

private theorem mem_physPart_Q (k : ℕ) (p : ℤ × ℤ) :
    p ∈ physPart (List.replicate k Digit.three) .Q ↔
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp [physPart, tileNums_threes, normPart, partRegionQ, xyBox, TileNums.h]

private theorem physical_threes (k : ℕ) : Physical (List.replicate k Digit.three) := by
  rcases k with _ | k
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)

private theorem aFloor_le_of_eq' {m : ℕ} (hm : 0 < m) {x : ℚ} {s : ℤ} (h : (s : ℚ) = x) :
    aFloor m x ≤ s := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 := Int.floor_le (x / m)
  rw [le_div_iff₀ hm'] at h1
  have : (aFloor m x : ℚ) ≤ s := by unfold aFloor; push_cast; linarith
  exact_mod_cast this

private theorem le_aCeil_of_eq' {m : ℕ} (hm : 0 < m) {x : ℚ} {s : ℤ} (h : (s : ℚ) = x) :
    s ≤ aCeil m x := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 := Int.le_ceil (x / m)
  rw [div_le_iff₀ hm'] at h1
  have : (s : ℚ) ≤ aCeil m x := by unfold aCeil; push_cast; linarith
  exact_mod_cast this

/-- A grid equal to a profile all of whose rows are axes is its grid function. -/
private theorem isGridFun_of_rows {L : Profile} {U : ℤ → ℤ → ℤ}
    (hU : ∀ j i, (U j i : ℚ) = L.eval j i) (hax : ∀ i, ∃ k : ℤ, L.hslope i = k) :
    IsGridFun 1 2 L U := by
  have hh : ∀ j i, ((U (j + 1) i - U j i : ℤ) : ℚ) = L.hslope i := by
    intro j i; push_cast; rw [hU, hU]; simp only [Profile.eval, Profile.hslope]; push_cast; ring
  have hv : ∀ j i, ((U j (i + 1) - U j i : ℤ) : ℚ) = L.vslope j := by
    intro j i; push_cast; rw [hU, hU]; simp only [Profile.eval, Profile.vslope]; push_cast; ring
  refine ⟨⟨⟨fun j i => ⟨aFloor_le_of_eq' (by norm_num) (hh j i),
      le_aCeil_of_eq' (by norm_num) (hh j i)⟩,
    fun j i => ⟨aFloor_le_of_eq' (by norm_num) (hv j i),
      le_aCeil_of_eq' (by norm_num) (hv j i)⟩⟩, ?_⟩,
    fun j i _ => hU j i, ⟨0, fun j i => by rw [hU]; simp⟩⟩
  intro j i
  left
  obtain ⟨k, hk⟩ := hax i
  have h1 := hh (j - 1) i
  have h2 := hh j i
  rw [sub_add_cancel, hk] at h1
  rw [hk] at h2
  have e1 : U j i - U (j - 1) i = k := by exact_mod_cast h1
  have e2 : k = U (j + 1) i - U j i := by exact_mod_cast h2.symm
  refine ⟨k, ?_, ?_⟩ <;> push_cast <;> omega

private theorem fracOdd_threes (k : ℕ) :
    StandardClause.fracOdd (List.replicate k Digit.three) = ⟨1, 2 * (k : ℤ) + 2⟩ :=
  (Construction.baseChildren_threes k).2

private theorem fracEven_threes (k : ℕ) :
    StandardClause.fracEven (List.replicate k Digit.three) = ⟨1, 2 * (k : ℤ) + 3⟩ :=
  (Construction.baseChildren_threes k).1

/-- The physical grid of `P` at `3^k` is `(2k + 3) j i`. -/
private theorem physGrid_P_threes (k : ℕ) :
    physGrid (List.replicate k Digit.three) .P = fun j i => (2 * (k : ℤ) + 3) * j * i := by
  refine (eq_gridFun (admissible_physProfile_of _ _) (isGridFun_of_rows (fun j i => ?_)
    (fun i => ⟨(2 * (k : ℤ) + 3) * i, ?_⟩))).symm
  · simp only [physProfile, TileType.frac, fracOdd_threes, numProfile, Profile.eval, sigNum,
      tauNum, kapNum]
    push_cast; ring
  · simp only [physProfile, TileType.frac, fracOdd_threes, numProfile, Profile.hslope, sigNum,
      tauNum, kapNum]
    push_cast; ring

/-- The physical grid of `Q` at `3^k` is `(2k + 4) j i`. -/
private theorem physGrid_Q_threes (k : ℕ) :
    physGrid (List.replicate k Digit.three) .Q = fun j i => (2 * (k : ℤ) + 4) * j * i := by
  refine (eq_gridFun (admissible_physProfile_of _ _) (isGridFun_of_rows (fun j i => ?_)
    (fun i => ⟨(2 * (k : ℤ) + 4) * i, ?_⟩))).symm
  · simp only [physProfile, TileType.frac, fracEven_threes, numProfile, Profile.eval, sigNum,
      tauNum, kapNum]
    push_cast; ring
  · simp only [physProfile, TileType.frac, fracEven_threes, numProfile, Profile.hslope, sigNum,
      tauNum, kapNum]
    push_cast; ring

/-- A grid `m j i` with `m ≥ 3` obeying some grid rules is ambient. -/
private theorem ambient_of_prod {m : ℤ} (hm : 3 ≤ m) {L : Profile}
    (hL : GridRules 1 2 L fun j i => m * j * i) : Ambient fun j i => m * j * i := by
  refine ⟨⟨L, hL⟩, fun i j => ?_⟩
  have : mixed (fun j i => m * j * i) i j = m := by
    unfold mixed Dfun; ring
  rw [this]; exact hm

private theorem ambient_physGrid_P (k : ℕ) :
    Ambient (physGrid (List.replicate k Digit.three) .P) := by
  have h := (gridFun_spec (admissible_physProfile_of (List.replicate k Digit.three) .P)).1
  have e := physGrid_P_threes k
  unfold physGrid at e ⊢
  rw [e] at h ⊢
  exact ambient_of_prod (by omega) h

private theorem ambient_physGrid_Q (k : ℕ) :
    Ambient (physGrid (List.replicate k Digit.three) .Q) := by
  have h := (gridFun_spec (admissible_physProfile_of (List.replicate k Digit.three) .Q)).1
  have e := physGrid_Q_threes k
  unfold physGrid at e ⊢
  rw [e] at h ⊢
  exact ambient_of_prod (by omega) h

/-! ### The rows on an ambient grid agreeing with a variant -/

private theorem rowsP (k : ℕ) {V U : ℤ → ℤ → ℤ}
    (hV : PartVariant (List.replicate k Digit.three) .P V)
    (hag : ∀ p ∈ physPart (List.replicate k Digit.three) .P, U p.1 p.2 = V p.1 p.2) :
    ∃ A B : ℤ, (A = 0 ∨ A = 1) ∧ (B = 0 ∨ B = 1) ∧ PRows U (2 * k + 3) A B := by
  have g : ∀ j i : ℤ, 0 ≤ j → j ≤ 2 → 0 ≤ i → i ≤ 1 → U j i = V j i :=
    fun j i a b c d => hag (j, i) ((mem_physPart_P k _).2 ⟨a, b, c, d⟩)
  have e : ∀ A B, PRows U (2 * k + 3) A B ↔ PRows V (2 * k + 3) A B := by
    intro A B
    unfold PRows
    rw [g 0 0 le_rfl (by norm_num) le_rfl (by norm_num), g 1 0 (by norm_num) (by norm_num) le_rfl
      (by norm_num), g 2 0 (by norm_num) le_rfl le_rfl (by norm_num),
      g 0 1 le_rfl (by norm_num) (by norm_num) le_rfl,
      g 1 1 (by norm_num) (by norm_num) (by norm_num) le_rfl,
      g 2 1 (by norm_num) le_rfl (by norm_num) le_rfl]
  simp only [e]
  rcases hV with rfl | ⟨-, c, hc, rfl⟩
  · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by
      unfold PRows; simp only [physGrid_P_threes]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring⟩
  · simp only [baseCorners, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, 0, Or.inr rfl, Or.inl rfl, by
        unfold PRows; simp only [bump, physGrid_P_threes]; norm_num; ring⟩
    · exact ⟨0, 1, Or.inl rfl, Or.inr rfl, by
        unfold PRows; simp only [bump, physGrid_P_threes]; norm_num; ring⟩

private theorem rowsQ (k : ℕ) {V U : ℤ → ℤ → ℤ}
    (hV : PartVariant (List.replicate k Digit.three) .Q V)
    (hag : ∀ p ∈ physPart (List.replicate k Digit.three) .Q, U p.1 p.2 = V p.1 p.2) :
    ∃ A B : ℤ, (A = 0 ∨ A = 1) ∧ (B = 0 ∨ B = 1) ∧ QRows U (2 * k + 4) A B := by
  have g : ∀ j i : ℤ, 0 ≤ j → j ≤ 1 → 0 ≤ i → i ≤ 1 → U j i = V j i :=
    fun j i a b c d => hag (j, i) ((mem_physPart_Q k _).2 ⟨a, b, c, d⟩)
  have e : ∀ A B, QRows U (2 * k + 4) A B ↔ QRows V (2 * k + 4) A B := by
    intro A B
    unfold QRows
    rw [g 0 0 le_rfl (by norm_num) le_rfl (by norm_num), g 1 0 (by norm_num) le_rfl le_rfl
      (by norm_num), g 0 1 le_rfl (by norm_num) (by norm_num) le_rfl,
      g 1 1 (by norm_num) le_rfl (by norm_num) le_rfl]
  simp only [e]
  rcases hV with rfl | ⟨-, c, hc, rfl⟩
  · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by
      unfold QRows; simp only [physGrid_Q_threes]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring⟩
  · simp only [baseCorners, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, 0, Or.inr rfl, Or.inl rfl, by
        unfold QRows; simp only [bump, physGrid_Q_threes]; norm_num⟩
    · exact ⟨0, 1, Or.inl rfl, Or.inr rfl, by
        unfold QRows; simp only [bump, physGrid_Q_threes]; norm_num⟩

/-! ### The printed base values -/

private theorem family_doms_std (f : Word → JSlice)
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) :
    (f w).tOdd.dom = Standard.oddTile w ∧ (f w).tEven.dom = Standard.evenTile w := by
  obtain ⟨⟨-, -, hT, -⟩, -⟩ := hf w
  obtain ⟨-, -, -, -, -, -, -, -, hdo, hde, -, -⟩ := hT
  exact ⟨hdo, hde⟩

private theorem family_base_cond (f : Word → JSlice)
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (w : Word) (hw : Standard.IsBase w) :
    SurgicalWeak.PaperBaseCond w (f w).tOdd (f w).tEven := by
  obtain ⟨⟨hW, -, hTP, -⟩, -⟩ := hf w
  have h := hW.2.2.1 hw
  have e := hTP.1 hw
  rw [e.1, e.2.1]
  exact h

private theorem isBase_threes (k : ℕ) : Standard.IsBase (List.replicate k Digit.three) :=
  Or.inr (Or.inl fun _ hd => List.eq_of_mem_replicate hd)

/-! ### The printed tiles against the readings -/

/-- The doubled staircase of `3^k`, `k ≥ 1` (Lemma 6.7, `d = m - 1`), is read by `pF`. -/
private theorem ladder_reading {m x y : ℤ} (hm : 5 ≤ m)
    (h : (x, y) ∈ Construction.paperLadderTile (m - 1)) :
    pDom m x y ∧
      Construction.paperLadderValue (m - 1) (x, y) = pF m x y - y * (y + 1) / 2 := by
  simp only [Construction.paperLadderTile, Construction.paperLadderA,
    Construction.paperLadderB, Construction.paperLadderC, Construction.paperLadderD,
    Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq,
    Prod.ext_iff] at h
  refine ⟨by unfold pDom; omega, ?_⟩
  simp only [Construction.paperLadderValue, Construction.paperLadderA,
    Construction.paperLadderB, Set.indicator_apply, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_setOf_eq, Prod.ext_iff, pF]
  generalize y * (y + 1) / 2 = t
  split_ifs <;> omega

/-- The staircase of `3^k` (Lemma 6.2, `d = m - 1`) is read by `qF`. -/
private theorem stair_reading {m x y : ℤ} (hm : 4 ≤ m)
    (h : (x, y) ∈ Construction.paperStairTile (m - 1)) :
    qDom m x y ∧
      Construction.paperStairValue (m - 1) (x, y) = qF m x y - y * (y + 1) / 2 := by
  simp only [Construction.paperStairTile, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_setOf_eq, Prod.ext_iff] at h
  refine ⟨by unfold qDom; omega, ?_⟩
  simp only [Construction.paperStairValue, Prod.ext_iff, qF]
  generalize y * (y + 1) / 2 = t
  split_ifs <;> omega

/-- The near-one staircase of the empty word (Lemma 6.3 with parameter three, read at
`x + (0, 1)`) is read by `pF` with `m = 3`. -/
private theorem nearStair_reading {x y : ℤ} (h : (x, y) ∈ Standard.nstairN 3) :
    pDom 3 x y ∧
      Construction.paperNearStairValue 3 ((x, y) + (0, 1)) = pF 3 x y - y * (y + 1) / 2 := by
  rw [EvenPlusBase.mem_nstairN_iff] at h
  simp only [Standard.nstairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Prod.mk_add_mk, add_zero] at h
  obtain ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, h⟩ := h
  have hx1' : 0 ≤ x := hx1
  have hx2' : x ≤ 4 := by omega
  have hy1' : 0 ≤ y := by omega
  have hy2' : y ≤ 4 := by omega
  simp only [Prod.mk_add_mk, add_zero]
  interval_cases x <;> interval_cases y <;>
    simp_all [pDom, pF, Construction.paperNearStairValue]

/-! ### Lemma "Base readings" and the identification for `P` and `Q` -/

private theorem not_mem_baseOmit_P (u : Word) (z : Site) : z ∉ baseOmit u .P := by
  simp [baseOmit, baseOmitListed]

private theorem not_mem_baseOmit_Q (u : Word) (z : Site) : z ∉ baseOmit u .Q := by
  simp [baseOmit, baseOmitListed]

/-- The odd standard tile at `3^k`, `k ≥ 1`, with its printed values. -/
private theorem oddStd_threes (f : Word → JSlice)
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) (hk : 1 ≤ k) (z : Site)
    (hz : z ∈ TileType.P.tile (List.replicate k Digit.three)) :
    z ∈ Construction.paperLadderTile (2 * (k : ℤ) + 2) ∧
      (TileType.P.odometer f (List.replicate k Digit.three)).val z =
        Construction.paperLadderValue (2 * (k : ℤ) + 2) z := by
  obtain ⟨hd, hv, -, -⟩ := (family_base_cond f hf _ (isBase_threes k)).2.1 k hk rfl
  have hz' : z ∈ (f (List.replicate k Digit.three)).tOdd.dom := by
    rw [(family_doms_std f hf _).1]; exact_mod_cast hz
  refine ⟨(Standard.mem_ladderF_iff_paper (by omega) z).1 (hd ▸ hz'), hv z hz'⟩

/-- The odd standard tile at the empty word with its printed values. -/
private theorem oddStd_nil (f : Word → JSlice)
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (z : Site)
    (hz : z ∈ TileType.P.tile []) :
    z ∈ Standard.nstairN 3 ∧ (TileType.P.odometer f []).val z =
      Construction.paperNearStairValue 3 (z + (0, 1)) := by
  obtain ⟨hd, hv, -, -⟩ := (family_base_cond f hf [] (Or.inl rfl)).1 rfl
  have hz' : z ∈ (f []).tOdd.dom := by
    rw [(family_doms_std f hf _).1]; exact_mod_cast hz
  exact ⟨hd ▸ hz', hv z hz'⟩

/-- The even standard tile at `3^k` with its printed values. -/
private theorem evenStd_threes (f : Word → JSlice)
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) (z : Site)
    (hz : z ∈ TileType.Q.tile (List.replicate k Digit.three)) :
    z ∈ Construction.paperStairTile (2 * (k : ℤ) + 3) ∧
      (TileType.Q.odometer f (List.replicate k Digit.three)).val z =
        Construction.paperStairValue (2 * (k : ℤ) + 3) z := by
  have hbase := family_base_cond f hf _ (isBase_threes k)
  have hz' : z ∈ (f (List.replicate k Digit.three)).tEven.dom := by
    rw [(family_doms_std f hf _).2]; exact_mod_cast hz
  have hc : (f (List.replicate k Digit.three)).tEven.dom = Standard.stairF (2 * (k : ℤ) + 3) ∧
      ∀ x ∈ (f (List.replicate k Digit.three)).tEven.dom,
        (f (List.replicate k Digit.three)).tEven.val x =
          Construction.paperStairValue (2 * (k : ℤ) + 3) x := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨-, -, hd, hv⟩ := hbase.1 rfl
      exact ⟨by simpa using hd, fun x hx => by simpa using hv x hx⟩
    · obtain ⟨-, -, hd, hv⟩ := hbase.2.1 k hk rfl
      exact ⟨hd, hv⟩
  exact ⟨(Standard.mem_stairF_iff_paper (by omega) z).1 (hc.1 ▸ hz'), hc.2 z hz'⟩

/-- **Lemma "Base readings"** for the odd standard `P` at `3^k`, `k ≥ 1` (fl-a 799–823): the
base part, also with a unit increase at its lower left or upper right corner, determines the
tile odometer on the whole tile. -/
theorem baseDetAt_P_threes {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) (hk : 1 ≤ k) :
    BaseDetAt f (List.replicate k Digit.three) .P := by
  refine ⟨0, fun V hV U hU hag z hz => ?_⟩
  obtain ⟨A, B, hA, hB, hr⟩ := rowsP k hV hag
  obtain ⟨ht, hv⟩ := oddStd_threes f hf k hk z hz.1
  obtain ⟨x, y⟩ := z
  obtain ⟨hd, he⟩ := ladder_reading (m := 2 * (k : ℤ) + 3) (by omega)
    (by rw [show 2 * (k : ℤ) + 3 - 1 = 2 * k + 2 by ring]; exact ht)
  rw [show 2 * (k : ℤ) + 3 - 1 = 2 * k + 2 by ring] at he
  show invField U (x, y) = _ + 0
  unfold invField
  rw [coreP hU (by omega) (by omega) hA hB hr x y hd, hv, he]
  ring

/-- **Lemma "Base readings"** for the odd standard `P` at the empty word (fl-a 816–823, the
table for parameter three). -/
theorem baseDetAt_P_nil {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) : BaseDetAt f [] .P := by
  refine ⟨0, fun V hV U hU hag z hz => ?_⟩
  obtain ⟨A, B, hA, hB, hr⟩ := rowsP 0 hV hag
  obtain ⟨ht, hv⟩ := oddStd_nil f hf z hz.1
  obtain ⟨x, y⟩ := z
  obtain ⟨hd, he⟩ := nearStair_reading ht
  show invField U (x, y) = _ + 0
  unfold invField
  rw [coreP (m := 3) hU (by omega) (by omega) hA hB (by simpa using hr) x y hd, hv, he]
  ring

/-- **Lemma "Base readings"** for the odd standard `P` at every base word `3^k`. -/
theorem baseDetAt_P_base {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) :
    BaseDetAt f (List.replicate k Digit.three) .P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact baseDetAt_P_nil hf
  · exact baseDetAt_P_threes hf k hk

/-- **Lemma "Base readings"** for the even standard `Q` at `3^k` (fl-a 808–810): the base part,
also with a unit increase at its lower left or upper right corner, determines the tile odometer
on the whole tile. -/
theorem baseDetAt_Q_threes {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) :
    BaseDetAt f (List.replicate k Digit.three) .Q := by
  refine ⟨0, fun V hV U hU hag z hz => ?_⟩
  obtain ⟨A, B, hA, hB, hr⟩ := rowsQ k hV hag
  obtain ⟨ht, hv⟩ := evenStd_threes f hf k z hz.1
  obtain ⟨x, y⟩ := z
  obtain ⟨hd, he⟩ := stair_reading (m := 2 * (k : ℤ) + 4) (by omega)
    (by rw [show 2 * (k : ℤ) + 4 - 1 = 2 * k + 3 by ring]; exact ht)
  rw [show 2 * (k : ℤ) + 4 - 1 = 2 * k + 3 by ring] at he
  show invField U (x, y) = _ + 0
  unfold invField
  rw [coreQ hU (by omega) (by omega) hA hB hr x y hd, hv, he]
  ring

/-- The base case of the identification for `P` at `3^k`: the physical inverse is the tile
odometer on the whole tile. -/
theorem identAt_P_base {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) :
    IdentAt f (List.replicate k Digit.three) .P := by
  obtain ⟨c, h⟩ := baseDetAt_P_base hf k
  exact ⟨c, fun x hx => h _ (Or.inl rfl) _ (ambient_physGrid_P k) (fun _ _ => rfl) x
    ⟨hx, not_mem_baseOmit_P _ x⟩⟩

/-- The base case of the identification for `P` at `3^k`, `k ≥ 1`. -/
theorem identAt_P_threes {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) (_hk : 1 ≤ k) :
    IdentAt f (List.replicate k Digit.three) .P :=
  identAt_P_base hf k

/-- The base case of the identification for `P` at the empty word. -/
theorem identAt_P_nil {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) : IdentAt f [] .P :=
  identAt_P_base hf 0

/-- The base case of the identification for `Q` at `3^k`: the physical inverse is the tile
odometer on the whole tile. -/
theorem identAt_Q_threes {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (k : ℕ) :
    IdentAt f (List.replicate k Digit.three) .Q := by
  obtain ⟨c, h⟩ := baseDetAt_Q_threes hf k
  exact ⟨c, fun x hx => h _ (Or.inl rfl) _ (ambient_physGrid_Q k) (fun _ _ => rfl) x
    ⟨hx, not_mem_baseOmit_Q _ x⟩⟩

end FLatticePaper.Section9.Ident
