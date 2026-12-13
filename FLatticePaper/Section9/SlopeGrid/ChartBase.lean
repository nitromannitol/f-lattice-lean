import FLatticePaper.Section9.SlopeGrid.ChartInduction

/-! # The base words of the rectangle induction (the proof of Lemma 9.4)

At the physical base word `3^k` the odd parent is `0/1` and the even parent `1/(2k+1)`; at its
turn `2^k` they are `k/(k+1)` and `1/1`. All sizes are one, so the four native profiles in either
chart are `m x y` plus at most a half unit; their grid functions are the profile itself, or the
profile rounded down along the one direction without axes (`J` in chart one, `H` in chart two).
This gives the rows (bases) with `n = 1`, `m = d + 1`, and `C = m ≥ 3` on every square. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper FLatticePaper.Farey

/-! ### Grid functions equal to their profile -/

private theorem aFloor_le_of_eq {m : ℕ} (hm : 0 < m) {x : ℚ} {s : ℤ} (h : (s : ℚ) = x) :
    aFloor m x ≤ s := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 := Int.floor_le (x / m)
  rw [le_div_iff₀ hm'] at h1
  have : (aFloor m x : ℚ) ≤ s := by unfold aFloor; push_cast; linarith
  exact_mod_cast this

private theorem le_aCeil_of_eq {m : ℕ} (hm : 0 < m) {x : ℚ} {s : ℤ} (h : (s : ℚ) = x) :
    s ≤ aCeil m x := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 := Int.le_ceil (x / m)
  rw [div_le_iff₀ hm'] at h1
  have : (s : ℚ) ≤ aCeil m x := by unfold aCeil; push_cast; linarith
  exact_mod_cast this

private theorem aFloor_eq {m : ℕ} (hm : 0 < m) {x : ℚ} {k : ℤ} (h1 : (m : ℚ) * k ≤ x)
    (h2 : x < (m : ℚ) * (k + 1)) : aFloor m x = m * k := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  unfold aFloor
  rw [Int.floor_eq_iff.2 ⟨by rw [le_div_iff₀ hm']; linarith, by rw [div_lt_iff₀ hm']; linarith⟩]

private theorem aCeil_eq {m : ℕ} (hm : 0 < m) {x : ℚ} {k : ℤ} (h1 : (m : ℚ) * (k - 1) < x)
    (h2 : x ≤ (m : ℚ) * k) : aCeil m x = m * k := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  unfold aCeil
  rw [Int.ceil_eq_iff.2 ⟨by rw [lt_div_iff₀ hm']; linarith,
    by rw [div_le_iff₀ hm']; linarith⟩]

private theorem admissible_of {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : Profile}
    {U : ℤ → ℤ → ℤ} (h0 : OnAxis a b L 0 0)
    (hax : ∀ j i, OnAxis a b L j i → (U j i : ℚ) = L.eval j i) : Admissible a b L :=
  ⟨ha, hb, ⟨0, 0, h0⟩, fun j i h => ⟨U j i, (hax j i h).symm⟩⟩

/-- A grid equal to its profile, when every point lies on an axis, is the grid function. -/
private theorem isGridFun_of_eval {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : Profile}
    {U : ℤ → ℤ → ℤ} (hU : ∀ j i, (U j i : ℚ) = L.eval j i)
    (hax : ∀ j i, (∃ k : ℤ, L.hslope i = (a : ℚ) * k) ∨ ∃ k : ℤ, L.vslope j = (b : ℚ) * k) :
    IsGridFun a b L U := by
  have hh : ∀ j i, ((U (j + 1) i - U j i : ℤ) : ℚ) = L.hslope i := by
    intro j i; push_cast; rw [hU, hU]; simp only [Profile.eval, Profile.hslope]; push_cast; ring
  have hv : ∀ j i, ((U j (i + 1) - U j i : ℤ) : ℚ) = L.vslope j := by
    intro j i; push_cast; rw [hU, hU]; simp only [Profile.eval, Profile.vslope]; push_cast; ring
  refine ⟨⟨⟨fun j i => ⟨aFloor_le_of_eq ha (hh j i), le_aCeil_of_eq ha (hh j i)⟩,
    fun j i => ⟨aFloor_le_of_eq hb (hv j i), le_aCeil_of_eq hb (hv j i)⟩⟩, ?_⟩,
    fun j i _ => hU j i, ⟨0, fun j i => by rw [hU]; simp⟩⟩
  intro j i
  rcases hax j i with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    have h1 := hh (j - 1) i
    have h2 := hh j i
    rw [sub_add_cancel, hk] at h1
    rw [hk] at h2
    exact ⟨k, le_of_eq (by exact_mod_cast h1), le_of_eq (by exact_mod_cast h2.symm)⟩
  · right
    have h1 := hv j (i - 1)
    have h2 := hv j i
    rw [sub_add_cancel, hk] at h1
    rw [hk] at h2
    exact ⟨k, le_of_eq (by exact_mod_cast h1), le_of_eq (by exact_mod_cast h2.symm)⟩

private theorem gridFun_of_eval {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : Profile}
    {U : ℤ → ℤ → ℤ} (hU : ∀ j i, (U j i : ℚ) = L.eval j i)
    (hax : ∀ j i, (∃ k : ℤ, L.hslope i = (a : ℚ) * k) ∨ ∃ k : ℤ, L.vslope j = (b : ℚ) * k) :
    gridFun a b L = U := by
  have h0 : OnAxis a b L 0 0 := hax 0 0
  exact (eq_gridFun (admissible_of ha hb h0 (fun j i _ => hU j i))
    (isGridFun_of_eval ha hb hU hax)).symm

/-! ### The two rounded grids -/

private theorem half_cast (j : ℤ) : ((j / 2 : ℤ) : ℚ) = (j : ℚ) / 2 - ((j % 2 : ℤ) : ℚ) / 2 := by
  have h : j = j % 2 + 2 * (j / 2) := by omega
  have : (j : ℚ) = ((j % 2 : ℤ) : ℚ) + 2 * ((j / 2 : ℤ) : ℚ) := by exact_mod_cast h
  linarith

private theorem mod_two (j : ℤ) : j % 2 = 0 ∨ j % 2 = 1 := by omega

private theorem not_axis_half (m t k : ℤ) (hk : (m : ℚ) * t + 1 / 2 = k) : False := by
  have : ((2 * (m * t) + 1 : ℤ) : ℚ) = ((2 * k : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective this
  omega

private theorem even_of_axis (m t k : ℤ) (hm : Odd m) (hk : (m : ℚ) * t = 2 * k) : t % 2 = 0 := by
  have h1 : m * t = 2 * k := by exact_mod_cast hk
  have h2 : Even (m * t) := ⟨k, by omega⟩
  rcases Int.even_mul.1 h2 with h | h
  · exact absurd h (Int.not_even_iff_odd.2 hm)
  · exact Int.even_iff.1 h

/-- In chart one, the profile `m x y + x / 2` with `m` odd has the grid `m x y + ⌊x / 2⌋`. -/
private theorem gridFun_floorJ (m : ℤ) (hm : Odd m) :
    gridFun 1 2 ⟨m, 0, 1 / 2, 0⟩ = fun j i => m * j * i + j / 2 := by
  set L : Profile := ⟨m, 0, 1 / 2, 0⟩
  set U : ℤ → ℤ → ℤ := fun j i => m * j * i + j / 2
  have hev : ∀ j i, L.eval j i = m * i * j + j / 2 := by
    intro j i; simp only [L, Profile.eval]; ring
  have hhd : ∀ j i, U (j + 1) i - U j i = m * i + ((j + 1) / 2 - j / 2) := by
    intro j i; simp only [U]; ring
  have hvd : ∀ j i, U j (i + 1) - U j i = m * j := by intro j i; simp only [U]; ring
  -- no row is an axis; the columns `j` even are the axes
  have hrow : ∀ i, ¬ IsHAxis 1 L i := by
    rintro i ⟨k, hk⟩
    exact not_axis_half m i k (by simp only [L, Profile.hslope] at hk; push_cast at hk; linarith)
  have hcol : ∀ j, IsVAxis 2 L j → j % 2 = 0 := by
    rintro j ⟨k, hk⟩
    exact even_of_axis m j k hm (by simp only [L, Profile.vslope] at hk; push_cast at hk; linarith)
  have hax : ∀ j i, OnAxis 1 2 L j i → (U j i : ℚ) = L.eval j i := by
    rintro j i (h | h)
    · exact absurd h (hrow i)
    · have h0 := hcol j h
      simp only [U]; push_cast; rw [half_cast, hev, h0]; push_cast; ring
  have h00 : OnAxis 1 2 L 0 0 := Or.inr ⟨0, by simp [L, Profile.vslope]⟩
  have hadm := admissible_of (by norm_num) (by norm_num) h00 hax
  refine (eq_gridFun hadm ⟨⟨⟨fun j i => ?_, fun j i => ?_⟩, fun j i => ?_⟩, hax, ⟨1, ?_⟩⟩).symm
  · -- horizontal: the slope `m i + 1/2` has floor `m i` and ceiling `m i + 1`
    have hf : aFloor 1 (L.hslope i) = 1 * (m * i) := by
      apply aFloor_eq (by norm_num) <;> (simp only [L, Profile.hslope]; push_cast; linarith)
    have hc : aCeil 1 (L.hslope i) = 1 * (m * i + 1) := by
      apply aCeil_eq (by norm_num) <;> (simp only [L, Profile.hslope]; push_cast; linarith)
    rw [hf, hc, hhd]
    have : 0 ≤ (j + 1) / 2 - j / 2 ∧ (j + 1) / 2 - j / 2 ≤ 1 := by omega
    constructor <;> linarith
  · -- vertical: the difference is the slope `m j` itself
    have hd : ((U j (i + 1) - U j i : ℤ) : ℚ) = L.vslope j := by
      rw [hvd]; simp only [L, Profile.vslope]; push_cast; ring
    exact ⟨aFloor_le_of_eq (by norm_num) hd, le_aCeil_of_eq (by norm_num) hd⟩
  · -- support: vertically at even columns, horizontally at odd ones
    rcases mod_two j with h | h
    · right
      obtain ⟨t, rfl⟩ : ∃ t, j = 2 * t := ⟨j / 2, by omega⟩
      refine ⟨m * t, le_of_eq ?_, le_of_eq ?_⟩
      · have := hvd (2 * t) (i - 1); rw [sub_add_cancel] at this; rw [this]; push_cast; ring
      · rw [hvd]; push_cast; ring
    · left
      refine ⟨m * i, le_of_eq ?_, ?_⟩
      · have := hhd (j - 1) i; rw [sub_add_cancel] at this; rw [this]
        have : j / 2 - (j - 1) / 2 = 0 := by omega
        rw [this]; push_cast; ring
      · rw [hhd]
        have : (j + 1) / 2 - j / 2 = 1 := by omega
        rw [this]; push_cast; linarith
  · intro j i
    have e : L.eval j i - (U j i : ℚ) = ((j % 2 : ℤ) : ℚ) / 2 := by
      simp only [U]; push_cast; rw [half_cast, hev]; ring
    rw [e]
    rcases mod_two j with h | h <;> rw [h] <;> norm_num [abs_le]

/-- In chart two, the profile `m x y + y / 2` (index `x`) with `m` odd has the grid
`m x y + ⌊y / 2⌋`. -/
private theorem gridFun_floorH (m : ℤ) (hm : Odd m) :
    gridFun 2 1 ⟨m, 1 / 2, 0, 0⟩ = fun j i => m * j * i + i / 2 := by
  set L : Profile := ⟨m, 1 / 2, 0, 0⟩
  set U : ℤ → ℤ → ℤ := fun j i => m * j * i + i / 2
  have hev : ∀ j i, L.eval j i = m * i * j + i / 2 := by
    intro j i; simp only [L, Profile.eval]; ring
  have hvd : ∀ j i, U j (i + 1) - U j i = m * j + ((i + 1) / 2 - i / 2) := by
    intro j i; simp only [U]; ring
  have hhd : ∀ j i, U (j + 1) i - U j i = m * i := by intro j i; simp only [U]; ring
  have hcol : ∀ j, ¬ IsVAxis 1 L j := by
    rintro j ⟨k, hk⟩
    exact not_axis_half m j k (by simp only [L, Profile.vslope] at hk; push_cast at hk; linarith)
  have hrow : ∀ i, IsHAxis 2 L i → i % 2 = 0 := by
    rintro i ⟨k, hk⟩
    exact even_of_axis m i k hm (by simp only [L, Profile.hslope] at hk; push_cast at hk; linarith)
  have hax : ∀ j i, OnAxis 2 1 L j i → (U j i : ℚ) = L.eval j i := by
    rintro j i (h | h)
    · have h0 := hrow i h
      simp only [U]; push_cast; rw [half_cast, hev, h0]; push_cast; ring
    · exact absurd h (hcol j)
  have h00 : OnAxis 2 1 L 0 0 := Or.inl ⟨0, by simp [L, Profile.hslope]⟩
  have hadm := admissible_of (by norm_num) (by norm_num) h00 hax
  refine (eq_gridFun hadm ⟨⟨⟨fun j i => ?_, fun j i => ?_⟩, fun j i => ?_⟩, hax, ⟨1, ?_⟩⟩).symm
  · have hd : ((U (j + 1) i - U j i : ℤ) : ℚ) = L.hslope i := by
      rw [hhd]; simp only [L, Profile.hslope]; push_cast; ring
    exact ⟨aFloor_le_of_eq (by norm_num) hd, le_aCeil_of_eq (by norm_num) hd⟩
  · have hf : aFloor 1 (L.vslope j) = 1 * (m * j) := by
      apply aFloor_eq (by norm_num) <;> (simp only [L, Profile.vslope]; push_cast; linarith)
    have hc : aCeil 1 (L.vslope j) = 1 * (m * j + 1) := by
      apply aCeil_eq (by norm_num) <;> (simp only [L, Profile.vslope]; push_cast; linarith)
    rw [hf, hc, hvd]
    have : 0 ≤ (i + 1) / 2 - i / 2 ∧ (i + 1) / 2 - i / 2 ≤ 1 := by omega
    constructor <;> linarith
  · rcases mod_two i with h | h
    · left
      obtain ⟨t, rfl⟩ : ∃ t, i = 2 * t := ⟨i / 2, by omega⟩
      refine ⟨m * t, le_of_eq ?_, le_of_eq ?_⟩
      · have := hhd (j - 1) (2 * t); rw [sub_add_cancel] at this; rw [this]; push_cast; ring
      · rw [hhd]; push_cast; ring
    · right
      refine ⟨m * j, le_of_eq ?_, ?_⟩
      · have := hvd j (i - 1); rw [sub_add_cancel] at this; rw [this]
        have : i / 2 - (i - 1) / 2 = 0 := by omega
        rw [this]; push_cast; ring
      · rw [hvd]
        have : (i + 1) / 2 - i / 2 = 1 := by omega
        rw [this]; push_cast; linarith
  · intro j i
    have e : L.eval j i - (U j i : ℚ) = ((i % 2 : ℤ) : ℚ) / 2 := by
      simp only [U]; push_cast; rw [half_cast, hev]; ring
    rw [e]
    rcases mod_two i with h | h <;> rw [h] <;> norm_num [abs_le]

/-! ### The numbers at `3^k` and `2^k` -/

private theorem parents_three (k : ℕ) :
    parentsAt (List.replicate k Digit.three) = ⟨⟨0, 1⟩, ⟨1, 2 * k + 1⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', parentsAt_append_singleton, ih]
    simp [Parents.step, Parents.current, Parents.combine]; ring

private theorem parents_two (k : ℕ) :
    parentsAt (List.replicate k Digit.two) = ⟨⟨k, k + 1⟩, ⟨1, 1⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', parentsAt_append_singleton, ih]
    simp [Parents.step, Parents.current, Parents.combine]

private theorem tileNums_three (k : ℕ) :
    tileNums 1 (List.replicate k Digit.three) = ⟨0, 1, 1, 2 * k + 2, 1⟩ := by
  simp only [tileNums, chartPair, chartSign, parents_three, Fraction.det, if_true]
  congr 1; ring

private theorem tileNums_two (k : ℕ) :
    tileNums 2 (List.replicate k Digit.two) = ⟨1, 0, -(k + 1), -1, 1⟩ := by
  simp only [tileNums, chartPair, chartSign, parents_two, Fraction.det]
  norm_num

/-! ### The eight grids -/

section Grids

variable (k : ℕ)

private theorem gridP_three :
    chartGrid 1 (nativeP 1 (tileNums 1 (List.replicate k Digit.three))) =
      fun j i : ℤ => (2 * (k : ℤ) + 3) * j * i := by
  rw [show chartGrid 1 = gridFun 1 2 from rfl, tileNums_three]
  apply gridFun_of_eval (by norm_num) (by norm_num)
  · intro j i
    simp only [nativeP, xyProfile, Profile.eval, TileNums.wa, TileNums.a]; push_cast; ring
  · intro j i; left; exact ⟨(2 * (k : ℤ) + 3) * i, by
      simp only [nativeP, xyProfile, Profile.hslope, TileNums.wa, TileNums.a]; push_cast; ring⟩

private theorem gridQ_three :
    chartGrid 1 (nativeQ 1 (tileNums 1 (List.replicate k Digit.three))) =
      fun j i : ℤ => (2 * (k : ℤ) + 4) * j * i := by
  rw [show chartGrid 1 = gridFun 1 2 from rfl, tileNums_three]
  apply gridFun_of_eval (by norm_num) (by norm_num)
  · intro j i
    simp only [nativeQ, xyProfile, Profile.eval, TileNums.wh, TileNums.h]; push_cast; ring
  · intro j i; left; exact ⟨(2 * (k : ℤ) + 4) * i, by
      simp only [nativeQ, xyProfile, Profile.hslope, TileNums.wh, TileNums.h]; push_cast; ring⟩

private theorem gridH_three :
    chartGrid 1 (nativeH 1 (tileNums 1 (List.replicate k Digit.three))) =
      fun j i : ℤ => (2 * (k : ℤ) + 4) * j * i + i := by
  rw [show chartGrid 1 = gridFun 1 2 from rfl, tileNums_three]
  apply gridFun_of_eval (by norm_num) (by norm_num)
  · intro j i
    simp only [nativeH, xyProfile, Profile.eval, TileNums.wh, TileNums.h]; push_cast; ring
  · intro j i; left; exact ⟨(2 * (k : ℤ) + 4) * i, by
      simp only [nativeH, xyProfile, Profile.hslope, TileNums.wh, TileNums.h]; push_cast; ring⟩

private theorem gridJ_three :
    chartGrid 1 (nativeJ 1 (tileNums 1 (List.replicate k Digit.three))) =
      fun j i : ℤ => (2 * (k : ℤ) + 3) * j * i + j / 2 := by
  have hL : nativeJ 1 (tileNums 1 (List.replicate k Digit.three)) =
      ⟨((2 * k + 3 : ℤ) : ℚ), 0, 1 / 2, 0⟩ := by
    rw [tileNums_three]; simp [nativeJ, xyProfile, TileNums.wa, TileNums.a]; ring
  rw [show chartGrid 1 = gridFun 1 2 from rfl, hL]
  exact gridFun_floorJ (2 * (k : ℤ) + 3) ⟨(k : ℤ) + 1, by ring⟩

private theorem gridP_two :
    chartGrid 2 (nativeP 2 (tileNums 2 (List.replicate k Digit.two))) =
      fun j i : ℤ => -(2 * (k : ℤ) + 4) * j * i := by
  rw [show chartGrid 2 = gridFun 2 1 from rfl, tileNums_two]
  apply gridFun_of_eval (by norm_num) (by norm_num)
  · intro j i
    simp only [nativeP, xyProfile, Profile.eval, TileNums.wa, TileNums.a]; push_cast; ring
  · intro j i; left; exact ⟨-((k : ℤ) + 2) * i, by
      simp only [nativeP, xyProfile, Profile.hslope, TileNums.wa, TileNums.a]; push_cast; ring⟩

private theorem gridQ_two :
    chartGrid 2 (nativeQ 2 (tileNums 2 (List.replicate k Digit.two))) =
      fun j i : ℤ => -(2 * (k : ℤ) + 3) * j * i := by
  rw [show chartGrid 2 = gridFun 2 1 from rfl, tileNums_two]
  apply gridFun_of_eval (by norm_num) (by norm_num)
  · intro j i
    simp only [nativeQ, xyProfile, Profile.eval, TileNums.wh, TileNums.h]; push_cast; ring
  · intro j i; right; exact ⟨-(2 * (k : ℤ) + 3) * j, by
      simp only [nativeQ, xyProfile, Profile.vslope, TileNums.wh, TileNums.h]; push_cast; ring⟩

private theorem gridH_two :
    chartGrid 2 (nativeH 2 (tileNums 2 (List.replicate k Digit.two))) =
      fun j i : ℤ => -(2 * (k : ℤ) + 3) * j * i + i / 2 := by
  have hL : nativeH 2 (tileNums 2 (List.replicate k Digit.two)) =
      ⟨((-(2 * (k : ℤ) + 3) : ℤ) : ℚ), 1 / 2, 0, 0⟩ := by
    rw [tileNums_two]; simp [nativeH, xyProfile, TileNums.wh, TileNums.h]; ring
  rw [show chartGrid 2 = gridFun 2 1 from rfl, hL]
  exact gridFun_floorH (-(2 * (k : ℤ) + 3)) ⟨-((k : ℤ) + 2), by ring⟩

private theorem gridJ_two :
    chartGrid 2 (nativeJ 2 (tileNums 2 (List.replicate k Digit.two))) =
      fun j i : ℤ => -(2 * (k : ℤ) + 4) * j * i + j := by
  rw [show chartGrid 2 = gridFun 2 1 from rfl, tileNums_two]
  apply gridFun_of_eval (by norm_num) (by norm_num)
  · intro j i
    simp only [nativeJ, xyProfile, Profile.eval, TileNums.wa, TileNums.a]; push_cast; ring
  · intro j i; right; exact ⟨-(2 * (k : ℤ) + 4) * j, by
      simp only [nativeJ, xyProfile, Profile.vslope, TileNums.wa, TileNums.a]; push_cast; ring⟩

end Grids

/-! ### The base case -/

private theorem mixedGood_of {σ m : ℤ} {V : ℤ → ℤ → ℤ} (h : ∀ j i, sqMixed V j i = m)
    (hm : 3 ≤ σ * m) : MixedGood σ V := fun j i => by rw [h]; exact hm

/-- The rows (bases) at `3^k`, and `C = m ≥ 3` on all four grids at `3^k` (chart one) and at its
turn `2^k` (chart two) (the proof of Lemma 9.4). -/
theorem baseStatement : BaseStatement := by
  intro k
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  refine ⟨?_, ?_, ?_⟩
  · have hmo :
        ((parentsAt (List.replicate k Digit.three)).current .odd).den + 1 = 2 * (k : ℤ) + 3 := by
      rw [parents_three]; simp [Parents.current, Parents.combine]; ring
    have hme :
        ((parentsAt (List.replicate k Digit.three)).current .even).den + 1 = 2 * (k : ℤ) + 4 := by
      rw [parents_three]; simp [Parents.current, Parents.combine]; ring
    simp only [BaseRows, hmo, hme, gridP_three, gridQ_three, gridJ_three, gridH_three]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> norm_num <;> ring
  · refine ⟨mixedGood_of (m := 2 * (k : ℤ) + 3) (fun j i => ?_) ?_,
      mixedGood_of (m := 2 * (k : ℤ) + 4) (fun j i => ?_) ?_,
      mixedGood_of (m := 2 * (k : ℤ) + 3) (fun j i => ?_) ?_,
      mixedGood_of (m := 2 * (k : ℤ) + 4) (fun j i => ?_) ?_⟩ <;>
      simp only [chartOrient, if_true, one_mul, sqMixed, gridP_three, gridQ_three, gridJ_three,
        gridH_three] <;> first | omega | ring
  · have ho : chartOrient 2 = -1 := rfl
    refine ⟨mixedGood_of (m := -(2 * (k : ℤ) + 4)) (fun j i => ?_) ?_,
      mixedGood_of (m := -(2 * (k : ℤ) + 3)) (fun j i => ?_) ?_,
      mixedGood_of (m := -(2 * (k : ℤ) + 4)) (fun j i => ?_) ?_,
      mixedGood_of (m := -(2 * (k : ℤ) + 3)) (fun j i => ?_) ?_⟩ <;>
      simp only [ho, sqMixed, gridP_two, gridQ_two, gridJ_two, gridH_two] <;>
      first | omega | ring

end FLatticePaper.Section9.SlopeGrid
