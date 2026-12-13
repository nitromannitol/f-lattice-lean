import FLatticePaper.Section9.SlopeGrid.ChartRect

/-! # Coverage of the period box by the pieces (the proof of Lemma 9.4)

Modulo the periods every elementary square lies in one piece. In `x`-units the lower pieces
`F_* = [0,g]²`, `P_k = [u_k, u_k + 2a] × [0, a]`, `S_* = [2a, 2a+c] × [a, a+c]`, their opposites
under `(x, y) ↦ (2a - x, h - y)`, and the strip parts `J_k` cover:

* the column `0 ≤ x ≤ 2a`, `0 ≤ y ≤ h`: `F_*`, `P_0` below, their opposites above, and the strip
  in between;
* the right block `2a ≤ x ≤ 2a + c`: `P_k` for `y ≤ a` and `S_*` for `a ≤ y ≤ a + c`;
* the left block `-c ≤ x ≤ 0`: the opposites of the right block.

For `P` (`ε = 0`, `h = a + c`) the box `[-c, 2a + c] × [0, h]` is one period box (`2h × h`). For
`H` (`ε = 1`, `h = 2a + c`) the period box is `[0, 2a + c] × [0, h]`; its corner
`[2a, 2a + c] × [h - a, h]` is one horizontal period away from the opposite of `P_N`. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

/-- An index square whose `x`-range and `y`-range lie in those of a box lies in the box. -/
theorem square_subset_xyBox {r : ℕ} {x0 x1 y0 y1 j i : ℤ} (h1 : x0 ≤ (r : ℤ) * j)
    (h2 : (r : ℤ) * j + r ≤ x1) (h3 : y0 ≤ i) (h4 : i + 1 ≤ y1) :
    square j i ⊆ xyBox r x0 x1 y0 y1 := by
  have h0 : (0 : ℤ) ≤ r := by positivity
  intro p hp
  simp only [square, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp only [xyBox, Set.mem_setOf_eq, mul_add, mul_one] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

namespace RectData

variable (D : RectData)

/-- The square at `(j, i)` lies in some piece. -/
def Covered (j i : ℤ) : Prop := ∃ P ∈ D.pieces, square j i ⊆ P.region

/-- The square at `(j, i)` lies in some lower piece. -/
def LowCovered (j i : ℤ) : Prop := ∃ P ∈ D.lowerPieces, square j i ⊆ P.region

variable {D}

theorem Covered.of_low {j i : ℤ} (h : D.LowCovered j i) : D.Covered j i := by
  obtain ⟨P, hP, hs⟩ := h
  exact ⟨P, List.mem_append_left _ (List.mem_append_left _ hP), hs⟩

/-- A square whose opposite square lies in a lower piece lies in the opposite piece. -/
theorem Covered.of_opp {j i : ℤ} (h : D.LowCovered (D.ix (2 * D.a) - j - 1) (D.h - i - 1)) :
    D.Covered j i := by
  obtain ⟨P, hP, hs⟩ := h
  refine ⟨D.oppPiece P,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hP)), ?_⟩
  intro p hp
  show D.oppPt p ∈ P.region
  apply hs
  simp only [square, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
  simp only [oppPt]
  rcases hp with rfl | rfl | rfl | rfl
  · right; right; right; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · right; right; left; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · right; left; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · left; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-! ### Arithmetic of the data -/

private theorem Valid.a_pos (hV : D.Valid) : 1 ≤ D.a := by
  have := hV.z_nonneg; have := hV.q_nonneg
  unfold a
  by_cases hz : D.z = 0
  · have := (hV.z_zero hz).2; omega
  · omega

private theorem Valid.r_pos (hV : D.Valid) : (1 : ℤ) ≤ D.r := by
  rcases hV.r_cases with h | h <;> simp [h]

theorem Valid.q_le_a (hV : D.Valid) : D.q ≤ D.a := by
  have := hV.z_nonneg; unfold a; omega

theorem Valid.g_bounds (hV : D.Valid) : D.q ≤ D.g ∧ D.g ≤ 2 * D.a - D.q := by
  have := hV.z_nonneg; have := hV.q_nonneg
  unfold g a
  cases D.one <;> simp <;> omega

/-- In chart two the abscissae `g`, `q` are even and `a` is odd. -/
theorem Valid.parity (hV : D.Valid) (hr : D.r = 2) : D.g % 2 = 0 ∧ D.q % 2 = 0 ∧ D.a % 2 = 1 := by
  obtain ⟨ha, hq, -⟩ := hV.chart_two hr
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨q', hq'⟩ := hq
  refine ⟨?_, by omega, by omega⟩
  unfold g
  cases D.one <;> simp
  · omega
  · unfold a at ha' ⊢; omega

theorem c_eq : D.c = D.g + 2 * ((D.N : ℤ) * D.a) := by unfold c; ring

theorem h_eq : D.h = 2 * ((D.N : ℤ) * D.a) + ((D.eps : ℤ) + 1) * D.a + D.g := by
  unfold h t; push_cast; ring

theorem Valid.h_eq_cases (hV : D.Valid) :
    (D.eps = 0 ∧ D.h = 2 * ((D.N : ℤ) * D.a) + D.a + D.g) ∨
      (D.eps = 1 ∧ D.h = 2 * ((D.N : ℤ) * D.a) + 2 * D.a + D.g) := by
  rw [h_eq]
  have := hV.eps_le
  rcases (by omega : D.eps = 0 ∨ D.eps = 1) with he | he <;> simp [he]

theorem Valid.Na_cases (hV : D.Valid) :
    (D.N = 0 ∧ (D.N : ℤ) * D.a = 0) ∨ (1 ≤ D.N ∧ D.a ≤ (D.N : ℤ) * D.a) := by
  rcases Nat.eq_zero_or_pos D.N with hN | hN
  · left; simp [hN]
  · right; refine ⟨hN, ?_⟩
    have := hV.a_pos
    have : (1 : ℤ) ≤ D.N := by exact_mod_cast hN
    nlinarith

/-- `r · ix x = x` when `x` is a multiple of `r ∈ {1, 2}`. -/
private theorem Valid.r_mul_ix (hV : D.Valid) {x : ℤ} (hx : D.r = 2 → x % 2 = 0) :
    (D.r : ℤ) * D.ix x = x := by
  unfold ix
  rcases hV.r_cases with h | h
  · simp [h]
  · simp only [h, Nat.cast_ofNat]; have := hx h; omega

/-- `t a = h - a - g`. -/
theorem ta_eq : (D.t : ℤ) * D.a = D.h - D.a - D.g := by unfold h; ring

/-! ### Covering by the individual pieces -/

theorem lowCovered_F (hV : D.Valid) {j i : ℤ} (h1 : 0 ≤ (D.r : ℤ) * j)
    (h2 : (D.r : ℤ) * j + D.r ≤ D.g) (h3 : 0 ≤ i) (h4 : i + 1 ≤ D.g) : D.LowCovered j i := by
  have hr := hV.r_pos
  have hg : D.g ≠ 0 := by omega
  refine ⟨D.pieceF, ?_, square_subset_xyBox h1 h2 h3 h4⟩
  simp [lowerPieces, hg]

theorem lowCovered_S {j i : ℤ} (h1 : 2 * D.a ≤ (D.r : ℤ) * j)
    (h2 : (D.r : ℤ) * j + D.r ≤ 2 * D.a + D.c) (h3 : D.a ≤ i) (h4 : i + 1 ≤ D.a + D.c) :
    D.LowCovered j i :=
  ⟨D.pieceS, by simp [lowerPieces], square_subset_xyBox h1 h2 h3 h4⟩

theorem lowCovered_P (hV : D.Valid) {j i : ℤ} (h1 : D.g ≤ (D.r : ℤ) * j)
    (h2 : (D.r : ℤ) * j + D.r ≤ D.g + 2 * ((D.N : ℤ) + 1) * D.a) (h3 : 0 ≤ i)
    (h4 : i + 1 ≤ D.a) : D.LowCovered j i := by
  have ha := hV.a_pos
  set X := (D.r : ℤ) * j with hX
  set m := (X - D.g) / (2 * D.a) with hm
  have hdiv := Int.mul_ediv_add_emod (X - D.g) (2 * D.a)
  have hmod0 := Int.emod_nonneg (X - D.g) (by omega : 2 * D.a ≠ 0)
  have hmod1 := Int.emod_lt_of_pos (X - D.g) (by omega : 0 < 2 * D.a)
  rw [← hm] at hdiv
  set e := (X - D.g) % (2 * D.a) with he
  have hm0 : 0 ≤ m := by
    by_contra hneg
    have : 2 * D.a * m ≤ 2 * D.a * (-1) := by
      apply mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  have hmN : m ≤ D.N := by
    by_contra hlt
    have : 2 * D.a * ((D.N : ℤ) + 1) ≤ 2 * D.a * m :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have := hV.r_pos
    linarith
  -- the right end: `X + r ≤ u_m + 2a`
  have hend : X + D.r ≤ D.g + 2 * D.a * m + 2 * D.a := by
    rcases hV.r_cases with hr | hr
    · rw [hr]; push_cast; omega
    · obtain ⟨hg2, -, -⟩ := hV.parity hr
      have hX2 : X % 2 = 0 := by rw [hX, hr]; push_cast; omega
      have : e % 2 = 0 := by
        have : e = X - D.g - 2 * (D.a * m) := by rw [← hdiv]; ring
        omega
      rw [hr]; push_cast
      have : 2 * D.a * m = 2 * (D.a * m) := by ring
      omega
  refine ⟨D.pieceP m.toNat, ?_, ?_⟩
  · simp only [lowerPieces, List.mem_append, List.mem_map, List.mem_range]
    left; right; exact ⟨m.toNat, by omega, rfl⟩
  · apply square_subset_xyBox _ _ h3 h4
    · simp only [uP, Int.toNat_of_nonneg hm0]; linarith
    · simp only [uP, Int.toNat_of_nonneg hm0]; linarith

theorem covered_J (k : ℕ) (hk : k < D.t) {j i : ℤ}
    (hs : square j i ⊆ D.regionJ k) : D.Covered j i := by
  refine ⟨D.pieceJ k, ?_, hs⟩
  simp only [pieces, stripPieces, List.mem_append, List.mem_map, List.mem_range]
  right; exact ⟨k, hk, rfl⟩

/-- The strip index `k` with `y₀ + k a ≤ i < y₀ + (k + 1) a`, `0 ≤ k < t`. -/
theorem strip_index (hV : D.Valid) {y0 i : ℤ} (h3 : y0 ≤ i)
    (h4 : i + 1 ≤ y0 + (D.t : ℤ) * D.a) :
    ∃ k : ℕ, k < D.t ∧ y0 + (k : ℤ) * D.a ≤ i ∧ i + 1 ≤ y0 + D.a + (k : ℤ) * D.a := by
  have ha := hV.a_pos
  set m := (i - y0) / D.a with hm
  have hdiv := Int.mul_ediv_add_emod (i - y0) D.a
  have hmod0 := Int.emod_nonneg (i - y0) (by omega : D.a ≠ 0)
  have hmod1 := Int.emod_lt_of_pos (i - y0) (by omega : 0 < D.a)
  rw [← hm] at hdiv
  have hm0 : 0 ≤ m := by
    by_contra hneg
    have : D.a * m ≤ D.a * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  have hmt : m < D.t := by
    by_contra hlt
    have : D.a * (D.t : ℤ) ≤ D.a * m := mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  refine ⟨m.toNat, by omega, ?_, ?_⟩ <;> rw [Int.toNat_of_nonneg hm0] <;> linarith

theorem covered_J1 (hV : D.Valid) {j i : ℤ} (h1 : 0 ≤ (D.r : ℤ) * j)
    (h2 : (D.r : ℤ) * j + D.r ≤ 2 * D.a - D.q) (h3 : D.g ≤ i) (h4 : i + 1 ≤ D.h - D.a) :
    D.Covered j i := by
  obtain ⟨k, hk, hk1, hk2⟩ := strip_index hV h3 (by rw [ta_eq]; linarith)
  exact covered_J k hk ((square_subset_xyBox h1 h2 hk1 hk2).trans Set.subset_union_left)

theorem covered_J2 (hV : D.Valid) {j i : ℤ} (h1 : D.q ≤ (D.r : ℤ) * j)
    (h2 : (D.r : ℤ) * j + D.r ≤ 2 * D.a) (h3 : D.a ≤ i) (h4 : i + 1 ≤ D.h - D.g) :
    D.Covered j i := by
  obtain ⟨k, hk, hk1, hk2⟩ := strip_index hV h3 (by rw [ta_eq]; linarith)
  exact covered_J k hk ((square_subset_xyBox h1 (by linarith) hk1
    (by linarith)).trans Set.subset_union_right)


theorem g_cases : D.g = 2 * D.a - D.q ∨ D.g = D.q := by
  unfold g a; cases D.one <;> simp; omega

/-! ### The period box -/

/-- On the box `[-c, 2a + c] × [0, h]`, minus its left part below `h - a - c` and its right part
above `a + c` (both empty for `P`), every square lies in a piece. -/
theorem covered_box (hV : D.Valid) {j i : ℤ} (hx0 : -D.c ≤ (D.r : ℤ) * j)
    (hx1 : (D.r : ℤ) * j + D.r ≤ 2 * D.a + D.c) (hi0 : 0 ≤ i) (hi1 : i + 1 ≤ D.h)
    (hl : (D.r : ℤ) * j < 0 → D.h - D.a - D.c ≤ i)
    (hrt : 2 * D.a ≤ (D.r : ℤ) * j → i + 1 ≤ D.a + D.c) : D.Covered j i := by
  have ha := hV.a_pos
  have hqa := hV.q_le_a
  have hq0 := hV.q_nonneg
  have hgb := hV.g_bounds
  have hgc := g_cases (D := D)
  have hgz := hV.g_zero
  have hNa := hV.Na_cases
  have hhc := hV.h_eq_cases
  have hc := c_eq (D := D)
  have hP2 : D.g + 2 * ((D.N : ℤ) + 1) * D.a = D.g + 2 * ((D.N : ℤ) * D.a) + 2 * D.a := by ring
  have hA : (D.r : ℤ) * D.ix (2 * D.a) = 2 * D.a := hV.r_mul_ix (fun _ => by omega)
  have hj' : (D.r : ℤ) * (D.ix (2 * D.a) - j - 1) = 2 * D.a - D.r * j - D.r := by
    rw [mul_sub, mul_sub, hA]; ring
  have hpar : D.r = 1 ∨ (D.r = 2 ∧ ((D.r : ℤ) * j) % 2 = 0 ∧ D.g % 2 = 0 ∧ D.q % 2 = 0) := by
    rcases hV.r_cases with hr | hr
    · exact Or.inl hr
    · obtain ⟨h1, h2, -⟩ := hV.parity hr
      exact Or.inr ⟨hr, by rw [hr]; push_cast; omega, h1, h2⟩
  have hgN : D.g = 0 → 1 ≤ D.N := hgz
  set X := (D.r : ℤ) * j with hX
  set M := (D.N : ℤ) * D.a with hM
  by_cases hneg : X < 0
  · -- the left block: opposite of the right block
    apply Covered.of_opp
    have hl' := hl hneg
    by_cases hb : D.h - i - 1 + 1 ≤ D.a
    · exact lowCovered_P hV (by rw [hj']; omega) (by rw [hj', hP2]; omega) (by omega) hb
    · exact lowCovered_S (by rw [hj']; omega) (by rw [hj']; omega) (by omega) (by omega)
  by_cases hpos : 2 * D.a ≤ X
  · -- the right block
    by_cases hb : i + 1 ≤ D.a
    · exact Covered.of_low (lowCovered_P hV (by omega) (by rw [hP2]; omega) hi0 hb)
    · exact Covered.of_low (lowCovered_S hpos (by omega) (by omega) (hrt hpos))
  -- the column `0 ≤ x ≤ 2a`
  by_cases hF : X + D.r ≤ D.g ∧ i + 1 ≤ D.g
  · exact Covered.of_low (lowCovered_F hV (by omega) hF.1 hi0 hF.2)
  by_cases hP : D.g ≤ X ∧ i + 1 ≤ D.a
  · exact Covered.of_low (lowCovered_P hV hP.1 (by rw [hP2]; omega) hi0 hP.2)
  by_cases hoF : 2 * D.a - D.g ≤ X ∧ D.h - D.g ≤ i
  · exact Covered.of_opp
      (lowCovered_F hV (by rw [hj']; omega) (by rw [hj']; omega) (by omega) (by omega))
  by_cases hoP : X + D.r ≤ 2 * D.a - D.g ∧ D.h - D.a ≤ i
  · exact Covered.of_opp
      (lowCovered_P hV (by rw [hj']; omega) (by rw [hj', hP2]; omega) (by omega) (by omega))
  by_cases hJ1 : X + D.r ≤ 2 * D.a - D.q ∧ D.g ≤ i ∧ i + 1 ≤ D.h - D.a
  · exact covered_J1 hV (by omega) hJ1.1 hJ1.2.1 hJ1.2.2
  by_cases hJ2 : D.q ≤ X ∧ D.a ≤ i ∧ i + 1 ≤ D.h - D.g
  · exact covered_J2 hV hJ2.1 (by omega) hJ2.2.1 hJ2.2.2
  exfalso
  omega

/-- **Coverage** (the proof of Lemma 9.4): modulo the periods every elementary square lies in a piece. -/
theorem coverage (hV : D.Valid) : D.Coverage := by
  intro j i
  have ha := hV.a_pos
  have hgb := hV.g_bounds
  have hq0 := hV.q_nonneg
  have hhc := hV.h_eq_cases
  have hNa := hV.Na_cases
  have hc := c_eq (D := D)
  have hr1 := hV.r_pos
  have hh0 : 0 < D.h := by omega
  -- vertical reduction
  have hdi := Int.mul_ediv_add_emod i D.h
  have hi0 := Int.emod_nonneg i (by omega : D.h ≠ 0)
  have hi1 := Int.emod_lt_of_pos i hh0
  have hi : i + (-(i / D.h)) * D.perI = i % D.h := by
    unfold perI; linear_combination (-1 : ℤ) * hdi
  -- horizontal reduction to `[x₀, x₀ + period)`
  have hred : ∀ (x0 per : ℤ), (D.r : ℤ) * D.ix x0 = x0 → (D.r : ℤ) * D.perJ = per → 0 < per →
      ∃ k : ℤ, x0 ≤ (D.r : ℤ) * (j + k * D.perJ) ∧
        (D.r : ℤ) * (j + k * D.perJ) + D.r ≤ x0 + per := by
    intro x0 per hx0 hper hper0
    have hP0 : 0 < D.perJ := by
      by_contra hneg
      have : (D.r : ℤ) * D.perJ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    set e := (j - D.ix x0) % D.perJ with he
    have hd := Int.mul_ediv_add_emod (j - D.ix x0) D.perJ
    have he0 := Int.emod_nonneg (j - D.ix x0) (by omega : D.perJ ≠ 0)
    have he1 := Int.emod_lt_of_pos (j - D.ix x0) hP0
    refine ⟨-((j - D.ix x0) / D.perJ), ?_, ?_⟩
    · have hj : j + -((j - D.ix x0) / D.perJ) * D.perJ = D.ix x0 + e := by
        linear_combination (-1 : ℤ) * hd
      rw [hj, mul_add, hx0]
      have : 0 ≤ (D.r : ℤ) * e := mul_nonneg (by omega) he0
      omega
    · have hj : j + -((j - D.ix x0) / D.perJ) * D.perJ = D.ix x0 + e := by
        linear_combination (-1 : ℤ) * hd
      rw [hj, mul_add, hx0]
      have : (D.r : ℤ) * (e + 1) ≤ D.r * D.perJ := mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [mul_add] at this
      omega
  have hpar : D.r = 2 → D.g % 2 = 0 := fun hr => (hV.parity hr).1
  rcases hhc with ⟨he, hh⟩ | ⟨he, hh⟩
  · -- `P`: the box `[-c, 2a + c] × [0, h]`
    have hper : (D.r : ℤ) * D.perJ = 2 * D.h := by
      unfold perJ; rw [if_pos he]; exact hV.r_mul_ix (fun _ => by omega)
    have hx0 : (D.r : ℤ) * D.ix (-D.c) = -D.c :=
      hV.r_mul_ix (fun hr => by have := hpar hr; omega)
    obtain ⟨k, hk0, hk1⟩ := hred (-D.c) (2 * D.h) hx0 hper (by omega)
    refine ⟨k, -(i / D.h), ?_⟩
    rw [hi]
    exact covered_box hV hk0 (by omega) hi0 (by omega) (fun _ => by omega) (fun _ => by omega)
  · -- `H`: the box `[0, 2a + c] × [0, h]`, its top right corner one period to the left
    have hper : (D.r : ℤ) * D.perJ = D.h := by
      unfold perJ; rw [if_neg (by omega)]
      exact hV.r_mul_ix (fun hr => by have := hpar hr; omega)
    have hx0 : (D.r : ℤ) * D.ix 0 = 0 := hV.r_mul_ix (fun _ => by omega)
    obtain ⟨k, hk0, hk1⟩ := hred 0 D.h hx0 hper hh0
    by_cases hcorner : 2 * D.a ≤ (D.r : ℤ) * (j + k * D.perJ) ∧ D.a + D.c ≤ i % D.h
    · refine ⟨k - 1, -(i / D.h), ?_⟩
      rw [hi]
      have hj : (D.r : ℤ) * (j + (k - 1) * D.perJ) = D.r * (j + k * D.perJ) - D.h := by
        rw [← hper]; ring
      exact covered_box hV (by rw [hj]; omega) (by rw [hj]; omega) hi0 (by omega)
        (fun _ => by omega) (fun _ => by rw [hj] at *; omega)
    · refine ⟨k, -(i / D.h), ?_⟩
      rw [hi]
      exact covered_box hV (by omega) (by omega) hi0 (by omega) (fun _ => by omega)
        (fun h2 => by omega)

end RectData

/-- **Coverage** (the proof of Lemma 9.4): for valid data, modulo the periods every elementary square lies
in one of the pieces. -/
theorem coverageStatement : CoverageStatement := fun _ hV => RectData.coverage hV

end

end FLatticePaper.Section9.SlopeGrid
