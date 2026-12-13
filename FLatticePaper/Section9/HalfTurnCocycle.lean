import FLatticePaper.Section9.CocycleGlue

/-! # Increments forced by a half turn

A function on a set symmetric under `x ↦ D - x`, satisfying the half-turn identity, with constant increment along `v₁`,
one value at the lower point of every overlap along `v₂ + k v₁`, and no other overlaps, has the lattice increments
`lcoc` with `c₁ = 0`. -/

namespace FLatticePaper.Section9

open FLatticePaper.Tiles.CommonExtFamily

private theorem dotZ_vP_gen (a v1 v2 p : ℤ × ℤ) :
    dotZ a (vP v1 v2 p) = p.1 * dotZ a v1 + p.2 * dotZ a v2 := by
  simp only [dotZ, vP]
  ring

private theorem dotZ_sub' (a x y : ℤ × ℤ) : dotZ a (x - y) = dotZ a x - dotZ a y := by
  simp only [dotZ, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem dotZ_add' (a x y : ℤ × ℤ) : dotZ a (x + y) = dotZ a x + dotZ a y := by
  simp only [dotZ, Prod.fst_add, Prod.snd_add]
  ring

private theorem lcoc_one (v2 a : ℤ × ℤ) (c2 i : ℤ) (y : ℤ × ℤ) :
    lcoc v2 a 0 c2 (i, 1) y = c2 + dotZ a y := by
  norm_num [lcoc]

private theorem lcoc_neg_one (v2 a : ℤ × ℤ) (c2 i : ℤ) (y : ℤ × ℤ) :
    lcoc v2 a 0 c2 (i, -1) y = -c2 - dotZ a y + dotZ a v2 := by
  norm_num [lcoc]
  ring

/-- **Increments forced by a half turn.** A function on a set that is symmetric under `x ↦ D - x` with the half-turn
identity, has a constant increment along `v1`, takes one value at the lower point of every overlap along `v2 + k v1`,
and has no overlap along other lattice vectors than `0`, `±v1`, `±(v2 + k v1)`, has the increments `lcoc` with `c1 = 0`
between any two of its points that differ by a lattice vector. -/
theorem halfTurn_cocycle_consistency (S : Set (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (v1 v2 a D : ℤ × ℤ) (β : ℤ)
    (ha1 : dotZ a v1 = 0)
    (hhalf : ∀ x ∈ S, D - x ∈ S ∧ 2 * (f (D - x) - f x) = dotZ a D - 2 * dotZ a x)
    (hv1 : ∃ c : ℤ, ∀ x ∈ S, x + v1 ∈ S → f (x + v1) - f x = c)
    (hbottom : ∀ u ∈ S, ∀ k : ℤ, u + vP v1 v2 (k, 1) ∈ S → f u = β)
    (hfar : ∀ y ∈ S, ∀ p : ℤ × ℤ, y + vP v1 v2 p ∈ S →
      (p.2 = 0 ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = -1)) ∨ p.2 = 1 ∨ p.2 = -1) :
    ∃ c1 c2 : ℤ, c1 = 0 ∧ ∀ y ∈ S, ∀ p : ℤ × ℤ, y + vP v1 v2 p ∈ S →
      f (y + vP v1 v2 p) = f y + lcoc v2 a c1 c2 p y := by
  obtain ⟨c, hc⟩ := hv1
  -- the increment along `v1` vanishes
  have hc0 : ∀ x ∈ S, x + v1 ∈ S → f (x + v1) - f x = 0 := by
    intro x hx hx1
    obtain ⟨hDx, hx2⟩ := hhalf x hx
    obtain ⟨hDx1, hx3⟩ := hhalf (x + v1) hx1
    have e : D - (x + v1) + v1 = D - x := by abel
    have h1 := hc (D - (x + v1)) hDx1 (by rw [e]; exact hDx)
    rw [e] at h1
    have h2 := hc x hx hx1
    rw [dotZ_add', ha1] at hx3
    omega
  have hvp10 : vP v1 v2 (1, 0) = v1 := by ext <;> simp [vP]
  have hvp00 : vP v1 v2 (0, 0) = 0 := by ext <;> simp [vP]
  have hvpm10 : vP v1 v2 (-1, 0) = -v1 := by ext <;> simp [vP]
  -- the case `j = 1`
  have H1 : ∀ y ∈ S, ∀ i : ℤ, y + vP v1 v2 (i, 1) ∈ S →
      2 * (f (y + vP v1 v2 (i, 1)) - f y) = 2 * dotZ a y + 2 * dotZ a v2 - dotZ a D := by
    intro y hy i hyt
    obtain ⟨hDt, hh⟩ := hhalf _ hyt
    have e : D - (y + vP v1 v2 (i, 1)) + vP v1 v2 (i, 1) = D - y := by abel
    have hb1 := hbottom y hy i hyt
    have hDy : D - y ∈ S := (hhalf y hy).1
    have hb2 := hbottom _ hDt i (by rw [e]; exact hDy)
    rw [dotZ_add', dotZ_vP_gen, ha1] at hh
    simp only at hh
    omega
  -- the case `j = -1`
  have H2 : ∀ y ∈ S, ∀ i : ℤ, y + vP v1 v2 (i, -1) ∈ S →
      2 * (f (y + vP v1 v2 (i, -1)) - f y) = dotZ a D - 2 * dotZ a y := by
    intro y hy i hyt
    have e1 : y + vP v1 v2 (i, -1) + vP v1 v2 (-i, 1) = y := by
      ext <;> simp [vP] <;> ring
    have e2 : D - y + vP v1 v2 (-i, 1) = D - (y + vP v1 v2 (i, -1)) := by
      ext <;> simp [vP] <;> ring
    have hb1 := hbottom _ hyt (-i) (by rw [e1]; exact hy)
    obtain ⟨hDy, hh⟩ := hhalf y hy
    have hb2 := hbottom _ hDy (-i) (by rw [e2]; exact (hhalf _ hyt).1)
    omega
  have hmain : ∀ c2 : ℤ, (2 * c2 = 2 * dotZ a v2 - dotZ a D ∨ Odd (dotZ a D)) →
      ∀ y ∈ S, ∀ p : ℤ × ℤ, y + vP v1 v2 p ∈ S →
        f (y + vP v1 v2 p) = f y + lcoc v2 a 0 c2 p y := by
    intro c2 hc2 y hy p hp
    rcases hfar y hy p hp with ⟨h2, h1 | h1 | h1⟩ | h2 | h2
    · obtain ⟨i, j⟩ := p
      simp only at h2 h1
      subst h2 h1
      rw [hvp00] at hp ⊢
      simp [lcoc]
    · obtain ⟨i, j⟩ := p
      simp only at h2 h1
      subst h2 h1
      rw [hvp10] at hp ⊢
      have := hc0 y hy hp
      simp [lcoc]
      omega
    · obtain ⟨i, j⟩ := p
      simp only at h2 h1
      subst h2 h1
      rw [hvpm10] at hp ⊢
      have hy1 : y + -v1 + v1 = y := by abel
      have := hc0 (y + -v1) hp (by rw [hy1]; exact hy)
      rw [hy1] at this
      simp [lcoc]
      omega
    · obtain ⟨i, j⟩ := p
      simp only at h2
      subst h2
      have := H1 y hy i hp
      rw [lcoc_one]
      rcases hc2 with h | h
      · omega
      · obtain ⟨m, hm⟩ := h
        omega
    · obtain ⟨i, j⟩ := p
      simp only at h2
      subst h2
      have := H2 y hy i hp
      rw [lcoc_neg_one]
      rcases hc2 with h | h
      · omega
      · obtain ⟨m, hm⟩ := h
        omega
  by_cases hev : Even (dotZ a D)
  · obtain ⟨m, hm⟩ := hev
    exact ⟨0, dotZ a v2 - m, rfl, hmain _ (Or.inl (by omega))⟩
  · exact ⟨0, 0, rfl, hmain 0 (Or.inr (Int.not_even_iff_odd.mp hev))⟩

end FLatticePaper.Section9
