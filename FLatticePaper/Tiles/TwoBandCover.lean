import FLatticePaper.Tiles.CorrectedCellsBands

/-! # Covering by two translated bands -/

namespace FLatticePaper.Tiles.TwoBandCover

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open CorrectedCellsBands

private theorem interval_rep (x l m : ℤ) (hm : 0 < m) :
    ∃ k : ℤ, l ≤ x - k * m ∧ x - k * m < l + m := by
  let k := (x - l) / m
  have he := Int.emod_add_ediv_mul (x - l) m
  have h0 := Int.emod_nonneg (x - l) hm.ne'
  have h1 := Int.emod_lt_of_pos (x - l) hm
  refine ⟨k, ?_, ?_⟩
  · dsimp [k]
    linarith
  · dsimp [k]
    linarith

private theorem cross_sub_right (a z b : Site) : cross a (z - b) = cross a z - cross a b := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem cross_smul_right (a b : Site) (k : ℤ) : cross a (k • b) = k * cross a b := by
  change a.1 * (k * b.2) - a.2 * (k * b.1) = _
  unfold cross
  ring

private theorem cross_sub_smul_left (a z b : Site) (k : ℤ) :
    cross (z - k • a) b = cross z b - k * cross a b := by
  change (z.1 - k * a.1) * b.2 - (z.2 - k * a.2) * b.1 = _
  unfold cross
  ring

private theorem oddSite_sub (z b : Site) (hb : (b.1 + b.2) % 2 = 0) :
    oddSite (z - b) = oddSite z := by
  have he : (z - b).1 + (z - b).2 = (z.1 + z.2) - (b.1 + b.2) := by
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  simp only [oddSite, he, Int.sub_emod, hb, sub_zero, Int.emod_emod]

private theorem oddSite_sub_smul (z b : Site) (k : ℤ) (hb : (b.1 + b.2) % 2 = 0) :
    oddSite (z - k • b) = oddSite z := by
  apply oddSite_sub
  change (k * b.1 + k * b.2) % 2 = 0
  rw [← mul_add, Int.mul_emod, hb, mul_zero, Int.zero_emod]

private theorem horizontal_width (a b : Site) (h : -b.1 ≤ b.2) (o : Bool) :
    (allowances a b o).2.2.1 + cross a b ≤ (allowances a b o).2.2.2 + 1 := by
  obtain ⟨x, y⟩ := b
  cases o with
  | false =>
    simp [allowances, probe, cross, mulI]
    all_goals linarith
  | true =>
    by_cases h' : -(3 * x) ≤ y <;>
      simp [allowances, probe, cross, mulI, h'] <;> linarith

private theorem vertical_width (a b : Site) (h : a.2 < a.1) (h3 : a.1 ≠ 3 * a.2)
    (ha : (a.1 + a.2) % 2 = 0) (o : Bool) :
    (allowances a b o).1 + cross a b + 2 ≤ (allowances a b o).2.1 := by
  obtain ⟨d, n⟩ := a
  change n < d at h
  change d ≠ 3 * n at h3
  change (d + n) % 2 = 0 at ha
  cases o
  · by_cases h' : 3 * n ≤ d
    · have hk : 3 * n + 2 ≤ d := by omega
      simp [allowances, probe, cross, h']
      linarith
    · have hk : d + 2 ≤ 3 * n := by omega
      simp [allowances, probe, cross, h']
      linarith
  · have hk : n + 2 ≤ d := by omega
    simp [allowances, probe, cross]
    linarith

/-- The translates of a band by its first period fill its full horizontal determinant interval. -/
private theorem horizontal_rep (a b z : Site) (hm : 0 < cross a b) (hb : -b.1 ≤ b.2)
    (ha : (a.1 + a.2) % 2 = 0)
    (hlo : (allowances a b (oddSite z)).1 ≤ cross a z)
    (hhi : cross a z ≤ (allowances a b (oddSite z)).2.1) :
    ∃ k : ℤ, Band a b 0 0 (z - k • a) := by
  let t := allowances a b (oddSite z)
  obtain ⟨k, hk0, hk1⟩ := interval_rep (cross z b) t.2.2.1 (cross a b) hm
  refine ⟨k, ?_⟩
  have hs : cross a (z - k • a) = cross a z := by
    rw [cross_sub_right, cross_smul_right, show cross a a = 0 by unfold cross; ring,
      mul_zero, sub_zero]
  have hpar := oddSite_sub_smul z a k ha
  have hw := horizontal_width a b hb (oddSite z)
  simp only [Band, hpar, hs, cross_sub_smul_left, Nat.cast_zero, zero_mul, add_zero]
  exact ⟨hlo, hhi, hk0, by dsimp [t] at hk1; omega⟩

/-- A second band at the indicated vertical displacement fills one whole period cell. -/
theorem reps (a b h g : Site)
    (ha : (a.1 + a.2) % 2 = 0) (hh : (h.1 + h.2) % 2 = 0)
    (hg : (g.1 + g.2) % 2 = 0)
    (ha1 : a.2 < a.1) (ha3 : a.1 ≠ 3 * a.2) (hb : -b.1 ≤ b.2)
    (hm : 0 < cross a b)
    (hj0 : 2 ≤ cross a h - cross a b) (hj1 : cross a h - cross a b ≤ cross a b)
    (hgap : cross a g = cross a h - cross a b - 2) (z : Site) :
    ∃ k l : ℤ, Band a b 0 0 (z - (k • a + l • h)) ∨ Band a b 0 0 (z - (k • a + l • h) - g) := by
  let t := allowances a b (oddSite z)
  have hperiod : 0 < cross a h := by omega
  obtain ⟨l, hl0, hl1⟩ := interval_rep (cross a z) t.1 (cross a h) hperiod
  let x := z - l • h
  have hp : oddSite x = oddSite z := oddSite_sub_smul z h l hh
  have hq : oddSite (x - g) = oddSite z := (oddSite_sub x g hg).trans hp
  have hx : cross a x = cross a z - l * cross a h := by
    simp only [x, cross_sub_right, cross_smul_right]
  rw [← hx] at hl0 hl1
  have hw : t.1 + cross a b + 2 ≤ t.2.1 := vertical_width a b ha1 ha3 ha (oddSite z)
  by_cases hs : cross a x ≤ t.2.1
  · have h0 : (allowances a b (oddSite x)).1 ≤ cross a x := by simpa only [hp] using hl0
    have h1 : cross a x ≤ (allowances a b (oddSite x)).2.1 := by simpa only [hp] using hs
    obtain ⟨k, hk⟩ := horizontal_rep a b x hm hb ha h0 h1
    refine ⟨k, l, Or.inl ?_⟩
    rw [show z - (k • a + l • h) = x - k • a by dsimp [x]; abel]
    exact hk
  · have hlo : (allowances a b (oddSite (x - g))).1 ≤ cross a (x - g) := by
      rw [hq, cross_sub_right, hgap]
      change t.1 ≤ _
      omega
    have hhi : cross a (x - g) ≤ (allowances a b (oddSite (x - g))).2.1 := by
      rw [hq, cross_sub_right, hgap]
      change _ ≤ t.2.1
      omega
    obtain ⟨k, hk⟩ := horizontal_rep a b (x - g) hm hb ha hlo hhi
    refine ⟨k, l, Or.inr ?_⟩
    rw [show z - (k • a + l • h) - g = (x - g) - k • a by dsimp [x]; abel]
    exact hk

end FLatticePaper.Tiles.TwoBandCover
