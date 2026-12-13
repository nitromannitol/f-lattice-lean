import FLatticePaper.Section9.CocycleGlue
import FLatticePaper.Plane.OdometerTheorem
import FLatticePaper.Plane.AlternatePeriods
import FLatticePaper.Plane.PeriodCocycle

/-! # The half-turn pins the lattice increments of a plane field

A function with increment `e₁` along `v₁` and `a · x + e₂` along `v₂` has the explicit cocycle increments `lcoc` along
every lattice vector. If it also has a half-turn identity on a set, comparing increments from a point and from its
half-turn image gives one linear relation between `e₁` and `e₂`; two independent relations force `e₁` and `e₂`
to the values dictated by the half-turn. -/

namespace FLatticePaper.Section9

open FLatticePaper.Tiles.CommonExtFamily

private theorem dotZ_vP' (a v1 v2 : ℤ × ℤ) (p : ℤ × ℤ) :
    dotZ a (vP v1 v2 p) = p.1 * dotZ a v1 + p.2 * dotZ a v2 := by
  simp only [dotZ, vP]
  ring

private theorem tri_two_mul' (j : ℤ) : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
  have h : (2 : ℤ) ∣ j * (j - 1) := by
    rcases Int.emod_two_eq_zero_or_one j with h | h
    · exact Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero h) _
    · exact Dvd.dvd.mul_left (by omega) _
  exact Int.mul_ediv_cancel' h

/-- A function with the generator increments has the cocycle increments `lcoc` along every lattice vector. -/
theorem increment_vP (g : ℤ × ℤ → ℤ) (v1 v2 a : ℤ × ℤ) (e1 e2 : ℤ) (ha : dotZ a v1 = 0)
    (h1 : ∀ x, g (x + v1) = g x + e1) (h2 : ∀ x, g (x + v2) = g x + dotZ a x + e2) (p y : ℤ × ℤ) :
    g (y + vP v1 v2 p) = g y + lcoc v2 a e1 e2 p y := by
  let P : ℤ × ℤ → Prop := fun p => ∀ y, g (y + vP v1 v2 p) = g y + lcoc v2 a e1 e2 p y
  have hadd : ∀ p q, P p → P q → P (p + q) := by
    intro p q hp hq y
    have e : y + vP v1 v2 (p + q) = (y + vP v1 v2 p) + vP v1 v2 q := by
      rw [vP_add]; abel
    rw [e, hq, hp, lcoc_add v1 v2 a e1 e2 ha]
    ring
  have hv1 : vP v1 v2 (1, 0) = v1 := by ext <;> simp [vP]
  have hv2 : vP v1 v2 (0, 1) = v2 := by ext <;> simp [vP]
  have P10 : P (1, 0) := by
    intro y
    rw [hv1, h1]
    simp [lcoc]
  have P01 : P (0, 1) := by
    intro y
    rw [hv2, h2]
    simp [lcoc]
    ring
  have Pm10 : P (-1, 0) := by
    intro y
    have e : vP v1 v2 (-1, 0) = -v1 := by ext <;> simp [vP]
    have := h1 (y + vP v1 v2 (-1, 0))
    rw [e] at this ⊢
    rw [show y + -v1 + v1 = y by abel] at this
    simp only [lcoc]
    simp
    linarith
  have P0m1 : P (0, -1) := by
    intro y
    have e : vP v1 v2 (0, -1) = -v2 := by ext <;> simp [vP]
    have := h2 (y + vP v1 v2 (0, -1))
    rw [e] at this ⊢
    rw [show y + -v2 + v2 = y by abel] at this
    have hd : dotZ a (y + -v2) = dotZ a y - dotZ a v2 := by
      simp only [dotZ, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
      ring
    rw [hd] at this
    simp only [lcoc]
    norm_num
    linarith
  have hx : ∀ i : ℤ, P (i, 0) := by
    intro i
    induction i using Int.induction_on with
    | zero =>
      intro y
      simp [lcoc, vP, Prod.mk_zero_zero]
    | succ i ih =>
      have := hadd _ _ ih P10
      simpa using this
    | pred i ih =>
      have := hadd _ _ ih Pm10
      simpa [sub_eq_add_neg] using this
  have hy : ∀ j : ℤ, P (0, j) := by
    intro j
    induction j using Int.induction_on with
    | zero =>
      intro y
      simp [lcoc, vP, Prod.mk_zero_zero]
    | succ j ih =>
      have := hadd _ _ ih P01
      simpa using this
    | pred j ih =>
      have := hadd _ _ ih P0m1
      simpa [sub_eq_add_neg] using this
  have := hadd _ _ (hx p.1) (hy p.2)
  have hp : ((p.1, 0) + (0, p.2) : ℤ × ℤ) = p := by ext <;> simp
  rw [hp] at this
  exact this y

/-- **One relation from the half-turn.** If `x` and `x + p₁v₁ + p₂v₂` lie in a set on which `g` has the half-turn identity
about `D` with factor `b`, the lattice constants satisfy one linear relation. -/
theorem halfTurn_increment_relation (S : Set (ℤ × ℤ)) (g : ℤ × ℤ → ℤ) (v1 v2 a b D : ℤ × ℤ) (e1 e2 : ℤ)
    (ha : dotZ a v1 = 0) (h1 : ∀ x, g (x + v1) = g x + e1) (h2 : ∀ x, g (x + v2) = g x + dotZ a x + e2)
    (hhalf : ∀ x ∈ S, D - x ∈ S ∧ 2 * (g (D - x) - g x) = dotZ b D - 2 * dotZ b x)
    (x : ℤ × ℤ) (hx : x ∈ S) (p : ℤ × ℤ) (hxp : x + vP v1 v2 p ∈ S) :
    p.1 * (2 * e1 - dotZ b v1) + p.2 * (2 * e2 + dotZ a D - dotZ a v2 - dotZ b v2) = 0 := by
  have E1 := (hhalf x hx).2
  have E2 := (hhalf _ hxp).2
  have hD : D - (x + vP v1 v2 p) = D - x - vP v1 v2 p := (sub_sub _ _ _).symm
  rw [hD] at E2
  have I1 := increment_vP g v1 v2 a e1 e2 ha h1 h2 p (D - x - vP v1 v2 p)
  rw [sub_add_cancel] at I1
  have I2 := increment_vP g v1 v2 a e1 e2 ha h1 h2 p x
  have hm := tri_two_mul' p.2
  have hb : dotZ b (x + vP v1 v2 p) = dotZ b x + p.1 * dotZ b v1 + p.2 * dotZ b v2 := by
    simp only [dotZ, vP, Prod.fst_add, Prod.snd_add]
    ring
  have E' : g (D - x) - g (D - x - vP v1 v2 p) + (g (x + vP v1 v2 p) - g x) =
      p.1 * dotZ b v1 + p.2 * dotZ b v2 := by
    rw [hb] at E2
    linarith
  rw [I1, I2] at E'
  simp only [lcoc] at E'
  generalize p.2 * (p.2 - 1) / 2 = m at E' hm
  simp only [dotZ, vP, Prod.fst_sub, Prod.snd_sub] at E' ha ⊢
  linear_combination E' + (p.1 * p.2) * ha - (a.1 * v2.1 + a.2 * v2.2) * hm

/-- The same relation when the half-turn image of `x` is its lattice translate: `D - 2x = p₁v₁ + p₂v₂`. -/
theorem halfTurn_center_relation (S : Set (ℤ × ℤ)) (g : ℤ × ℤ → ℤ) (v1 v2 a b D : ℤ × ℤ) (e1 e2 : ℤ)
    (ha : dotZ a v1 = 0) (h1 : ∀ x, g (x + v1) = g x + e1) (h2 : ∀ x, g (x + v2) = g x + dotZ a x + e2)
    (hhalf : ∀ x ∈ S, D - x ∈ S ∧ 2 * (g (D - x) - g x) = dotZ b D - 2 * dotZ b x)
    (x : ℤ × ℤ) (hx : x ∈ S) (p : ℤ × ℤ) (hp : D - x = x + vP v1 v2 p) :
    p.1 * (2 * e1 - dotZ b v1) + p.2 * (2 * e2 + dotZ a D - dotZ a v2 - dotZ b v2) = 0 := by
  have hxp : x + vP v1 v2 p ∈ S := by
    rw [← hp]
    exact (hhalf x hx).1
  exact halfTurn_increment_relation S g v1 v2 a b D e1 e2 ha h1 h2 hhalf x hx p hxp

/-- Two relations with nonzero determinant force both coefficients to vanish. -/
theorem eq_zero_of_two_relations (E1 E2 : ℤ) (p q : ℤ × ℤ) (hp : p.1 * E1 + p.2 * E2 = 0)
    (hq : q.1 * E1 + q.2 * E2 = 0) (hdet : p.1 * q.2 - p.2 * q.1 ≠ 0) : E1 = 0 ∧ E2 = 0 := by
  have h1 : (p.1 * q.2 - p.2 * q.1) * E1 = 0 := by linear_combination q.2 * hp - p.2 * hq
  have h2 : (p.1 * q.2 - p.2 * q.1) * E2 = 0 := by linear_combination p.1 * hq - q.1 * hp
  exact ⟨(mul_eq_zero.mp h1).resolve_left hdet, (mul_eq_zero.mp h2).resolve_left hdet⟩

open Farey in
private theorem dot_matrix_combine' {F : Fraction} (hint : F.InUnitInterval) (site : Site) (i j : ℤ) :
    dotProduct (siteVector site) (F.matrix.mulVec (siteVector (F.modifiedDeck.combine i j))) =
      -(j : ℝ) * (F.transverseGrade site : ℝ) := by
  have hden : (F.periodDenominator : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Fraction.periodDenominator_pos hint)
  rw [Fraction.matrix_mulVec_grade, Fraction.modifiedDeck_combine, Fraction.transverseGrade_combine]
  push_cast
  rw [mul_comm (F.periodDenominator : ℝ), mul_div_cancel_right₀ _ hden]
  simp [dotProduct, Fin.sum_univ_two, siteVector, Fraction.transverseGrade]
  ring

open Farey in
/-- **Generator increments of a plane field.** -/
theorem generators_of_satisfiesPeriodicity {F : Fraction} (hint : F.InUnitInterval) {g : Field}
    (h : SatisfiesPeriodicity F g) : ∃ e1 e2 : ℤ, (∀ x, g (x + F.modifiedDeck.kernel) = g x + e1) ∧
      ∀ x, g (x + F.modifiedDeck.transverse) = g x + dotZ (F.num, -F.den) x + e2 := by
  have hk : F.modifiedDeck.kernel = F.modifiedDeck.combine 1 0 := by
    ext <;> simp [PeriodDeck.combine]
  have ht : F.modifiedDeck.transverse = F.modifiedDeck.combine 0 1 := by
    ext <;> simp [PeriodDeck.combine]
  obtain ⟨c1, hc1⟩ := h F.modifiedDeck.kernel ⟨1, 0, hk⟩
  obtain ⟨c2, hc2⟩ := h F.modifiedDeck.transverse ⟨0, 1, ht⟩
  refine ⟨c1, c2, fun x => ?_, fun x => ?_⟩
  · have := hc1 x
    rw [hk] at this ⊢
    rw [dot_matrix_combine' hint] at this
    simp at this
    exact_mod_cast this
  · have := hc2 x
    rw [ht] at this ⊢
    rw [dot_matrix_combine' hint] at this
    simp only [Fraction.transverseGrade, dotZ] at this ⊢
    push_cast at this
    have h' : ((g (x + F.modifiedDeck.combine 0 1) : ℤ) : ℝ) =
        ((g x + (F.num * x.1 + -F.den * x.2) + c2 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h'

/-- An integer affine function has even increment along a vector of `2ℤ²`. -/
theorem not_integerAffine_of_odd_increment (h : Field) (v x : ℤ × ℤ) (hv1 : v.1 % 2 = 0) (hv2 : v.2 % 2 = 0)
    (hodd : (h (x + v) - h x) % 2 = 1) : ¬ IntegerAffine h := by
  rintro ⟨γ, c, hγ⟩
  obtain ⟨s, hs⟩ : ∃ s, v.1 = 2 * s := ⟨v.1 / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, v.2 = 2 * t := ⟨v.2 / 2, by omega⟩
  have : h (x + v) - h x = 2 * (γ.1 * s + γ.2 * t) := by
    rw [hγ, hγ]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [hs, ht]
    ring
  omega

end FLatticePaper.Section9
