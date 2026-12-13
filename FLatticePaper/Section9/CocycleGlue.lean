import FLatticePaper.Tiles.CommonExtensionFamily
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # Gluing along a lattice by a cocycle

A function on a set `T` whose translates by the lattice `ℤ v₁ + ℤ v₂` cover the plane, and whose increments between two
points of `T` differing by a lattice vector are given by the explicit integer cocycle `lcoc`, extends to the plane with
increment `c₁` along `v₁` and increment `a · x + c₂` along `v₂`. No division by the period denominator is needed:
the triangular number `j (j - 1) / 2` is an integer. -/

namespace FLatticePaper.Section9

open FLatticePaper.Tiles.CommonExtFamily

/-- The increment of the glued field along the lattice vector `p.1 • v1 + p.2 • v2` from `y`. -/
def lcoc (v2 a : ℤ × ℤ) (c1 c2 : ℤ) (p y : ℤ × ℤ) : ℤ :=
  c1 * p.1 + c2 * p.2 + p.2 * dotZ a y + (p.2 * (p.2 - 1) / 2) * dotZ a v2

private theorem tri_two_mul (j : ℤ) : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
  have h : (2 : ℤ) ∣ j * (j - 1) := by
    rcases Int.emod_two_eq_zero_or_one j with h | h
    · exact Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero h) _
    · exact Dvd.dvd.mul_left (by omega) _
  exact Int.mul_ediv_cancel' h

private theorem tri_add (p q : ℤ) :
    (p + q) * (p + q - 1) / 2 = p * (p - 1) / 2 + q * (q - 1) / 2 + p * q := by
  have h1 := tri_two_mul (p + q)
  have h2 := tri_two_mul p
  have h3 := tri_two_mul q
  have : 2 * ((p + q) * (p + q - 1) / 2) = 2 * (p * (p - 1) / 2 + q * (q - 1) / 2 + p * q) := by
    rw [h1]
    linear_combination (-1 : ℤ) * h2 - h3
  omega

private theorem dotZ_vP (a v1 v2 : ℤ × ℤ) (ha : dotZ a v1 = 0) (p : ℤ × ℤ) :
    dotZ a (vP v1 v2 p) = p.2 * dotZ a v2 := by
  have : dotZ a (vP v1 v2 p) = p.1 * dotZ a v1 + p.2 * dotZ a v2 := by
    simp only [dotZ, vP]
    ring
  rw [this, ha]
  ring

private theorem dotZ_add (a x y : ℤ × ℤ) : dotZ a (x + y) = dotZ a x + dotZ a y := by
  simp only [dotZ, Prod.fst_add, Prod.snd_add]
  ring

/-- The cocycle identity for `lcoc`. -/
theorem lcoc_add (v1 v2 a : ℤ × ℤ) (c1 c2 : ℤ) (ha : dotZ a v1 = 0) (p q y : ℤ × ℤ) :
    lcoc v2 a c1 c2 (p + q) y = lcoc v2 a c1 c2 p y + lcoc v2 a c1 c2 q (y + vP v1 v2 p) := by
  unfold lcoc
  rw [dotZ_add, dotZ_vP a v1 v2 ha]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [tri_add]
  ring

private theorem lcoc_zero (v2 a : ℤ × ℤ) (c1 c2 : ℤ) (y : ℤ × ℤ) :
    lcoc v2 a c1 c2 (0, 0) y = 0 := by
  simp [lcoc]

private theorem vP_zero (v1 v2 : ℤ × ℤ) : vP v1 v2 (0, 0) = 0 := by
  ext <;> simp [vP]

/-- **Cocycle gluing.** A function on a set whose lattice translates cover the plane, with the increments `lcoc` between
any two of its points that differ by a lattice vector, extends to the plane with increment `c1` along `v1` and
`a·x + c2` along `v2`. -/
theorem lattice_cocycle_extension (T : Set (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (v1 v2 a : ℤ × ℤ) (c1 c2 : ℤ)
    (ha : dotZ a v1 = 0) (hcover : ∀ x : ℤ × ℤ, ∃ p, x ∈ dom T v1 v2 p)
    (hcons : ∀ y ∈ T, ∀ p : ℤ × ℤ, y + vP v1 v2 p ∈ T → f (y + vP v1 v2 p) = f y + lcoc v2 a c1 c2 p y) :
    ∃ F : ℤ × ℤ → ℤ, (∀ y ∈ T, F y = f y) ∧ (∀ x, F (x + v1) = F x + c1) ∧
      ∀ x, F (x + v2) = F x + dotZ a x + c2 := by
  classical
  let F : ℤ × ℤ → ℤ := fun x =>
    f (x - vP v1 v2 (Classical.choose (hcover x))) +
      lcoc v2 a c1 c2 (Classical.choose (hcover x)) (x - vP v1 v2 (Classical.choose (hcover x)))
  have key : ∀ x p, x ∈ dom T v1 v2 p →
      F x = f (x - vP v1 v2 p) + lcoc v2 a c1 c2 p (x - vP v1 v2 p) := by
    intro x p hp
    have hq : x ∈ dom T v1 v2 (Classical.choose (hcover x)) := Classical.choose_spec (hcover x)
    show f (x - vP v1 v2 (Classical.choose (hcover x))) +
      lcoc v2 a c1 c2 (Classical.choose (hcover x)) (x - vP v1 v2 (Classical.choose (hcover x))) = _
    generalize Classical.choose (hcover x) = p' at hq ⊢
    have hy : x - vP v1 v2 p ∈ T := hp
    have hy' : x - vP v1 v2 p' ∈ T := hq
    have e : x - vP v1 v2 p' + vP v1 v2 (p' - p) = x - vP v1 v2 p := by
      have : vP v1 v2 p' = vP v1 v2 p + vP v1 v2 (p' - p) := by
        rw [← vP_add]
        congr 1
        abel
      rw [this]
      abel
    have h1 := hcons _ hy' (p' - p) (by rw [e]; exact hy)
    rw [e] at h1
    have h2 := lcoc_add v1 v2 a c1 c2 ha (p' - p) p (x - vP v1 v2 p')
    have h3 : p' - p + p = p' := by abel
    rw [h3, e] at h2
    rw [h1, h2]
    ring
  have hF0 : ∀ y ∈ T, F y = f y := by
    intro y hy
    have h0 : y ∈ dom T v1 v2 (0, 0) := by
      show y - vP v1 v2 (0, 0) ∈ T
      rw [vP_zero, sub_zero]
      exact hy
    rw [key y (0, 0) h0, vP_zero, sub_zero, lcoc_zero, add_zero]
  have hv1 : vP v1 v2 (1, 0) = v1 := by ext <;> simp [vP]
  have hv2 : vP v1 v2 (0, 1) = v2 := by ext <;> simp [vP]
  refine ⟨F, hF0, fun x => ?_, fun x => ?_⟩
  · obtain ⟨p, hp⟩ := hcover x
    have e : x + v1 - vP v1 v2 (p + (1, 0)) = x - vP v1 v2 p := by
      rw [vP_add, hv1]
      abel
    have hp' : x + v1 ∈ dom T v1 v2 (p + (1, 0)) := by
      show x + v1 - vP v1 v2 (p + (1, 0)) ∈ T
      rw [e]
      exact hp
    rw [key _ _ hp', key x p hp, e]
    simp only [lcoc, Prod.fst_add, Prod.snd_add, add_zero]
    ring
  · obtain ⟨p, hp⟩ := hcover x
    have e : x + v2 - vP v1 v2 (p + (0, 1)) = x - vP v1 v2 p := by
      rw [vP_add, hv2]
      abel
    have hp' : x + v2 ∈ dom T v1 v2 (p + (0, 1)) := by
      show x + v2 - vP v1 v2 (p + (0, 1)) ∈ T
      rw [e]
      exact hp
    rw [key _ _ hp', key x p hp, e]
    have hx : dotZ a x = dotZ a (x - vP v1 v2 p) + p.2 * dotZ a v2 := by
      have : x = (x - vP v1 v2 p) + vP v1 v2 p := by abel
      conv_lhs => rw [this]
      rw [dotZ_add, dotZ_vP a v1 v2 ha]
    rw [hx]
    simp only [lcoc, Prod.fst_add, Prod.snd_add]
    have h5 := tri_add p.2 1
    have h6 : (1 : ℤ) * (1 - 1) / 2 = 0 := by norm_num
    rw [h6] at h5
    have h7 : (p.2 + 1) * (p.2 + 1 - 1) / 2 = p.2 * (p.2 - 1) / 2 + p.2 := by
      rw [h5]; ring
    rw [h7]
    ring

end FLatticePaper.Section9
