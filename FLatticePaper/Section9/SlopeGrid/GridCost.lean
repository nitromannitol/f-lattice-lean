import FLatticePaper.Section9.SlopeGrid.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.LinearCombination

/-! # The slope grid: step costs and deficits

A step `v → w` of the slope grid costs the least nonnegative residue of `L v - L w` modulo
the unit of its direction (`a` horizontally, `b` vertically). For an integer function `U`
the deficit `δ = L - U` satisfies `δ v ≤ cost(v,w) + δ w` along every step exactly when `U`
satisfies the difference bounds, and, given these, support says that at every point some
step is an equality. Two deficits with these properties, bounded below and zero on the
axes, coincide: following equality steps reaches an axis, since off the axes every step
costs at least `1 / N` for a common denominator `N` of the profile. -/

namespace FLatticePaper.Section9.SlopeGrid

/-! ### Residues -/

/-- The least nonnegative residue of `x` modulo `m`: `x - m ⌊x / m⌋`. -/
def resid (m : ℕ) (x : ℚ) : ℚ := x - m * ⌊x / m⌋

theorem resid_nonneg {m : ℕ} (hm : 0 < m) (x : ℚ) : 0 ≤ resid m x := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 := Int.floor_le (x / m)
  have h2 : (m : ℚ) * ⌊x / m⌋ ≤ m * (x / m) := mul_le_mul_of_nonneg_left h1 hm'.le
  have h3 : (m : ℚ) * (x / m) = x := by field_simp
  unfold resid
  linarith

theorem resid_lt {m : ℕ} (hm : 0 < m) (x : ℚ) : resid m x < m := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 := Int.lt_floor_add_one (x / m)
  have h2 : (m : ℚ) * (x / m) < m * (⌊x / m⌋ + 1) := mul_lt_mul_of_pos_left h1 hm'
  have h3 : (m : ℚ) * (x / m) = x := by field_simp
  unfold resid
  linarith

/-- `x` minus its residue is the allowed floor. -/
theorem sub_resid (m : ℕ) (x : ℚ) : x - resid m x = aFloor m x := by
  unfold resid aFloor
  push_cast
  ring

/-- `x` plus the residue of `-x` is the allowed ceiling. -/
theorem add_resid_neg (m : ℕ) (x : ℚ) : x + resid m (-x) = aCeil m x := by
  unfold resid aCeil
  rw [neg_div, Int.floor_neg]
  push_cast
  ring

/-- The residue vanishes exactly at the multiples of `m`. -/
theorem resid_eq_zero_iff {m : ℕ} (hm : 0 < m) (x : ℚ) :
    resid m x = 0 ↔ ∃ k : ℤ, x = (m : ℚ) * k := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · intro h
    exact ⟨⌊x / m⌋, by unfold resid at h; linarith⟩
  · rintro ⟨k, rfl⟩
    have : (m : ℚ) * k / m = k := by field_simp
    unfold resid
    rw [this, Int.floor_intCast]
    ring

theorem resid_neg_eq_zero_iff {m : ℕ} (hm : 0 < m) (x : ℚ) :
    resid m (-x) = 0 ↔ ∃ k : ℤ, x = (m : ℚ) * k := by
  rw [resid_eq_zero_iff hm]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩

/-! ### Integral rationals and the common denominator -/

/-- A rational number is an integer. -/
def IsIntQ (q : ℚ) : Prop := ∃ k : ℤ, q = k

theorem IsIntQ.add {p q : ℚ} (hp : IsIntQ p) (hq : IsIntQ q) : IsIntQ (p + q) := by
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨l, rfl⟩ := hq
  exact ⟨k + l, by push_cast; ring⟩

theorem IsIntQ.sub {p q : ℚ} (hp : IsIntQ p) (hq : IsIntQ q) : IsIntQ (p - q) := by
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨l, rfl⟩ := hq
  exact ⟨k - l, by push_cast; ring⟩

theorem IsIntQ.neg {p : ℚ} (hp : IsIntQ p) : IsIntQ (-p) := by
  obtain ⟨k, rfl⟩ := hp
  exact ⟨-k, by push_cast; ring⟩

theorem IsIntQ.mul_int {p : ℚ} (hp : IsIntQ p) (k : ℤ) : IsIntQ (p * k) := by
  obtain ⟨l, rfl⟩ := hp
  exact ⟨l * k, by push_cast; ring⟩

theorem isIntQ_int (k : ℤ) : IsIntQ k := ⟨k, rfl⟩

/-- A common denominator of the coefficients `λ, σ, τ` of the profile. -/
def Profile.den (L : Profile) : ℕ := L.lam.den * L.sig.den * L.tau.den

theorem Profile.den_pos (L : Profile) : 0 < L.den :=
  Nat.mul_pos (Nat.mul_pos L.lam.den_pos L.sig.den_pos) L.tau.den_pos

theorem Profile.isIntQ_den_mul_lam (L : Profile) : IsIntQ (L.den * L.lam) := by
  refine ⟨L.lam.num * L.sig.den * L.tau.den, ?_⟩
  have h := Rat.mul_den_eq_num L.lam
  unfold Profile.den
  push_cast
  linear_combination (L.sig.den * L.tau.den : ℚ) * h

theorem Profile.isIntQ_den_mul_sig (L : Profile) : IsIntQ (L.den * L.sig) := by
  refine ⟨L.sig.num * L.lam.den * L.tau.den, ?_⟩
  have h := Rat.mul_den_eq_num L.sig
  unfold Profile.den
  push_cast
  linear_combination (L.lam.den * L.tau.den : ℚ) * h

theorem Profile.isIntQ_den_mul_tau (L : Profile) : IsIntQ (L.den * L.tau) := by
  refine ⟨L.tau.num * L.lam.den * L.sig.den, ?_⟩
  have h := Rat.mul_den_eq_num L.tau
  unfold Profile.den
  push_cast
  linear_combination (L.lam.den * L.sig.den : ℚ) * h

theorem Profile.isIntQ_den_mul_hslope (L : Profile) (i : ℤ) :
    IsIntQ (L.den * L.hslope i) := by
  have : (L.den : ℚ) * L.hslope i = L.den * L.lam * i + L.den * L.tau := by
    unfold Profile.hslope; ring
  rw [this]
  exact (L.isIntQ_den_mul_lam.mul_int i).add L.isIntQ_den_mul_tau

theorem Profile.isIntQ_den_mul_vslope (L : Profile) (j : ℤ) :
    IsIntQ (L.den * L.vslope j) := by
  have : (L.den : ℚ) * L.vslope j = L.den * L.lam * j + L.den * L.sig := by
    unfold Profile.vslope; ring
  rw [this]
  exact (L.isIntQ_den_mul_lam.mul_int j).add L.isIntQ_den_mul_sig

theorem isIntQ_den_mul_resid (N m : ℕ) {x : ℚ} (hx : IsIntQ (N * x)) :
    IsIntQ (N * resid m x) := by
  have : (N : ℚ) * resid m x = N * x - ((N * m * ⌊x / m⌋ : ℤ) : ℚ) := by
    unfold resid; push_cast; ring
  rw [this]
  exact hx.sub (isIntQ_int _)

/-! ### Steps of the grid -/

theorem Profile.eval_add_one_left (L : Profile) (j i : ℤ) :
    L.eval (j + 1) i = L.eval j i + L.hslope i := by
  unfold Profile.eval Profile.hslope; push_cast; ring

theorem Profile.eval_sub_one_left (L : Profile) (j i : ℤ) :
    L.eval (j - 1) i = L.eval j i - L.hslope i := by
  unfold Profile.eval Profile.hslope; push_cast; ring

theorem Profile.eval_add_one_right (L : Profile) (j i : ℤ) :
    L.eval j (i + 1) = L.eval j i + L.vslope j := by
  unfold Profile.eval Profile.vslope; push_cast; ring

theorem Profile.eval_sub_one_right (L : Profile) (j i : ℤ) :
    L.eval j (i - 1) = L.eval j i - L.vslope j := by
  unfold Profile.eval Profile.vslope; push_cast; ring

/-- The four unit steps of the grid `(j, i)`. -/
inductive Dir
  | east
  | west
  | north
  | south
  deriving DecidableEq

/-- The neighbor of a point in a direction. -/
def Dir.move : Dir → ℤ × ℤ → ℤ × ℤ
  | .east, p => (p.1 + 1, p.2)
  | .west, p => (p.1 - 1, p.2)
  | .north, p => (p.1, p.2 + 1)
  | .south, p => (p.1, p.2 - 1)

/-- The cost of a step `v → w`: the least nonnegative residue of `L v - L w` modulo `a`
horizontally and modulo `b` vertically. -/
def stepCost (a b : ℕ) (L : Profile) : Dir → ℤ × ℤ → ℚ
  | .east, p => resid a (-L.hslope p.2)
  | .west, p => resid a (L.hslope p.2)
  | .north, p => resid b (-L.vslope p.1)
  | .south, p => resid b (L.vslope p.1)

theorem stepCost_nonneg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (L : Profile) (d : Dir)
    (p : ℤ × ℤ) : 0 ≤ stepCost a b L d p := by
  cases d <;> simp only [stepCost] <;> exact resid_nonneg (by assumption) _

theorem stepCost_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (L : Profile) (d : Dir)
    (p : ℤ × ℤ) : stepCost a b L d p ≤ a + b := by
  have ha' : (0 : ℚ) ≤ a := by positivity
  have hb' : (0 : ℚ) ≤ b := by positivity
  cases d <;> simp only [stepCost]
  · linarith [resid_lt ha (-L.hslope p.2)]
  · linarith [resid_lt ha (L.hslope p.2)]
  · linarith [resid_lt hb (-L.vslope p.1)]
  · linarith [resid_lt hb (L.vslope p.1)]

/-- Each step cost is congruent to `L v - L w` modulo one. -/
theorem isIntQ_step (a b : ℕ) (L : Profile) (d : Dir) (p : ℤ × ℤ) :
    IsIntQ (L.eval p.1 p.2 - L.eval (d.move p).1 (d.move p).2 - stepCost a b L d p) := by
  obtain ⟨j, i⟩ := p
  cases d <;> simp only [Dir.move, stepCost]
  · rw [L.eval_add_one_left]
    have := sub_resid a (-L.hslope i)
    exact ⟨aFloor a (-L.hslope i), by linarith⟩
  · rw [L.eval_sub_one_left]
    have := sub_resid a (L.hslope i)
    exact ⟨aFloor a (L.hslope i), by linarith⟩
  · rw [L.eval_add_one_right]
    have := sub_resid b (-L.vslope j)
    exact ⟨aFloor b (-L.vslope j), by linarith⟩
  · rw [L.eval_sub_one_right]
    have := sub_resid b (L.vslope j)
    exact ⟨aFloor b (L.vslope j), by linarith⟩

/-- Scaled by the common denominator, each step cost is an integer. -/
theorem isIntQ_den_mul_stepCost (a b : ℕ) (L : Profile) (d : Dir) (p : ℤ × ℤ) :
    IsIntQ (L.den * stepCost a b L d p) := by
  cases d <;> simp only [stepCost] <;> apply isIntQ_den_mul_resid
  · simpa only [mul_neg] using (L.isIntQ_den_mul_hslope p.2).neg
  · exact L.isIntQ_den_mul_hslope p.2
  · simpa only [mul_neg] using (L.isIntQ_den_mul_vslope p.1).neg
  · exact L.isIntQ_den_mul_vslope p.1

/-- A step of zero cost starts on an axis. -/
theorem onAxis_of_stepCost_eq_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : Profile}
    {d : Dir} {p : ℤ × ℤ} (h : stepCost a b L d p = 0) : OnAxis a b L p.1 p.2 := by
  cases d <;> simp only [stepCost] at h
  · exact Or.inl ((resid_neg_eq_zero_iff ha _).1 h)
  · exact Or.inl ((resid_eq_zero_iff ha _).1 h)
  · exact Or.inr ((resid_neg_eq_zero_iff hb _).1 h)
  · exact Or.inr ((resid_eq_zero_iff hb _).1 h)

/-- Off the axes every step costs at least `1 / N`. -/
theorem inv_den_le_stepCost {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : Profile} (d : Dir)
    {p : ℤ × ℤ} (hp : ¬ OnAxis a b L p.1 p.2) : 1 / (L.den : ℚ) ≤ stepCost a b L d p := by
  have hN : (0 : ℚ) < L.den := by exact_mod_cast L.den_pos
  have h0 := stepCost_nonneg ha hb L d p
  have hne : stepCost a b L d p ≠ 0 := fun h => hp (onAxis_of_stepCost_eq_zero ha hb h)
  have hpos : 0 < stepCost a b L d p := lt_of_le_of_ne h0 (Ne.symm hne)
  obtain ⟨k, hk⟩ := isIntQ_den_mul_stepCost a b L d p
  have hk0 : (0 : ℚ) < k := by rw [← hk]; positivity
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast (show (0 : ℤ) < k by exact_mod_cast hk0)
  rw [div_le_iff₀ hN]
  linarith

/-- Along a horizontal axis the eastward step costs zero. -/
theorem stepCost_east_of_hAxis {a b : ℕ} (ha : 0 < a) {L : Profile} {p : ℤ × ℤ}
    (h : IsHAxis a L p.2) : stepCost a b L .east p = 0 :=
  (resid_neg_eq_zero_iff ha _).2 h

/-- Along a vertical axis the northward step costs zero. -/
theorem stepCost_north_of_vAxis {a b : ℕ} (hb : 0 < b) {L : Profile} {p : ℤ × ℤ}
    (h : IsVAxis b L p.1) : stepCost a b L .north p = 0 :=
  (resid_neg_eq_zero_iff hb _).2 h

/-! ### Deficits -/

/-- Along every step, `δ v ≤ cost(v, w) + δ w`. -/
def EdgeIneq (a b : ℕ) (L : Profile) (δ : ℤ × ℤ → ℚ) : Prop :=
  ∀ d p, δ p ≤ stepCost a b L d p + δ (d.move p)

/-- Some step from `p` is an equality: `δ p = cost(p, w) + δ w`. -/
def EqEdge (a b : ℕ) (L : Profile) (δ : ℤ × ℤ → ℚ) (p : ℤ × ℤ) : Prop :=
  ∃ d, δ p = stepCost a b L d p + δ (d.move p)

/-- The deficit `L - U` of an integer function. -/
def deficit (L : Profile) (U : ℤ → ℤ → ℤ) (p : ℤ × ℤ) : ℚ := L.eval p.1 p.2 - U p.1 p.2

section gaps

variable (a b : ℕ) (L : Profile) (U : ℤ → ℤ → ℤ) (j i : ℤ)

theorem gap_east :
    deficit L U (j, i) - (stepCost a b L .east (j, i) + deficit L U (Dir.east.move (j, i))) =
      ((U (j + 1) i - U j i - aCeil a (L.hslope i) : ℤ) : ℚ) := by
  have := add_resid_neg a (L.hslope i)
  simp only [deficit, Dir.move, stepCost, L.eval_add_one_left]
  push_cast
  linarith

theorem gap_west :
    deficit L U (j, i) - (stepCost a b L .west (j, i) + deficit L U (Dir.west.move (j, i))) =
      ((aFloor a (L.hslope i) - (U j i - U (j - 1) i) : ℤ) : ℚ) := by
  have := sub_resid a (L.hslope i)
  simp only [deficit, Dir.move, stepCost, L.eval_sub_one_left]
  push_cast
  linarith

theorem gap_north :
    deficit L U (j, i) - (stepCost a b L .north (j, i) + deficit L U (Dir.north.move (j, i))) =
      ((U j (i + 1) - U j i - aCeil b (L.vslope j) : ℤ) : ℚ) := by
  have := add_resid_neg b (L.vslope j)
  simp only [deficit, Dir.move, stepCost, L.eval_add_one_right]
  push_cast
  linarith

theorem gap_south :
    deficit L U (j, i) - (stepCost a b L .south (j, i) + deficit L U (Dir.south.move (j, i))) =
      ((aFloor b (L.vslope j) - (U j i - U j (i - 1)) : ℤ) : ℚ) := by
  have := sub_resid b (L.vslope j)
  simp only [deficit, Dir.move, stepCost, L.eval_sub_one_right]
  push_cast
  linarith

end gaps

theorem le_iff_gap {x c y : ℚ} {g : ℤ} (h : x - (c + y) = g) : x ≤ c + y ↔ g ≤ 0 := by
  constructor
  · intro hx
    have : (g : ℚ) ≤ 0 := by linarith
    exact_mod_cast this
  · intro hg
    have : (g : ℚ) ≤ 0 := by exact_mod_cast hg
    linarith

theorem eq_iff_gap {x c y : ℚ} {g : ℤ} (h : x - (c + y) = g) : x = c + y ↔ g = 0 := by
  constructor
  · intro hx
    have : (g : ℚ) = 0 := by linarith
    exact_mod_cast this
  · intro hg
    have : (g : ℚ) = 0 := by exact_mod_cast hg
    linarith

/-- The step inequalities of the deficit are exactly the difference bounds. -/
theorem edgeIneq_deficit_iff {a b : ℕ} {L : Profile} {U : ℤ → ℤ → ℤ} :
    EdgeIneq a b L (deficit L U) ↔ DiffBounds a b L U := by
  constructor
  · intro h
    refine ⟨fun j i => ⟨?_, ?_⟩, fun j i => ⟨?_, ?_⟩⟩
    · have := (le_iff_gap (gap_west a b L U (j + 1) i)).1 (h .west (j + 1, i))
      rw [add_sub_cancel_right] at this
      omega
    · have := (le_iff_gap (gap_east a b L U j i)).1 (h .east (j, i))
      omega
    · have := (le_iff_gap (gap_south a b L U j (i + 1))).1 (h .south (j, i + 1))
      rw [add_sub_cancel_right] at this
      omega
    · have := (le_iff_gap (gap_north a b L U j i)).1 (h .north (j, i))
      omega
  · rintro ⟨hh, hv⟩ d ⟨j, i⟩
    cases d
    · rw [le_iff_gap (gap_east a b L U j i)]
      have := (hh j i).2
      omega
    · rw [le_iff_gap (gap_west a b L U j i)]
      have := (hh (j - 1) i).1
      rw [sub_add_cancel] at this
      omega
    · rw [le_iff_gap (gap_north a b L U j i)]
      have := (hv j i).2
      omega
    · rw [le_iff_gap (gap_south a b L U j i)]
      have := (hv j (i - 1)).1
      rw [sub_add_cancel] at this
      omega

/-- Two differences within the allowed floor and ceiling bracket an allowed value, in that
order, exactly when the backward one is the floor or the forward one is the ceiling. -/
theorem bracket_iff {m : ℕ} (hm : 0 < m) {x : ℚ} {s t : ℤ} (hs : s ≤ aCeil m x)
    (ht : aFloor m x ≤ t) (hs' : aFloor m x ≤ s) (ht' : t ≤ aCeil m x) :
    (∃ k : ℤ, s ≤ (m : ℤ) * k ∧ (m : ℤ) * k ≤ t) ↔ s = aFloor m x ∨ t = aCeil m x := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  unfold aFloor aCeil at *
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have h1 : ⌊x / m⌋ ≤ k := Int.le_of_mul_le_mul_left (hs'.trans hk1) hm'
    have h2 : k ≤ ⌈x / m⌉ := Int.le_of_mul_le_mul_left (hk2.trans ht') hm'
    have h3 := Int.ceil_le_floor_add_one (x / m)
    rcases eq_or_lt_of_le h1 with h | h
    · left
      subst h
      exact le_antisymm hk1 hs'
    · right
      have hk : k = ⌈x / m⌉ := le_antisymm h2 (by omega)
      subst hk
      exact le_antisymm ht' hk2
  · rintro (h | h)
    · exact ⟨⌊x / m⌋, h.le, ht⟩
    · exact ⟨⌈x / m⌉, hs, h.ge⟩

/-- Given the difference bounds, support says that from every point some step of the
deficit is an equality. -/
theorem support_iff_eqEdge {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : Profile}
    {U : ℤ → ℤ → ℤ} (hD : DiffBounds a b L U) :
    Support a b U ↔ ∀ p, EqEdge a b L (deficit L U) p := by
  have key : ∀ j i, ((∃ k : ℤ, U j i - U (j - 1) i ≤ (a : ℤ) * k ∧
      (a : ℤ) * k ≤ U (j + 1) i - U j i) ∨
      (∃ k : ℤ, U j i - U j (i - 1) ≤ (b : ℤ) * k ∧ (b : ℤ) * k ≤ U j (i + 1) - U j i)) ↔
      EqEdge a b L (deficit L U) (j, i) := by
    intro j i
    have hw := hD.1 (j - 1) i
    have hv := hD.2 j (i - 1)
    rw [sub_add_cancel] at hw hv
    rw [bracket_iff ha hw.2 (hD.1 j i).1 hw.1 (hD.1 j i).2,
      bracket_iff hb hv.2 (hD.2 j i).1 hv.1 (hD.2 j i).2]
    have e1 := eq_iff_gap (gap_east a b L U j i)
    have e2 := eq_iff_gap (gap_west a b L U j i)
    have e3 := eq_iff_gap (gap_north a b L U j i)
    have e4 := eq_iff_gap (gap_south a b L U j i)
    constructor
    · rintro ((h | h) | (h | h))
      · exact ⟨.west, e2.2 (by omega)⟩
      · exact ⟨.east, e1.2 (by omega)⟩
      · exact ⟨.south, e4.2 (by omega)⟩
      · exact ⟨.north, e3.2 (by omega)⟩
    · rintro ⟨d, hd⟩
      cases d
      · have := e1.1 hd; omega
      · have := e2.1 hd; omega
      · have := e3.1 hd; omega
      · have := e4.1 hd; omega
  constructor
  · rintro h ⟨j, i⟩
    exact (key j i).1 (h j i)
  · intro h j i
    exact (key j i).2 (h (j, i))

/-- A deficit `δ'` with the step inequalities is at most a deficit `δ` that is bounded
below and has an equality step from every point off the axes, when `δ' ≤ δ` on the axes:
following equality steps of `δ` reaches an axis. -/
theorem le_of_edgeIneq_of_eqEdge {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : Profile}
    {δ δ' : ℤ × ℤ → ℚ} (h' : EdgeIneq a b L δ')
    (hE : ∀ p : ℤ × ℤ, ¬ OnAxis a b L p.1 p.2 → EqEdge a b L δ p) {m : ℚ}
    (hm : ∀ p, m ≤ δ p) (hax : ∀ p : ℤ × ℤ, OnAxis a b L p.1 p.2 → δ' p ≤ δ p) (p : ℤ × ℤ) :
    δ' p ≤ δ p := by
  set ε : ℚ := 1 / L.den with hεdef
  have hε : 0 < ε := by have := L.den_pos; positivity
  have main : ∀ n : ℕ, ∀ p, δ p - m ≤ n * ε → δ' p ≤ δ p := by
    intro n
    induction n with
    | zero =>
      intro p hp
      by_cases hax' : OnAxis a b L p.1 p.2
      · exact hax p hax'
      · obtain ⟨d, hd⟩ := hE p hax'
        have hc := inv_den_le_stepCost ha hb d hax'
        have := hm (d.move p)
        push_cast at hp
        linarith
    | succ n ih =>
      intro p hp
      by_cases hax' : OnAxis a b L p.1 p.2
      · exact hax p hax'
      · obtain ⟨d, hd⟩ := hE p hax'
        have hc := inv_den_le_stepCost ha hb d hax'
        have hw : δ (d.move p) - m ≤ n * ε := by push_cast at hp; linarith
        have := ih _ hw
        have := h' d p
        linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((δ p - m) / ε)
  exact main n p (by rwa [div_le_iff₀ hε] at hn)

end FLatticePaper.Section9.SlopeGrid
