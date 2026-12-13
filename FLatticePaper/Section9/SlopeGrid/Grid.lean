import FLatticePaper.Section9.SlopeGrid.GridCost

/-! # The grid function (Lemma "The grid function")

For an admissible profile `L` there is a unique integer function `U` agreeing with `L` on
the axes, with bounded `L - U`, satisfying the difference bounds and support; moreover
`U ≤ L`. The deficit `L - U` is the least cost of a path to an axis. Scaled by the common
denominator `N` of the profile, path costs are natural numbers, so least costs exist; they
are bounded since the axes recur periodically; and they are congruent to `L` modulo one,
since step costs telescope and `L` is integral on the axes. -/

namespace FLatticePaper.Section9.SlopeGrid

/-! ### Scaled path costs -/

/-- The cost of a step scaled by the common denominator `N`, as a natural number. -/
def scaledCost (a b : ℕ) (L : Profile) (d : Dir) (p : ℤ × ℤ) : ℕ :=
  (⌊(L.den : ℚ) * stepCost a b L d p⌋).toNat

theorem scaledCost_cast {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (L : Profile) (d : Dir)
    (p : ℤ × ℤ) : (scaledCost a b L d p : ℚ) = L.den * stepCost a b L d p := by
  obtain ⟨k, hk⟩ := isIntQ_den_mul_stepCost a b L d p
  have h0 : (0 : ℚ) ≤ L.den * stepCost a b L d p :=
    mul_nonneg (by positivity) (stepCost_nonneg ha hb L d p)
  rw [hk] at h0 ⊢
  have hk0 : 0 ≤ k := by exact_mod_cast h0
  unfold scaledCost
  rw [hk, Int.floor_intCast]
  exact_mod_cast Int.toNat_of_nonneg hk0

theorem scaledCost_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (L : Profile) (d : Dir)
    (p : ℤ × ℤ) : (scaledCost a b L d p : ℚ) / L.den = stepCost a b L d p := by
  have hN : (L.den : ℚ) ≠ 0 := by exact_mod_cast L.den_pos.ne'
  rw [scaledCost_cast ha hb]
  field_simp

theorem scaledCost_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (L : Profile) (d : Dir)
    (p : ℤ × ℤ) : scaledCost a b L d p ≤ L.den * (a + b) := by
  have h := stepCost_le ha hb L d p
  have hN : (0 : ℚ) ≤ L.den := by positivity
  have : (scaledCost a b L d p : ℚ) ≤ L.den * (a + b) := by
    rw [scaledCost_cast ha hb]
    exact mul_le_mul_of_nonneg_left h hN
  exact_mod_cast this

/-- `Reach p n`: some path from `p` to a point on an axis has scaled cost `n`. -/
inductive Reach (a b : ℕ) (L : Profile) : ℤ × ℤ → ℕ → Prop
  | axis {p : ℤ × ℤ} : OnAxis a b L p.1 p.2 → Reach a b L p 0
  | step {p : ℤ × ℤ} {n : ℕ} (d : Dir) :
      Reach a b L (d.move p) n → Reach a b L p (scaledCost a b L d p + n)

theorem Reach.cases' {a b : ℕ} {L : Profile} {p : ℤ × ℤ} {n : ℕ} (h : Reach a b L p n) :
    (OnAxis a b L p.1 p.2 ∧ n = 0) ∨
      ∃ d m, Reach a b L (d.move p) m ∧ n = scaledCost a b L d p + m := by
  cases h with
  | axis h => exact Or.inl ⟨h, rfl⟩
  | step d h => exact Or.inr ⟨d, _, h, rfl⟩

/-- A path cost is congruent to `L` modulo one: `L p - n / N` is an integer. -/
theorem Reach.isIntQ {a b : ℕ} {L : Profile} (hL : Admissible a b L) {p : ℤ × ℤ} {n : ℕ}
    (h : Reach a b L p n) : IsIntQ (L.eval p.1 p.2 - n / L.den) := by
  induction h with
  | axis hp =>
    obtain ⟨k, hk⟩ := hL.integral _ _ hp
    exact ⟨k, by simp [hk]⟩
  | @step p n d _ ih =>
    have e : L.eval p.1 p.2 - ((scaledCost a b L d p + n : ℕ) : ℚ) / L.den =
        (L.eval p.1 p.2 - L.eval (d.move p).1 (d.move p).2 - stepCost a b L d p) +
          (L.eval (d.move p).1 (d.move p).2 - n / L.den) := by
      rw [← scaledCost_div hL.a_pos hL.b_pos]
      push_cast
      ring
    rw [e]
    exact (isIntQ_step a b L d p).add ih

/-! ### Periodicity of the axes -/

theorem isHAxis_add {a : ℕ} {L : Profile} {i : ℤ} (h : IsHAxis a L i) (t : ℤ) :
    IsHAxis a L (i + t * (a * L.lam.den)) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + t * L.lam.num, ?_⟩
  have h2 := Rat.mul_den_eq_num L.lam
  unfold Profile.hslope at hk ⊢
  push_cast
  linear_combination hk + (a * t : ℚ) * h2

theorem isVAxis_add {b : ℕ} {L : Profile} {j : ℤ} (h : IsVAxis b L j) (t : ℤ) :
    IsVAxis b L (j + t * (b * L.lam.den)) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + t * L.lam.num, ?_⟩
  have h2 := Rat.mul_den_eq_num L.lam
  unfold Profile.vslope at hk ⊢
  push_cast
  linear_combination hk + (b * t : ℚ) * h2

/-- Below any index, within a period `P`, lies a translate of `i0` by a multiple of `P`. -/
theorem exists_near {P : ℤ} (hP : 0 < P) (i0 i : ℤ) :
    ∃ t : ℤ, ∃ n : ℕ, i = i0 + t * P + n ∧ (n : ℤ) < P := by
  refine ⟨(i - i0) / P, ((i - i0) % P).toNat, ?_, ?_⟩
  · have h1 := Int.mul_ediv_add_emod (i - i0) P
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hP.ne')]
    linarith
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hP.ne')]
    exact Int.emod_lt_of_pos _ hP

/-! ### Paths to the axes -/

theorem reach_south {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : Profile} {i0 : ℤ}
    (h0 : IsHAxis a L i0) (j : ℤ) (n : ℕ) :
    ∃ c, Reach a b L (j, i0 + n) c ∧ c ≤ n * (L.den * (a + b)) := by
  induction n with
  | zero => exact ⟨0, Reach.axis (by simpa [OnAxis] using Or.inl h0), by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, hcb⟩ := ih
    have e : Dir.south.move (j, i0 + ((n + 1 : ℕ) : ℤ)) = (j, i0 + n) := by
      simp only [Dir.move, Prod.mk.injEq, true_and]
      push_cast
      ring
    rw [← e] at hc
    refine ⟨_, Reach.step .south hc, ?_⟩
    have := scaledCost_le ha hb L .south (j, i0 + ((n + 1 : ℕ) : ℤ))
    rw [Nat.succ_mul]
    omega

theorem reach_west {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : Profile} {j0 : ℤ}
    (h0 : IsVAxis b L j0) (i : ℤ) (n : ℕ) :
    ∃ c, Reach a b L (j0 + n, i) c ∧ c ≤ n * (L.den * (a + b)) := by
  induction n with
  | zero => exact ⟨0, Reach.axis (by simpa [OnAxis] using Or.inr h0), by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, hcb⟩ := ih
    have e : Dir.west.move (j0 + ((n + 1 : ℕ) : ℤ), i) = (j0 + n, i) := by
      simp only [Dir.move, Prod.mk.injEq, and_true]
      push_cast
      ring
    rw [← e] at hc
    refine ⟨_, Reach.step .west hc, ?_⟩
    have := scaledCost_le ha hb L .west (j0 + ((n + 1 : ℕ) : ℤ), i)
    rw [Nat.succ_mul]
    omega

/-- The bound on least scaled costs. -/
def reachBound (a b : ℕ) (L : Profile) : ℕ := (a + b) * L.lam.den * (L.den * (a + b))

/-- From every point some path reaches an axis, at scaled cost at most `reachBound`. -/
theorem exists_reach {a b : ℕ} {L : Profile} (hL : Admissible a b L) (p : ℤ × ℤ) :
    ∃ c, Reach a b L p c ∧ c ≤ reachBound a b L := by
  have ha := hL.a_pos
  have hb := hL.b_pos
  have hD := L.lam.den_pos
  obtain ⟨j0, i0, hax | hax⟩ := hL.exists_axis
  · have hP : (0 : ℤ) < a * L.lam.den := by positivity
    obtain ⟨t, n, hn, hnP⟩ := exists_near hP i0 p.2
    obtain ⟨c, hc, hcb⟩ := reach_south ha hb (isHAxis_add hax t) p.1 n
    rw [← hn] at hc
    refine ⟨c, hc, hcb.trans ?_⟩
    have : n ≤ (a + b) * L.lam.den := by
      have : (n : ℤ) ≤ (a + b) * L.lam.den := by
        have : (a : ℤ) * L.lam.den ≤ (a + b) * L.lam.den :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        omega
      exact_mod_cast this
    exact Nat.mul_le_mul_right _ this
  · have hP : (0 : ℤ) < b * L.lam.den := by positivity
    obtain ⟨t, n, hn, hnP⟩ := exists_near hP j0 p.1
    obtain ⟨c, hc, hcb⟩ := reach_west ha hb (isVAxis_add hax t) p.2 n
    rw [← hn] at hc
    refine ⟨c, hc, hcb.trans ?_⟩
    have : n ≤ (a + b) * L.lam.den := by
      have : (n : ℤ) ≤ (a + b) * L.lam.den := by
        have : (b : ℤ) * L.lam.den ≤ (a + b) * L.lam.den :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        omega
      exact_mod_cast this
    exact Nat.mul_le_mul_right _ this

/-! ### Least path costs -/

open Classical in
/-- The least scaled cost of a path from `p` to an axis (zero if there is none). -/
noncomputable def leastCost (a b : ℕ) (L : Profile) (p : ℤ × ℤ) : ℕ :=
  if h : ∃ n, Reach a b L p n then Nat.find h else 0

theorem leastCost_le {a b : ℕ} {L : Profile} {p : ℤ × ℤ} {n : ℕ} (h : Reach a b L p n) :
    leastCost a b L p ≤ n := by
  classical
  have h' : ∃ n, Reach a b L p n := ⟨n, h⟩
  unfold leastCost
  rw [dif_pos h']
  exact Nat.find_min' h' h

theorem reach_leastCost {a b : ℕ} {L : Profile} {p : ℤ × ℤ} (h : ∃ n, Reach a b L p n) :
    Reach a b L p (leastCost a b L p) := by
  classical
  unfold leastCost
  rw [dif_pos h]
  exact Nat.find_spec h

theorem leastCost_eq_zero {a b : ℕ} {L : Profile} {p : ℤ × ℤ} (h : OnAxis a b L p.1 p.2) :
    leastCost a b L p = 0 :=
  Nat.le_zero.1 (leastCost_le (Reach.axis h))

/-- The least path cost to an axis, as a rational number: the deficit of the grid
function. -/
noncomputable def dist (a b : ℕ) (L : Profile) (p : ℤ × ℤ) : ℚ :=
  (leastCost a b L p : ℚ) / L.den

theorem dist_nonneg {a b : ℕ} {L : Profile} (p : ℤ × ℤ) : 0 ≤ dist a b L p := by
  unfold dist; positivity

theorem dist_eq_zero {a b : ℕ} {L : Profile} {p : ℤ × ℤ} (h : OnAxis a b L p.1 p.2) :
    dist a b L p = 0 := by
  unfold dist; rw [leastCost_eq_zero h]; simp

section dist

variable {a b : ℕ} {L : Profile} (hL : Admissible a b L)
include hL

theorem dist_le_bound (p : ℤ × ℤ) : dist a b L p ≤ (reachBound a b L : ℚ) / L.den := by
  obtain ⟨c, hc, hcb⟩ := exists_reach hL p
  have hN : (0 : ℚ) < L.den := by exact_mod_cast L.den_pos
  unfold dist
  apply div_le_div_of_nonneg_right _ hN.le
  exact_mod_cast (leastCost_le hc).trans hcb

theorem isIntQ_dist (p : ℤ × ℤ) : IsIntQ (L.eval p.1 p.2 - dist a b L p) := by
  obtain ⟨c, hc, -⟩ := exists_reach hL p
  exact (reach_leastCost ⟨c, hc⟩).isIntQ hL

theorem leastCost_edge (d : Dir) (p : ℤ × ℤ) :
    leastCost a b L p ≤ scaledCost a b L d p + leastCost a b L (d.move p) := by
  obtain ⟨c, hc, -⟩ := exists_reach hL (d.move p)
  exact leastCost_le (Reach.step d (reach_leastCost ⟨c, hc⟩))

theorem leastCost_eqEdge (p : ℤ × ℤ) : ∃ d : Dir,
    leastCost a b L p = scaledCost a b L d p + leastCost a b L (d.move p) := by
  obtain ⟨c, hc, -⟩ := exists_reach hL p
  rcases (reach_leastCost ⟨c, hc⟩).cases' with ⟨hax, h0⟩ | ⟨d, m, hm, he⟩
  · rcases hax with hh | hv
    · refine ⟨.east, ?_⟩
      have h1 : scaledCost a b L .east p = 0 := by
        unfold scaledCost; rw [stepCost_east_of_hAxis hL.a_pos hh]; simp
      have h2 : leastCost a b L (Dir.east.move p) = 0 :=
        leastCost_eq_zero (Or.inl (by simpa [Dir.move] using hh))
      rw [h0, h1, h2]
    · refine ⟨.north, ?_⟩
      have h1 : scaledCost a b L .north p = 0 := by
        unfold scaledCost; rw [stepCost_north_of_vAxis hL.b_pos hv]; simp
      have h2 : leastCost a b L (Dir.north.move p) = 0 :=
        leastCost_eq_zero (Or.inr (by simpa [Dir.move] using hv))
      rw [h0, h1, h2]
  · refine ⟨d, le_antisymm (leastCost_edge hL d p) ?_⟩
    have := leastCost_le hm
    omega

theorem dist_edgeIneq : EdgeIneq a b L (dist a b L) := by
  intro d p
  have hN : (0 : ℚ) < L.den := by exact_mod_cast L.den_pos
  have h : (leastCost a b L p : ℚ) ≤ scaledCost a b L d p + leastCost a b L (d.move p) := by
    exact_mod_cast leastCost_edge hL d p
  unfold dist
  rw [← scaledCost_div hL.a_pos hL.b_pos, ← add_div]
  exact div_le_div_of_nonneg_right h hN.le

theorem dist_eqEdge (p : ℤ × ℤ) : EqEdge a b L (dist a b L) p := by
  obtain ⟨d, hd⟩ := leastCost_eqEdge hL p
  refine ⟨d, ?_⟩
  unfold dist
  rw [← scaledCost_div hL.a_pos hL.b_pos, ← add_div, hd]
  push_cast
  rfl

end dist

/-! ### The grid function -/

/-- The candidate grid function `L - δ`, with `δ` the least cost of a path to an axis. -/
noncomputable def gridCand (a b : ℕ) (L : Profile) (j i : ℤ) : ℤ :=
  ⌊L.eval j i - dist a b L (j, i)⌋

theorem gridCand_cast {a b : ℕ} {L : Profile} (hL : Admissible a b L) (j i : ℤ) :
    (gridCand a b L j i : ℚ) = L.eval j i - dist a b L (j, i) := by
  obtain ⟨k, hk⟩ := isIntQ_dist hL (j, i)
  unfold gridCand
  simp only at hk
  rw [hk, Int.floor_intCast]

theorem deficit_gridCand {a b : ℕ} {L : Profile} (hL : Admissible a b L) :
    deficit L (gridCand a b L) = dist a b L := by
  funext p
  unfold deficit
  rw [gridCand_cast hL]
  ring

theorem isGridFun_gridCand {a b : ℕ} {L : Profile} (hL : Admissible a b L) :
    IsGridFun a b L (gridCand a b L) := by
  have hD : DiffBounds a b L (gridCand a b L) := by
    rw [← edgeIneq_deficit_iff, deficit_gridCand hL]
    exact dist_edgeIneq hL
  refine ⟨⟨hD, ?_⟩, ?_, ⟨(reachBound a b L : ℚ) / L.den, ?_⟩⟩
  · rw [support_iff_eqEdge hL.a_pos hL.b_pos hD, deficit_gridCand hL]
    exact dist_eqEdge hL
  · intro j i h
    rw [gridCand_cast hL, dist_eq_zero (p := (j, i)) h]
    ring
  · intro j i
    rw [gridCand_cast hL, sub_sub_cancel, abs_of_nonneg (dist_nonneg (a := a) (b := b) _)]
    exact dist_le_bound hL _

/-- The deficit of a grid function is bounded below. -/
theorem deficit_bddBelow {a b : ℕ} {L : Profile} {U : ℤ → ℤ → ℤ} (hU : IsGridFun a b L U) :
    ∃ m : ℚ, ∀ p, m ≤ deficit L U p := by
  obtain ⟨B, hB⟩ := hU.2.2
  refine ⟨-B, fun p => ?_⟩
  have h1 := hB p.1 p.2
  have h2 := neg_abs_le (L.eval p.1 p.2 - U p.1 p.2)
  unfold deficit
  linarith

/-- The deficit of a grid function vanishes on the axes. -/
theorem deficit_eq_zero {a b : ℕ} {L : Profile} {U : ℤ → ℤ → ℤ} (hU : IsGridFun a b L U)
    {p : ℤ × ℤ} (h : OnAxis a b L p.1 p.2) : deficit L U p = 0 := by
  unfold deficit
  rw [hU.2.1 _ _ h]
  ring

/-- Of two grid functions, the deficit of one is at most the deficit of the other. -/
theorem deficit_le {a b : ℕ} {L : Profile} (ha : 0 < a) (hb : 0 < b) {U V : ℤ → ℤ → ℤ}
    (hU : IsGridFun a b L U) (hV : IsGridFun a b L V) (p : ℤ × ℤ) :
    deficit L V p ≤ deficit L U p := by
  obtain ⟨m, hm⟩ := deficit_bddBelow hU
  refine le_of_edgeIneq_of_eqEdge ha hb (edgeIneq_deficit_iff.2 hV.1.1) ?_ hm ?_ p
  · intro q _
    exact (support_iff_eqEdge ha hb hU.1.1).1 hU.1.2 q
  · intro q hq
    rw [deficit_eq_zero hU hq, deficit_eq_zero hV hq]

/-- The grid function is unique. -/
theorem isGridFun_unique {a b : ℕ} {L : Profile} (h : Admissible a b L) {U V : ℤ → ℤ → ℤ}
    (hU : IsGridFun a b L U) (hV : IsGridFun a b L V) : U = V := by
  funext j i
  have h1 := deficit_le h.a_pos h.b_pos hU hV (j, i)
  have h2 := deficit_le h.a_pos h.b_pos hV hU (j, i)
  unfold deficit at h1 h2
  have : (U j i : ℚ) = V j i := by linarith
  exact_mod_cast this

/-- The grid function exists and lies below the profile. -/
theorem exists_isGridFun {a b : ℕ} {L : Profile} (h : Admissible a b L) :
    ∃ U : ℤ → ℤ → ℤ, IsGridFun a b L U ∧ ∀ j i, (U j i : ℚ) ≤ L.eval j i := by
  refine ⟨gridCand a b L, isGridFun_gridCand h, fun j i => ?_⟩
  rw [gridCand_cast h]
  linarith [dist_nonneg (a := a) (b := b) (L := L) (j, i)]

/-- A grid function lies below the profile. -/
theorem isGridFun_le {a b : ℕ} {L : Profile} (h : Admissible a b L) {U : ℤ → ℤ → ℤ}
    (hU : IsGridFun a b L U) (j i : ℤ) : (U j i : ℚ) ≤ L.eval j i := by
  obtain ⟨V, hV, hle⟩ := exists_isGridFun h
  rw [isGridFun_unique h hU hV]
  exact hle j i

open Classical in
/-- The grid function of an admissible profile (chosen; unique by `isGridFun_unique`). -/
noncomputable def gridFun (a b : ℕ) (L : Profile) : ℤ → ℤ → ℤ :=
  if h : ∃ U, IsGridFun a b L U then Classical.choose h else fun _ _ => 0

theorem gridFun_spec {a b : ℕ} {L : Profile} (h : Admissible a b L) :
    IsGridFun a b L (gridFun a b L) := by
  have h' : ∃ U, IsGridFun a b L U := (exists_isGridFun h).imp fun _ hU => hU.1
  unfold gridFun
  rw [dif_pos h']
  exact Classical.choose_spec h'

theorem eq_gridFun {a b : ℕ} {L : Profile} (h : Admissible a b L) {U : ℤ → ℤ → ℤ}
    (hU : IsGridFun a b L U) : U = gridFun a b L :=
  isGridFun_unique h hU (gridFun_spec h)

end FLatticePaper.Section9.SlopeGrid
