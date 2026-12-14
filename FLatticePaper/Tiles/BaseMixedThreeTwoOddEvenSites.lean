import FLatticePaper.Tiles.CorrectedFiniteFaces
import Mathlib.Tactic.ClearExcept

/-! Both inclusions of the odd alternate diagram for base family 3 and exit 2 on even sites. -/

namespace FLatticePaper.Tiles.BaseMixedThreeTwoOddEvenSites

open CorrectedFiniteFaces CorrectedLevelTests Lean

structure Register where
  d : ℤ
  X : ℤ
  Y : ℤ

structure Frame (r : Register) : Prop where
  f0 : 0 ≤ (r.d-4)
  f1 : r.d%2=0
  f2 : r.X%2=0

/-- The four levels of each polygon and the explicit boundary conditions on each component of the alternate parent. -/
def test (r : Register) : ℕ → ℕ → Test
  | 0, 0 => .line 12 (.sloped (r.Y+1) (3*r.d+2) (3*r.X+6))
  | 0, 1 => .line 12 (.sloped (2*r.d-r.Y+1) (3*r.d+2) (-3*r.X+18))
  | 0, 2 => .line 12 (.sloped (r.X) (2*r.d+1) (4*r.Y))
  | 0, 3 => .line 12 (.sloped (3*r.d-r.X+2) (2*r.d+1) (-4*r.Y+8))
  | 1, 0 => .line 12 (.sloped (r.Y+1) (r.d) (r.X+2))
  | 1, 1 => .line 12 (.sloped (r.d-r.Y) (r.d) (-r.X+4))
  | 1, 2 => .line 12 (.sloped (r.X) (r.d) (2*r.Y))
  | 1, 3 => .line 12 (.sloped (r.d-r.X) (r.d) (-2*r.Y))
  | 2, 0 => .line 12 (.sloped (-2*r.d+r.Y-4) (r.d) (-3*r.d+r.X-4))
  | 2, 1 => .line 12 (.sloped (3*r.d-r.Y+5) (r.d) (3*r.d-r.X+10))
  | 2, 2 => .line 12 (.sloped (-3*r.d+r.X-6) (r.d) (-4*r.d+2*r.Y-10))
  | 2, 3 => .line 12 (.sloped (4*r.d-r.X+6) (r.d) (4*r.d-2*r.Y+10))
  | 3, 0 => .line 12 (.sloped (r.Y) (2*r.d+2) (-2*r.d+2*r.X+4))
  | 3, 1 => .line 12 (.sloped (r.d-r.Y+2) (2*r.d+2) (2*r.d-2*r.X+8))
  | 3, 2 => .line 12 (.sloped (-r.d+r.X) (r.d+1) (2*r.Y-2))
  | 3, 3 => .line 12 (.sloped (3*r.d-r.X+2) (r.d+1) (-2*r.Y+4))
  | 4, 0 => .line 12 (.sloped (-r.d+r.Y-2) (2*r.d+2) (-4*r.d+2*r.X))
  | 4, 1 => .line 12 (.sloped (2*r.d-r.Y+4) (2*r.d+2) (4*r.d-2*r.X+12))
  | 4, 2 => .line 12 (.sloped (-2*r.d+r.X-2) (r.d+1) (-2*r.d+2*r.Y-6))
  | 4, 3 => .line 12 (.sloped (4*r.d-r.X+4) (r.d+1) (2*r.d-2*r.Y+8))
  | 5, 0 => .line 12 (.sloped (-r.d+r.Y+1) (2*r.d+2) (2*r.X))
  | 5, 1 => .line 12 (.sloped (2*r.d-r.Y+1) (2*r.d+2) (-2*r.X+12))
  | 5, 2 => .line 12 (.sloped (r.X-2) (r.d+1) (-2*r.d+2*r.Y))
  | 5, 3 => .line 12 (.sloped (2*r.d-r.X+4) (r.d+1) (2*r.d-2*r.Y+2))
  | 6, 0 => .line 12 (.sloped (-2*r.d+r.Y-1) (2*r.d+2) (-2*r.d+2*r.X-4))
  | 6, 1 => .line 12 (.sloped (3*r.d-r.Y+3) (2*r.d+2) (2*r.d-2*r.X+16))
  | 6, 2 => .line 12 (.sloped (-r.d+r.X-4) (r.d+1) (-4*r.d+2*r.Y-4))
  | 6, 3 => .line 12 (.sloped (3*r.d-r.X+6) (r.d+1) (4*r.d-2*r.Y+6))
  | 9, 0 => .line 12 (.sloped (-r.d+r.Y-1) (3*r.d+2) (-3*r.d+3*r.X))
  | 9, 1 => .line 12 (.sloped (3*r.d-r.Y+3) (3*r.d+2) (3*r.d-3*r.X+24))
  | 9, 2 => .line 12 (.sloped (-r.d+r.X-2) (2*r.d+1) (-4*r.d+4*r.Y-8))
  | 9, 3 => .line 12 (.sloped (4*r.d-r.X+4) (2*r.d+1) (4*r.d-4*r.Y+16))
  | _, _ => .boundary True

def arity : ℕ → ℕ
  | 0 => 4
  | 1 => 4
  | 2 => 4
  | 3 => 4
  | 4 => 4
  | 5 => 4
  | 6 => 4
  | 9 => 4
  | _ => 0

def contains (r : Register) (i : ℕ) : Prop := ∀ j : Fin (arity i), (test r i j.val).holds

private abbrev Pos (r : Register) (i : ℕ) := ∀ j : Fin (arity i), ∀ k : Fin 26, (test r i j.val).bound true k.val
private abbrev Neg (r : Register) (i j : ℕ) := ∀ k : Fin 26, (test r i j).bound false k.val


/-- Unfold one test by evaluation and close its validity condition. -/
local macro "valid_case" : tactic =>
  `(tactic| (whnf <;> (try simp only [Line.valid, true_and]) <;> (first | trivial | omega)))

private theorem valid0 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 0 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid1 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 1 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid2 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 2 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid3 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 3 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid4 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 4 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid5 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 5 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid6 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 6 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid7 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 7 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid8 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 8 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid9 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 9 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem ok (r : Register) (h : Frame r) (i : Fin 10) (j : Fin 12) (k : Fin 26) :
    (test r i.val j.val).valid k.val := by
  fin_cases i
  · exact valid0 r h j k
  · exact valid1 r h j k
  · exact valid2 r h j k
  · exact valid3 r h j k
  · exact valid4 r h j k
  · exact valid5 r h j k
  · exact valid6 r h j k
  · exact valid7 r h j k
  · exact valid8 r h j k
  · exact valid9 r h j k

private theorem positive (r : Register) (h : Frame r) (i : Fin 10) (hit : contains r i.val) : Pos r i.val := by
  intro j k
  have bound : arity i.val≤12 := by fin_cases i <;> decide
  exact Test.bounds _ true _ (ok r h i ⟨j.val,by have := j.isLt; omega⟩ k) (hit j)

private abbrev Outside0 (r : Register) := Neg r 0 0 ∨ Neg r 0 1 ∨ Neg r 0 2 ∨ Neg r 0 3
private theorem outside0 {r : Register} (h : Frame r) (miss : ¬contains r 0) : Outside0 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 0 j.val := fun k =>
    Test.bounds _ false _ (ok r h 0 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside0 <;> tauto

private abbrev Outside9 (r : Register) := Neg r 9 0 ∨ Neg r 9 1 ∨ Neg r 9 2 ∨ Neg r 9 3
private theorem outside9 {r : Register} (h : Frame r) (miss : ¬contains r 9) : Outside9 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 9 j.val := fun k =>
    Test.bounds _ false _ (ok r h 9 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside9 <;> tauto

private abbrev Outside1 (r : Register) := Neg r 1 0 ∨ Neg r 1 1 ∨ Neg r 1 2 ∨ Neg r 1 3
private theorem outside1 {r : Register} (h : Frame r) (miss : ¬contains r 1) : Outside1 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 1 j.val := fun k =>
    Test.bounds _ false _ (ok r h 1 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside1 <;> tauto

private abbrev Outside2 (r : Register) := Neg r 2 0 ∨ Neg r 2 1 ∨ Neg r 2 2 ∨ Neg r 2 3
private theorem outside2 {r : Register} (h : Frame r) (miss : ¬contains r 2) : Outside2 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 2 j.val := fun k =>
    Test.bounds _ false _ (ok r h 2 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside2 <;> tauto

private abbrev Outside3 (r : Register) := Neg r 3 0 ∨ Neg r 3 1 ∨ Neg r 3 2 ∨ Neg r 3 3
private theorem outside3 {r : Register} (h : Frame r) (miss : ¬contains r 3) : Outside3 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 3 j.val := fun k =>
    Test.bounds _ false _ (ok r h 3 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside3 <;> tauto

private abbrev Outside4 (r : Register) := Neg r 4 0 ∨ Neg r 4 1 ∨ Neg r 4 2 ∨ Neg r 4 3
private theorem outside4 {r : Register} (h : Frame r) (miss : ¬contains r 4) : Outside4 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 4 j.val := fun k =>
    Test.bounds _ false _ (ok r h 4 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside4 <;> tauto

private abbrev Outside5 (r : Register) := Neg r 5 0 ∨ Neg r 5 1 ∨ Neg r 5 2 ∨ Neg r 5 3
private theorem outside5 {r : Register} (h : Frame r) (miss : ¬contains r 5) : Outside5 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 5 j.val := fun k =>
    Test.bounds _ false _ (ok r h 5 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside5 <;> tauto

private abbrev Outside6 (r : Register) := Neg r 6 0 ∨ Neg r 6 1 ∨ Neg r 6 2 ∨ Neg r 6 3
private theorem outside6 {r : Register} (h : Frame r) (miss : ¬contains r 6) : Outside6 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 6 j.val := fun k =>
    Test.bounds _ false _ (ok r h 6 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside6 <;> tauto

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [test,Test.bound,fact] at x; exact x))

private theorem fact0 {r : Register} (b0 : Frame r) :
    4 ≤ r.d := by
  normalize_fact b0.f0

private theorem fact1 {r : Register} (b0 : Neg r 3 0) :
    r.Y ≤ 12 := by
  normalize_fact b0 0

private theorem fact2 {r : Register} (b0 : Neg r 3 0) :
    r.Y < 0 ∨ 0 < -(2 * r.d) + 2 * r.X + 4 := by
  normalize_fact b0 13

private theorem fact3 {r : Register} (b0 : Neg r 3 0) :
    r.Y < 1 ∨ 2 * r.d + 2 < -(2 * r.d) + 2 * r.X + 4 := by
  normalize_fact b0 14

private theorem fact4 {r : Register} (b0 : Neg r 3 0) :
    r.Y < 2 ∨ 2 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X + 4 := by
  normalize_fact b0 15

private theorem fact5 {r : Register} (b0 : Neg r 3 0) :
    r.Y < 3 ∨ 3 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X + 4 := by
  normalize_fact b0 16

private theorem fact6 {r : Register} (b0 : Neg r 3 0) :
    r.Y < 4 ∨ 4 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X + 4 := by
  normalize_fact b0 17

private theorem fact7 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + 1 ∨ 3 * r.X + 6 ≤ -(3 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + 1 ∨ 3 * r.X + 6 ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    0 < r.Y ∨ 3 * r.X + 6 ≤ 3 * r.d + 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    2 < r.Y + 1 ∨ 3 * r.X + 6 ≤ 2 * (3 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    3 < r.Y + 1 ∨ 3 * r.X + 6 ≤ 3 * (3 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 16

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    4 < r.Y + 1 ∨ 3 * r.X + 6 ≤ 4 * (3 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 17

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    -12 ≤ r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact14 {r : Register} (b0 : Pos r 0) :
    -2 < r.X ∨ 4 * r.Y ≤ -(2 * (2 * r.d + 1)) := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact15 {r : Register} (b0 : Pos r 0) :
    -6 < 3 * r.d - r.X + 2 ∨ 8 + 6 * (2 * r.d + 1) ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 7

private theorem fact16 {r : Register} (b0 : Frame r) :
    r.d % 2 = 0 := by
  normalize_fact b0.f1

private theorem fact17 {r : Register} (b0 : Frame r) :
    r.X % 2 = 0 := by
  normalize_fact b0.f2

private theorem fact18 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 2 < -1 ∨ -2 < 2 * r.d - 2 * r.X + 8 + 2 * r.d := by
  normalize_fact b0 12

private theorem fact19 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 2 < 0 ∨ 0 < 2 * r.d - 2 * r.X + 8 := by
  normalize_fact b0 13

private theorem fact20 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 2 < 1 ∨ 2 * r.d + 2 < 2 * r.d - 2 * r.X + 8 := by
  normalize_fact b0 14

private theorem fact21 {r : Register} (b0 : Neg r 3 1) :
    r.d < r.Y ∨ 2 * (2 * r.d + 2) < 2 * r.d - 2 * r.X + 8 := by
  normalize_fact b0 15

private theorem fact22 {r : Register} (b0 : Neg r 4 0) :
    r.Y < r.d + 2 ∨ 4 * r.d < 2 * r.X := by
  normalize_fact b0 13

private theorem fact23 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y - 2 < 1 ∨ 4 * r.d + (2 * r.d + 2) < 2 * r.X := by
  normalize_fact b0 14

private theorem fact24 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y - 2 < 2 ∨ 4 * r.d + 2 * (2 * r.d + 2) < 2 * r.X := by
  normalize_fact b0 15

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + 1 ∨ 3 * r.X + 6 ≤ -(4 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact26 {r : Register} (b0 : Pos r 0) :
    -5 < 2 * r.d - r.Y + 1 ∨ 18 + 5 * (3 * r.d + 2) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact27 {r : Register} (b0 : Pos r 0) :
    2 < r.X ∨ 4 * r.Y ≤ 2 * (2 * r.d + 1) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact28 {r : Register} (b0 : Pos r 0) :
    -12 ≤ 3 * r.d - r.X + 2 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact29 {r : Register} (b0 : Neg r 1 0) :
    r.Y < 0 ∨ r.d < r.X + 2 := by
  normalize_fact b0 14

private theorem fact30 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 1 < 2 ∨ 2 * r.d < r.X + 2 := by
  normalize_fact b0 15

private theorem fact31 {r : Register} (b0 : Neg r 3 2) :
    r.X ≤ r.d + 12 := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Neg r 3 2) :
    r.X < r.d + 3 ∨ 3 * (r.d + 1) < 2 * r.Y - 2 := by
  normalize_fact b0 16

private theorem fact33 {r : Register} (b0 : Neg r 1 1) :
    r.d - r.Y < 1 ∨ r.X + r.d < 4 := by
  normalize_fact b0 14

private theorem fact34 {r : Register} (b0 : Neg r 3 2) :
    r.X < r.d + 2 ∨ 2 * (r.d + 1) < 2 * r.Y - 2 := by
  normalize_fact b0 15

private theorem fact35 {r : Register} (b0 : Neg r 5 0) :
    -r.d + r.Y + 1 < 0 ∨ 0 < r.X := by
  normalize_fact b0 13

private theorem fact36 {r : Register} (b0 : Neg r 5 0) :
    r.Y < r.d ∨ 2 * r.d + 2 < 2 * r.X := by
  normalize_fact b0 14

private theorem fact37 {r : Register} (b0 : Neg r 5 0) :
    -r.d + r.Y + 1 < 2 ∨ 2 * r.d + 2 < r.X := by
  normalize_fact b0 15

private theorem fact38 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 1 < 2 ∨ 2 * r.X + 2 * (2 * r.d + 2) < 12 := by
  normalize_fact b0 15

private theorem fact40 {r : Register} (b0 : Neg r 5 2) :
    r.X ≤ 14 := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Neg r 5 2) :
    r.X < 2 ∨ r.d < r.Y := by
  normalize_fact b0 13

private theorem fact42 {r : Register} (b0 : Neg r 5 2) :
    r.X - 2 < 2 ∨ 2 * r.d + 2 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 15

private theorem fact43 {r : Register} (b0 : Pos r 0) :
    0 < r.X ∨ 4 * r.Y ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact44 {r : Register} (b0 : Neg r 5 3) :
    2 * r.d - r.X + 4 ≤ 12 := by
  normalize_fact b0 0

private theorem fact45 {r : Register} (b0 : Neg r 5 3) :
    2 * r.d - r.X + 4 < 0 ∨ 0 < 2 * r.d - 2 * r.Y + 2 := by
  normalize_fact b0 13

private theorem fact46 {r : Register} (b0 : Neg r 5 3) :
    2 * r.d - r.X + 4 < 1 ∨ r.d + 1 < 2 * r.d - 2 * r.Y + 2 := by
  normalize_fact b0 14

private theorem fact47 {r : Register} (b0 : Pos r 0) :
    -3 < 2 * r.d - r.Y + 1 ∨ 18 + 3 * (3 * r.d + 2) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact48 {r : Register} (b0 : Neg r 1 2) :
    r.X ≤ 12 := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : Neg r 1 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 13

private theorem fact50 {r : Register} (b0 : Neg r 1 2) :
    r.X < 2 ∨ r.d < r.Y := by
  normalize_fact b0 15

private theorem fact51 {r : Register} (b0 : Neg r 1 2) :
    r.X < 3 ∨ 3 * r.d < 2 * r.Y := by
  normalize_fact b0 16

private theorem fact52 {r : Register} (b0 : Neg r 1 3) :
    r.d ≤ 12 + r.X := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : Neg r 1 3) :
    r.d - r.X < -2 ∨ r.Y < r.d := by
  normalize_fact b0 11

private theorem fact54 {r : Register} (b0 : Neg r 1 3) :
    r.d < r.X ∨ 2 * r.Y < 0 := by
  normalize_fact b0 13

private theorem fact55 {r : Register} (b0 : Neg r 1 3) :
    r.d - r.X < 1 ∨ r.d < -(2 * r.Y) := by
  normalize_fact b0 14

private theorem fact56 {r : Register} (b0 : Neg r 3 2) :
    r.X < r.d ∨ 1 < r.Y := by
  normalize_fact b0 13

private theorem fact57 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + 1 ∨ 3 * r.X + 6 ≤ -(2 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact58 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 2 ≤ 12 := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 2 < -2 ∨ 2 * r.Y < 4 + 2 * (r.d + 1) := by
  normalize_fact b0 11

private theorem fact60 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 2 < 0 ∨ 2 * r.Y < 4 := by
  normalize_fact b0 13

private theorem fact61 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 2 < 1 ∨ 2 * r.Y + (r.d + 1) < 4 := by
  normalize_fact b0 14

private theorem fact62 {r : Register} (b0 : Pos r 0) :
    -4 < 3 * r.d - r.X + 2 ∨ 8 + 4 * (2 * r.d + 1) ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact63 {r : Register} (b0 : Pos r 0) :
    -2 < 3 * r.d - r.X + 2 ∨ 8 + 2 * (2 * r.d + 1) ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact64 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 4 ≤ 12 := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 4 < 1 ∨ 2 * r.d + 2 < 4 * r.d - 2 * r.X + 12 := by
  normalize_fact b0 14

private theorem fact66 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 4 < 3 ∨ 3 * (2 * r.d + 2) < 4 * r.d - 2 * r.X + 12 := by
  normalize_fact b0 16

private theorem fact67 {r : Register} (b0 : Pos r 0) :
    -1 < 2 * r.d - r.Y + 1 ∨ -(3 * r.X) + 18 + 3 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact68 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact69 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 1 < 3 ∨ 3 * r.d < r.X + 2 := by
  normalize_fact b0 16

private theorem fact70 {r : Register} (b0 : Neg r 4 2) :
    -(2 * r.d) + r.X - 2 < 2 ∨ 2 * (r.d + 1) < -(2 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 15

private theorem fact71 {r : Register} (b0 : Neg r 1 1) :
    r.d < r.Y ∨ r.X < 4 := by
  normalize_fact b0 13

private theorem fact72 {r : Register} (b0 : Neg r 4 2) :
    r.X ≤ 2 * r.d + 14 := by
  normalize_fact b0 0

private theorem fact73 {r : Register} (b0 : Neg r 4 2) :
    r.X < 2 * r.d + 2 ∨ 2 * r.d + 6 < 2 * r.Y := by
  normalize_fact b0 13

private theorem fact74 {r : Register} (b0 : Pos r 0) :
    -4 < 2 * r.d - r.Y + 1 ∨ 18 + 4 * (3 * r.d + 2) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact75 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 1 < -1 ∨ 2 * r.X + (-2 + -(2 * r.d)) < 12 := by
  normalize_fact b0 12

private theorem fact76 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 1 < 0 ∨ 2 * r.X < 12 := by
  normalize_fact b0 13

private theorem fact77 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d < r.Y ∨ 2 * r.X + (2 * r.d + 2) < 12 := by
  normalize_fact b0 14

private theorem fact78 {r : Register} (b0 : Pos r 0) :
    -2 < 2 * r.d - r.Y + 1 ∨ 18 + 2 * (3 * r.d + 2) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact79 {r : Register} (b0 : Pos r 0) :
    0 < 2 * r.d - r.Y + 1 ∨ 18 ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact80 {r : Register} (b0 : Pos r 0) :
    r.Y < 2 * r.d ∨ 18 ≤ 3 * r.X + (3 * r.d + 2) := by
  normalize_fact b0 ⟨1,by decide⟩ 14

private theorem fact81 {r : Register} (b0 : Neg r 5 2) :
    r.X - 2 < 3 ∨ 2 * r.d + 3 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 16

private theorem fact82 {r : Register} (b0 : Neg r 1 2) :
    r.X < 4 ∨ 4 * r.d < 2 * r.Y := by
  normalize_fact b0 17

private theorem fact83 {r : Register} (b0 : Neg r 1 2) :
    r.X < 5 ∨ 5 * r.d < 2 * r.Y := by
  normalize_fact b0 18

private theorem fact84 {r : Register} (b0 : Neg r 3 2) :
    r.X < r.d + 4 ∨ 4 * (r.d + 1) < 2 * r.Y - 2 := by
  normalize_fact b0 17

private theorem fact85 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 4 ≤ 12 := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 4 < 0 ∨ 0 < 2 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 13

private theorem fact87 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 4 < 2 ∨ 2 * (r.d + 1) < 2 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 15

private theorem fact88 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 4 < 3 ∨ 3 * (r.d + 1) < 2 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 16

private theorem fact89 {r : Register} (b0 : Pos r 9) :
    1 < 3 + (-r.d + r.Y) ∨ 3 * r.X + 3 * (3 * r.d + 2) ≤ 3 * r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact90 {r : Register} (b0 : Pos r 9) :
    1 < 2 + (-r.d + r.Y) ∨ 3 * r.X + 2 * (3 * r.d + 2) ≤ 3 * r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact91 {r : Register} (b0 : Pos r 9) :
    2 ≤ -r.d + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact92 {r : Register} (b0 : Pos r 9) :
    r.d < r.X ∨ 2 * (2 * r.d + 1) + (-(4 * r.d) + 4 * r.Y) ≤ 8 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact93 {r : Register} (b0 : Pos r 9) :
    -2 < 4 * r.d - r.X + 4 ∨ 4 * r.d - 4 * r.Y + 16 ≤ -(2 * (2 * r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact94 {r : Register} (b0 : Neg r 5 0) :
    -r.d + r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact95 {r : Register} (b0 : Neg r 5 0) :
    -r.d + r.Y + 1 < 3 ∨ 3 * (2 * r.d + 2) < 2 * r.X := by
  normalize_fact b0 16

private theorem fact96 {r : Register} (b0 : Neg r 5 0) :
    -r.d + r.Y + 1 < 5 ∨ 5 * (2 * r.d + 2) < 2 * r.X := by
  normalize_fact b0 18

private theorem fact97 {r : Register} (b0 : Pos r 9) :
    2 < -r.d + r.Y - 1 ∨ 3 * r.X ≤ 3 * r.d + 2 * (3 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact98 {r : Register} (b0 : Pos r 9) :
    -4 < 4 * r.d - r.X + 4 ∨ 4 * r.d - 4 * r.Y + 16 ≤ -(4 * (2 * r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact99 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 1 < -2 ∨ 2 * r.X < 12 + 2 * (2 * r.d + 2) := by
  normalize_fact b0 11

private theorem fact100 {r : Register} (b0 : Neg r 6 0) :
    r.Y ≤ 2 * r.d + 13 := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 1 < 1 ∨ 2 * r.d + 2 < -(2 * r.d) + 2 * r.X - 4 := by
  normalize_fact b0 14

private theorem fact102 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 1 < 2 ∨ 2 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X - 4 := by
  normalize_fact b0 15

private theorem fact103 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 1 < 3 ∨ 3 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X - 4 := by
  normalize_fact b0 16

private theorem fact104 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 1 < 4 ∨ 4 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X - 4 := by
  normalize_fact b0 17

private theorem fact105 {r : Register} (b0 : Pos r 9) :
    -6 < 4 * r.d - r.X + 4 ∨ 4 * r.d - 4 * r.Y + 16 ≤ -(6 * (2 * r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 7

private theorem fact106 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 3 ≤ 12 := by
  normalize_fact b0 0

private theorem fact107 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 3 < -2 ∨ -(2 * (2 * r.d + 2)) < 2 * r.d - 2 * r.X + 16 := by
  normalize_fact b0 11

private theorem fact108 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 3 < -1 ∨ -2 < 2 * r.d - 2 * r.X + 16 + 2 * r.d := by
  normalize_fact b0 12

private theorem fact109 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 3 < 0 ∨ 0 < 2 * r.d - 2 * r.X + 16 := by
  normalize_fact b0 13

private theorem fact110 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 3 < 1 ∨ 2 * r.d + 2 < 2 * r.d - 2 * r.X + 16 := by
  normalize_fact b0 14

private theorem fact111 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 3 < 2 ∨ 2 * (2 * r.d + 2) < 2 * r.d - 2 * r.X + 16 := by
  normalize_fact b0 15

private theorem fact112 {r : Register} (b0 : Pos r 9) :
    -5 < 3 * r.d - r.Y + 3 ∨ 3 * r.d - 3 * r.X + 24 ≤ -(5 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact113 {r : Register} (b0 : Pos r 9) :
    -3 < 3 * r.d - r.Y + 3 ∨ 3 * r.d - 3 * r.X + 24 ≤ -(3 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact114 {r : Register} (b0 : Pos r 9) :
    -2 < 3 * r.d - r.Y + 3 ∨ 3 * r.d - 3 * r.X + 24 ≤ -(2 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact115 {r : Register} (b0 : Pos r 9) :
    -1 < 3 * r.d - r.Y + 3 ∨ 3 * r.d - 3 * r.X + 24 + 3 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact116 {r : Register} (b0 : Pos r 9) :
    0 < 3 * r.d - r.Y + 3 ∨ 3 * r.d - 3 * r.X + 24 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact117 {r : Register} (b0 : Pos r 9) :
    1 < 3 * r.d - r.Y + 3 ∨ 3 * r.d - 3 * r.X + 24 ≤ 3 * r.d + 2 := by
  normalize_fact b0 ⟨1,by decide⟩ 14

private theorem fact118 {r : Register} (b0 : Pos r 9) :
    -12 ≤ 4 * r.d - r.X + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact119 {r : Register} (b0 : Neg r 6 2) :
    r.X ≤ r.d + 16 := by
  normalize_fact b0 0

private theorem fact120 {r : Register} (b0 : Neg r 6 2) :
    r.X < r.d + 4 ∨ 4 * r.d + 4 < 2 * r.Y := by
  normalize_fact b0 13

private theorem fact121 {r : Register} (b0 : Neg r 6 2) :
    -r.d + r.X - 4 < 2 ∨ 2 * (r.d + 1) < -(4 * r.d) + 2 * r.Y - 4 := by
  normalize_fact b0 15

private theorem fact122 {r : Register} (b0 : Neg r 6 2) :
    -r.d + r.X - 4 < 3 ∨ 3 * (r.d + 1) < -(4 * r.d) + 2 * r.Y - 4 := by
  normalize_fact b0 16

private theorem fact123 {r : Register} (b0 : Pos r 9) :
    r.d + 2 < r.X ∨ 4 * r.Y ≤ 4 * r.d + 8 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact124 {r : Register} (b0 : Pos r 9) :
    2 < -r.d + r.X - 2 ∨ 4 * r.Y ≤ 4 * r.d + (2 * (2 * r.d + 1) + 8) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact125 {r : Register} (b0 : Neg r 4 0) :
    r.Y ≤ r.d + 14 := by
  normalize_fact b0 0

private theorem fact126 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y - 2 < 4 ∨ 4 * r.d + 4 * (2 * r.d + 2) < 2 * r.X := by
  normalize_fact b0 17

private theorem fact127 {r : Register} (b0 : Neg r 6 3) :
    3 * r.d - r.X + 6 ≤ 12 := by
  normalize_fact b0 0

private theorem fact128 {r : Register} (b0 : Neg r 2 0) :
    -(2 * r.d) + r.Y - 4 < 2 ∨ 2 * r.d < -(3 * r.d) + r.X - 4 := by
  normalize_fact b0 15

private theorem fact129 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 4 < -2 ∨ -(2 * (2 * r.d + 2)) < 4 * r.d - 2 * r.X + 12 := by
  normalize_fact b0 11

private theorem fact130 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 4 < -1 ∨ -2 < 4 * r.d - 2 * r.X + 12 + 2 * r.d := by
  normalize_fact b0 12

private theorem fact131 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 4 < 0 ∨ 0 < 4 * r.d - 2 * r.X + 12 := by
  normalize_fact b0 13

private theorem fact132 {r : Register} (b0 : Neg r 6 3) :
    3 * r.d - r.X + 6 < 0 ∨ 0 < 4 * r.d - 2 * r.Y + 6 := by
  normalize_fact b0 13

private theorem fact133 {r : Register} (b0 : Neg r 6 3) :
    3 * r.d - r.X + 6 < 1 ∨ r.d + 1 < 4 * r.d - 2 * r.Y + 6 := by
  normalize_fact b0 14

private theorem fact134 {r : Register} (b0 : Neg r 4 2) :
    -(2 * r.d) + r.X - 2 < 3 ∨ 3 * (r.d + 1) < -(2 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 16

private theorem fact135 {r : Register} (b0 : Pos r 9) :
    r.d + 1 < r.Y ∨ r.X ≤ r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact136 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 4 < -2 ∨ -(2 * (r.d + 1)) < 2 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 11

private theorem fact137 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 5 < 0 ∨ 0 < 3 * r.d - r.X + 10 := by
  normalize_fact b0 13

private theorem fact138 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 5 < 1 ∨ r.d < 3 * r.d - r.X + 10 := by
  normalize_fact b0 14

private theorem fact139 {r : Register} (b0 : Neg r 2 2) :
    r.X ≤ 3 * r.d + 18 := by
  normalize_fact b0 0

private theorem fact140 {r : Register} (b0 : Neg r 2 2) :
    r.X < 3 * r.d + 6 ∨ 4 * r.d + 10 < 2 * r.Y := by
  normalize_fact b0 13

private theorem fact141 {r : Register} (b0 : Neg r 2 2) :
    -(3 * r.d) + r.X - 6 < 2 ∨ 2 * r.d < -(4 * r.d) + 2 * r.Y - 10 := by
  normalize_fact b0 15

private theorem fact142 {r : Register} (b0 : Neg r 2 2) :
    -(3 * r.d) + r.X - 6 < 3 ∨ 3 * r.d < -(4 * r.d) + 2 * r.Y - 10 := by
  normalize_fact b0 16

private theorem fact143 {r : Register} (b0 : Neg r 6 3) :
    3 * r.d - r.X + 6 < -2 ∨ -(2 * (r.d + 1)) < 4 * r.d - 2 * r.Y + 6 := by
  normalize_fact b0 11

private theorem fact144 {r : Register} (b0 : Pos r 9) :
    -4 < 3 * r.d - r.Y + 3 ∨ 3 * r.d - 3 * r.X + 24 ≤ -(4 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact145 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 6 ≤ 12 := by
  normalize_fact b0 0

private theorem fact146 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 6 < -2 ∨ -(2 * r.d) < 4 * r.d - 2 * r.Y + 10 := by
  normalize_fact b0 11

private theorem fact147 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 6 < 0 ∨ 0 < 4 * r.d - 2 * r.Y + 10 := by
  normalize_fact b0 13

private theorem fact148 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 6 < 2 ∨ 2 * r.d < 4 * r.d - 2 * r.Y + 10 := by
  normalize_fact b0 15

private theorem fact149 {r : Register} (b0 : Neg r 5 2) :
    r.X - 2 < 4 ∨ 2 * r.d + 4 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 17

private theorem fact150 {r : Register} (b0 : Neg r 5 2) :
    r.X - 2 < 5 ∨ 2 * r.d + 5 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 18

private theorem fact151 {r : Register} (b0 : Pos r 9) :
    1 < 4 + (-r.d + r.Y) ∨ 3 * r.X + 4 * (3 * r.d + 2) ≤ 3 * r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact152 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y - 2 < 3 ∨ 4 * r.d + 3 * (2 * r.d + 2) < 2 * r.X := by
  normalize_fact b0 16

private theorem fact153 {r : Register} (b0 : Pos r 9) :
    r.d < r.Y ∨ 3 * r.X ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact154 {r : Register} (b0 : Pos r 9) :
    3 < -r.d + r.Y - 1 ∨ 3 * r.X ≤ 3 * r.d + 3 * (3 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 16

private theorem fact155 {r : Register} (b0 : Pos r 9) :
    4 < -r.d + r.Y - 1 ∨ 3 * r.X ≤ 3 * r.d + 4 * (3 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 17

private theorem fact156 {r : Register} (b0 : Neg r 2 0) :
    -(2 * r.d) + r.Y - 4 < 1 ∨ r.d < -(3 * r.d) + r.X - 4 := by
  normalize_fact b0 14

private theorem fact157 {r : Register} (b0 : Neg r 5 3) :
    2 * r.d - r.X + 4 < -2 ∨ -(2 * (r.d + 1)) < 2 * r.d - 2 * r.Y + 2 := by
  normalize_fact b0 11

private theorem fact158 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 4 < 1 ∨ r.d + 1 < 2 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 14

private theorem fact159 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 5 ≤ 12 := by
  normalize_fact b0 0

private theorem fact160 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 5 < 2 ∨ 2 * r.d < 3 * r.d - r.X + 10 := by
  normalize_fact b0 15

private theorem fact161 {r : Register} (b0 : Neg r 4 2) :
    -(2 * r.d) + r.X - 2 < 4 ∨ 4 * (r.d + 1) < -(2 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 17

private theorem fact162 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 6 < 3 ∨ 3 * r.d < 4 * r.d - 2 * r.Y + 10 := by
  normalize_fact b0 16

private theorem fact163 {r : Register} (b0 : Pos r 9) :
    1 < -r.d + r.Y - 1 ∨ 3 * r.X ≤ 3 * r.d + (3 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact164 {r : Register} (b0 : Neg r 3 2) :
    r.X < r.d + 6 ∨ 6 * (r.d + 1) < 2 * r.Y - 2 := by
  normalize_fact b0 19

private theorem fact165 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 2 < -1 ∨ 2 * r.Y + (-1 + -r.d) < 4 := by
  normalize_fact b0 12

private theorem fact166 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 2 < -4 ∨ 2 * r.Y < 4 + 4 * (r.d + 1) := by
  normalize_fact b0 9

private theorem fact167 {r : Register} (b0 : Neg r 2 2) :
    -(3 * r.d) + r.X - 6 < -2 ∨ 10 < 2 * r.d + (-(4 * r.d) + 2 * r.Y) := by
  normalize_fact b0 11

private theorem fact168 {r : Register} (b0 : Neg r 0 0) :
    r.Y < 0 ∨ 3 * r.d + 2 < 3 * r.X + 6 := by
  normalize_fact b0 14

private theorem fact169 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 < 2 ∨ 2 * (3 * r.d + 2) < 3 * r.X + 6 := by
  normalize_fact b0 15

private theorem fact170 {r : Register} (b0 : Pos r 1) :
    -3 < r.Y + 1 ∨ r.X + 2 ≤ -(3 * r.d) := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact171 {r : Register} (b0 : Pos r 1) :
    0 < r.Y + 1 ∨ r.X + 2 ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact172 {r : Register} (b0 : Pos r 1) :
    0 < r.Y ∨ r.X + 2 ≤ r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact173 {r : Register} (b0 : Pos r 1) :
    r.Y < 4 + r.d ∨ 4 + 4 * r.d ≤ r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact174 {r : Register} (b0 : Pos r 1) :
    -12 ≤ r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact175 {r : Register} (b0 : Pos r 1) :
    -2 < r.X ∨ 2 * r.Y ≤ -(2 * r.d) := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact176 {r : Register} (b0 : Pos r 1) :
    r.X ≤ r.d + 12 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact177 {r : Register} (b0 : Pos r 1) :
    r.X < 4 + r.d ∨ 4 * r.d ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact178 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact179 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 1 < 2 ∨ 3 * r.X + 2 * (3 * r.d + 2) < 18 := by
  normalize_fact b0 15

private theorem fact180 {r : Register} (b0 : Neg r 0 2) :
    r.X ≤ 12 := by
  normalize_fact b0 0

private theorem fact181 {r : Register} (b0 : Neg r 0 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 13

private theorem fact182 {r : Register} (b0 : Neg r 0 2) :
    r.X < 2 ∨ 2 * (2 * r.d + 1) < 4 * r.Y := by
  normalize_fact b0 15

private theorem fact183 {r : Register} (b0 : Neg r 0 2) :
    r.X < 3 ∨ 3 * (2 * r.d + 1) < 4 * r.Y := by
  normalize_fact b0 16

private theorem fact184 {r : Register} (b0 : Pos r 1) :
    r.Y < 3 + r.d ∨ 4 + 3 * r.d ≤ r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact185 {r : Register} (b0 : Pos r 1) :
    r.Y < r.d ∨ 4 ≤ r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact186 {r : Register} (b0 : Pos r 1) :
    0 < r.X ∨ 2 * r.Y ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact187 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 2 ≤ 12 := by
  normalize_fact b0 0

private theorem fact188 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 2 < 1 ∨ 4 * r.Y + (2 * r.d + 1) < 8 := by
  normalize_fact b0 14

private theorem fact189 {r : Register} (b0 : Neg r 9 0) :
    r.Y ≤ r.d + 13 := by
  normalize_fact b0 0

private theorem fact190 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y - 1 < 5 ∨ 3 * r.d + 5 * (3 * r.d + 2) < 3 * r.X := by
  normalize_fact b0 18

private theorem fact191 {r : Register} (b0 : Pos r 2) :
    4 < 3 + (-(2 * r.d) + r.Y) ∨ r.X ≤ 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact192 {r : Register} (b0 : Pos r 2) :
    6 ≤ -(3 * r.d) + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact193 {r : Register} (b0 : Pos r 2) :
    -4 < 4 * r.d - r.X + 6 ∨ 4 * r.d - 2 * r.Y + 10 ≤ -(4 * r.d) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact194 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < -2 ∨ -(2 * (3 * r.d + 2)) < 3 * r.d - 3 * r.X + 24 := by
  normalize_fact b0 11

private theorem fact195 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < -1 ∨ -2 < 3 * r.d - 3 * r.X + 24 + 3 * r.d := by
  normalize_fact b0 12

private theorem fact196 {r : Register} (b0 : Pos r 2) :
    -4 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - r.X + 10 ≤ -(4 * r.d) := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact197 {r : Register} (b0 : Pos r 2) :
    -1 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - r.X + 10 ≤ -r.d := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact198 {r : Register} (b0 : Pos r 2) :
    0 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - r.X + 10 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact199 {r : Register} (b0 : Pos r 2) :
    6 < 2 + (-(3 * r.d) + r.X) ∨ 2 * r.d + (-(4 * r.d) + 2 * r.Y) ≤ 10 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact200 {r : Register} (b0 : Pos r 2) :
    -12 ≤ 4 * r.d - r.X + 6 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact201 {r : Register} (b0 : Neg r 9 2) :
    r.X ≤ r.d + 14 := by
  normalize_fact b0 0

private theorem fact202 {r : Register} (b0 : Neg r 9 2) :
    -r.d + r.X - 2 < 4 ∨ 4 * (2 * r.d + 1) < -(4 * r.d) + 4 * r.Y - 8 := by
  normalize_fact b0 17

private theorem fact203 {r : Register} (b0 : Pos r 2) :
    3 * r.d + 6 < r.X ∨ 2 * r.Y ≤ 4 * r.d + 10 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact204 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 4 ≤ 12 := by
  normalize_fact b0 0

private theorem fact205 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 4 < -4 ∨ -(4 * (2 * r.d + 1)) < 4 * r.d - 4 * r.Y + 16 := by
  normalize_fact b0 9

private theorem fact206 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 4 < -2 ∨ -(2 * (2 * r.d + 1)) < 4 * r.d - 4 * r.Y + 16 := by
  normalize_fact b0 11

private theorem fact207 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 4 < 0 ∨ 0 < 4 * r.d - 4 * r.Y + 16 := by
  normalize_fact b0 13

private theorem fact208 {r : Register} (b0 : Pos r 2) :
    1 < -(2 * r.d) + r.Y - 4 ∨ r.X ≤ 3 * r.d + (r.d + 4) := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact209 {r : Register} (b0 : Pos r 2) :
    -2 < 4 * r.d - r.X + 6 ∨ 4 * r.d - 2 * r.Y + 10 ≤ -(2 * r.d) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact210 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact211 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 < 3 ∨ 3 * (3 * r.d + 2) < 3 * r.X + 6 := by
  normalize_fact b0 16

private theorem fact212 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 < 4 ∨ 4 * (3 * r.d + 2) < 3 * r.X + 6 := by
  normalize_fact b0 17

private theorem fact213 {r : Register} (b0 : Pos r 3) :
    -3 < r.Y ∨ -(2 * r.d) + 2 * r.X + 4 ≤ -(3 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact214 {r : Register} (b0 : Pos r 3) :
    0 < r.Y ∨ -(2 * r.d) + 2 * r.X + 4 ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact215 {r : Register} (b0 : Pos r 3) :
    1 < r.Y ∨ -(2 * r.d) + 2 * r.X + 4 ≤ 2 * r.d + 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact216 {r : Register} (b0 : Pos r 3) :
    2 < r.Y ∨ -(2 * r.d) + 2 * r.X + 4 ≤ 2 * (2 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact217 {r : Register} (b0 : Pos r 3) :
    r.d ≤ r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact218 {r : Register} (b0 : Pos r 3) :
    r.d < r.X + 2 ∨ 2 * (r.d + 1) + 2 * r.Y ≤ 2 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact219 {r : Register} (b0 : Pos r 3) :
    -4 < 3 * r.d - r.X + 2 ∨ 4 + 4 * (r.d + 1) ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact220 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 1 < 0 ∨ 3 * r.X < 18 := by
  normalize_fact b0 13

private theorem fact221 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d < r.Y ∨ 3 * r.X + (3 * r.d + 2) < 18 := by
  normalize_fact b0 14

private theorem fact222 {r : Register} (b0 : Pos r 3) :
    -4 < r.d - r.Y + 2 ∨ 2 * r.d - 2 * r.X + 8 ≤ -(4 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact223 {r : Register} (b0 : Pos r 3) :
    -3 < r.d - r.Y + 2 ∨ 2 * r.d - 2 * r.X + 8 ≤ -(3 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact224 {r : Register} (b0 : Pos r 3) :
    -12 ≤ 3 * r.d - r.X + 2 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact225 {r : Register} (b0 : Pos r 3) :
    -4 < r.Y ∨ -(2 * r.d) + 2 * r.X + 4 ≤ -(4 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact226 {r : Register} (b0 : Pos r 3) :
    -1 < r.d - r.Y + 2 ∨ 2 * r.d - 2 * r.X + 8 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact227 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 2 < -2 ∨ 4 * r.Y < 8 + 2 * (2 * r.d + 1) := by
  normalize_fact b0 11

private theorem fact228 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 2 < 0 ∨ 4 * r.Y < 8 := by
  normalize_fact b0 13

private theorem fact229 {r : Register} (b0 : Pos r 3) :
    -1 < r.Y ∨ -(2 * r.d) + 2 * r.X + 4 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact230 {r : Register} (b0 : Pos r 3) :
    -2 < 3 * r.d - r.X + 2 ∨ 4 + 2 * (r.d + 1) ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact231 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y - 1 < 2 ∨ 3 * r.d + 2 * (3 * r.d + 2) < 3 * r.X := by
  normalize_fact b0 15

private theorem fact232 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y - 1 < 3 ∨ 3 * r.d + 3 * (3 * r.d + 2) < 3 * r.X := by
  normalize_fact b0 16

private theorem fact233 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y - 1 < 4 ∨ 3 * r.d + 4 * (3 * r.d + 2) < 3 * r.X := by
  normalize_fact b0 17

private theorem fact234 {r : Register} (b0 : Pos r 4) :
    2 < 3 + (-r.d + r.Y) ∨ 2 * r.X + 3 * (2 * r.d + 2) ≤ 4 * r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact235 {r : Register} (b0 : Pos r 4) :
    r.d + 2 < r.Y ∨ 2 * r.X ≤ 4 * r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact236 {r : Register} (b0 : Pos r 4) :
    1 < -r.d + r.Y - 2 ∨ 2 * r.X ≤ 4 * r.d + (2 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact237 {r : Register} (b0 : Pos r 4) :
    2 < -r.d + r.Y - 2 ∨ 2 * r.X ≤ 4 * r.d + 2 * (2 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact238 {r : Register} (b0 : Pos r 4) :
    2 ≤ -(2 * r.d) + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact239 {r : Register} (b0 : Pos r 4) :
    2 * r.d < r.X ∨ 2 * (r.d + 1) + (-(2 * r.d) + 2 * r.Y) ≤ 6 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact240 {r : Register} (b0 : Pos r 4) :
    -4 < 4 * r.d - r.X + 4 ∨ 2 * r.d - 2 * r.Y + 8 ≤ -(4 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact241 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < 1 ∨ 3 * r.d + 2 < 3 * r.d - 3 * r.X + 24 := by
  normalize_fact b0 14

private theorem fact242 {r : Register} (b0 : Pos r 4) :
    -4 < 2 * r.d - r.Y + 4 ∨ 4 * r.d - 2 * r.X + 12 ≤ -(4 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact243 {r : Register} (b0 : Pos r 4) :
    -3 < 2 * r.d - r.Y + 4 ∨ 4 * r.d - 2 * r.X + 12 ≤ -(3 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact244 {r : Register} (b0 : Pos r 4) :
    -12 ≤ 4 * r.d - r.X + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact245 {r : Register} (b0 : Neg r 9 2) :
    -r.d + r.X - 2 < 3 ∨ 3 * (2 * r.d + 1) < -(4 * r.d) + 4 * r.Y - 8 := by
  normalize_fact b0 16

private theorem fact246 {r : Register} (b0 : Pos r 4) :
    2 < 4 + (-r.d + r.Y) ∨ 2 * r.X + 4 * (2 * r.d + 2) ≤ 4 * r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact247 {r : Register} (b0 : Pos r 4) :
    -1 < 2 * r.d - r.Y + 4 ∨ 4 * r.d - 2 * r.X + 12 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact248 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 4 < 1 ∨ 2 * r.d + 1 < 4 * r.d - 4 * r.Y + 16 := by
  normalize_fact b0 14

private theorem fact249 {r : Register} (b0 : Pos r 4) :
    2 < 1 + (-r.d + r.Y) ∨ -(4 * r.d) + 2 * r.X + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact250 {r : Register} (b0 : Pos r 4) :
    -2 < 4 * r.d - r.X + 4 ∨ 2 * r.d - 2 * r.Y + 8 ≤ -(2 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact251 {r : Register} (b0 : Pos r 5) :
    -3 < -r.d + r.Y + 1 ∨ 2 * r.X ≤ -(3 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact252 {r : Register} (b0 : Pos r 5) :
    -1 < -r.d + r.Y + 1 ∨ 2 * r.X + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact253 {r : Register} (b0 : Pos r 5) :
    2 ≤ r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact254 {r : Register} (b0 : Pos r 5) :
    0 < r.X ∨ 2 * r.Y + 2 * (r.d + 1) ≤ 2 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact255 {r : Register} (b0 : Pos r 5) :
    -4 < 2 * r.d - r.X + 4 ∨ 2 * r.d - 2 * r.Y + 2 ≤ -(4 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact256 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 1 < -1 ∨ 3 * r.X + (-2 + -(3 * r.d)) < 18 := by
  normalize_fact b0 12

private theorem fact257 {r : Register} (b0 : Pos r 5) :
    -4 < 2 * r.d - r.Y + 1 ∨ 12 + 4 * (2 * r.d + 2) ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact258 {r : Register} (b0 : Pos r 5) :
    -2 < 2 * r.d - r.Y + 1 ∨ 12 + 2 * (2 * r.d + 2) ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact259 {r : Register} (b0 : Pos r 5) :
    -1 < 2 * r.d - r.Y + 1 ∨ -(2 * r.X) + 12 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact260 {r : Register} (b0 : Pos r 5) :
    0 < 2 * r.d - r.Y + 1 ∨ 12 ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact261 {r : Register} (b0 : Pos r 5) :
    -12 ≤ 2 * r.d - r.X + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact262 {r : Register} (b0 : Neg r 0 2) :
    r.X < 4 ∨ 2 * r.d + 1 < r.Y := by
  normalize_fact b0 17

private theorem fact263 {r : Register} (b0 : Neg r 0 2) :
    r.X < 5 ∨ 5 * (2 * r.d + 1) < 4 * r.Y := by
  normalize_fact b0 18

private theorem fact264 {r : Register} (b0 : Pos r 5) :
    -4 < -r.d + r.Y + 1 ∨ 2 * r.X ≤ -(4 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact265 {r : Register} (b0 : Pos r 5) :
    2 < r.X ∨ r.Y ≤ r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact266 {r : Register} (b0 : Pos r 5) :
    -2 < -r.d + r.Y + 1 ∨ 2 * r.X ≤ -(2 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact267 {r : Register} (b0 : Pos r 6) :
    1 < 3 + (-(2 * r.d) + r.Y) ∨ 3 * (2 * r.d + 2) + (-(2 * r.d) + 2 * r.X) ≤ 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact268 {r : Register} (b0 : Pos r 6) :
    2 * r.d < r.Y ∨ -(2 * r.d) + 2 * r.X - 4 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact269 {r : Register} (b0 : Pos r 6) :
    4 ≤ -r.d + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact270 {r : Register} (b0 : Pos r 6) :
    -4 < 3 * r.d - r.X + 6 ∨ 4 * r.d - 2 * r.Y + 6 ≤ -(4 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact271 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < 0 ∨ 0 < 3 * r.d - 3 * r.X + 24 := by
  normalize_fact b0 13

private theorem fact272 {r : Register} (b0 : Pos r 6) :
    -4 < 3 * r.d - r.Y + 3 ∨ 2 * r.d - 2 * r.X + 16 ≤ -(4 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact273 {r : Register} (b0 : Pos r 6) :
    -2 < 3 * r.d - r.Y + 3 ∨ 2 * r.d - 2 * r.X + 16 ≤ -(2 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact274 {r : Register} (b0 : Pos r 6) :
    -1 < 3 * r.d - r.Y + 3 ∨ 2 * r.d - 2 * r.X + 16 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact275 {r : Register} (b0 : Pos r 6) :
    0 < 3 * r.d - r.Y + 3 ∨ 2 * r.d - 2 * r.X + 16 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact276 {r : Register} (b0 : Pos r 6) :
    4 < 2 + (-r.d + r.X) ∨ 2 * (r.d + 1) + (-(4 * r.d) + 2 * r.Y) ≤ 4 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact277 {r : Register} (b0 : Pos r 6) :
    -12 ≤ 3 * r.d - r.X + 6 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact278 {r : Register} (b0 : Neg r 9 2) :
    -r.d + r.X - 2 < 2 ∨ 2 * (2 * r.d + 1) < -(4 * r.d) + 4 * r.Y - 8 := by
  normalize_fact b0 15

private theorem fact279 {r : Register} (b0 : Neg r 9 2) :
    -r.d + r.X - 2 < 5 ∨ 5 * (2 * r.d + 1) < -(4 * r.d) + 4 * r.Y - 8 := by
  normalize_fact b0 18

private theorem fact280 {r : Register} (b0 : Pos r 6) :
    1 < 4 + (-(2 * r.d) + r.Y) ∨ 4 * (2 * r.d + 2) + (-(2 * r.d) + 2 * r.X) ≤ 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact281 {r : Register} (b0 : Pos r 6) :
    r.d + 4 < r.X ∨ 2 * r.Y ≤ 4 * r.d + 4 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact282 {r : Register} (b0 : Pos r 6) :
    1 < 2 + (-(2 * r.d) + r.Y) ∨ 2 * (2 * r.d + 2) + (-(2 * r.d) + 2 * r.X) ≤ 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem cell0 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 n_3_0; have f2 := fact2 n_3_0; have f3 := fact3 n_3_0
  have f4 := fact4 n_3_0; have f5 := fact5 n_3_0; have f6 := fact6 n_3_0; have f7 := fact7 p
  have f8 := fact8 p; have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p
  have f12 := fact12 p; have f13 := fact13 p; have f14 := fact14 p; have f15 := fact15 p
  have f16 := fact16 h; have f17 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell1 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact18 n_3_1; have f3 := fact19 n_3_1
  have f4 := fact20 n_3_1; have f5 := fact21 n_3_1; have f6 := fact22 n_4_0; have f7 := fact23 n_4_0
  have f8 := fact24 n_4_0; have f9 := fact25 p; have f10 := fact26 p; have f11 := fact13 p
  have f12 := fact14 p; have f13 := fact27 p; have f14 := fact28 p; have f15 := fact15 p
  have f16 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell2 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact29 n_1_0; have f2 := fact30 n_1_0; have f3 := fact31 n_3_2
  have f4 := fact32 n_3_2; have f5 := fact24 n_4_0; have f6 := fact7 p; have f7 := fact8 p
  have f8 := fact9 p; have f9 := fact13 p; have f10 := fact14 p; have f11 := fact16 h
  have f12 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell3 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact33 n_1_1; have f3 := fact31 n_3_2
  have f4 := fact34 n_3_2; have f5 := fact32 n_3_2; have f6 := fact24 n_4_0; have f7 := fact35 n_5_0
  have f8 := fact36 n_5_0; have f9 := fact37 n_5_0; have f10 := fact7 p; have f11 := fact13 p
  have f12 := fact14 p; have f13 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell4 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_5_1 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact31 n_3_2; have f2 := fact24 n_4_0; have f3 := fact38 n_5_1
  have f4 := fact39 n_5_1; have f5 := fact14 p; have f6 := fact16 h; have f7 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell5 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_0 : Neg r 4 0) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact33 n_1_1; have f3 := fact24 n_4_0
  have f4 := fact40 n_5_2; have f5 := fact41 n_5_2; have f6 := fact42 n_5_2; have f7 := fact7 p
  have f8 := fact13 p; have f9 := fact14 p; have f10 := fact43 p; have f11 := fact27 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell6 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact33 n_1_1; have f2 := fact31 n_3_2; have f3 := fact32 n_3_2
  have f4 := fact24 n_4_0; have f5 := fact44 n_5_3; have f6 := fact45 n_5_3; have f7 := fact46 n_5_3
  have f8 := fact8 p; have f9 := fact47 p; have f10 := fact16 h; have f11 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell7 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact48 n_1_2; have f3 := fact49 n_1_2
  have f4 := fact50 n_1_2; have f5 := fact51 n_1_2; have f6 := fact23 n_4_0; have f7 := fact7 p
  have f8 := fact13 p; have f9 := fact14 p; have f10 := fact43 p; have f11 := fact27 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell8 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact52 n_1_3
  have f4 := fact53 n_1_3; have f5 := fact54 n_1_3; have f6 := fact55 n_1_3; have f7 := fact31 n_3_2
  have f8 := fact56 n_3_2; have f9 := fact34 n_3_2; have f10 := fact32 n_3_2
  have f11 := fact24 n_4_0; have f12 := fact57 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell9 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact58 n_3_3
  have f4 := fact59 n_3_3; have f5 := fact60 n_3_3; have f6 := fact61 n_3_3; have f7 := fact24 n_4_0
  have f8 := fact8 p; have f9 := fact11 p; have f10 := fact26 p; have f11 := fact28 p
  have f12 := fact15 p; have f13 := fact62 p; have f14 := fact63 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell10 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact64 n_4_1; have f2 := fact65 n_4_1; have f3 := fact66 n_4_1
  have f4 := fact26 p; have f5 := fact47 p; have f6 := fact67 p; have f7 := fact14 p
  have f8 := fact28 p; have f9 := fact15 p; have f10 := fact16 h; have f11 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell11 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact68 n_1_0; have f3 := fact29 n_1_0
  have f4 := fact30 n_1_0; have f5 := fact69 n_1_0; have f6 := fact70 n_4_2; have f7 := fact7 p
  have f8 := fact8 p; have f9 := fact9 p; have f10 := fact10 p; have f11 := fact13 p
  have f12 := fact14 p; have f13 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell12 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_2 : Neg r 4 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact71 n_1_1; have f3 := fact33 n_1_1
  have f4 := fact72 n_4_2; have f5 := fact73 n_4_2; have f6 := fact70 n_4_2; have f7 := fact36 n_5_0
  have f8 := fact37 n_5_0; have f9 := fact7 p; have f10 := fact74 p; have f11 := fact13 p
  have f12 := fact14 p; have f13 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell13 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact72 n_4_2; have f2 := fact70 n_4_2; have f3 := fact38 n_5_1
  have f4 := fact75 n_5_1; have f5 := fact76 n_5_1; have f6 := fact77 n_5_1; have f7 := fact39 n_5_1
  have f8 := fact74 p; have f9 := fact78 p; have f10 := fact67 p; have f11 := fact79 p
  have f12 := fact80 p; have f13 := fact14 p; have f14 := fact16 h; have f15 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell14 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact33 n_1_1; have f3 := fact40 n_5_2
  have f4 := fact41 n_5_2; have f5 := fact42 n_5_2; have f6 := fact81 n_5_2; have f7 := fact7 p
  have f8 := fact78 p; have f9 := fact79 p; have f10 := fact13 p; have f11 := fact14 p
  have f12 := fact43 p; have f13 := fact27 p; have f14 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell15 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact33 n_1_1; have f2 := fact72 n_4_2; have f3 := fact70 n_4_2
  have f4 := fact44 n_5_3; have f5 := fact46 n_5_3; have f6 := fact74 p; have f7 := fact16 h
  have f8 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell16 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact48 n_1_2; have f3 := fact49 n_1_2
  have f4 := fact50 n_1_2; have f5 := fact82 n_1_2; have f6 := fact83 n_1_2; have f7 := fact7 p
  have f8 := fact78 p; have f9 := fact79 p; have f10 := fact13 p; have f11 := fact14 p
  have f12 := fact43 p; have f13 := fact27 p; have f14 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell17 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_0 : Neg r 3 0) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact52 n_1_3; have f2 := fact55 n_1_3; have f3 := fact1 n_3_0
  have f4 := fact3 n_3_0; have f5 := fact4 n_3_0; have f6 := fact70 n_4_2; have f7 := fact57 p
  have f8 := fact9 p; have f9 := fact10 p; have f10 := fact16 h; have f11 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell18 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact52 n_1_3; have f3 := fact55 n_1_3
  have f4 := fact20 n_3_1; have f5 := fact72 n_4_2; have f6 := fact70 n_4_2; have f7 := fact37 n_5_0
  have f8 := fact57 p; have f9 := fact74 p; have f10 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell19 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact52 n_1_3; have f2 := fact55 n_1_3; have f3 := fact72 n_4_2
  have f4 := fact70 n_4_2; have f5 := fact75 n_5_1; have f6 := fact76 n_5_1; have f7 := fact77 n_5_1
  have f8 := fact57 p; have f9 := fact74 p; have f10 := fact78 p; have f11 := fact67 p
  have f12 := fact79 p; have f13 := fact16 h; have f14 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell20 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_2 : Neg r 4 2) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact52 n_1_3; have f2 := fact55 n_1_3; have f3 := fact70 n_4_2
  have f4 := fact40 n_5_2; have f5 := fact42 n_5_2; have f6 := fact81 n_5_2; have f7 := fact57 p
  have f8 := fact78 p; have f9 := fact67 p; have f10 := fact16 h; have f11 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell21 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact54 n_1_3; have f2 := fact20 n_3_1; have f3 := fact72 n_4_2
  have f4 := fact70 n_4_2; have f5 := fact44 n_5_3; have f6 := fact45 n_5_3; have f7 := fact8 p
  have f8 := fact74 p; have f9 := fact16 h; have f10 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell22 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_2 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact52 n_1_3
  have f4 := fact53 n_1_3; have f5 := fact54 n_1_3; have f6 := fact55 n_1_3; have f7 := fact31 n_3_2
  have f8 := fact56 n_3_2; have f9 := fact34 n_3_2; have f10 := fact84 n_3_2; have f11 := fact57 p
  have f12 := fact47 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell23 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact58 n_3_3; have f2 := fact61 n_3_3; have f3 := fact72 n_4_2
  have f4 := fact70 n_4_2; have f5 := fact8 p; have f6 := fact74 p; have f7 := fact16 h
  have f8 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell24 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact85 n_4_3; have f3 := fact86 n_4_3
  have f4 := fact87 n_4_3; have f5 := fact88 n_4_3; have f6 := fact10 p; have f7 := fact11 p
  have f8 := fact26 p; have f9 := fact28 p; have f10 := fact15 p; have f11 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell25 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 n_3_0; have f2 := fact6 n_3_0; have f3 := fact89 p
  have f4 := fact90 p; have f5 := fact91 p; have f6 := fact92 p; have f7 := fact93 p
  have f8 := fact16 h; have f9 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell26 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_0 : Neg r 5 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact20 n_3_1; have f2 := fact94 n_5_0; have f3 := fact95 n_5_0
  have f4 := fact96 n_5_0; have f5 := fact89 p; have f6 := fact97 p; have f7 := fact91 p
  have f8 := fact92 p; have f9 := fact98 p; have f10 := fact16 h; have f11 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell27 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (n_6_0 : Neg r 6 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact99 n_5_1; have f3 := fact75 n_5_1
  have f4 := fact76 n_5_1; have f5 := fact100 n_6_0; have f6 := fact101 n_6_0
  have f7 := fact102 n_6_0; have f8 := fact103 n_6_0; have f9 := fact104 n_6_0; have f10 := fact89 p
  have f11 := fact91 p; have f12 := fact92 p; have f13 := fact105 p; have f14 := fact93 p
  have f15 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell28 {r : Register} (h : Frame r) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact106 n_6_1; have f2 := fact107 n_6_1; have f3 := fact108 n_6_1
  have f4 := fact109 n_6_1; have f5 := fact110 n_6_1; have f6 := fact111 n_6_1; have f7 := fact112 p
  have f8 := fact113 p; have f9 := fact114 p; have f10 := fact115 p; have f11 := fact116 p
  have f12 := fact117 p; have f13 := fact92 p; have f14 := fact118 p; have f15 := fact105 p
  have f16 := fact16 h; have f17 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell29 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact76 n_5_1
  have f4 := fact119 n_6_2; have f5 := fact120 n_6_2; have f6 := fact121 n_6_2
  have f7 := fact122 n_6_2; have f8 := fact89 p; have f9 := fact114 p; have f10 := fact116 p
  have f11 := fact91 p; have f12 := fact92 p; have f13 := fact123 p; have f14 := fact124 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell30 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact125 n_4_0; have f2 := fact126 n_4_0; have f3 := fact76 n_5_1
  have f4 := fact127 n_6_3; have f5 := fact105 p; have f6 := fact16 h; have f7 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell31 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_1 : Neg r 4 1) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact128 n_2_0; have f3 := fact129 n_4_1
  have f4 := fact130 n_4_1; have f5 := fact131 n_4_1; have f6 := fact76 n_5_1
  have f7 := fact127 n_6_3; have f8 := fact132 n_6_3; have f9 := fact133 n_6_3
  have f10 := fact112 p; have f11 := fact118 p; have f12 := fact105 p; have f13 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell32 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact128 n_2_0; have f2 := fact72 n_4_2; have f3 := fact70 n_4_2
  have f4 := fact134 n_4_2; have f5 := fact76 n_5_1; have f6 := fact127 n_6_3
  have f7 := fact133 n_6_3; have f8 := fact135 p; have f9 := fact113 p; have f10 := fact16 h
  have f11 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell33 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_3 : Neg r 4 3) (n_5_1 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact128 n_2_0; have f3 := fact85 n_4_3
  have f4 := fact136 n_4_3; have f5 := fact86 n_4_3; have f6 := fact76 n_5_1; have f7 := fact112 p
  have f8 := fact118 p; have f9 := fact105 p; have f10 := fact98 p; have f11 := fact93 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell34 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact137 n_2_1; have f2 := fact138 n_2_1; have f3 := fact76 n_5_1
  have f4 := fact127 n_6_3; have f5 := fact133 n_6_3; have f6 := fact112 p; have f7 := fact113 p
  have f8 := fact114 p; have f9 := fact118 p; have f10 := fact105 p; have f11 := fact16 h
  have f12 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell35 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact139 n_2_2
  have f4 := fact140 n_2_2; have f5 := fact141 n_2_2; have f6 := fact142 n_2_2
  have f7 := fact76 n_5_1; have f8 := fact127 n_6_3; have f9 := fact143 n_6_3
  have f10 := fact132 n_6_3; have f11 := fact133 n_6_3; have f12 := fact144 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell36 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_5_1 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact145 n_2_3; have f3 := fact146 n_2_3
  have f4 := fact147 n_2_3; have f5 := fact148 n_2_3; have f6 := fact76 n_5_1; have f7 := fact112 p
  have f8 := fact118 p; have f9 := fact105 p; have f10 := fact98 p; have f11 := fact93 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell37 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact40 n_5_2; have f3 := fact42 n_5_2
  have f4 := fact149 n_5_2; have f5 := fact150 n_5_2; have f6 := fact151 p; have f7 := fact115 p
  have f8 := fact116 p; have f9 := fact91 p; have f10 := fact92 p; have f11 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell38 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact18 n_3_1; have f2 := fact20 n_3_1; have f3 := fact125 n_4_0
  have f4 := fact24 n_4_0; have f5 := fact152 n_4_0; have f6 := fact126 n_4_0
  have f7 := fact44 n_5_3; have f8 := fact45 n_5_3; have f9 := fact153 p; have f10 := fact154 p
  have f11 := fact155 p; have f12 := fact92 p; have f13 := fact105 p; have f14 := fact16 h
  have f15 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell39 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (n_5_3 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact156 n_2_0; have f3 := fact128 n_2_0
  have f4 := fact20 n_3_1; have f5 := fact130 n_4_1; have f6 := fact131 n_4_1
  have f7 := fact44 n_5_3; have f8 := fact157 n_5_3; have f9 := fact45 n_5_3; have f10 := fact153 p
  have f11 := fact112 p; have f12 := fact92 p; have f13 := fact118 p; have f14 := fact105 p
  have f15 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell40 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact128 n_2_0; have f2 := fact20 n_3_1; have f3 := fact72 n_4_2
  have f4 := fact134 n_4_2; have f5 := fact44 n_5_3; have f6 := fact45 n_5_3; have f7 := fact153 p
  have f8 := fact92 p; have f9 := fact16 h; have f10 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell41 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact128 n_2_0; have f3 := fact19 n_3_1
  have f4 := fact85 n_4_3; have f5 := fact136 n_4_3; have f6 := fact86 n_4_3
  have f7 := fact158 n_4_3; have f8 := fact154 p; have f9 := fact112 p; have f10 := fact118 p
  have f11 := fact105 p; have f12 := fact98 p; have f13 := fact93 p; have f14 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell42 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact159 n_2_1; have f3 := fact137 n_2_1
  have f4 := fact138 n_2_1; have f5 := fact160 n_2_1; have f6 := fact20 n_3_1
  have f7 := fact45 n_5_3; have f8 := fact112 p; have f9 := fact113 p; have f10 := fact114 p
  have f11 := fact115 p; have f12 := fact92 p; have f13 := fact118 p; have f14 := fact105 p
  have f15 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell43 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact142 n_2_2; have f2 := fact18 n_3_1; have f3 := fact20 n_3_1
  have f4 := fact125 n_4_0; have f5 := fact24 n_4_0; have f6 := fact152 n_4_0
  have f7 := fact44 n_5_3; have f8 := fact45 n_5_3; have f9 := fact153 p; have f10 := fact154 p
  have f11 := fact92 p; have f12 := fact16 h; have f13 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell44 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (n_5_3 : Neg r 5 3) (n_6_0 : Neg r 6 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact139 n_2_2; have f3 := fact142 n_2_2
  have f4 := fact20 n_3_1; have f5 := fact131 n_4_1; have f6 := fact44 n_5_3
  have f7 := fact45 n_5_3; have f8 := fact103 n_6_0; have f9 := fact153 p; have f10 := fact144 p
  have f11 := fact92 p; have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell45 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact139 n_2_2; have f2 := fact142 n_2_2; have f3 := fact20 n_3_1
  have f4 := fact45 n_5_3; have f5 := fact106 n_6_1; have f6 := fact108 n_6_1
  have f7 := fact109 n_6_1; have f8 := fact144 p; have f9 := fact114 p; have f10 := fact115 p
  have f11 := fact92 p; have f12 := fact16 h; have f13 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell46 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (n_5_3 : Neg r 5 3) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact20 n_3_1; have f3 := fact131 n_4_1
  have f4 := fact45 n_5_3; have f5 := fact119 n_6_2; have f6 := fact122 n_6_2; have f7 := fact89 p
  have f8 := fact114 p; have f9 := fact91 p; have f10 := fact92 p; have f11 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell47 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_1 : Neg r 4 1) (n_5_3 : Neg r 5 3) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact139 n_2_2
  have f4 := fact141 n_2_2; have f5 := fact142 n_2_2; have f6 := fact131 n_4_1
  have f7 := fact45 n_5_3; have f8 := fact127 n_6_3; have f9 := fact143 n_6_3
  have f10 := fact132 n_6_3; have f11 := fact135 p; have f12 := fact144 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell48 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact20 n_3_1; have f3 := fact72 n_4_2
  have f4 := fact161 n_4_2; have f5 := fact44 n_5_3; have f6 := fact45 n_5_3; have f7 := fact153 p
  have f8 := fact113 p; have f9 := fact92 p; have f10 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell49 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_5_3 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact139 n_2_2; have f2 := fact142 n_2_2; have f3 := fact19 n_3_1
  have f4 := fact85 n_4_3; have f5 := fact86 n_4_3; have f6 := fact158 n_4_3
  have f7 := fact45 n_5_3; have f8 := fact97 p; have f9 := fact144 p; have f10 := fact16 h
  have f11 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell50 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact145 n_2_3; have f3 := fact146 n_2_3
  have f4 := fact147 n_2_3; have f5 := fact148 n_2_3; have f6 := fact162 n_2_3; have f7 := fact163 p
  have f8 := fact154 p; have f9 := fact112 p; have f10 := fact118 p; have f11 := fact105 p
  have f12 := fact98 p; have f13 := fact93 p; have f14 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell51 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact31 n_3_2
  have f4 := fact34 n_3_2; have f5 := fact84 n_3_2; have f6 := fact164 n_3_2; have f7 := fact151 p
  have f8 := fact115 p; have f9 := fact91 p; have f10 := fact92 p; have f11 := fact123 p
  have f12 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell52 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact58 n_3_3; have f2 := fact165 n_3_3; have f3 := fact125 n_4_0
  have f4 := fact24 n_4_0; have f5 := fact152 n_4_0; have f6 := fact126 n_4_0; have f7 := fact153 p
  have f8 := fact97 p; have f9 := fact154 p; have f10 := fact155 p; have f11 := fact105 p
  have f12 := fact16 h; have f13 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell53 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact128 n_2_0; have f3 := fact58 n_3_3
  have f4 := fact166 n_3_3; have f5 := fact165 n_3_3; have f6 := fact130 n_4_1
  have f7 := fact131 n_4_1; have f8 := fact153 p; have f9 := fact112 p; have f10 := fact118 p
  have f11 := fact105 p; have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell54 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact128 n_2_0; have f2 := fact58 n_3_3; have f3 := fact165 n_3_3
  have f4 := fact72 n_4_2; have f5 := fact134 n_4_2; have f6 := fact153 p; have f7 := fact16 h
  have f8 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell55 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact128 n_2_0; have f3 := fact85 n_4_3
  have f4 := fact136 n_4_3; have f5 := fact86 n_4_3; have f6 := fact158 n_4_3; have f7 := fact135 p
  have f8 := fact154 p; have f9 := fact112 p; have f10 := fact118 p; have f11 := fact105 p
  have f12 := fact98 p; have f13 := fact93 p; have f14 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell56 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_3 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact159 n_2_1; have f3 := fact137 n_2_1
  have f4 := fact138 n_2_1; have f5 := fact160 n_2_1; have f6 := fact165 n_3_3; have f7 := fact112 p
  have f8 := fact113 p; have f9 := fact114 p; have f10 := fact115 p; have f11 := fact118 p
  have f12 := fact105 p; have f13 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell57 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact139 n_2_2
  have f4 := fact167 n_2_2; have f5 := fact140 n_2_2; have f6 := fact141 n_2_2
  have f7 := fact142 n_2_2; have f8 := fact58 n_3_3; have f9 := fact166 n_3_3
  have f10 := fact59 n_3_3; have f11 := fact165 n_3_3; have f12 := fact153 p; have f13 := fact144 p
  have f14 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell58 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact168 n_0_0; have f2 := fact169 n_0_0; have f3 := fact170 p
  have f4 := fact171 p; have f5 := fact172 p; have f6 := fact173 p; have f7 := fact174 p
  have f8 := fact175 p; have f9 := fact176 p; have f10 := fact177 p; have f11 := fact16 h
  have f12 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell59 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact178 n_0_1; have f2 := fact179 n_0_1; have f3 := fact173 p
  have f4 := fact175 p; have f5 := fact176 p; have f6 := fact16 h; have f7 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell60 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact180 n_0_2; have f3 := fact181 n_0_2
  have f4 := fact182 n_0_2; have f5 := fact183 n_0_2; have f6 := fact170 p; have f7 := fact184 p
  have f8 := fact185 p; have f9 := fact174 p; have f10 := fact175 p; have f11 := fact186 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell61 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact187 n_0_3; have f2 := fact188 n_0_3; have f3 := fact171 p
  have f4 := fact173 p; have f5 := fact176 p; have f6 := fact177 p; have f7 := fact16 h
  have f8 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell62 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact189 n_9_0; have f2 := fact190 n_9_0; have f3 := fact191 p
  have f4 := fact192 p; have f5 := fact193 p; have f6 := fact16 h; have f7 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell63 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact194 n_9_1; have f2 := fact195 n_9_1; have f3 := fact191 p
  have f4 := fact196 p; have f5 := fact197 p; have f6 := fact198 p; have f7 := fact192 p
  have f8 := fact199 p; have f9 := fact200 p; have f10 := fact193 p; have f11 := fact16 h
  have f12 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell64 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact201 n_9_2; have f2 := fact202 n_9_2; have f3 := fact191 p
  have f4 := fact192 p; have f5 := fact199 p; have f6 := fact203 p; have f7 := fact16 h
  have f8 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell65 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact204 n_9_3; have f3 := fact205 n_9_3
  have f4 := fact206 n_9_3; have f5 := fact207 n_9_3; have f6 := fact191 p; have f7 := fact208 p
  have f8 := fact196 p; have f9 := fact200 p; have f10 := fact193 p; have f11 := fact209 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell66 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact210 n_0_0; have f3 := fact169 n_0_0
  have f4 := fact211 n_0_0; have f5 := fact212 n_0_0; have f6 := fact213 p; have f7 := fact214 p
  have f8 := fact215 p; have f9 := fact216 p; have f10 := fact217 p; have f11 := fact218 p
  have f12 := fact219 p; have f13 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell67 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact220 n_0_1; have f2 := fact221 n_0_1; have f3 := fact213 p
  have f4 := fact222 p; have f5 := fact223 p; have f6 := fact217 p; have f7 := fact218 p
  have f8 := fact224 p; have f9 := fact16 h; have f10 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell68 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact180 n_0_2; have f2 := fact183 n_0_2; have f3 := fact225 p
  have f4 := fact226 p; have f5 := fact217 p; have f6 := fact218 p; have f7 := fact16 h
  have f8 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell69 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact187 n_0_3
  have f4 := fact227 n_0_3; have f5 := fact228 n_0_3; have f6 := fact188 n_0_3; have f7 := fact229 p
  have f8 := fact216 p; have f9 := fact222 p; have f10 := fact224 p; have f11 := fact219 p
  have f12 := fact230 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell70 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact189 n_9_0; have f3 := fact231 n_9_0
  have f4 := fact232 n_9_0; have f5 := fact233 n_9_0; have f6 := fact234 p; have f7 := fact235 p
  have f8 := fact236 p; have f9 := fact237 p; have f10 := fact238 p; have f11 := fact239 p
  have f12 := fact240 p; have f13 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell71 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact241 n_9_1; have f3 := fact234 p
  have f4 := fact242 p; have f5 := fact243 p; have f6 := fact238 p; have f7 := fact239 p
  have f8 := fact244 p; have f9 := fact240 p; have f10 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell72 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact201 n_9_2; have f2 := fact245 n_9_2; have f3 := fact246 p
  have f4 := fact247 p; have f5 := fact238 p; have f6 := fact239 p; have f7 := fact16 h
  have f8 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell73 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact204 n_9_3; have f3 := fact206 n_9_3
  have f4 := fact207 n_9_3; have f5 := fact248 n_9_3; have f6 := fact249 p; have f7 := fact237 p
  have f8 := fact242 p; have f9 := fact244 p; have f10 := fact240 p; have f11 := fact250 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell74 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact210 n_0_0; have f3 := fact212 n_0_0
  have f4 := fact251 p; have f5 := fact252 p; have f6 := fact253 p; have f7 := fact254 p
  have f8 := fact255 p; have f9 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell75 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact256 n_0_1; have f3 := fact220 n_0_1
  have f4 := fact221 n_0_1; have f5 := fact251 p; have f6 := fact257 p; have f7 := fact258 p
  have f8 := fact259 p; have f9 := fact260 p; have f10 := fact253 p; have f11 := fact254 p
  have f12 := fact261 p; have f13 := fact255 p; have f14 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell76 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact180 n_0_2; have f3 := fact182 n_0_2
  have f4 := fact262 n_0_2; have f5 := fact263 n_0_2; have f6 := fact264 p; have f7 := fact258 p
  have f8 := fact260 p; have f9 := fact253 p; have f10 := fact254 p; have f11 := fact265 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell77 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact187 n_0_3; have f3 := fact228 n_0_3
  have f4 := fact266 p; have f5 := fact257 p; have f6 := fact261 p; have f7 := fact255 p
  have f8 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell78 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact189 n_9_0; have f2 := fact231 n_9_0; have f3 := fact233 n_9_0
  have f4 := fact267 p; have f5 := fact268 p; have f6 := fact269 p; have f7 := fact270 p
  have f8 := fact16 h; have f9 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell79 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact195 n_9_1; have f3 := fact271 n_9_1
  have f4 := fact241 n_9_1; have f5 := fact267 p; have f6 := fact272 p; have f7 := fact273 p
  have f8 := fact274 p; have f9 := fact275 p; have f10 := fact269 p; have f11 := fact276 p
  have f12 := fact277 p; have f13 := fact270 p; have f14 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell80 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact201 n_9_2
  have f4 := fact278 n_9_2; have f5 := fact202 n_9_2; have f6 := fact279 n_9_2; have f7 := fact280 p
  have f8 := fact273 p; have f9 := fact275 p; have f10 := fact269 p; have f11 := fact276 p
  have f12 := fact281 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell81 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact204 n_9_3; have f3 := fact207 n_9_3
  have f4 := fact282 p; have f5 := fact272 p; have f6 := fact277 p; have f7 := fact270 p
  have f8 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cover0 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell3 h n_1_1 n_3_2 n_4_0 n_5_0 p
  · exact cell4 h n_3_2 n_4_0 n_5_1 p
  · exact cell5 h n_1_1 n_4_0 n_5_2 p
  · exact cell6 h n_1_1 n_3_2 n_4_0 n_5_3 p

private theorem cover1 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (o_1 : Outside1 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell2 h n_1_0 n_3_2 n_4_0 p
  · exact cover0 h n_1_1 n_3_2 n_4_0 o_5 p
  · exact cell7 h n_1_2 n_4_0 p
  · exact cell8 h n_1_3 n_3_2 n_4_0 p

private theorem cover2 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell0 h n_3_0 p
  · exact cell1 h n_3_1 n_4_0 p
  · exact cover1 h n_3_2 n_4_0 o_1 o_5 p
  · exact cell9 h n_3_3 n_4_0 p

private theorem cover3 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_2 : Neg r 4 2) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell12 h n_1_1 n_4_2 n_5_0 p
  · exact cell13 h n_4_2 n_5_1 p
  · exact cell14 h n_1_1 n_5_2 p
  · exact cell15 h n_1_1 n_4_2 n_5_3 p

private theorem cover4 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell18 h n_1_3 n_3_1 n_4_2 n_5_0 p
  · exact cell19 h n_1_3 n_4_2 n_5_1 p
  · exact cell20 h n_1_3 n_4_2 n_5_2 p
  · exact cell21 h n_1_3 n_3_1 n_4_2 n_5_3 p

private theorem cover5 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_2 : Neg r 4 2) (o_3 : Outside3 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell17 h n_1_3 n_3_0 n_4_2 p
  · exact cover4 h n_1_3 n_3_1 n_4_2 o_5 p
  · exact cell22 h n_1_3 n_3_2 p
  · exact cell23 h n_3_3 n_4_2 p

private theorem cover6 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell11 h n_1_0 n_4_2 p
  · exact cover3 h n_1_1 n_4_2 o_5 p
  · exact cell16 h n_1_2 p
  · exact cover5 h n_1_3 n_4_2 o_3 o_5 p

private theorem cover7 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover2 h n_4_0 o_1 o_3 o_5 p
  · exact cell10 h n_4_1 p
  · exact cover6 h n_4_2 o_1 o_3 o_5 p
  · exact cell24 h n_4_3 p

private theorem cover8 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell30 h n_4_0 n_5_1 n_6_3 p
  · exact cell31 h n_2_0 n_4_1 n_5_1 n_6_3 p
  · exact cell32 h n_2_0 n_4_2 n_5_1 n_6_3 p
  · exact cell33 h n_2_0 n_4_3 n_5_1 p

private theorem cover9 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (o_2 : Outside2 r) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cover8 h n_2_0 n_5_1 n_6_3 o_4 p
  · exact cell34 h n_2_1 n_5_1 n_6_3 p
  · exact cell35 h n_2_2 n_5_1 n_6_3 p
  · exact cell36 h n_2_3 n_5_1 p

private theorem cover10 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell27 h n_5_1 n_6_0 p
  · exact cell28 h n_6_1 p
  · exact cell29 h n_5_1 n_6_2 p
  · exact cover9 h n_5_1 n_6_3 o_2 o_4 p

private theorem cover11 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell38 h n_3_1 n_4_0 n_5_3 p
  · exact cell39 h n_2_0 n_3_1 n_4_1 n_5_3 p
  · exact cell40 h n_2_0 n_3_1 n_4_2 n_5_3 p
  · exact cell41 h n_2_0 n_3_1 n_4_3 p

private theorem cover12 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (n_5_3 : Neg r 5 3) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell44 h n_2_2 n_3_1 n_4_1 n_5_3 n_6_0 p
  · exact cell45 h n_2_2 n_3_1 n_5_3 n_6_1 p
  · exact cell46 h n_3_1 n_4_1 n_5_3 n_6_2 p
  · exact cell47 h n_2_2 n_4_1 n_5_3 n_6_3 p

private theorem cover13 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (o_4 : Outside4 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell43 h n_2_2 n_3_1 n_4_0 n_5_3 p
  · exact cover12 h n_2_2 n_3_1 n_4_1 n_5_3 o_6 p
  · exact cell48 h n_3_1 n_4_2 n_5_3 p
  · exact cell49 h n_2_2 n_3_1 n_4_3 n_5_3 p

private theorem cover14 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cover11 h n_2_0 n_3_1 n_5_3 o_4 p
  · exact cell42 h n_2_1 n_3_1 n_5_3 p
  · exact cover13 h n_2_2 n_3_1 n_5_3 o_4 o_6 p
  · exact cell50 h n_2_3 p

private theorem cover15 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell26 h n_3_1 n_5_0 p
  · exact cover10 h n_5_1 o_2 o_4 o_6 p
  · exact cell37 h n_5_2 p
  · exact cover14 h n_3_1 n_5_3 o_2 o_4 o_6 p

private theorem cover16 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell52 h n_3_3 n_4_0 p
  · exact cell53 h n_2_0 n_3_3 n_4_1 p
  · exact cell54 h n_2_0 n_3_3 n_4_2 p
  · exact cell55 h n_2_0 n_4_3 p

private theorem cover17 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (o_2 : Outside2 r) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cover16 h n_2_0 n_3_3 o_4 p
  · exact cell56 h n_2_1 n_3_3 p
  · exact cell57 h n_2_2 n_3_3 p
  · exact cell50 h n_2_3 p

private theorem cover18 {r : Register} (h : Frame r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell25 h n_3_0 p
  · exact cover15 h n_3_1 o_2 o_4 o_5 o_6 p
  · exact cell51 h n_3_2 p
  · exact cover17 h n_3_3 o_2 o_4 p

private theorem cover19 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 1) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell58 h n_0_0 p
  · exact cell59 h n_0_1 p
  · exact cell60 h n_0_2 p
  · exact cell61 h n_0_3 p

private theorem cover20 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 2) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell62 h n_9_0 p
  · exact cell63 h n_9_1 p
  · exact cell64 h n_9_2 p
  · exact cell65 h n_9_3 p

private theorem cover21 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 3) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell66 h n_0_0 p
  · exact cell67 h n_0_1 p
  · exact cell68 h n_0_2 p
  · exact cell69 h n_0_3 p

private theorem cover22 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 4) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell70 h n_9_0 p
  · exact cell71 h n_9_1 p
  · exact cell72 h n_9_2 p
  · exact cell73 h n_9_3 p

private theorem cover23 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 5) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell74 h n_0_0 p
  · exact cell75 h n_0_1 p
  · exact cell76 h n_0_2 p
  · exact cell77 h n_0_3 p

private theorem cover24 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 6) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell78 h n_9_0 p
  · exact cell79 h n_9_1 p
  · exact cell80 h n_9_2 p
  · exact cell81 h n_9_3 p

private theorem included0 {r : Register} (h : Frame r) (yes : contains r 0) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 := by
  by_contra miss
  have p := positive r h 0 yes
  exact cover7 h (outside1 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside5 h (by tauto)) p

private theorem included9 {r : Register} (h : Frame r) (yes : contains r 9) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 := by
  by_contra miss
  have p := positive r h 9 yes
  exact cover18 h (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside5 h (by tauto)) (outside6 h (by tauto)) p

private theorem included1 {r : Register} (h : Frame r) (yes : contains r 1) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 1 yes
  exact cover19 h (outside0 h (by tauto)) p

private theorem included2 {r : Register} (h : Frame r) (yes : contains r 2) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 2 yes
  exact cover20 h (outside9 h (by tauto)) p

private theorem included3 {r : Register} (h : Frame r) (yes : contains r 3) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 3 yes
  exact cover21 h (outside0 h (by tauto)) p

private theorem included4 {r : Register} (h : Frame r) (yes : contains r 4) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 4 yes
  exact cover22 h (outside9 h (by tauto)) p

private theorem included5 {r : Register} (h : Frame r) (yes : contains r 5) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 5 yes
  exact cover23 h (outside0 h (by tauto)) p

private theorem included6 {r : Register} (h : Frame r) (yes : contains r 6) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 6 yes
  exact cover24 h (outside9 h (by tauto)) p

/-- Both inclusions, for all admissible denominators and every site of the specified checkerboard. -/
theorem coverage (r : Register) (h : Frame r) : (contains r 0 ∨ contains r 9) ↔ contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 := by
  constructor
  · exact fun t => t.elim (included0 h) (included9 h)
  · rintro (t|t|t|t|t|t)
    · exact included1 h t
    · exact included2 h t
    · exact included3 h t
    · exact included4 h t
    · exact included5 h t
    · exact included6 h t

end FLatticePaper.Tiles.BaseMixedThreeTwoOddEvenSites
