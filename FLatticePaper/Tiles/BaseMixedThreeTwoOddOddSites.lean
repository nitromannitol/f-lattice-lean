import FLatticePaper.Tiles.CorrectedFiniteFaces
import Mathlib.Tactic.ClearExcept

/-! Both inclusions of the odd alternate diagram for base family 3 and exit 2 on odd sites. -/

namespace FLatticePaper.Tiles.BaseMixedThreeTwoOddOddSites

open CorrectedFiniteFaces CorrectedLevelTests Lean

structure Register where
  d : ℤ
  X : ℤ
  Y : ℤ

structure Frame (r : Register) : Prop where
  f0 : 0 ≤ (r.d-4)
  f1 : r.d%2=0
  f2 : r.X%2=1

/-- The four levels of each polygon and the explicit boundary conditions on each component of the alternate parent. -/
def test (r : Register) : ℕ → ℕ → Test
  | 0, 0 => .line 12 (.sloped (r.Y+1) (3*r.d+2) (3*r.X+3))
  | 0, 1 => .line 12 (.sloped (2*r.d-r.Y+1) (3*r.d+2) (-3*r.X+15))
  | 0, 2 => .line 12 (.sloped (r.X+1) (2*r.d+1) (4*r.Y+8))
  | 0, 3 => .line 12 (.sloped (3*r.d-r.X+3) (2*r.d+1) (-4*r.Y+16))
  | 1, 0 => .line 12 (.sloped (r.Y+1) (r.d) (r.X+1))
  | 1, 1 => .line 12 (.sloped (r.d-r.Y) (r.d) (-r.X+3))
  | 1, 2 => .line 12 (.sloped (r.X+1) (r.d) (2*r.Y+4))
  | 1, 3 => .line 12 (.sloped (r.d-r.X+1) (r.d) (-2*r.Y+4))
  | 2, 0 => .line 12 (.sloped (-2*r.d+r.Y-4) (r.d) (-3*r.d+r.X-5))
  | 2, 1 => .line 12 (.sloped (3*r.d-r.Y+5) (r.d) (3*r.d-r.X+9))
  | 2, 2 => .line 12 (.sloped (-3*r.d+r.X-5) (r.d) (-4*r.d+2*r.Y-6))
  | 2, 3 => .line 12 (.sloped (4*r.d-r.X+7) (r.d) (4*r.d-2*r.Y+14))
  | 3, 0 => .line 12 (.sloped (r.Y) (2*r.d+2) (-2*r.d+2*r.X+2))
  | 3, 1 => .line 12 (.sloped (r.d-r.Y+2) (2*r.d+2) (2*r.d-2*r.X+6))
  | 3, 2 => .line 12 (.sloped (-r.d+r.X+1) (r.d+1) (2*r.Y+2))
  | 3, 3 => .line 12 (.sloped (3*r.d-r.X+3) (r.d+1) (-2*r.Y+8))
  | 4, 0 => .line 12 (.sloped (-r.d+r.Y-2) (2*r.d+2) (-4*r.d+2*r.X-2))
  | 4, 1 => .line 12 (.sloped (2*r.d-r.Y+4) (2*r.d+2) (4*r.d-2*r.X+10))
  | 4, 2 => .line 12 (.sloped (-2*r.d+r.X-1) (r.d+1) (-2*r.d+2*r.Y-2))
  | 4, 3 => .line 12 (.sloped (4*r.d-r.X+5) (r.d+1) (2*r.d-2*r.Y+12))
  | 5, 0 => .line 12 (.sloped (-r.d+r.Y+1) (2*r.d+2) (2*r.X-2))
  | 5, 1 => .line 12 (.sloped (2*r.d-r.Y+1) (2*r.d+2) (-2*r.X+10))
  | 5, 2 => .line 12 (.sloped (r.X-1) (r.d+1) (-2*r.d+2*r.Y+4))
  | 5, 3 => .line 12 (.sloped (2*r.d-r.X+5) (r.d+1) (2*r.d-2*r.Y+6))
  | 6, 0 => .line 12 (.sloped (-2*r.d+r.Y-1) (2*r.d+2) (-2*r.d+2*r.X-6))
  | 6, 1 => .line 12 (.sloped (3*r.d-r.Y+3) (2*r.d+2) (2*r.d-2*r.X+14))
  | 6, 2 => .line 12 (.sloped (-r.d+r.X-3) (r.d+1) (-4*r.d+2*r.Y))
  | 6, 3 => .line 12 (.sloped (3*r.d-r.X+7) (r.d+1) (4*r.d-2*r.Y+10))
  | 9, 0 => .line 12 (.sloped (-r.d+r.Y-1) (3*r.d+2) (-3*r.d+3*r.X-3))
  | 9, 1 => .line 12 (.sloped (3*r.d-r.Y+3) (3*r.d+2) (3*r.d-3*r.X+21))
  | 9, 2 => .line 12 (.sloped (-r.d+r.X-1) (2*r.d+1) (-4*r.d+4*r.Y))
  | 9, 3 => .line 12 (.sloped (4*r.d-r.X+5) (2*r.d+1) (4*r.d-4*r.Y+24))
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
    r.Y < 0 ∨ 0 < -(2 * r.d) + 2 * r.X + 2 := by
  normalize_fact b0 13

private theorem fact3 {r : Register} (b0 : Neg r 3 0) :
    r.Y < 1 ∨ 2 * r.d + 2 * r.d < 2 * r.X := by
  normalize_fact b0 14

private theorem fact4 {r : Register} (b0 : Neg r 3 0) :
    r.Y < 2 ∨ 2 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X + 2 := by
  normalize_fact b0 15

private theorem fact5 {r : Register} (b0 : Neg r 3 0) :
    r.Y < 3 ∨ 3 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X + 2 := by
  normalize_fact b0 16

private theorem fact6 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + 1 ∨ 3 * r.X + 3 ≤ -(3 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact7 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + 1 ∨ 3 * r.X + 3 + 3 * r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + 1 ∨ 3 * r.X + 3 ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    0 < r.Y ∨ 3 * r.X + 3 ≤ 3 * r.d + 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    2 < r.Y + 1 ∨ 3 * r.X + 3 ≤ 2 * (3 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    3 < r.Y + 1 ∨ 3 * r.X + 3 ≤ 3 * (3 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 16

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    -12 ≤ r.X + 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    -2 < r.X + 1 ∨ 4 * r.Y + 8 ≤ -(2 * (2 * r.d + 1)) := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact14 {r : Register} (b0 : Pos r 0) :
    0 < r.X + 1 ∨ 4 * r.Y + 8 ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact15 {r : Register} (b0 : Pos r 0) :
    -4 < 3 * r.d - r.X + 3 ∨ 16 + 4 * (2 * r.d + 1) ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact16 {r : Register} (b0 : Frame r) :
    r.d % 2 = 0 := by
  normalize_fact b0.f1

private theorem fact17 {r : Register} (b0 : Frame r) :
    r.X % 2 = 1 := by
  normalize_fact b0.f2

private theorem fact18 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 2 < -1 ∨ -2 < 2 * r.d - 2 * r.X + 6 + 2 * r.d := by
  normalize_fact b0 12

private theorem fact19 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 2 < 0 ∨ 0 < 2 * r.d - 2 * r.X + 6 := by
  normalize_fact b0 13

private theorem fact20 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 2 < 1 ∨ 2 * r.d + 2 < 2 * r.d - 2 * r.X + 6 := by
  normalize_fact b0 14

private theorem fact21 {r : Register} (b0 : Neg r 3 1) :
    r.d < r.Y ∨ 2 * (2 * r.d + 2) < 2 * r.d - 2 * r.X + 6 := by
  normalize_fact b0 15

private theorem fact22 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y - 2 < -1 ∨ -2 < -(4 * r.d) + 2 * r.X - 2 + 2 * r.d := by
  normalize_fact b0 12

private theorem fact23 {r : Register} (b0 : Neg r 4 0) :
    r.Y < r.d + 2 ∨ 4 * r.d + 2 < 2 * r.X := by
  normalize_fact b0 13

private theorem fact24 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y - 2 < 1 ∨ 2 * r.d + 2 < -(4 * r.d) + 2 * r.X - 2 := by
  normalize_fact b0 14

private theorem fact25 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y - 2 < 2 ∨ 2 * (2 * r.d + 2) < -(4 * r.d) + 2 * r.X - 2 := by
  normalize_fact b0 15

private theorem fact26 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + 1 ∨ 3 * r.X + 3 ≤ -(4 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact27 {r : Register} (b0 : Pos r 0) :
    -9 < 2 * r.d - r.Y + 1 ∨ 15 + 9 * (3 * r.d + 2) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact28 {r : Register} (b0 : Pos r 0) :
    -12 ≤ 3 * r.d - r.X + 3 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact29 {r : Register} (b0 : Pos r 0) :
    -6 < 3 * r.d - r.X + 3 ∨ 16 + 6 * (2 * r.d + 1) ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 7

private theorem fact30 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 4 ≤ 12 := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 4 < -1 ∨ -2 < 4 * r.d - 2 * r.X + 10 + 2 * r.d := by
  normalize_fact b0 12

private theorem fact32 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 4 < 1 ∨ 2 * r.d + 2 < 4 * r.d - 2 * r.X + 10 := by
  normalize_fact b0 14

private theorem fact33 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 4 < 3 ∨ 3 * (2 * r.d + 2) < 4 * r.d - 2 * r.X + 10 := by
  normalize_fact b0 16

private theorem fact34 {r : Register} (b0 : Pos r 0) :
    -5 < 2 * r.d - r.Y + 1 ∨ 15 + 5 * (3 * r.d + 2) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact35 {r : Register} (b0 : Pos r 0) :
    -3 < 2 * r.d - r.Y + 1 ∨ 15 + 3 * (3 * r.d + 2) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact36 {r : Register} (b0 : Pos r 0) :
    -1 < 2 * r.d - r.Y + 1 ∨ -(3 * r.X) + 15 + 3 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact37 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 2 ≤ 12 := by
  normalize_fact b0 0

private theorem fact38 {r : Register} (b0 : Neg r 4 2) :
    r.X ≤ 2 * r.d + 13 := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Neg r 4 2) :
    -(2 * r.d) + r.X - 1 < 3 ∨ 3 * (r.d + 1) < -(2 * r.d) + 2 * r.Y - 2 := by
  normalize_fact b0 16

private theorem fact40 {r : Register} (b0 : Neg r 5 0) :
    -r.d + r.Y + 1 < 2 ∨ 2 * (2 * r.d + 2) < 2 * r.X - 2 := by
  normalize_fact b0 15

private theorem fact41 {r : Register} (b0 : Pos r 0) :
    -4 < 2 * r.d - r.Y + 1 ∨ 15 + 4 * (3 * r.d + 2) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact42 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact43 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 1 < -1 ∨ 2 * r.X + (-2 + -(2 * r.d)) < 10 := by
  normalize_fact b0 12

private theorem fact44 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 1 < 0 ∨ 2 * r.X < 10 := by
  normalize_fact b0 13

private theorem fact45 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 1 < 2 ∨ 2 * r.X + 2 * (2 * r.d + 2) < 10 := by
  normalize_fact b0 15

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    -2 < 2 * r.d - r.Y + 1 ∨ 15 + 2 * (3 * r.d + 2) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact47 {r : Register} (b0 : Pos r 0) :
    4 < r.X + 1 ∨ 4 * r.Y + 8 ≤ 4 * (2 * r.d + 1) := by
  normalize_fact b0 ⟨2,by decide⟩ 17

private theorem fact48 {r : Register} (b0 : Neg r 5 2) :
    r.X ≤ 13 := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : Neg r 5 2) :
    r.X - 1 < 2 ∨ 2 * (r.d + 1) < -(2 * r.d) + 2 * r.Y + 4 := by
  normalize_fact b0 15

private theorem fact50 {r : Register} (b0 : Neg r 5 2) :
    r.X - 1 < 4 ∨ 4 * (r.d + 1) < -(2 * r.d) + 2 * r.Y + 4 := by
  normalize_fact b0 17

private theorem fact51 {r : Register} (b0 : Pos r 0) :
    2 < r.X + 1 ∨ 4 * r.Y + 8 ≤ 2 * (2 * r.d + 1) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact52 {r : Register} (b0 : Neg r 5 3) :
    2 * r.d - r.X + 5 ≤ 12 := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : Neg r 5 3) :
    2 * r.d - r.X + 5 < 1 ∨ r.d + 1 < 2 * r.d - 2 * r.Y + 6 := by
  normalize_fact b0 14

private theorem fact54 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 5 ≤ 12 := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 5 < 2 ∨ 2 * (r.d + 1) < 2 * r.d - 2 * r.Y + 12 := by
  normalize_fact b0 15

private theorem fact56 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact57 {r : Register} (b0 : Neg r 1 0) :
    r.Y < 0 ∨ r.d < r.X + 1 := by
  normalize_fact b0 14

private theorem fact58 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 1 < 2 ∨ 2 * r.d < r.X + 1 := by
  normalize_fact b0 15

private theorem fact59 {r : Register} (b0 : Neg r 3 2) :
    -r.d + r.X + 1 < 5 ∨ 5 * (r.d + 1) < 2 * r.Y + 2 := by
  normalize_fact b0 18

private theorem fact60 {r : Register} (b0 : Neg r 1 1) :
    r.d < r.Y ∨ r.X < 3 := by
  normalize_fact b0 13

private theorem fact61 {r : Register} (b0 : Neg r 1 1) :
    r.d - r.Y < 1 ∨ r.X + r.d < 3 := by
  normalize_fact b0 14

private theorem fact62 {r : Register} (b0 : Neg r 3 2) :
    -r.d + r.X + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Pos r 0) :
    -6 < r.Y + 1 ∨ 3 * r.X + 3 ≤ -(6 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 7

private theorem fact64 {r : Register} (b0 : Neg r 1 2) :
    r.X + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Neg r 1 2) :
    r.X + 1 < 0 ∨ 0 < 2 * r.Y + 4 := by
  normalize_fact b0 13

private theorem fact66 {r : Register} (b0 : Neg r 1 2) :
    r.X + 1 < 2 ∨ 2 * r.d < 2 * r.Y + 4 := by
  normalize_fact b0 15

private theorem fact67 {r : Register} (b0 : Neg r 1 2) :
    r.X + 1 < 3 ∨ 3 * r.d < 2 * r.Y + 4 := by
  normalize_fact b0 16

private theorem fact68 {r : Register} (b0 : Neg r 1 3) :
    r.d - r.X + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact69 {r : Register} (b0 : Neg r 1 3) :
    r.d - r.X + 1 < 2 ∨ 2 * r.Y + 2 * r.d < 4 := by
  normalize_fact b0 15

private theorem fact70 {r : Register} (b0 : Neg r 3 2) :
    -r.d + r.X + 1 < 2 ∨ 2 * (r.d + 1) < 2 * r.Y + 2 := by
  normalize_fact b0 15

private theorem fact71 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + 1 ∨ 3 * r.X + 3 ≤ -(2 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact72 {r : Register} (b0 : Neg r 5 2) :
    r.X < 1 ∨ 0 < -(2 * r.d) + 2 * r.Y + 4 := by
  normalize_fact b0 13

private theorem fact73 {r : Register} (b0 : Pos r 0) :
    -5 < r.Y + 1 ∨ 3 * r.X + 3 ≤ -(5 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 8

private theorem fact74 {r : Register} (b0 : Neg r 5 3) :
    2 * r.d - r.X + 5 < 3 ∨ 3 * (r.d + 1) < 2 * r.d - 2 * r.Y + 6 := by
  normalize_fact b0 16

private theorem fact75 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 3 ≤ 12 := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 3 < -2 ∨ 2 * r.Y < 8 + 2 * (r.d + 1) := by
  normalize_fact b0 11

private theorem fact77 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 3 < 0 ∨ 2 * r.Y < 8 := by
  normalize_fact b0 13

private theorem fact78 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 3 < 2 ∨ 2 * r.Y + 2 * (r.d + 1) < 8 := by
  normalize_fact b0 15

private theorem fact79 {r : Register} (b0 : Pos r 0) :
    -2 < 3 * r.d - r.X + 3 ∨ 16 + 2 * (2 * r.d + 1) ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact80 {r : Register} (b0 : Pos r 0) :
    0 < 3 * r.d - r.X + 3 ∨ 16 ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 13

private theorem fact81 {r : Register} (b0 : Neg r 3 0) :
    r.Y < 4 ∨ 4 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X + 2 := by
  normalize_fact b0 17

private theorem fact82 {r : Register} (b0 : Pos r 9) :
    1 < 3 + (-r.d + r.Y) ∨ 3 * (3 * r.d + 2) + (-(3 * r.d) + 3 * r.X) ≤ 3 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact83 {r : Register} (b0 : Pos r 9) :
    1 < 2 + (-r.d + r.Y) ∨ 2 * (3 * r.d + 2) + (-(3 * r.d) + 3 * r.X) ≤ 3 := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact84 {r : Register} (b0 : Pos r 9) :
    1 ≤ -r.d + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact85 {r : Register} (b0 : Pos r 9) :
    -2 < 4 * r.d - r.X + 5 ∨ 4 * r.d - 4 * r.Y + 24 ≤ -(2 * (2 * r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact86 {r : Register} (b0 : Neg r 4 0) :
    r.Y ≤ r.d + 14 := by
  normalize_fact b0 0

private theorem fact87 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y - 2 < 3 ∨ 3 * (2 * r.d + 2) < -(4 * r.d) + 2 * r.X - 2 := by
  normalize_fact b0 16

private theorem fact88 {r : Register} (b0 : Pos r 9) :
    1 < -r.d + r.Y - 1 ∨ 3 * r.X ≤ 3 * r.d + (3 * r.d + 2 + 3) := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact89 {r : Register} (b0 : Pos r 9) :
    2 < -r.d + r.Y - 1 ∨ 3 * r.X ≤ 3 * r.d + (2 * (3 * r.d + 2) + 3) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact90 {r : Register} (b0 : Pos r 9) :
    3 < -r.d + r.Y - 1 ∨ 3 * r.X ≤ 3 * r.d + (3 * (3 * r.d + 2) + 3) := by
  normalize_fact b0 ⟨0,by decide⟩ 16

private theorem fact91 {r : Register} (b0 : Pos r 9) :
    1 < 2 + (-r.d + r.X) ∨ 4 * r.Y + 2 * (2 * r.d + 1) ≤ 4 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact92 {r : Register} (b0 : Pos r 9) :
    -4 < 4 * r.d - r.X + 5 ∨ 4 * r.d - 4 * r.Y + 24 ≤ -(4 * (2 * r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact93 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 4 < 2 ∨ 2 * (2 * r.d + 2) < 4 * r.d - 2 * r.X + 10 := by
  normalize_fact b0 15

private theorem fact94 {r : Register} (b0 : Neg r 6 0) :
    r.Y ≤ 2 * r.d + 13 := by
  normalize_fact b0 0

private theorem fact95 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 1 < 2 ∨ 2 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X - 6 := by
  normalize_fact b0 15

private theorem fact96 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 1 < 4 ∨ 4 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X - 6 := by
  normalize_fact b0 17

private theorem fact97 {r : Register} (b0 : Pos r 9) :
    -6 < 4 * r.d - r.X + 5 ∨ 4 * r.d - 4 * r.Y + 24 ≤ -(6 * (2 * r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 7

private theorem fact98 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 3 ≤ 12 := by
  normalize_fact b0 0

private theorem fact99 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 3 < -2 ∨ -(2 * (2 * r.d + 2)) < 2 * r.d - 2 * r.X + 14 := by
  normalize_fact b0 11

private theorem fact100 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 3 < -1 ∨ -2 < 2 * r.d - 2 * r.X + 14 + 2 * r.d := by
  normalize_fact b0 12

private theorem fact101 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 3 < 0 ∨ 0 < 2 * r.d - 2 * r.X + 14 := by
  normalize_fact b0 13

private theorem fact102 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 3 < 2 ∨ 2 * (2 * r.d + 2) < 2 * r.d - 2 * r.X + 14 := by
  normalize_fact b0 15

private theorem fact103 {r : Register} (b0 : Pos r 9) :
    -5 < 3 * r.d - r.Y + 3 ∨ 3 * r.d - 3 * r.X + 21 ≤ -(5 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact104 {r : Register} (b0 : Pos r 9) :
    -4 < 3 * r.d - r.Y + 3 ∨ 3 * r.d - 3 * r.X + 21 ≤ -(4 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact105 {r : Register} (b0 : Pos r 9) :
    -3 < 3 * r.d - r.Y + 3 ∨ 3 * r.d - 3 * r.X + 21 ≤ -(3 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact106 {r : Register} (b0 : Pos r 9) :
    -2 < 3 * r.d - r.Y + 3 ∨ 3 * r.d - 3 * r.X + 21 ≤ -(2 * (3 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact107 {r : Register} (b0 : Pos r 9) :
    -1 < 3 * r.d - r.Y + 3 ∨ 3 * r.d - 3 * r.X + 21 + 3 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact108 {r : Register} (b0 : Pos r 9) :
    4 < -r.d + r.X - 1 ∨ 4 * r.Y ≤ 4 * r.d + 4 * (2 * r.d + 1) := by
  normalize_fact b0 ⟨2,by decide⟩ 17

private theorem fact109 {r : Register} (b0 : Pos r 9) :
    -12 ≤ 4 * r.d - r.X + 5 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact110 {r : Register} (b0 : Neg r 6 2) :
    r.X ≤ r.d + 15 := by
  normalize_fact b0 0

private theorem fact111 {r : Register} (b0 : Neg r 6 2) :
    -r.d + r.X - 3 < 2 ∨ 4 * r.d + 2 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 15

private theorem fact112 {r : Register} (b0 : Neg r 6 2) :
    -r.d + r.X - 3 < 4 ∨ 4 * r.d + 4 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 17

private theorem fact113 {r : Register} (b0 : Pos r 9) :
    2 < -r.d + r.X - 1 ∨ 4 * r.Y ≤ 4 * r.d + 2 * (2 * r.d + 1) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact114 {r : Register} (b0 : Neg r 2 0) :
    -(2 * r.d) + r.Y - 4 < 2 ∨ 2 * r.d < -(3 * r.d) + r.X - 5 := by
  normalize_fact b0 15

private theorem fact115 {r : Register} (b0 : Neg r 6 3) :
    3 * r.d - r.X + 7 ≤ 12 := by
  normalize_fact b0 0

private theorem fact116 {r : Register} (b0 : Neg r 6 3) :
    3 * r.d - r.X + 7 < 1 ∨ r.d + 1 < 4 * r.d - 2 * r.Y + 10 := by
  normalize_fact b0 14

private theorem fact117 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 5 < 0 ∨ 0 < 3 * r.d - r.X + 9 := by
  normalize_fact b0 13

private theorem fact118 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 5 < 1 ∨ r.d < 3 * r.d - r.X + 9 := by
  normalize_fact b0 14

private theorem fact119 {r : Register} (b0 : Neg r 2 2) :
    r.X ≤ 3 * r.d + 17 := by
  normalize_fact b0 0

private theorem fact120 {r : Register} (b0 : Neg r 2 2) :
    -(3 * r.d) + r.X - 5 < 2 ∨ 2 * r.d < -(4 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 15

private theorem fact121 {r : Register} (b0 : Neg r 2 2) :
    -(3 * r.d) + r.X - 5 < 4 ∨ 4 * r.d < -(4 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 17

private theorem fact122 {r : Register} (b0 : Neg r 6 3) :
    3 * r.d - r.X + 7 < -1 ∨ -1 < 4 * r.d - 2 * r.Y + 10 + r.d := by
  normalize_fact b0 12

private theorem fact123 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 7 ≤ 12 := by
  normalize_fact b0 0

private theorem fact124 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 7 < -2 ∨ -(2 * r.d) < 4 * r.d - 2 * r.Y + 14 := by
  normalize_fact b0 11

private theorem fact125 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 7 < 0 ∨ 0 < 4 * r.d - 2 * r.Y + 14 := by
  normalize_fact b0 13

private theorem fact126 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 7 < 2 ∨ 2 * r.d < 4 * r.d - 2 * r.Y + 14 := by
  normalize_fact b0 15

private theorem fact127 {r : Register} (b0 : Neg r 4 2) :
    -(2 * r.d) + r.X - 1 < 4 ∨ 4 * (r.d + 1) < -(2 * r.d) + 2 * r.Y - 2 := by
  normalize_fact b0 17

private theorem fact128 {r : Register} (b0 : Neg r 5 0) :
    -r.d + r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact129 {r : Register} (b0 : Neg r 4 2) :
    -(2 * r.d) + r.X - 1 < 2 ∨ 2 * (r.d + 1) < -(2 * r.d) + 2 * r.Y - 2 := by
  normalize_fact b0 15

private theorem fact130 {r : Register} (b0 : Neg r 4 2) :
    -(2 * r.d) + r.X - 1 < 5 ∨ 5 * (r.d + 1) < -(2 * r.d) + 2 * r.Y - 2 := by
  normalize_fact b0 18

private theorem fact131 {r : Register} (b0 : Neg r 6 0) :
    r.Y < 2 * r.d + 1 ∨ 2 * r.d + 6 < 2 * r.X := by
  normalize_fact b0 13

private theorem fact132 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 1 < 1 ∨ 2 * r.d + 2 < -(2 * r.d) + 2 * r.X - 6 := by
  normalize_fact b0 14

private theorem fact133 {r : Register} (b0 : Pos r 9) :
    1 < 4 + (-r.d + r.Y) ∨ 4 * (3 * r.d + 2) + (-(3 * r.d) + 3 * r.X) ≤ 3 := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact134 {r : Register} (b0 : Neg r 6 3) :
    3 * r.d - r.X + 7 < 0 ∨ 0 < 4 * r.d - 2 * r.Y + 10 := by
  normalize_fact b0 13

private theorem fact135 {r : Register} (b0 : Neg r 6 3) :
    3 * r.d - r.X + 7 < 2 ∨ 2 * (r.d + 1) < 4 * r.d - 2 * r.Y + 10 := by
  normalize_fact b0 15

private theorem fact136 {r : Register} (b0 : Neg r 5 2) :
    r.X - 1 < 6 ∨ 6 * (r.d + 1) < -(2 * r.d) + 2 * r.Y + 4 := by
  normalize_fact b0 19

private theorem fact137 {r : Register} (b0 : Pos r 9) :
    r.d + 1 < r.X ∨ r.Y ≤ r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact138 {r : Register} (b0 : Neg r 5 3) :
    2 * r.d - r.X + 5 < 0 ∨ 0 < 2 * r.d - 2 * r.Y + 6 := by
  normalize_fact b0 13

private theorem fact139 {r : Register} (b0 : Pos r 9) :
    r.d < r.Y ∨ -(3 * r.d) + 3 * r.X - 3 + 3 * r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact140 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 5 < -2 ∨ -(2 * (r.d + 1)) < 2 * r.d - 2 * r.Y + 12 := by
  normalize_fact b0 11

private theorem fact141 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 5 < 0 ∨ 0 < 2 * r.d - 2 * r.Y + 12 := by
  normalize_fact b0 13

private theorem fact142 {r : Register} (b0 : Pos r 9) :
    0 < 4 * r.d - r.X + 5 ∨ 4 * r.d - 4 * r.Y + 24 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 13

private theorem fact143 {r : Register} (b0 : Neg r 3 2) :
    -r.d + r.X + 1 < 4 ∨ 4 * (r.d + 1) < 2 * r.Y + 2 := by
  normalize_fact b0 17

private theorem fact144 {r : Register} (b0 : Neg r 3 2) :
    -r.d + r.X + 1 < 6 ∨ 6 * (r.d + 1) < 2 * r.Y + 2 := by
  normalize_fact b0 19

private theorem fact145 {r : Register} (b0 : Neg r 3 2) :
    -r.d + r.X + 1 < 7 ∨ 7 * (r.d + 1) < 2 * r.Y + 2 := by
  normalize_fact b0 20

private theorem fact146 {r : Register} (b0 : Neg r 2 0) :
    -(2 * r.d) + r.Y - 4 < 1 ∨ r.d < -(3 * r.d) + r.X - 5 := by
  normalize_fact b0 14

private theorem fact147 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 4 < 0 ∨ 0 < 4 * r.d - 2 * r.X + 10 := by
  normalize_fact b0 13

private theorem fact148 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 5 ≤ 12 := by
  normalize_fact b0 0

private theorem fact149 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 3 < -4 ∨ 2 * r.Y < 8 + 4 * (r.d + 1) := by
  normalize_fact b0 9

private theorem fact150 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 3 < -3 ∨ 2 * r.Y < 8 + 3 * (r.d + 1) := by
  normalize_fact b0 10

private theorem fact151 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 7 < 1 ∨ r.d < 4 * r.d - 2 * r.Y + 14 := by
  normalize_fact b0 14

private theorem fact152 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 3 < -1 ∨ 2 * r.Y + (-1 + -r.d) < 8 := by
  normalize_fact b0 12

private theorem fact153 {r : Register} (b0 : Pos r 9) :
    r.d + 1 < r.Y ∨ 3 * r.X ≤ 3 * r.d + 3 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact154 {r : Register} (b0 : Neg r 0 0) :
    r.Y < 0 ∨ 3 * r.d + 2 < 3 * r.X + 3 := by
  normalize_fact b0 14

private theorem fact155 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 < 2 ∨ 2 * (3 * r.d + 2) < 3 * r.X + 3 := by
  normalize_fact b0 15

private theorem fact156 {r : Register} (b0 : Pos r 1) :
    -4 < r.Y + 1 ∨ r.X + 1 ≤ -(4 * r.d) := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact157 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y + 1 ∨ r.X + 1 ≤ -r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact158 {r : Register} (b0 : Pos r 1) :
    0 < r.Y + 1 ∨ r.X + 1 ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact159 {r : Register} (b0 : Pos r 1) :
    0 < r.Y ∨ r.X + 1 ≤ r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact160 {r : Register} (b0 : Pos r 1) :
    r.Y < 4 + r.d ∨ 3 + 4 * r.d ≤ r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact161 {r : Register} (b0 : Pos r 1) :
    -12 ≤ r.X + 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact162 {r : Register} (b0 : Pos r 1) :
    -2 < r.X + 1 ∨ 2 * r.Y + 4 ≤ -(2 * r.d) := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact163 {r : Register} (b0 : Pos r 1) :
    0 < r.X + 1 ∨ 2 * r.Y + 4 ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact164 {r : Register} (b0 : Pos r 1) :
    -12 ≤ r.d - r.X + 1 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact165 {r : Register} (b0 : Pos r 1) :
    -4 < r.d - r.X + 1 ∨ 4 + 4 * r.d ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact166 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact167 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 1 < 2 ∨ 3 * r.X + 2 * (3 * r.d + 2) < 15 := by
  normalize_fact b0 15

private theorem fact168 {r : Register} (b0 : Neg r 0 2) :
    r.X + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact169 {r : Register} (b0 : Neg r 0 2) :
    r.X + 1 < 0 ∨ 0 < 4 * r.Y + 8 := by
  normalize_fact b0 13

private theorem fact170 {r : Register} (b0 : Neg r 0 2) :
    r.X + 1 < 2 ∨ 2 * (2 * r.d + 1) < 4 * r.Y + 8 := by
  normalize_fact b0 15

private theorem fact171 {r : Register} (b0 : Neg r 0 2) :
    r.X + 1 < 4 ∨ 4 * (2 * r.d + 1) < 4 * r.Y + 8 := by
  normalize_fact b0 17

private theorem fact172 {r : Register} (b0 : Pos r 1) :
    -5 < r.Y + 1 ∨ r.X + 1 ≤ -(5 * r.d) := by
  normalize_fact b0 ⟨0,by decide⟩ 8

private theorem fact173 {r : Register} (b0 : Pos r 1) :
    r.Y < 3 + r.d ∨ 3 + 3 * r.d ≤ r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact174 {r : Register} (b0 : Pos r 1) :
    2 < r.X + 1 ∨ 2 * r.Y + 4 ≤ 2 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact175 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 3 ≤ 12 := by
  normalize_fact b0 0

private theorem fact176 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 3 < 2 ∨ 4 * r.Y + 2 * (2 * r.d + 1) < 16 := by
  normalize_fact b0 15

private theorem fact177 {r : Register} (b0 : Neg r 9 0) :
    r.Y ≤ r.d + 13 := by
  normalize_fact b0 0

private theorem fact178 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y - 1 < 4 ∨ 4 * (3 * r.d + 2) < -(3 * r.d) + 3 * r.X - 3 := by
  normalize_fact b0 17

private theorem fact179 {r : Register} (b0 : Pos r 2) :
    2 * r.d < r.Y ∨ 4 * r.d + (-(3 * r.d) + r.X) ≤ 5 := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact180 {r : Register} (b0 : Pos r 2) :
    5 ≤ -(3 * r.d) + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact181 {r : Register} (b0 : Pos r 2) :
    -2 < 4 * r.d - r.X + 7 ∨ 4 * r.d - 2 * r.Y + 14 ≤ -(2 * r.d) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact182 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < -2 ∨ -(2 * (3 * r.d + 2)) < 3 * r.d - 3 * r.X + 21 := by
  normalize_fact b0 11

private theorem fact183 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < -1 ∨ -2 < 3 * r.d - 3 * r.X + 21 + 3 * r.d := by
  normalize_fact b0 12

private theorem fact184 {r : Register} (b0 : Pos r 2) :
    -4 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - r.X + 9 ≤ -(4 * r.d) := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact185 {r : Register} (b0 : Pos r 2) :
    -2 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - r.X + 9 ≤ -(2 * r.d) := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact186 {r : Register} (b0 : Pos r 2) :
    -1 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - r.X + 9 ≤ -r.d := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact187 {r : Register} (b0 : Pos r 2) :
    0 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - r.X + 9 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact188 {r : Register} (b0 : Pos r 2) :
    5 < 2 + (-(3 * r.d) + r.X) ∨ 2 * r.d + (-(4 * r.d) + 2 * r.Y) ≤ 6 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact189 {r : Register} (b0 : Pos r 2) :
    -12 ≤ 4 * r.d - r.X + 7 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact190 {r : Register} (b0 : Pos r 2) :
    -4 < 4 * r.d - r.X + 7 ∨ 4 * r.d - 2 * r.Y + 14 ≤ -(4 * r.d) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact191 {r : Register} (b0 : Neg r 9 2) :
    r.X ≤ r.d + 13 := by
  normalize_fact b0 0

private theorem fact192 {r : Register} (b0 : Neg r 9 2) :
    -r.d + r.X - 1 < 4 ∨ 4 * r.d + 4 * (2 * r.d + 1) < 4 * r.Y := by
  normalize_fact b0 17

private theorem fact193 {r : Register} (b0 : Pos r 2) :
    3 * r.d + 5 < r.X ∨ 2 * r.Y ≤ 4 * r.d + 6 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact194 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 5 ≤ 12 := by
  normalize_fact b0 0

private theorem fact195 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 5 < -4 ∨ -(4 * (2 * r.d + 1)) < 4 * r.d - 4 * r.Y + 24 := by
  normalize_fact b0 9

private theorem fact196 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 5 < -2 ∨ -(2 * (2 * r.d + 1)) < 4 * r.d - 4 * r.Y + 24 := by
  normalize_fact b0 11

private theorem fact197 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 5 < 0 ∨ 0 < 4 * r.d - 4 * r.Y + 24 := by
  normalize_fact b0 13

private theorem fact198 {r : Register} (b0 : Pos r 2) :
    4 < 3 + (-(2 * r.d) + r.Y) ∨ r.X ≤ 5 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact199 {r : Register} (b0 : Pos r 2) :
    0 < 4 * r.d - r.X + 7 ∨ 4 * r.d - 2 * r.Y + 14 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 13

private theorem fact200 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact201 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 < 3 ∨ 3 * (3 * r.d + 2) < 3 * r.X + 3 := by
  normalize_fact b0 16

private theorem fact202 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 < 4 ∨ 4 * (3 * r.d + 2) < 3 * r.X + 3 := by
  normalize_fact b0 17

private theorem fact203 {r : Register} (b0 : Pos r 3) :
    -3 < r.Y ∨ -(2 * r.d) + 2 * r.X + 2 ≤ -(3 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact204 {r : Register} (b0 : Pos r 3) :
    -1 < r.Y ∨ -(2 * r.d) + 2 * r.X + 2 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact205 {r : Register} (b0 : Pos r 3) :
    0 < r.Y ∨ -(2 * r.d) + 2 * r.X + 2 ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact206 {r : Register} (b0 : Pos r 3) :
    1 < r.Y ∨ 2 * r.X ≤ 2 * r.d + 2 * r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact207 {r : Register} (b0 : Pos r 3) :
    2 < r.Y ∨ -(2 * r.d) + 2 * r.X + 2 ≤ 2 * (2 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact208 {r : Register} (b0 : Pos r 3) :
    -12 ≤ -r.d + r.X + 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact209 {r : Register} (b0 : Pos r 3) :
    -2 < -r.d + r.X + 1 ∨ 2 * r.Y + 2 ≤ -(2 * (r.d + 1)) := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact210 {r : Register} (b0 : Pos r 3) :
    0 < -r.d + r.X + 1 ∨ 2 * r.Y + 2 ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact211 {r : Register} (b0 : Pos r 3) :
    -4 < 3 * r.d - r.X + 3 ∨ 8 + 4 * (r.d + 1) ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact212 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 1 < -1 ∨ 3 * r.X + (-2 + -(3 * r.d)) < 15 := by
  normalize_fact b0 12

private theorem fact213 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d < r.Y ∨ 3 * r.X + (3 * r.d + 2) < 15 := by
  normalize_fact b0 14

private theorem fact214 {r : Register} (b0 : Pos r 3) :
    -5 < r.d - r.Y + 2 ∨ 2 * r.d - 2 * r.X + 6 ≤ -(5 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact215 {r : Register} (b0 : Pos r 3) :
    -3 < r.d - r.Y + 2 ∨ 2 * r.d - 2 * r.X + 6 ≤ -(3 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact216 {r : Register} (b0 : Pos r 3) :
    -12 ≤ 3 * r.d - r.X + 3 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact217 {r : Register} (b0 : Pos r 3) :
    -4 < r.Y ∨ -(2 * r.d) + 2 * r.X + 2 ≤ -(4 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact218 {r : Register} (b0 : Pos r 3) :
    -1 < r.d - r.Y + 2 ∨ 2 * r.d - 2 * r.X + 6 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact219 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 3 < -2 ∨ 4 * r.Y < 16 + 2 * (2 * r.d + 1) := by
  normalize_fact b0 11

private theorem fact220 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 3 < 0 ∨ 4 * r.Y < 16 := by
  normalize_fact b0 13

private theorem fact221 {r : Register} (b0 : Pos r 3) :
    -2 < 3 * r.d - r.X + 3 ∨ 8 + 2 * (r.d + 1) ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact222 {r : Register} (b0 : Pos r 3) :
    0 < 3 * r.d - r.X + 3 ∨ 8 ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 13

private theorem fact223 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y - 1 < 2 ∨ 2 * (3 * r.d + 2) < -(3 * r.d) + 3 * r.X - 3 := by
  normalize_fact b0 15

private theorem fact224 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y - 1 < 3 ∨ 3 * (3 * r.d + 2) < -(3 * r.d) + 3 * r.X - 3 := by
  normalize_fact b0 16

private theorem fact225 {r : Register} (b0 : Pos r 4) :
    2 < 3 + (-r.d + r.Y) ∨ 3 * (2 * r.d + 2) + (-(4 * r.d) + 2 * r.X) ≤ 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact226 {r : Register} (b0 : Pos r 4) :
    2 < 1 + (-r.d + r.Y) ∨ -(4 * r.d) + 2 * r.X - 2 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact227 {r : Register} (b0 : Pos r 4) :
    r.d + 2 < r.Y ∨ 2 * r.X ≤ 4 * r.d + 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact228 {r : Register} (b0 : Pos r 4) :
    1 < -r.d + r.Y - 2 ∨ 2 * r.X ≤ 4 * r.d + (2 * r.d + 2 + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact229 {r : Register} (b0 : Pos r 4) :
    2 < -r.d + r.Y - 2 ∨ 2 * r.X ≤ 4 * r.d + (2 * (2 * r.d + 2) + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact230 {r : Register} (b0 : Pos r 4) :
    1 ≤ -(2 * r.d) + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact231 {r : Register} (b0 : Pos r 4) :
    1 < 2 + (-(2 * r.d) + r.X) ∨ 2 * (r.d + 1) + (-(2 * r.d) + 2 * r.Y) ≤ 2 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact232 {r : Register} (b0 : Pos r 4) :
    2 * r.d + 1 < r.X ∨ 2 * r.Y ≤ 2 * r.d + 2 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact233 {r : Register} (b0 : Pos r 4) :
    -4 < 4 * r.d - r.X + 5 ∨ 2 * r.d - 2 * r.Y + 12 ≤ -(4 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact234 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < 1 ∨ 3 * r.d + 2 < 3 * r.d - 3 * r.X + 21 := by
  normalize_fact b0 14

private theorem fact235 {r : Register} (b0 : Pos r 4) :
    -5 < 2 * r.d - r.Y + 4 ∨ 4 * r.d - 2 * r.X + 10 ≤ -(5 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact236 {r : Register} (b0 : Pos r 4) :
    -3 < 2 * r.d - r.Y + 4 ∨ 4 * r.d - 2 * r.X + 10 ≤ -(3 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact237 {r : Register} (b0 : Pos r 4) :
    -12 ≤ 4 * r.d - r.X + 5 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact238 {r : Register} (b0 : Pos r 4) :
    2 < 4 + (-r.d + r.Y) ∨ 4 * (2 * r.d + 2) + (-(4 * r.d) + 2 * r.X) ≤ 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact239 {r : Register} (b0 : Pos r 4) :
    -1 < 2 * r.d - r.Y + 4 ∨ 4 * r.d - 2 * r.X + 10 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact240 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 5 < 2 ∨ 2 * (2 * r.d + 1) < 4 * r.d - 4 * r.Y + 24 := by
  normalize_fact b0 15

private theorem fact241 {r : Register} (b0 : Pos r 4) :
    -2 < 4 * r.d - r.X + 5 ∨ 2 * r.d - 2 * r.Y + 12 ≤ -(2 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact242 {r : Register} (b0 : Pos r 4) :
    0 < 4 * r.d - r.X + 5 ∨ 2 * r.d - 2 * r.Y + 12 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 13

private theorem fact243 {r : Register} (b0 : Pos r 5) :
    -3 < -r.d + r.Y + 1 ∨ 3 * (2 * r.d + 2) + 2 * r.X ≤ 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact244 {r : Register} (b0 : Pos r 5) :
    -2 < -r.d + r.Y + 1 ∨ 2 * (2 * r.d + 2) + 2 * r.X ≤ 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact245 {r : Register} (b0 : Pos r 5) :
    1 ≤ r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact246 {r : Register} (b0 : Pos r 5) :
    -2 < 2 * r.d - r.X + 5 ∨ 2 * r.d - 2 * r.Y + 6 ≤ -(2 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact247 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 1 < 0 ∨ 3 * r.X < 15 := by
  normalize_fact b0 13

private theorem fact248 {r : Register} (b0 : Pos r 5) :
    -5 < 2 * r.d - r.Y + 1 ∨ 10 + 5 * (2 * r.d + 2) ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact249 {r : Register} (b0 : Pos r 5) :
    -3 < 2 * r.d - r.Y + 1 ∨ 10 + 3 * (2 * r.d + 2) ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact250 {r : Register} (b0 : Pos r 5) :
    -2 < 2 * r.d - r.Y + 1 ∨ 10 + 2 * (2 * r.d + 2) ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact251 {r : Register} (b0 : Pos r 5) :
    -1 < 2 * r.d - r.Y + 1 ∨ -(2 * r.X) + 10 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact252 {r : Register} (b0 : Pos r 5) :
    0 < 2 * r.d - r.Y + 1 ∨ 10 ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact253 {r : Register} (b0 : Pos r 5) :
    1 < 2 + r.X ∨ -(2 * r.d) + 2 * r.Y + 4 ≤ -(2 * (r.d + 1)) := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact254 {r : Register} (b0 : Pos r 5) :
    -12 ≤ 2 * r.d - r.X + 5 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact255 {r : Register} (b0 : Pos r 5) :
    -4 < 2 * r.d - r.X + 5 ∨ 2 * r.d - 2 * r.Y + 6 ≤ -(4 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact256 {r : Register} (b0 : Neg r 0 2) :
    r.X + 1 < 6 ∨ 6 * (2 * r.d + 1) < 4 * r.Y + 8 := by
  normalize_fact b0 19

private theorem fact257 {r : Register} (b0 : Pos r 5) :
    -4 < -r.d + r.Y + 1 ∨ 4 * (2 * r.d + 2) + 2 * r.X ≤ 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact258 {r : Register} (b0 : Pos r 5) :
    1 < r.X ∨ -(2 * r.d) + 2 * r.Y + 4 ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact259 {r : Register} (b0 : Pos r 5) :
    2 < r.X - 1 ∨ -(2 * r.d) + 2 * r.Y + 4 ≤ 2 * (r.d + 1) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact260 {r : Register} (b0 : Pos r 5) :
    0 < -r.d + r.Y + 1 ∨ r.X ≤ 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact261 {r : Register} (b0 : Pos r 6) :
    1 < 3 + (-(2 * r.d) + r.Y) ∨ 3 * (2 * r.d + 2) + (-(2 * r.d) + 2 * r.X) ≤ 6 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact262 {r : Register} (b0 : Pos r 6) :
    1 < 2 + (-(2 * r.d) + r.Y) ∨ 2 * (2 * r.d + 2) + (-(2 * r.d) + 2 * r.X) ≤ 6 := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact263 {r : Register} (b0 : Pos r 6) :
    3 ≤ -r.d + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact264 {r : Register} (b0 : Pos r 6) :
    -2 < 3 * r.d - r.X + 7 ∨ 4 * r.d - 2 * r.Y + 10 ≤ -(2 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact265 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < 0 ∨ 0 < 3 * r.d - 3 * r.X + 21 := by
  normalize_fact b0 13

private theorem fact266 {r : Register} (b0 : Pos r 6) :
    -5 < 3 * r.d - r.Y + 3 ∨ 2 * r.d - 2 * r.X + 14 ≤ -(5 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact267 {r : Register} (b0 : Pos r 6) :
    -3 < 3 * r.d - r.Y + 3 ∨ 2 * r.d - 2 * r.X + 14 ≤ -(3 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact268 {r : Register} (b0 : Pos r 6) :
    -2 < 3 * r.d - r.Y + 3 ∨ 2 * r.d - 2 * r.X + 14 ≤ -(2 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact269 {r : Register} (b0 : Pos r 6) :
    -1 < 3 * r.d - r.Y + 3 ∨ 2 * r.d - 2 * r.X + 14 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact270 {r : Register} (b0 : Pos r 6) :
    0 < 3 * r.d - r.Y + 3 ∨ 2 * r.d - 2 * r.X + 14 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact271 {r : Register} (b0 : Pos r 6) :
    3 < 2 + (-r.d + r.X) ∨ 2 * r.Y + 2 * (r.d + 1) ≤ 4 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact272 {r : Register} (b0 : Pos r 6) :
    -12 ≤ 3 * r.d - r.X + 7 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact273 {r : Register} (b0 : Pos r 6) :
    -4 < 3 * r.d - r.X + 7 ∨ 4 * r.d - 2 * r.Y + 10 ≤ -(4 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact274 {r : Register} (b0 : Neg r 9 2) :
    -r.d + r.X - 1 < 2 ∨ 4 * r.d + 2 * (2 * r.d + 1) < 4 * r.Y := by
  normalize_fact b0 15

private theorem fact275 {r : Register} (b0 : Neg r 9 2) :
    -r.d + r.X - 1 < 6 ∨ 4 * r.d + 6 * (2 * r.d + 1) < 4 * r.Y := by
  normalize_fact b0 19

private theorem fact276 {r : Register} (b0 : Pos r 6) :
    1 < 4 + (-(2 * r.d) + r.Y) ∨ 4 * (2 * r.d + 2) + (-(2 * r.d) + 2 * r.X) ≤ 6 := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact277 {r : Register} (b0 : Pos r 6) :
    r.d + 3 < r.X ∨ 2 * r.Y ≤ 4 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact278 {r : Register} (b0 : Pos r 6) :
    2 < -r.d + r.X - 3 ∨ 2 * r.Y ≤ 4 * r.d + 2 * (r.d + 1) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact279 {r : Register} (b0 : Pos r 6) :
    2 * r.d + 1 < r.Y ∨ 2 * r.X ≤ 2 * r.d + 6 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem cell0 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 n_3_0; have f2 := fact2 n_3_0; have f3 := fact3 n_3_0
  have f4 := fact4 n_3_0; have f5 := fact5 n_3_0; have f6 := fact6 p; have f7 := fact7 p
  have f8 := fact8 p; have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p
  have f12 := fact12 p; have f13 := fact13 p; have f14 := fact14 p; have f15 := fact15 p
  have f16 := fact16 h; have f17 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell1 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact18 n_3_1; have f3 := fact19 n_3_1
  have f4 := fact20 n_3_1; have f5 := fact21 n_3_1; have f6 := fact22 n_4_0; have f7 := fact23 n_4_0
  have f8 := fact24 n_4_0; have f9 := fact25 n_4_0; have f10 := fact26 p; have f11 := fact27 p
  have f12 := fact12 p; have f13 := fact13 p; have f14 := fact28 p; have f15 := fact29 p
  have f16 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell2 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact30 n_4_1; have f2 := fact31 n_4_1; have f3 := fact32 n_4_1
  have f4 := fact33 n_4_1; have f5 := fact34 p; have f6 := fact35 p; have f7 := fact36 p
  have f8 := fact14 p; have f9 := fact28 p; have f10 := fact16 h; have f11 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell3 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact37 n_3_1; have f2 := fact21 n_3_1; have f3 := fact38 n_4_2
  have f4 := fact39 n_4_2; have f5 := fact40 n_5_0; have f6 := fact41 p; have f7 := fact13 p
  have f8 := fact16 h; have f9 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell4 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact38 n_4_2; have f3 := fact39 n_4_2
  have f4 := fact42 n_5_1; have f5 := fact43 n_5_1; have f6 := fact44 n_5_1; have f7 := fact45 n_5_1
  have f8 := fact41 p; have f9 := fact46 p; have f10 := fact36 p; have f11 := fact13 p
  have f12 := fact47 p; have f13 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell5 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact21 n_3_1; have f3 := fact48 n_5_2
  have f4 := fact49 n_5_2; have f5 := fact50 n_5_2; have f6 := fact6 p; have f7 := fact46 p
  have f8 := fact12 p; have f9 := fact13 p; have f10 := fact51 p; have f11 := fact47 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell6 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact21 n_3_1; have f2 := fact38 n_4_2; have f3 := fact39 n_4_2
  have f4 := fact52 n_5_3; have f5 := fact53 n_5_3; have f6 := fact41 p; have f7 := fact16 h
  have f8 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell7 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact19 n_3_1
  have f4 := fact54 n_4_3; have f5 := fact55 n_4_3; have f6 := fact10 p; have f7 := fact34 p
  have f8 := fact28 p; have f9 := fact29 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell8 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_2 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact56 n_1_0; have f2 := fact57 n_1_0; have f3 := fact58 n_1_0
  have f4 := fact59 n_3_2; have f5 := fact6 p; have f6 := fact7 p; have f7 := fact8 p
  have f8 := fact9 p; have f9 := fact12 p; have f10 := fact13 p; have f11 := fact14 p
  have f12 := fact16 h; have f13 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell9 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_2 : Neg r 3 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact60 n_1_1; have f3 := fact61 n_1_1
  have f4 := fact62 n_3_2; have f5 := fact59 n_3_2; have f6 := fact40 n_5_0; have f7 := fact63 p
  have f8 := fact35 p; have f9 := fact12 p; have f10 := fact13 p; have f11 := fact51 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell10 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact64 n_1_2; have f3 := fact65 n_1_2
  have f4 := fact66 n_1_2; have f5 := fact67 n_1_2; have f6 := fact40 n_5_0; have f7 := fact6 p
  have f8 := fact12 p; have f9 := fact13 p; have f10 := fact14 p; have f11 := fact51 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell11 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_2 : Neg r 3 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact68 n_1_3
  have f4 := fact69 n_1_3; have f5 := fact62 n_3_2; have f6 := fact70 n_3_2; have f7 := fact59 n_3_2
  have f8 := fact40 n_5_0; have f9 := fact71 p; have f10 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell12 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_5_1 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact62 n_3_2; have f3 := fact59 n_3_2
  have f4 := fact42 n_5_1; have f5 := fact44 n_5_1; have f6 := fact45 n_5_1; have f7 := fact35 p
  have f8 := fact36 p; have f9 := fact13 p; have f10 := fact47 p; have f11 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell13 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact48 n_5_2; have f3 := fact72 n_5_2
  have f4 := fact49 n_5_2; have f5 := fact50 n_5_2; have f6 := fact73 p; have f7 := fact7 p
  have f8 := fact46 p; have f9 := fact12 p; have f10 := fact13 p; have f11 := fact14 p
  have f12 := fact51 p; have f13 := fact47 p; have f14 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell14 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact62 n_3_2; have f2 := fact59 n_3_2; have f3 := fact52 n_5_3
  have f4 := fact74 n_5_3; have f5 := fact8 p; have f6 := fact35 p; have f7 := fact16 h
  have f8 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell15 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact75 n_3_3
  have f4 := fact76 n_3_3; have f5 := fact77 n_3_3; have f6 := fact78 n_3_3; have f7 := fact8 p
  have f8 := fact34 p; have f9 := fact41 p; have f10 := fact28 p; have f11 := fact29 p
  have f12 := fact15 p; have f13 := fact79 p; have f14 := fact80 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell16 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 n_3_0; have f2 := fact5 n_3_0; have f3 := fact81 n_3_0
  have f4 := fact82 p; have f5 := fact83 p; have f6 := fact84 p; have f7 := fact85 p
  have f8 := fact16 h; have f9 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell17 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact20 n_3_1; have f2 := fact86 n_4_0; have f3 := fact23 n_4_0
  have f4 := fact24 n_4_0; have f5 := fact25 n_4_0; have f6 := fact87 n_4_0; have f7 := fact82 p
  have f8 := fact88 p; have f9 := fact89 p; have f10 := fact90 p; have f11 := fact84 p
  have f12 := fact91 p; have f13 := fact92 p; have f14 := fact16 h; have f15 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell18 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_6_0 : Neg r 6 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact30 n_4_1; have f2 := fact31 n_4_1; have f3 := fact93 n_4_1
  have f4 := fact94 n_6_0; have f5 := fact95 n_6_0; have f6 := fact96 n_6_0; have f7 := fact91 p
  have f8 := fact97 p; have f9 := fact16 h; have f10 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell19 {r : Register} (h : Frame r) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact98 n_6_1
  have f4 := fact99 n_6_1; have f5 := fact100 n_6_1; have f6 := fact101 n_6_1
  have f7 := fact102 n_6_1; have f8 := fact103 p; have f9 := fact104 p; have f10 := fact105 p
  have f11 := fact106 p; have f12 := fact107 p; have f13 := fact91 p; have f14 := fact108 p
  have f15 := fact109 p; have f16 := fact97 p; have f17 := fact92 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell20 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact93 n_4_1
  have f4 := fact110 n_6_2; have f5 := fact111 n_6_2; have f6 := fact112 n_6_2; have f7 := fact82 p
  have f8 := fact106 p; have f9 := fact84 p; have f10 := fact91 p; have f11 := fact113 p
  have f12 := fact108 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell21 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_1 : Neg r 4 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact114 n_2_0; have f3 := fact31 n_4_1
  have f4 := fact93 n_4_1; have f5 := fact115 n_6_3; have f6 := fact116 n_6_3; have f7 := fact103 p
  have f8 := fact109 p; have f9 := fact97 p; have f10 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell22 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_4_1 : Neg r 4 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact117 n_2_1; have f2 := fact118 n_2_1; have f3 := fact93 n_4_1
  have f4 := fact115 n_6_3; have f5 := fact116 n_6_3; have f6 := fact103 p; have f7 := fact104 p
  have f8 := fact105 p; have f9 := fact106 p; have f10 := fact109 p; have f11 := fact97 p
  have f12 := fact92 p; have f13 := fact16 h; have f14 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell23 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_1 : Neg r 4 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact119 n_2_2; have f2 := fact120 n_2_2; have f3 := fact121 n_2_2
  have f4 := fact93 n_4_1; have f5 := fact115 n_6_3; have f6 := fact122 n_6_3
  have f7 := fact116 n_6_3; have f8 := fact104 p; have f9 := fact16 h; have f10 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell24 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact123 n_2_3; have f3 := fact124 n_2_3
  have f4 := fact125 n_2_3; have f5 := fact126 n_2_3; have f6 := fact32 n_4_1; have f7 := fact103 p
  have f8 := fact109 p; have f9 := fact97 p; have f10 := fact92 p; have f11 := fact85 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell25 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_0 : Neg r 5 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact20 n_3_1; have f3 := fact127 n_4_2
  have f4 := fact128 n_5_0; have f5 := fact40 n_5_0; have f6 := fact82 p; have f7 := fact84 p
  have f8 := fact91 p; have f9 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell26 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_6_0 : Neg r 6 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact38 n_4_2
  have f4 := fact129 n_4_2; have f5 := fact130 n_4_2; have f6 := fact44 n_5_1
  have f7 := fact131 n_6_0; have f8 := fact132 n_6_0; have f9 := fact95 n_6_0; have f10 := fact82 p
  have f11 := fact105 p; have f12 := fact84 p; have f13 := fact91 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell27 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact38 n_4_2
  have f4 := fact130 n_4_2; have f5 := fact98 n_6_1; have f6 := fact101 n_6_1
  have f7 := fact102 n_6_1; have f8 := fact105 p; have f9 := fact107 p; have f10 := fact91 p
  have f11 := fact108 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell28 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact44 n_5_1
  have f4 := fact110 n_6_2; have f5 := fact111 n_6_2; have f6 := fact112 n_6_2; have f7 := fact133 p
  have f8 := fact106 p; have f9 := fact84 p; have f10 := fact91 p; have f11 := fact113 p
  have f12 := fact108 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell29 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact19 n_3_1; have f3 := fact38 n_4_2
  have f4 := fact130 n_4_2; have f5 := fact44 n_5_1; have f6 := fact115 n_6_3
  have f7 := fact122 n_6_3; have f8 := fact134 n_6_3; have f9 := fact135 n_6_3
  have f10 := fact105 p; have f11 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell30 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_2 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact20 n_3_1; have f3 := fact48 n_5_2
  have f4 := fact136 n_5_2; have f5 := fact133 p; have f6 := fact107 p; have f7 := fact84 p
  have f8 := fact91 p; have f9 := fact137 p; have f10 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell31 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact19 n_3_1
  have f4 := fact38 n_4_2; have f5 := fact130 n_4_2; have f6 := fact52 n_5_3
  have f7 := fact138 n_5_3; have f8 := fact139 p; have f9 := fact105 p; have f10 := fact137 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell32 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact19 n_3_1; have f3 := fact54 n_4_3
  have f4 := fact140 n_4_3; have f5 := fact141 n_4_3; have f6 := fact55 n_4_3; have f7 := fact103 p
  have f8 := fact104 p; have f9 := fact109 p; have f10 := fact97 p; have f11 := fact92 p
  have f12 := fact85 p; have f13 := fact142 p; have f14 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell33 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact62 n_3_2
  have f4 := fact70 n_3_2; have f5 := fact143 n_3_2; have f6 := fact144 n_3_2
  have f7 := fact145 n_3_2; have f8 := fact133 p; have f9 := fact107 p; have f10 := fact84 p
  have f11 := fact91 p; have f12 := fact137 p; have f13 := fact113 p; have f14 := fact108 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell34 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact75 n_3_3; have f2 := fact77 n_3_3; have f3 := fact86 n_4_0
  have f4 := fact25 n_4_0; have f5 := fact87 n_4_0; have f6 := fact139 p; have f7 := fact89 p
  have f8 := fact90 p; have f9 := fact92 p; have f10 := fact16 h; have f11 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell35 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact146 n_2_0
  have f4 := fact114 n_2_0; have f5 := fact75 n_3_3; have f6 := fact77 n_3_3
  have f7 := fact147 n_4_1; have f8 := fact139 p; have f9 := fact103 p; have f10 := fact137 p
  have f11 := fact109 p; have f12 := fact97 p; have f13 := fact85 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell36 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_3 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact148 n_2_1; have f3 := fact117 n_2_1
  have f4 := fact118 n_2_1; have f5 := fact77 n_3_3; have f6 := fact103 p; have f7 := fact104 p
  have f8 := fact105 p; have f9 := fact106 p; have f10 := fact109 p; have f11 := fact97 p
  have f12 := fact92 p; have f13 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell37 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact119 n_2_2
  have f4 := fact121 n_2_2; have f5 := fact75 n_3_3; have f6 := fact149 n_3_3
  have f7 := fact150 n_3_3; have f8 := fact77 n_3_3; have f9 := fact31 n_4_1
  have f10 := fact147 n_4_1; have f11 := fact83 p; have f12 := fact139 p; have f13 := fact104 p
  have f14 := fact106 p; have f15 := fact137 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell38 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_3 : Neg r 3 3) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact123 n_2_3; have f3 := fact124 n_2_3
  have f4 := fact125 n_2_3; have f5 := fact151 n_2_3; have f6 := fact152 n_3_3
  have f7 := fact147 n_4_1; have f8 := fact88 p; have f9 := fact103 p; have f10 := fact109 p
  have f11 := fact97 p; have f12 := fact92 p; have f13 := fact85 p; have f14 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell39 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact75 n_3_3; have f2 := fact77 n_3_3; have f3 := fact38 n_4_2
  have f4 := fact130 n_4_2; have f5 := fact139 p; have f6 := fact105 p; have f7 := fact16 h
  have f8 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell40 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact54 n_4_3; have f3 := fact140 n_4_3
  have f4 := fact141 n_4_3; have f5 := fact55 n_4_3; have f6 := fact153 p; have f7 := fact103 p
  have f8 := fact104 p; have f9 := fact109 p; have f10 := fact97 p; have f11 := fact92 p
  have f12 := fact85 p; have f13 := fact142 p; have f14 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell41 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact154 n_0_0; have f2 := fact155 n_0_0; have f3 := fact156 p
  have f4 := fact157 p; have f5 := fact158 p; have f6 := fact159 p; have f7 := fact160 p
  have f8 := fact161 p; have f9 := fact162 p; have f10 := fact163 p; have f11 := fact164 p
  have f12 := fact165 p; have f13 := fact16 h; have f14 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell42 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact166 n_0_1; have f2 := fact167 n_0_1; have f3 := fact160 p
  have f4 := fact162 p; have f5 := fact164 p; have f6 := fact16 h; have f7 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell43 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact168 n_0_2; have f3 := fact169 n_0_2
  have f4 := fact170 n_0_2; have f5 := fact171 n_0_2; have f6 := fact172 p; have f7 := fact173 p
  have f8 := fact161 p; have f9 := fact162 p; have f10 := fact163 p; have f11 := fact174 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell44 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact175 n_0_3; have f2 := fact176 n_0_3; have f3 := fact158 p
  have f4 := fact160 p; have f5 := fact164 p; have f6 := fact165 p; have f7 := fact16 h
  have f8 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell45 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact177 n_9_0; have f3 := fact178 n_9_0
  have f4 := fact179 p; have f5 := fact180 p; have f6 := fact181 p; have f7 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell46 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact182 n_9_1; have f2 := fact183 n_9_1; have f3 := fact179 p
  have f4 := fact184 p; have f5 := fact185 p; have f6 := fact186 p; have f7 := fact187 p
  have f8 := fact180 p; have f9 := fact188 p; have f10 := fact189 p; have f11 := fact190 p
  have f12 := fact181 p; have f13 := fact16 h; have f14 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell47 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact191 n_9_2; have f2 := fact192 n_9_2; have f3 := fact179 p
  have f4 := fact180 p; have f5 := fact188 p; have f6 := fact193 p; have f7 := fact16 h
  have f8 := fact17 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell48 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact194 n_9_3; have f3 := fact195 n_9_3
  have f4 := fact196 n_9_3; have f5 := fact197 n_9_3; have f6 := fact198 p; have f7 := fact184 p
  have f8 := fact189 p; have f9 := fact190 p; have f10 := fact181 p; have f11 := fact199 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell49 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact200 n_0_0; have f3 := fact155 n_0_0
  have f4 := fact201 n_0_0; have f5 := fact202 n_0_0; have f6 := fact203 p; have f7 := fact204 p
  have f8 := fact205 p; have f9 := fact206 p; have f10 := fact207 p; have f11 := fact208 p
  have f12 := fact209 p; have f13 := fact210 p; have f14 := fact211 p; have f15 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell50 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact212 n_0_1; have f2 := fact213 n_0_1; have f3 := fact203 p
  have f4 := fact214 p; have f5 := fact215 p; have f6 := fact208 p; have f7 := fact209 p
  have f8 := fact216 p; have f9 := fact16 h; have f10 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell51 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact168 n_0_2; have f3 := fact171 n_0_2
  have f4 := fact217 p; have f5 := fact218 p; have f6 := fact208 p; have f7 := fact209 p
  have f8 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell52 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact175 n_0_3
  have f4 := fact219 n_0_3; have f5 := fact220 n_0_3; have f6 := fact176 n_0_3; have f7 := fact204 p
  have f8 := fact214 p; have f9 := fact216 p; have f10 := fact211 p; have f11 := fact221 p
  have f12 := fact222 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell53 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact177 n_9_0; have f3 := fact223 n_9_0
  have f4 := fact224 n_9_0; have f5 := fact178 n_9_0; have f6 := fact225 p; have f7 := fact226 p
  have f8 := fact227 p; have f9 := fact228 p; have f10 := fact229 p; have f11 := fact230 p
  have f12 := fact231 p; have f13 := fact232 p; have f14 := fact233 p; have f15 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell54 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact183 n_9_1; have f2 := fact234 n_9_1; have f3 := fact225 p
  have f4 := fact235 p; have f5 := fact236 p; have f6 := fact230 p; have f7 := fact231 p
  have f8 := fact237 p; have f9 := fact16 h; have f10 := fact17 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell55 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact191 n_9_2; have f3 := fact192 n_9_2
  have f4 := fact238 p; have f5 := fact239 p; have f6 := fact230 p; have f7 := fact231 p
  have f8 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell56 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact194 n_9_3; have f3 := fact196 n_9_3
  have f4 := fact197 n_9_3; have f5 := fact240 n_9_3; have f6 := fact226 p; have f7 := fact235 p
  have f8 := fact237 p; have f9 := fact233 p; have f10 := fact241 p; have f11 := fact242 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell57 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact200 n_0_0; have f3 := fact155 n_0_0
  have f4 := fact201 n_0_0; have f5 := fact243 p; have f6 := fact244 p; have f7 := fact245 p
  have f8 := fact246 p; have f9 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell58 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact212 n_0_1; have f3 := fact247 n_0_1
  have f4 := fact213 n_0_1; have f5 := fact243 p; have f6 := fact248 p; have f7 := fact249 p
  have f8 := fact250 p; have f9 := fact251 p; have f10 := fact252 p; have f11 := fact245 p
  have f12 := fact253 p; have f13 := fact254 p; have f14 := fact255 p; have f15 := fact246 p
  have f16 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell59 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact168 n_0_2; have f3 := fact170 n_0_2
  have f4 := fact171 n_0_2; have f5 := fact256 n_0_2; have f6 := fact257 p; have f7 := fact250 p
  have f8 := fact245 p; have f9 := fact253 p; have f10 := fact258 p; have f11 := fact259 p
  have f12 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell60 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact175 n_0_3; have f3 := fact220 n_0_3
  have f4 := fact260 p; have f5 := fact248 p; have f6 := fact254 p; have f7 := fact255 p
  have f8 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell61 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact177 n_9_0; have f3 := fact223 n_9_0
  have f4 := fact224 n_9_0; have f5 := fact261 p; have f6 := fact262 p; have f7 := fact263 p
  have f8 := fact264 p; have f9 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell62 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact183 n_9_1; have f3 := fact265 n_9_1
  have f4 := fact234 n_9_1; have f5 := fact261 p; have f6 := fact266 p; have f7 := fact267 p
  have f8 := fact268 p; have f9 := fact269 p; have f10 := fact270 p; have f11 := fact263 p
  have f12 := fact271 p; have f13 := fact272 p; have f14 := fact273 p; have f15 := fact264 p
  have f16 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell63 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact191 n_9_2
  have f4 := fact274 n_9_2; have f5 := fact192 n_9_2; have f6 := fact275 n_9_2; have f7 := fact276 p
  have f8 := fact268 p; have f9 := fact263 p; have f10 := fact271 p; have f11 := fact277 p
  have f12 := fact278 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell64 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact194 n_9_3; have f3 := fact197 n_9_3
  have f4 := fact279 p; have f5 := fact266 p; have f6 := fact272 p; have f7 := fact273 p
  have f8 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cover0 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell3 h n_3_1 n_4_2 n_5_0 p
  · exact cell4 h n_4_2 n_5_1 p
  · exact cell5 h n_3_1 n_5_2 p
  · exact cell6 h n_3_1 n_4_2 n_5_3 p

private theorem cover1 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell1 h n_3_1 n_4_0 p
  · exact cell2 h n_4_1 p
  · exact cover0 h n_3_1 n_4_2 o_5 p
  · exact cell7 h n_3_1 n_4_3 p

private theorem cover2 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_5_0 : Neg r 5 0) (o_1 : Outside1 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell8 h n_1_0 n_3_2 p
  · exact cell9 h n_1_1 n_3_2 n_5_0 p
  · exact cell10 h n_1_2 n_5_0 p
  · exact cell11 h n_1_3 n_3_2 n_5_0 p

private theorem cover3 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (o_1 : Outside1 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cover2 h n_3_2 n_5_0 o_1 p
  · exact cell12 h n_3_2 n_5_1 p
  · exact cell13 h n_5_2 p
  · exact cell14 h n_3_2 n_5_3 p

private theorem cover4 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell0 h n_3_0 p
  · exact cover1 h n_3_1 o_4 o_5 p
  · exact cover3 h n_3_2 o_1 o_5 p
  · exact cell15 h n_3_3 p

private theorem cover5 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_6_3 : Neg r 6 3) (o_2 : Outside2 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell21 h n_2_0 n_4_1 n_6_3 p
  · exact cell22 h n_2_1 n_4_1 n_6_3 p
  · exact cell23 h n_2_2 n_4_1 n_6_3 p
  · exact cell24 h n_2_3 n_4_1 p

private theorem cover6 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (o_2 : Outside2 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell18 h n_4_1 n_6_0 p
  · exact cell19 h n_6_1 p
  · exact cell20 h n_4_1 n_6_2 p
  · exact cover5 h n_4_1 n_6_3 o_2 p

private theorem cover7 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell26 h n_4_2 n_5_1 n_6_0 p
  · exact cell27 h n_4_2 n_6_1 p
  · exact cell28 h n_5_1 n_6_2 p
  · exact cell29 h n_3_1 n_4_2 n_5_1 n_6_3 p

private theorem cover8 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (o_5 : Outside5 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell25 h n_3_1 n_4_2 n_5_0 p
  · exact cover7 h n_3_1 n_4_2 n_5_1 o_6 p
  · exact cell30 h n_3_1 n_5_2 p
  · exact cell31 h n_3_1 n_4_2 n_5_3 p

private theorem cover9 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell17 h n_3_1 n_4_0 p
  · exact cover6 h n_4_1 o_2 o_6 p
  · exact cover8 h n_3_1 n_4_2 o_5 o_6 p
  · exact cell32 h n_3_1 n_4_3 p

private theorem cover10 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_1 : Neg r 4 1) (o_2 : Outside2 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell35 h n_2_0 n_3_3 n_4_1 p
  · exact cell36 h n_2_1 n_3_3 p
  · exact cell37 h n_2_2 n_3_3 n_4_1 p
  · exact cell38 h n_2_3 n_3_3 n_4_1 p

private theorem cover11 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (o_2 : Outside2 r) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell34 h n_3_3 n_4_0 p
  · exact cover10 h n_3_3 n_4_1 o_2 p
  · exact cell39 h n_3_3 n_4_2 p
  · exact cell40 h n_4_3 p

private theorem cover12 {r : Register} (h : Frame r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell16 h n_3_0 p
  · exact cover9 h n_3_1 o_2 o_4 o_5 o_6 p
  · exact cell33 h n_3_2 p
  · exact cover11 h n_3_3 o_2 o_4 p

private theorem cover13 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 1) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell41 h n_0_0 p
  · exact cell42 h n_0_1 p
  · exact cell43 h n_0_2 p
  · exact cell44 h n_0_3 p

private theorem cover14 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 2) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell45 h n_9_0 p
  · exact cell46 h n_9_1 p
  · exact cell47 h n_9_2 p
  · exact cell48 h n_9_3 p

private theorem cover15 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 3) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell49 h n_0_0 p
  · exact cell50 h n_0_1 p
  · exact cell51 h n_0_2 p
  · exact cell52 h n_0_3 p

private theorem cover16 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 4) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell53 h n_9_0 p
  · exact cell54 h n_9_1 p
  · exact cell55 h n_9_2 p
  · exact cell56 h n_9_3 p

private theorem cover17 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 5) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell57 h n_0_0 p
  · exact cell58 h n_0_1 p
  · exact cell59 h n_0_2 p
  · exact cell60 h n_0_3 p

private theorem cover18 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 6) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell61 h n_9_0 p
  · exact cell62 h n_9_1 p
  · exact cell63 h n_9_2 p
  · exact cell64 h n_9_3 p

private theorem included0 {r : Register} (h : Frame r) (yes : contains r 0) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 := by
  by_contra miss
  have p := positive r h 0 yes
  exact cover4 h (outside1 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside5 h (by tauto)) p

private theorem included9 {r : Register} (h : Frame r) (yes : contains r 9) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 := by
  by_contra miss
  have p := positive r h 9 yes
  exact cover12 h (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside5 h (by tauto)) (outside6 h (by tauto)) p

private theorem included1 {r : Register} (h : Frame r) (yes : contains r 1) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 1 yes
  exact cover13 h (outside0 h (by tauto)) p

private theorem included2 {r : Register} (h : Frame r) (yes : contains r 2) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 2 yes
  exact cover14 h (outside9 h (by tauto)) p

private theorem included3 {r : Register} (h : Frame r) (yes : contains r 3) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 3 yes
  exact cover15 h (outside0 h (by tauto)) p

private theorem included4 {r : Register} (h : Frame r) (yes : contains r 4) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 4 yes
  exact cover16 h (outside9 h (by tauto)) p

private theorem included5 {r : Register} (h : Frame r) (yes : contains r 5) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 5 yes
  exact cover17 h (outside0 h (by tauto)) p

private theorem included6 {r : Register} (h : Frame r) (yes : contains r 6) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 6 yes
  exact cover18 h (outside9 h (by tauto)) p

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

end FLatticePaper.Tiles.BaseMixedThreeTwoOddOddSites
