import FLatticePaper.Tiles.CorrectedFiniteFaces
import Mathlib.Tactic.ClearExcept

/-! Both inclusions of the even alternate diagram for base family 3 and exit 1 on odd sites. -/

namespace FLatticePaper.Tiles.BaseMixedThreeOneEvenOddSites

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
  | 0, 0 => .line 12 (.sloped (r.Y+1) (3*r.d+4) (3*r.X+3))
  | 0, 1 => .line 12 (.sloped (2*r.d-r.Y+3) (3*r.d+4) (-3*r.X+15))
  | 0, 2 => .line 12 (.sloped (r.X+1) (2*r.d+3) (4*r.Y+8))
  | 0, 3 => .line 12 (.sloped (3*r.d-r.X+5) (2*r.d+3) (-4*r.Y+16))
  | 1, 0 => .line 12 (.sloped (r.Y+1) (2*r.d+2) (2*r.X+2))
  | 1, 1 => .line 12 (.sloped (r.d-r.Y+1) (2*r.d+2) (-2*r.X+6))
  | 1, 2 => .line 12 (.sloped (r.X+1) (r.d+1) (2*r.Y+4))
  | 1, 3 => .line 12 (.sloped (2*r.d-r.X+3) (r.d+1) (-2*r.Y+6))
  | 2, 0 => .line 12 (.sloped (-2*r.d+r.Y-4) (2*r.d+2) (-4*r.d+2*r.X-14))
  | 2, 1 => .line 12 (.sloped (3*r.d-r.Y+6) (2*r.d+2) (4*r.d-2*r.X+22))
  | 2, 2 => .line 12 (.sloped (-2*r.d+r.X-7) (r.d+1) (-4*r.d+2*r.Y-6))
  | 2, 3 => .line 12 (.sloped (4*r.d-r.X+11) (r.d+1) (4*r.d-2*r.Y+16))
  | 3, 0 => .line 12 (.sloped (r.Y-1) (r.d+2) (-2*r.d+r.X-1))
  | 3, 1 => .line 12 (.sloped (r.d-r.Y+4) (r.d+2) (2*r.d-r.X+5))
  | 3, 2 => .line 12 (.sloped (-2*r.d+r.X-1) (r.d+2) (2*r.Y))
  | 3, 3 => .line 12 (.sloped (3*r.d-r.X+5) (r.d+2) (-2*r.Y+8))
  | 4, 0 => .line 12 (.sloped (-r.d+r.Y-3) (r.d+2) (-3*r.d+r.X-5))
  | 4, 1 => .line 12 (.sloped (2*r.d-r.Y+6) (r.d+2) (3*r.d-r.X+9))
  | 4, 2 => .line 12 (.sloped (-3*r.d+r.X-5) (r.d+2) (-2*r.d+2*r.Y-4))
  | 4, 3 => .line 12 (.sloped (4*r.d-r.X+9) (r.d+2) (2*r.d-2*r.Y+12))
  | 5, 0 => .line 12 (.sloped (-r.d+r.Y) (r.d+2) (r.X-1))
  | 5, 1 => .line 12 (.sloped (2*r.d-r.Y+3) (r.d+2) (-r.X+5))
  | 5, 2 => .line 12 (.sloped (r.X-1) (r.d+2) (-2*r.d+2*r.Y+2))
  | 5, 3 => .line 12 (.sloped (r.d-r.X+5) (r.d+2) (2*r.d-2*r.Y+6))
  | 6, 0 => .line 12 (.sloped (-2*r.d+r.Y-2) (r.d+2) (-r.d+r.X-5))
  | 6, 1 => .line 12 (.sloped (3*r.d-r.Y+5) (r.d+2) (r.d-r.X+9))
  | 6, 2 => .line 12 (.sloped (-r.d+r.X-5) (r.d+2) (-4*r.d+2*r.Y-2))
  | 6, 3 => .line 12 (.sloped (2*r.d-r.X+9) (r.d+2) (4*r.d-2*r.Y+10))
  | 9, 0 => .line 12 (.sloped (-r.d+r.Y-1) (3*r.d+4) (-3*r.d+3*r.X-9))
  | 9, 1 => .line 12 (.sloped (3*r.d-r.Y+5) (3*r.d+4) (3*r.d-3*r.X+27))
  | 9, 2 => .line 12 (.sloped (-r.d+r.X-3) (2*r.d+3) (-4*r.d+4*r.Y))
  | 9, 3 => .line 12 (.sloped (4*r.d-r.X+9) (2*r.d+3) (4*r.d-4*r.Y+24))
  | 10, 0 => .boundary (0 ≤ (r.X-r.Y-2))
  | 10, 1 => .boundary (0 ≤ (-r.X+r.Y+2))
  | 10, 2 => .boundary (0 ≤ (-r.d+r.Y-2))
  | 10, 3 => .boundary (0 ≤ (r.d-r.Y+2))
  | 10, 4 => .boundary ((0 ≤ (r.d-r.X+r.Y+2) ∨ 0 ≤ (-r.d+r.Y-4)))
  | 10, 5 => .boundary ((0 ≤ (r.X-r.Y-3) ∨ 0 ≤ (2*r.d-r.Y+3)))
  | 11, 0 => .boundary (0 ≤ (-r.d+r.X-r.Y-3))
  | 11, 1 => .boundary (0 ≤ (r.d-r.X+r.Y+3))
  | 11, 2 => .boundary (0 ≤ (-2*r.d+r.Y-5))
  | 11, 3 => .boundary (0 ≤ (2*r.d-r.Y+5))
  | 11, 4 => .boundary ((0 ≤ (r.d-r.X+r.Y+2) ∨ 0 ≤ (-r.d+r.Y-4)))
  | 11, 5 => .boundary ((0 ≤ (r.X-r.Y-3) ∨ 0 ≤ (2*r.d-r.Y+3)))
  | 12, 0 => .boundary (0 ≤ (r.X-r.Y-4))
  | 12, 1 => .boundary (0 ≤ (r.d-r.X+r.Y+1))
  | 12, 2 => .boundary (0 ≤ (-2*r.d+r.X-6))
  | 12, 3 => .boundary (0 ≤ (2*r.d-r.X+6))
  | 12, 4 => .boundary ((0 ≤ (r.d-r.X+r.Y+2) ∨ 0 ≤ (-r.d+r.Y-4)))
  | 12, 5 => .boundary ((0 ≤ (r.X-r.Y-3) ∨ 0 ≤ (2*r.d-r.Y+3)))
  | 13, 0 => .boundary (0 ≤ (r.d+r.X-r.Y-4))
  | 13, 1 => .boundary (0 ≤ (2*r.d-r.X+r.Y+1))
  | 13, 2 => .boundary (0 ≤ (-r.d+r.Y-2))
  | 13, 3 => .boundary (0 ≤ (2*r.d-r.Y+5))
  | 13, 4 => .boundary (0 ≤ (-r.d+r.X-5))
  | 13, 5 => .boundary (0 ≤ (3*r.d-r.X+7))
  | 13, 6 => .boundary ((0 ≤ (r.d-r.X+r.Y+2) ∨ 0 ≤ (-r.d+r.Y-4)))
  | 13, 7 => .boundary ((0 ≤ (r.X-r.Y-3) ∨ 0 ≤ (2*r.d-r.Y+3)))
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
  | 10 => 6
  | 11 => 6
  | 12 => 6
  | 13 => 8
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

private theorem valid10 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 10 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid11 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 11 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid12 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 12 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid13 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 13 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem ok (r : Register) (h : Frame r) (i : Fin 14) (j : Fin 12) (k : Fin 26) :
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
  · exact valid10 r h j k
  · exact valid11 r h j k
  · exact valid12 r h j k
  · exact valid13 r h j k

private theorem positive (r : Register) (h : Frame r) (i : Fin 14) (hit : contains r i.val) : Pos r i.val := by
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

private abbrev Outside10 (r : Register) := Neg r 10 0 ∨ Neg r 10 1 ∨ Neg r 10 2 ∨ Neg r 10 3 ∨ Neg r 10 4 ∨ Neg r 10 5
private theorem outside10 {r : Register} (h : Frame r) (miss : ¬contains r 10) : Outside10 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 10 j.val := fun k =>
    Test.bounds _ false _ (ok r h 10 ⟨j.val,by have hh := j.isLt; change j.val < 6 at hh; omega⟩ k) hj
  change Fin 6 at j
  fin_cases j <;> unfold Outside10 <;> tauto

private abbrev Outside11 (r : Register) := Neg r 11 0 ∨ Neg r 11 1 ∨ Neg r 11 2 ∨ Neg r 11 3 ∨ Neg r 11 4 ∨ Neg r 11 5
private theorem outside11 {r : Register} (h : Frame r) (miss : ¬contains r 11) : Outside11 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 11 j.val := fun k =>
    Test.bounds _ false _ (ok r h 11 ⟨j.val,by have hh := j.isLt; change j.val < 6 at hh; omega⟩ k) hj
  change Fin 6 at j
  fin_cases j <;> unfold Outside11 <;> tauto

private abbrev Outside12 (r : Register) := Neg r 12 0 ∨ Neg r 12 1 ∨ Neg r 12 2 ∨ Neg r 12 3 ∨ Neg r 12 4 ∨ Neg r 12 5
private theorem outside12 {r : Register} (h : Frame r) (miss : ¬contains r 12) : Outside12 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 12 j.val := fun k =>
    Test.bounds _ false _ (ok r h 12 ⟨j.val,by have hh := j.isLt; change j.val < 6 at hh; omega⟩ k) hj
  change Fin 6 at j
  fin_cases j <;> unfold Outside12 <;> tauto

private abbrev Outside13 (r : Register) := Neg r 13 0 ∨ Neg r 13 1 ∨ Neg r 13 2 ∨ Neg r 13 3 ∨ Neg r 13 4 ∨ Neg r 13 5 ∨ Neg r 13 6 ∨ Neg r 13 7
private theorem outside13 {r : Register} (h : Frame r) (miss : ¬contains r 13) : Outside13 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 13 j.val := fun k =>
    Test.bounds _ false _ (ok r h 13 ⟨j.val,by have hh := j.isLt; change j.val < 8 at hh; omega⟩ k) hj
  change Fin 8 at j
  fin_cases j <;> unfold Outside13 <;> tauto

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [test,Test.bound,fact] at x; exact x))

private theorem fact0 {r : Register} (b0 : Frame r) :
    4 ≤ r.d := by
  normalize_fact b0.f0

private theorem fact1 {r : Register} (b0 : Frame r) :
    r.d % 2 = 0 := by
  normalize_fact b0.f1

private theorem fact2 {r : Register} (b0 : Frame r) :
    r.X % 2 = 1 := by
  normalize_fact b0.f2

private theorem fact3 {r : Register} (b0 : Neg r 3 0) :
    r.Y ≤ 13 := by
  normalize_fact b0 0

private theorem fact4 {r : Register} (b0 : Neg r 3 0) :
    r.Y - 1 < -1 ∨ -2 < -(2 * r.d) + r.X - 1 + r.d := by
  normalize_fact b0 12

private theorem fact5 {r : Register} (b0 : Neg r 3 0) :
    r.Y < 1 ∨ 2 * r.d + 1 < r.X := by
  normalize_fact b0 13

private theorem fact6 {r : Register} (b0 : Neg r 3 0) :
    r.Y - 1 < 1 ∨ r.d + 2 < -(2 * r.d) + r.X - 1 := by
  normalize_fact b0 14

private theorem fact7 {r : Register} (b0 : Neg r 3 0) :
    r.Y - 1 < 2 ∨ 2 * (r.d + 2) < -(2 * r.d) + r.X - 1 := by
  normalize_fact b0 15

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + 1 ∨ 3 * r.X + 3 ≤ -(3 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + 1 ∨ 3 * r.X + 3 + 3 * r.d ≤ -4 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + 1 ∨ 3 * r.X + 3 ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    0 < r.Y ∨ 3 * r.X + 3 ≤ 3 * r.d + 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    2 < r.Y + 1 ∨ 3 * r.X + 3 ≤ 2 * (3 * r.d + 4) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    3 < r.Y + 1 ∨ 3 * r.X + 3 ≤ 3 * (3 * r.d + 4) := by
  normalize_fact b0 ⟨0,by decide⟩ 16

private theorem fact14 {r : Register} (b0 : Pos r 0) :
    -12 ≤ r.X + 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact15 {r : Register} (b0 : Pos r 0) :
    -2 < r.X + 1 ∨ 4 * r.Y + 8 ≤ -(2 * (2 * r.d + 3)) := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact16 {r : Register} (b0 : Pos r 0) :
    0 < r.X + 1 ∨ 4 * r.Y + 8 ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact17 {r : Register} (b0 : Pos r 0) :
    -4 < 3 * r.d - r.X + 5 ∨ 16 + 4 * (2 * r.d + 3) ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact18 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 4 ≤ 12 := by
  normalize_fact b0 0

private theorem fact19 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 4 < 0 ∨ 0 < 2 * r.d - r.X + 5 := by
  normalize_fact b0 13

private theorem fact20 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 4 < 3 ∨ 3 * (r.d + 2) < 2 * r.d - r.X + 5 := by
  normalize_fact b0 16

private theorem fact21 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y - 3 < -1 ∨ -2 < -(3 * r.d) + r.X - 5 + r.d := by
  normalize_fact b0 12

private theorem fact22 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y - 3 < 1 ∨ r.d + 2 < -(3 * r.d) + r.X - 5 := by
  normalize_fact b0 14

private theorem fact23 {r : Register} (b0 : Pos r 0) :
    -8 < 2 * r.d - r.Y + 3 ∨ 15 + 8 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact24 {r : Register} (b0 : Pos r 0) :
    -12 ≤ 3 * r.d - r.X + 5 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    -6 < 3 * r.d - r.X + 5 ∨ 16 + 6 * (2 * r.d + 3) ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 7

private theorem fact26 {r : Register} (b0 : Neg r 2 0) :
    -(2 * r.d) + r.Y - 4 < -1 ∨ -2 < -(4 * r.d) + 2 * r.X - 14 + 2 * r.d := by
  normalize_fact b0 12

private theorem fact27 {r : Register} (b0 : Neg r 2 0) :
    r.Y < 2 * r.d + 4 ∨ 4 * r.d + 14 < 2 * r.X := by
  normalize_fact b0 13

private theorem fact28 {r : Register} (b0 : Neg r 2 0) :
    -(2 * r.d) + r.Y - 4 < 2 ∨ 2 * (2 * r.d + 2) < -(4 * r.d) + 2 * r.X - 14 := by
  normalize_fact b0 15

private theorem fact29 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 6 ≤ 12 := by
  normalize_fact b0 0

private theorem fact30 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 6 < 1 ∨ r.d + 2 < 3 * r.d - r.X + 9 := by
  normalize_fact b0 14

private theorem fact31 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 6 < 2 ∨ 2 * (r.d + 2) < 3 * r.d - r.X + 9 := by
  normalize_fact b0 15

private theorem fact32 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 6 < 4 ∨ 4 * (r.d + 2) < 3 * r.d - r.X + 9 := by
  normalize_fact b0 17

private theorem fact33 {r : Register} (b0 : Pos r 0) :
    -9 < 2 * r.d - r.Y + 3 ∨ 15 + 9 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact34 {r : Register} (b0 : Neg r 4 2) :
    -(3 * r.d) + r.X - 5 < 3 ∨ 3 * (r.d + 2) < -(2 * r.d) + 2 * r.Y - 4 := by
  normalize_fact b0 16

private theorem fact35 {r : Register} (b0 : Neg r 5 0) :
    r.Y < r.d + 2 ∨ 2 * (r.d + 2) < r.X - 1 := by
  normalize_fact b0 15

private theorem fact36 {r : Register} (b0 : Neg r 5 0) :
    r.Y < r.d + 3 ∨ 3 * (r.d + 2) < r.X - 1 := by
  normalize_fact b0 16

private theorem fact37 {r : Register} (b0 : Pos r 0) :
    -5 < 2 * r.d - r.Y + 3 ∨ 15 + 5 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact38 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 3 ≤ 12 := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 3 < -2 ∨ r.X < 5 + 2 * (r.d + 2) := by
  normalize_fact b0 11

private theorem fact40 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 3 < -1 ∨ r.X + (-2 + -r.d) < 5 := by
  normalize_fact b0 12

private theorem fact41 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 3 < 1 ∨ r.X + (r.d + 2) < 5 := by
  normalize_fact b0 14

private theorem fact42 {r : Register} (b0 : Neg r 5 2) :
    r.X ≤ 13 := by
  normalize_fact b0 0

private theorem fact43 {r : Register} (b0 : Neg r 5 2) :
    r.X - 1 < 2 ∨ 2 * (r.d + 2) < -(2 * r.d) + 2 * r.Y + 2 := by
  normalize_fact b0 15

private theorem fact44 {r : Register} (b0 : Neg r 5 2) :
    r.X - 1 < 3 ∨ 3 * (r.d + 2) < -(2 * r.d) + 2 * r.Y + 2 := by
  normalize_fact b0 16

private theorem fact45 {r : Register} (b0 : Pos r 0) :
    2 < r.X + 1 ∨ 4 * r.Y + 8 ≤ 2 * (2 * r.d + 3) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    4 < r.X + 1 ∨ 4 * r.Y + 8 ≤ 4 * (2 * r.d + 3) := by
  normalize_fact b0 ⟨2,by decide⟩ 17

private theorem fact47 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 4 < 2 ∨ 2 * (r.d + 2) < 2 * r.d - r.X + 5 := by
  normalize_fact b0 15

private theorem fact48 {r : Register} (b0 : Neg r 5 3) :
    r.d - r.X + 5 ≤ 12 := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : Neg r 5 3) :
    r.d - r.X + 5 < -1 ∨ -2 < 2 * r.d - 2 * r.Y + 6 + r.d := by
  normalize_fact b0 12

private theorem fact50 {r : Register} (b0 : Neg r 5 3) :
    r.d - r.X + 5 < 0 ∨ 0 < 2 * r.d - 2 * r.Y + 6 := by
  normalize_fact b0 13

private theorem fact51 {r : Register} (b0 : Neg r 13 0) :
    r.d + r.X - r.Y < 4 := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Pos r 0) :
    -10 < 2 * r.d - r.Y + 3 ∨ 15 + 10 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact53 {r : Register} (b0 : Pos r 0) :
    -3 < 2 * r.d - r.Y + 3 ∨ 15 + 3 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact54 {r : Register} (b0 : Pos r 0) :
    -2 < 2 * r.d - r.Y + 3 ∨ 15 + 2 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact55 {r : Register} (b0 : Neg r 13 1) :
    2 * r.d - r.X + r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact56 {r : Register} (b0 : Pos r 0) :
    -2 < 3 * r.d - r.X + 5 ∨ 16 + 2 * (2 * r.d + 3) ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact57 {r : Register} (b0 : Neg r 13 2) :
    r.Y < r.d + 2 := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Neg r 13 3) :
    2 * r.d - r.Y + 5 < 0 := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Neg r 13 4) :
    r.X < r.d + 5 := by
  normalize_fact b0 0

private theorem fact60 {r : Register} (b0 : Neg r 13 5) :
    3 * r.d - r.X + 7 < 0 := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 4 < 1 ∨ r.d + 2 < 2 * r.d - r.X + 5 := by
  normalize_fact b0 14

private theorem fact62 {r : Register} (b0 : Neg r 13 6) :
    r.d - r.X + r.Y + 2 < 0 ∧ r.Y < r.d + 4 := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Neg r 13 6) :
    r.d - r.X + r.Y + 2 < 0 ∧ r.Y < r.d + 4 := by
  normalize_fact b0 1

private theorem fact64 {r : Register} (b0 : Neg r 13 7) :
    r.X - r.Y < 3 ∧ 2 * r.d - r.Y + 3 < 0 := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Neg r 13 7) :
    r.X - r.Y < 3 ∧ 2 * r.d - r.Y + 3 < 0 := by
  normalize_fact b0 1

private theorem fact66 {r : Register} (b0 : Pos r 0) :
    -4 < 2 * r.d - r.Y + 3 ∨ 15 + 4 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact67 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 9 ≤ 12 := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 9 < 1 ∨ r.d + 2 < 2 * r.d - 2 * r.Y + 12 := by
  normalize_fact b0 14

private theorem fact69 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Neg r 1 0) :
    r.Y < 0 ∨ r.d < r.X := by
  normalize_fact b0 14

private theorem fact71 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 1 < 2 ∨ 2 * (2 * r.d + 2) < 2 * r.X + 2 := by
  normalize_fact b0 15

private theorem fact72 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 1 < 3 ∨ 3 * (2 * r.d + 2) < 2 * r.X + 2 := by
  normalize_fact b0 16

private theorem fact73 {r : Register} (b0 : Neg r 3 2) :
    -(2 * r.d) + r.X - 1 < 4 ∨ 4 * (r.d + 2) < 2 * r.Y := by
  normalize_fact b0 17

private theorem fact74 {r : Register} (b0 : Neg r 1 1) :
    r.d - r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : Neg r 1 1) :
    r.d - r.Y + 1 < -1 ∨ 2 * r.X + (-2 + -(2 * r.d)) < 6 := by
  normalize_fact b0 12

private theorem fact76 {r : Register} (b0 : Neg r 1 1) :
    r.d < r.Y ∨ 2 * r.X + (2 * r.d + 2) < 6 := by
  normalize_fact b0 14

private theorem fact77 {r : Register} (b0 : Neg r 2 0) :
    -(2 * r.d) + r.Y - 4 < 1 ∨ 2 * r.d + 2 < -(4 * r.d) + 2 * r.X - 14 := by
  normalize_fact b0 14

private theorem fact78 {r : Register} (b0 : Neg r 3 2) :
    r.X ≤ 2 * r.d + 13 := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Neg r 5 0) :
    r.Y < r.d + 1 ∨ r.d + 2 < r.X - 1 := by
  normalize_fact b0 14

private theorem fact80 {r : Register} (b0 : Neg r 5 3) :
    r.d - r.X + 5 < 1 ∨ r.d + 2 < 2 * r.d - 2 * r.Y + 6 := by
  normalize_fact b0 14

private theorem fact81 {r : Register} (b0 : Neg r 3 2) :
    -(2 * r.d) + r.X - 1 < 3 ∨ 3 * (r.d + 2) < 2 * r.Y := by
  normalize_fact b0 16

private theorem fact82 {r : Register} (b0 : Pos r 0) :
    -5 < r.Y + 1 ∨ 3 * r.X + 3 ≤ -(5 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨0,by decide⟩ 8

private theorem fact83 {r : Register} (b0 : Pos r 0) :
    -6 < r.Y + 1 ∨ 3 * r.X + 3 ≤ -(6 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨0,by decide⟩ 7

private theorem fact84 {r : Register} (b0 : Neg r 1 2) :
    r.X + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact85 {r : Register} (b0 : Neg r 1 2) :
    r.X + 1 < 0 ∨ 0 < 2 * r.Y + 4 := by
  normalize_fact b0 13

private theorem fact86 {r : Register} (b0 : Neg r 1 2) :
    r.X + 1 < 2 ∨ 2 * (r.d + 1) < 2 * r.Y + 4 := by
  normalize_fact b0 15

private theorem fact87 {r : Register} (b0 : Neg r 1 2) :
    r.X + 1 < 3 ∨ 3 * (r.d + 1) < 2 * r.Y + 4 := by
  normalize_fact b0 16

private theorem fact88 {r : Register} (b0 : Neg r 1 2) :
    r.X + 1 < 6 ∨ 6 * (r.d + 1) < 2 * r.Y + 4 := by
  normalize_fact b0 19

private theorem fact89 {r : Register} (b0 : Neg r 5 0) :
    r.Y < r.d ∨ 1 < r.X := by
  normalize_fact b0 13

private theorem fact90 {r : Register} (b0 : Pos r 0) :
    0 < 2 * r.d - r.Y + 3 ∨ 15 ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact91 {r : Register} (b0 : Neg r 1 3) :
    2 * r.d - r.X + 3 ≤ 12 := by
  normalize_fact b0 0

private theorem fact92 {r : Register} (b0 : Neg r 1 3) :
    2 * r.d - r.X + 3 < 0 ∨ 2 * r.Y < 6 := by
  normalize_fact b0 13

private theorem fact93 {r : Register} (b0 : Neg r 1 3) :
    2 * r.d - r.X + 3 < 2 ∨ 2 * r.Y + 2 * (r.d + 1) < 6 := by
  normalize_fact b0 15

private theorem fact94 {r : Register} (b0 : Neg r 3 2) :
    -(2 * r.d) + r.X - 1 < 1 ∨ r.d + 2 < 2 * r.Y := by
  normalize_fact b0 14

private theorem fact95 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 5 ≤ 12 := by
  normalize_fact b0 0

private theorem fact96 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 5 < -2 ∨ 2 * r.Y < 8 + 2 * (r.d + 2) := by
  normalize_fact b0 11

private theorem fact97 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 5 < 0 ∨ 2 * r.Y < 8 := by
  normalize_fact b0 13

private theorem fact98 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 5 < 1 ∨ 2 * r.Y + (r.d + 2) < 8 := by
  normalize_fact b0 14

private theorem fact99 {r : Register} (b0 : Pos r 0) :
    0 < 3 * r.d - r.X + 5 ∨ 16 ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 13

private theorem fact100 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 6 ≤ 12 := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 6 < 3 ∨ 3 * (2 * r.d + 2) < 4 * r.d - 2 * r.X + 22 := by
  normalize_fact b0 16

private theorem fact102 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 6 < 4 ∨ 4 * (2 * r.d + 2) < 4 * r.d - 2 * r.X + 22 := by
  normalize_fact b0 17

private theorem fact103 {r : Register} (b0 : Neg r 2 2) :
    -(2 * r.d) + r.X - 7 < 1 ∨ r.d + 1 < -(4 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 14

private theorem fact104 {r : Register} (b0 : Neg r 2 2) :
    -(2 * r.d) + r.X - 7 < -2 ∨ 6 < 2 * (r.d + 1) + (-(4 * r.d) + 2 * r.Y) := by
  normalize_fact b0 11

private theorem fact105 {r : Register} (b0 : Neg r 2 2) :
    -(2 * r.d) + r.X - 7 < 2 ∨ 2 * (r.d + 1) < -(4 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 15

private theorem fact106 {r : Register} (b0 : Neg r 5 0) :
    r.Y ≤ r.d + 12 := by
  normalize_fact b0 0

private theorem fact107 {r : Register} (b0 : Neg r 2 2) :
    r.X ≤ 2 * r.d + 19 := by
  normalize_fact b0 0

private theorem fact108 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 3 < 0 ∨ r.X < 5 := by
  normalize_fact b0 13

private theorem fact109 {r : Register} (b0 : Pos r 0) :
    -1 < 2 * r.d - r.Y + 3 ∨ -(3 * r.X) + 15 + 3 * r.d ≤ -4 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact110 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 2 < 1 ∨ r.d + 2 < -r.d + r.X - 5 := by
  normalize_fact b0 14

private theorem fact111 {r : Register} (b0 : Neg r 2 2) :
    -(2 * r.d) + r.X - 7 < -1 ∨ -1 < -(4 * r.d) + 2 * r.Y - 6 + r.d := by
  normalize_fact b0 12

private theorem fact112 {r : Register} (b0 : Neg r 6 0) :
    r.Y ≤ 2 * r.d + 14 := by
  normalize_fact b0 0

private theorem fact113 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 5 ≤ 12 := by
  normalize_fact b0 0

private theorem fact114 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 5 < 1 ∨ r.d + 2 < r.d - r.X + 9 := by
  normalize_fact b0 14

private theorem fact115 {r : Register} (b0 : Neg r 6 2) :
    r.X ≤ r.d + 17 := by
  normalize_fact b0 0

private theorem fact116 {r : Register} (b0 : Neg r 6 2) :
    -r.d + r.X - 5 < 2 ∨ 2 * (r.d + 2) < -(4 * r.d) + 2 * r.Y - 2 := by
  normalize_fact b0 15

private theorem fact117 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 9 ≤ 12 := by
  normalize_fact b0 0

private theorem fact118 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 9 < 2 ∨ 2 * (r.d + 2) < 4 * r.d - 2 * r.Y + 10 := by
  normalize_fact b0 15

private theorem fact119 {r : Register} (b0 : Neg r 3 2) :
    -(2 * r.d) + r.X - 1 < 5 ∨ 5 * (r.d + 2) < 2 * r.Y := by
  normalize_fact b0 18

private theorem fact120 {r : Register} (b0 : Neg r 6 0) :
    r.Y < 2 * r.d + 2 ∨ r.d + 5 < r.X := by
  normalize_fact b0 13

private theorem fact121 {r : Register} (b0 : Neg r 3 2) :
    -(2 * r.d) + r.X - 1 < 2 ∨ r.d + 2 < r.Y := by
  normalize_fact b0 15

private theorem fact122 {r : Register} (b0 : Neg r 6 2) :
    r.X < r.d + 5 ∨ 4 * r.d + 2 < 2 * r.Y := by
  normalize_fact b0 13

private theorem fact123 {r : Register} (b0 : Neg r 1 1) :
    r.d - r.Y + 1 < 0 ∨ 2 * r.X < 6 := by
  normalize_fact b0 13

private theorem fact124 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 9 < 3 ∨ 3 * (r.d + 2) < 4 * r.d - 2 * r.Y + 10 := by
  normalize_fact b0 16

private theorem fact125 {r : Register} (b0 : Neg r 1 3) :
    2 * r.d - r.X + 3 < -4 ∨ 2 * r.Y < 6 + 4 * (r.d + 1) := by
  normalize_fact b0 9

private theorem fact126 {r : Register} (b0 : Neg r 1 3) :
    2 * r.d - r.X + 3 < -2 ∨ 2 * r.Y < 6 + 2 * (r.d + 1) := by
  normalize_fact b0 11

private theorem fact127 {r : Register} (b0 : Neg r 1 3) :
    2 * r.d - r.X + 3 < -1 ∨ 2 * r.Y + (-1 + -r.d) < 6 := by
  normalize_fact b0 12

private theorem fact128 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 11 ≤ 12 := by
  normalize_fact b0 0

private theorem fact129 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 11 < 6 ∨ 6 * (r.d + 1) < 4 * r.d - 2 * r.Y + 16 := by
  normalize_fact b0 19

private theorem fact130 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 1 < 4 ∨ 4 * (2 * r.d + 2) < 2 * r.X + 2 := by
  normalize_fact b0 17

private theorem fact131 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 1 < 6 ∨ 6 * (2 * r.d + 2) < 2 * r.X + 2 := by
  normalize_fact b0 19

private theorem fact132 {r : Register} (b0 : Pos r 9) :
    1 < 3 + (-r.d + r.Y) ∨ 3 * (3 * r.d + 4) + (-(3 * r.d) + 3 * r.X) ≤ 9 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact133 {r : Register} (b0 : Pos r 9) :
    r.d < r.Y ∨ -(3 * r.d) + 3 * r.X - 9 + 3 * r.d ≤ -4 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact134 {r : Register} (b0 : Pos r 9) :
    3 ≤ -r.d + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact135 {r : Register} (b0 : Pos r 9) :
    -2 < 4 * r.d - r.X + 9 ∨ 4 * r.d - 4 * r.Y + 24 ≤ -(2 * (2 * r.d + 3)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact136 {r : Register} (b0 : Neg r 1 1) :
    r.d - r.Y + 1 < -3 ∨ 2 * r.X < 6 + 3 * (2 * r.d + 2) := by
  normalize_fact b0 10

private theorem fact137 {r : Register} (b0 : Neg r 1 1) :
    r.d - r.Y + 1 < -2 ∨ 2 * r.X < 6 + 2 * (2 * r.d + 2) := by
  normalize_fact b0 11

private theorem fact138 {r : Register} (b0 : Neg r 4 0) :
    r.Y ≤ r.d + 15 := by
  normalize_fact b0 0

private theorem fact139 {r : Register} (b0 : Neg r 4 0) :
    r.Y < r.d + 3 ∨ 3 * r.d + 5 < r.X := by
  normalize_fact b0 13

private theorem fact140 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y - 3 < 2 ∨ 2 * (r.d + 2) < -(3 * r.d) + r.X - 5 := by
  normalize_fact b0 15

private theorem fact141 {r : Register} (b0 : Pos r 9) :
    3 < 2 + (-r.d + r.X) ∨ 4 * r.Y + 2 * (2 * r.d + 3) ≤ 4 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact142 {r : Register} (b0 : Pos r 9) :
    -4 < 4 * r.d - r.X + 9 ∨ 4 * r.d - 4 * r.Y + 24 ≤ -(4 * (2 * r.d + 3)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact143 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 6 < 0 ∨ 0 < 3 * r.d - r.X + 9 := by
  normalize_fact b0 13

private theorem fact144 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 6 < 3 ∨ 3 * (r.d + 2) < 3 * r.d - r.X + 9 := by
  normalize_fact b0 16

private theorem fact145 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 2 < 2 ∨ 2 * (r.d + 2) < -r.d + r.X - 5 := by
  normalize_fact b0 15

private theorem fact146 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 2 < 4 ∨ 4 * (r.d + 2) < -r.d + r.X - 5 := by
  normalize_fact b0 17

private theorem fact147 {r : Register} (b0 : Pos r 9) :
    -6 < 4 * r.d - r.X + 9 ∨ 4 * r.d - 4 * r.Y + 24 ≤ -(6 * (2 * r.d + 3)) := by
  normalize_fact b0 ⟨3,by decide⟩ 7

private theorem fact148 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 5 < -2 ∨ -(2 * (r.d + 2)) < r.d - r.X + 9 := by
  normalize_fact b0 11

private theorem fact149 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 5 < -1 ∨ -2 < r.d - r.X + 9 + r.d := by
  normalize_fact b0 12

private theorem fact150 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 5 < 0 ∨ 0 < r.d - r.X + 9 := by
  normalize_fact b0 13

private theorem fact151 {r : Register} (b0 : Pos r 9) :
    -9 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - 3 * r.X + 27 ≤ -(9 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact152 {r : Register} (b0 : Pos r 9) :
    -4 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - 3 * r.X + 27 ≤ -(4 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact153 {r : Register} (b0 : Pos r 9) :
    -3 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - 3 * r.X + 27 ≤ -(3 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact154 {r : Register} (b0 : Pos r 9) :
    -2 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - 3 * r.X + 27 ≤ -(2 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact155 {r : Register} (b0 : Pos r 9) :
    -1 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - 3 * r.X + 27 + 3 * r.d ≤ -4 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact156 {r : Register} (b0 : Pos r 9) :
    0 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - 3 * r.X + 27 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact157 {r : Register} (b0 : Pos r 9) :
    r.d + 3 < r.X ∨ r.Y ≤ r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact158 {r : Register} (b0 : Pos r 9) :
    -12 ≤ 4 * r.d - r.X + 9 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact159 {r : Register} (b0 : Neg r 6 2) :
    -r.d + r.X - 5 < 3 ∨ 3 * (r.d + 2) < -(4 * r.d) + 2 * r.Y - 2 := by
  normalize_fact b0 16

private theorem fact160 {r : Register} (b0 : Pos r 9) :
    2 < -r.d + r.X - 3 ∨ 4 * r.Y ≤ 4 * r.d + 2 * (2 * r.d + 3) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact161 {r : Register} (b0 : Pos r 9) :
    4 < -r.d + r.X - 3 ∨ 4 * r.Y ≤ 4 * r.d + 4 * (2 * r.d + 3) := by
  normalize_fact b0 ⟨2,by decide⟩ 17

private theorem fact162 {r : Register} (b0 : Neg r 2 0) :
    r.Y ≤ 2 * r.d + 16 := by
  normalize_fact b0 0

private theorem fact163 {r : Register} (b0 : Neg r 2 0) :
    -(2 * r.d) + r.Y - 4 < 3 ∨ 3 * (2 * r.d + 2) < -(4 * r.d) + 2 * r.X - 14 := by
  normalize_fact b0 16

private theorem fact164 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 6 < -1 ∨ -2 < 4 * r.d - 2 * r.X + 22 + 2 * r.d := by
  normalize_fact b0 12

private theorem fact165 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 6 < 0 ∨ 0 < 4 * r.d - 2 * r.X + 22 := by
  normalize_fact b0 13

private theorem fact166 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 9 < 0 ∨ 0 < 4 * r.d - 2 * r.Y + 10 := by
  normalize_fact b0 13

private theorem fact167 {r : Register} (b0 : Pos r 9) :
    -5 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - 3 * r.X + 27 ≤ -(5 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact168 {r : Register} (b0 : Neg r 2 2) :
    -(2 * r.d) + r.X - 7 < 4 ∨ 4 * (r.d + 1) < -(4 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 17

private theorem fact169 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 11 < -2 ∨ -(2 * (r.d + 1)) < 4 * r.d - 2 * r.Y + 16 := by
  normalize_fact b0 11

private theorem fact170 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 11 < 0 ∨ 0 < 4 * r.d - 2 * r.Y + 16 := by
  normalize_fact b0 13

private theorem fact171 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 11 < 1 ∨ r.d + 1 < 4 * r.d - 2 * r.Y + 16 := by
  normalize_fact b0 14

private theorem fact172 {r : Register} (b0 : Neg r 4 2) :
    -(3 * r.d) + r.X - 5 < 4 ∨ 4 * (r.d + 2) < -(2 * r.d) + 2 * r.Y - 4 := by
  normalize_fact b0 17

private theorem fact173 {r : Register} (b0 : Neg r 4 2) :
    r.X ≤ 3 * r.d + 17 := by
  normalize_fact b0 0

private theorem fact174 {r : Register} (b0 : Neg r 4 2) :
    -(3 * r.d) + r.X - 5 < 5 ∨ 5 * (r.d + 2) < -(2 * r.d) + 2 * r.Y - 4 := by
  normalize_fact b0 18

private theorem fact175 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 9 < 1 ∨ r.d + 2 < 4 * r.d - 2 * r.Y + 10 := by
  normalize_fact b0 14

private theorem fact176 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 6 < 1 ∨ 2 * r.d + 2 < 4 * r.d - 2 * r.X + 22 := by
  normalize_fact b0 14

private theorem fact177 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 9 < -1 ∨ -2 < 4 * r.d - 2 * r.Y + 10 + r.d := by
  normalize_fact b0 12

private theorem fact178 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 11 < 2 ∨ 2 * (r.d + 1) < 4 * r.d - 2 * r.Y + 16 := by
  normalize_fact b0 15

private theorem fact179 {r : Register} (b0 : Neg r 5 2) :
    r.X - 1 < 5 ∨ 5 * (r.d + 2) < -(2 * r.d) + 2 * r.Y + 2 := by
  normalize_fact b0 18

private theorem fact180 {r : Register} (b0 : Pos r 9) :
    1 < 7 + (-r.d + r.Y) ∨ 7 * (3 * r.d + 4) + (-(3 * r.d) + 3 * r.X) ≤ 9 := by
  normalize_fact b0 ⟨0,by decide⟩ 6

private theorem fact181 {r : Register} (b0 : Neg r 4 2) :
    -(3 * r.d) + r.X - 5 < 2 ∨ 2 * (r.d + 2) < -(2 * r.d) + 2 * r.Y - 4 := by
  normalize_fact b0 15

private theorem fact182 {r : Register} (b0 : Pos r 9) :
    r.d + 1 < r.Y ∨ 3 * r.X ≤ 3 * r.d + 9 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact183 {r : Register} (b0 : Pos r 9) :
    1 < -r.d + r.Y - 1 ∨ 3 * r.X ≤ 3 * r.d + (3 * r.d + 4 + 9) := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact184 {r : Register} (b0 : Pos r 9) :
    1 < 2 + (-r.d + r.Y) ∨ 2 * (3 * r.d + 4) + (-(3 * r.d) + 3 * r.X) ≤ 9 := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact185 {r : Register} (b0 : Pos r 9) :
    1 < 8 + (-r.d + r.Y) ∨ 8 * (3 * r.d + 4) + (-(3 * r.d) + 3 * r.X) ≤ 9 := by
  normalize_fact b0 ⟨0,by decide⟩ 5

private theorem fact186 {r : Register} (b0 : Pos r 9) :
    1 < 4 + (-r.d + r.Y) ∨ 4 * (3 * r.d + 4) + (-(3 * r.d) + 3 * r.X) ≤ 9 := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact187 {r : Register} (b0 : Neg r 5 3) :
    r.d - r.X + 5 < -2 ∨ -(2 * (r.d + 2)) < 2 * r.d - 2 * r.Y + 6 := by
  normalize_fact b0 11

private theorem fact188 {r : Register} (b0 : Neg r 2 3) :
    4 * r.d - r.X + 11 < 3 ∨ 3 * (r.d + 1) < 4 * r.d - 2 * r.Y + 16 := by
  normalize_fact b0 16

private theorem fact189 {r : Register} (b0 : Neg r 3 2) :
    -(2 * r.d) + r.X - 1 < 6 ∨ 6 * (r.d + 2) < 2 * r.Y := by
  normalize_fact b0 19

private theorem fact190 {r : Register} (b0 : Pos r 9) :
    1 ≤ -r.d + r.Y + 12 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact191 {r : Register} (b0 : Pos r 9) :
    1 < 5 + (-r.d + r.Y) ∨ 5 * (3 * r.d + 4) + (-(3 * r.d) + 3 * r.X) ≤ 9 := by
  normalize_fact b0 ⟨0,by decide⟩ 8

private theorem fact192 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 5 < -4 ∨ 2 * r.Y < 8 + 4 * (r.d + 2) := by
  normalize_fact b0 9

private theorem fact193 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 5 < -3 ∨ 2 * r.Y < 8 + 3 * (r.d + 2) := by
  normalize_fact b0 10

private theorem fact194 {r : Register} (b0 : Neg r 3 3) :
    3 * r.d - r.X + 5 < -1 ∨ 2 * r.Y + (-2 + -r.d) < 8 := by
  normalize_fact b0 12

private theorem fact195 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 9 < -2 ∨ -(2 * (r.d + 2)) < 2 * r.d - 2 * r.Y + 12 := by
  normalize_fact b0 11

private theorem fact196 {r : Register} (b0 : Neg r 4 3) :
    4 * r.d - r.X + 9 < 0 ∨ 0 < 2 * r.d - 2 * r.Y + 12 := by
  normalize_fact b0 13

private theorem fact197 {r : Register} (b0 : Pos r 9) :
    0 < 4 * r.d - r.X + 9 ∨ 4 * r.d - 4 * r.Y + 24 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 13

private theorem fact198 {r : Register} (b0 : Neg r 1 2) :
    r.X + 1 < 7 ∨ 7 * (r.d + 1) < 2 * r.Y + 4 := by
  normalize_fact b0 20

private theorem fact199 {r : Register} (b0 : Neg r 3 0) :
    r.Y - 1 < 3 ∨ 3 * (r.d + 2) < -(2 * r.d) + r.X - 1 := by
  normalize_fact b0 16

private theorem fact200 {r : Register} (b0 : Neg r 1 3) :
    2 * r.d - r.X + 3 < -3 ∨ 2 * r.Y < 6 + 3 * (r.d + 1) := by
  normalize_fact b0 10

private theorem fact201 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 4 < -2 ∨ -(2 * (r.d + 2)) < 2 * r.d - r.X + 5 := by
  normalize_fact b0 11

private theorem fact202 {r : Register} (b0 : Neg r 1 3) :
    2 * r.d - r.X + 3 < -5 ∨ 2 * r.Y < 6 + 5 * (r.d + 1) := by
  normalize_fact b0 8

private theorem fact203 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 6 < 2 ∨ 2 * (2 * r.d + 2) < 4 * r.d - 2 * r.X + 22 := by
  normalize_fact b0 15

private theorem fact204 {r : Register} (b0 : Pos r 9) :
    -10 < 3 * r.d - r.Y + 5 ∨ 3 * r.d - 3 * r.X + 27 ≤ -(10 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact205 {r : Register} (b0 : Neg r 2 2) :
    r.X < 2 * r.d + 7 ∨ 4 * r.d + 6 < 2 * r.Y := by
  normalize_fact b0 13

private theorem fact206 {r : Register} (b0 : Pos r 9) :
    2 < -r.d + r.Y - 1 ∨ 3 * r.X ≤ 3 * r.d + (2 * (3 * r.d + 4) + 9) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact207 {r : Register} (b0 : Pos r 9) :
    3 < -r.d + r.Y - 1 ∨ 3 * r.X ≤ 3 * r.d + (3 * (3 * r.d + 4) + 9) := by
  normalize_fact b0 ⟨0,by decide⟩ 16

private theorem fact208 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact209 {r : Register} (b0 : Neg r 0 0) :
    r.Y < 0 ∨ 3 * r.d + 4 < 3 * r.X + 3 := by
  normalize_fact b0 14

private theorem fact210 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 < 2 ∨ 2 * (3 * r.d + 4) < 3 * r.X + 3 := by
  normalize_fact b0 15

private theorem fact211 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 < 3 ∨ 3 * (3 * r.d + 4) < 3 * r.X + 3 := by
  normalize_fact b0 16

private theorem fact212 {r : Register} (b0 : Pos r 1) :
    -3 < r.Y + 1 ∨ 2 * r.X + 2 ≤ -(3 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact213 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y + 1 ∨ 2 * r.X + 2 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact214 {r : Register} (b0 : Pos r 1) :
    0 < r.Y + 1 ∨ 2 * r.X + 2 ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact215 {r : Register} (b0 : Pos r 1) :
    0 < r.Y ∨ r.X ≤ r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact216 {r : Register} (b0 : Pos r 1) :
    2 < r.Y + 1 ∨ 2 * r.X + 2 ≤ 2 * (2 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact217 {r : Register} (b0 : Pos r 1) :
    -12 ≤ r.X + 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact218 {r : Register} (b0 : Pos r 1) :
    -2 < r.X + 1 ∨ 2 * r.Y + 4 ≤ -(2 * (r.d + 1)) := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact219 {r : Register} (b0 : Pos r 1) :
    0 < r.X + 1 ∨ 2 * r.Y + 4 ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact220 {r : Register} (b0 : Pos r 1) :
    -4 < 2 * r.d - r.X + 3 ∨ 6 + 4 * (r.d + 1) ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact221 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 3 ≤ 12 := by
  normalize_fact b0 0

private theorem fact222 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 3 < 1 ∨ 3 * r.X + (3 * r.d + 4) < 15 := by
  normalize_fact b0 14

private theorem fact223 {r : Register} (b0 : Pos r 1) :
    -6 < r.d - r.Y + 1 ∨ 6 + 6 * (2 * r.d + 2) ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 7

private theorem fact224 {r : Register} (b0 : Pos r 1) :
    -12 ≤ 2 * r.d - r.X + 3 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact225 {r : Register} (b0 : Neg r 0 2) :
    r.X + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact226 {r : Register} (b0 : Neg r 0 2) :
    r.X + 1 < 0 ∨ 0 < 4 * r.Y + 8 := by
  normalize_fact b0 13

private theorem fact227 {r : Register} (b0 : Neg r 0 2) :
    r.X + 1 < 2 ∨ 2 * (2 * r.d + 3) < 4 * r.Y + 8 := by
  normalize_fact b0 15

private theorem fact228 {r : Register} (b0 : Neg r 0 2) :
    r.X + 1 < 3 ∨ 3 * (2 * r.d + 3) < 4 * r.Y + 8 := by
  normalize_fact b0 16

private theorem fact229 {r : Register} (b0 : Pos r 1) :
    -4 < r.Y + 1 ∨ 2 * r.X + 2 ≤ -(4 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact230 {r : Register} (b0 : Pos r 1) :
    -2 < r.d - r.Y + 1 ∨ 6 + 2 * (2 * r.d + 2) ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact231 {r : Register} (b0 : Pos r 1) :
    2 < r.X + 1 ∨ 2 * r.Y + 4 ≤ 2 * (r.d + 1) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact232 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 5 ≤ 12 := by
  normalize_fact b0 0

private theorem fact233 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 5 < 2 ∨ 4 * r.Y + 2 * (2 * r.d + 3) < 16 := by
  normalize_fact b0 15

private theorem fact234 {r : Register} (b0 : Pos r 1) :
    -5 < r.d - r.Y + 1 ∨ 6 + 5 * (2 * r.d + 2) ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact235 {r : Register} (b0 : Neg r 9 0) :
    r.Y ≤ r.d + 13 := by
  normalize_fact b0 0

private theorem fact236 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y - 1 < 4 ∨ 4 * (3 * r.d + 4) < -(3 * r.d) + 3 * r.X - 9 := by
  normalize_fact b0 17

private theorem fact237 {r : Register} (b0 : Pos r 2) :
    4 < 3 + (-(2 * r.d) + r.Y) ∨ 3 * (2 * r.d + 2) + (-(4 * r.d) + 2 * r.X) ≤ 14 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact238 {r : Register} (b0 : Pos r 2) :
    7 ≤ -(2 * r.d) + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact239 {r : Register} (b0 : Pos r 2) :
    -2 < 4 * r.d - r.X + 11 ∨ 4 * r.d - 2 * r.Y + 16 ≤ -(2 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact240 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 5 < -2 ∨ -(2 * (3 * r.d + 4)) < 3 * r.d - 3 * r.X + 27 := by
  normalize_fact b0 11

private theorem fact241 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 5 < -1 ∨ -4 < 3 * r.d - 3 * r.X + 27 + 3 * r.d := by
  normalize_fact b0 12

private theorem fact242 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 5 < 0 ∨ 0 < 3 * r.d - 3 * r.X + 27 := by
  normalize_fact b0 13

private theorem fact243 {r : Register} (b0 : Pos r 2) :
    -5 < 3 * r.d - r.Y + 6 ∨ 4 * r.d - 2 * r.X + 22 ≤ -(5 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact244 {r : Register} (b0 : Pos r 2) :
    -3 < 3 * r.d - r.Y + 6 ∨ 4 * r.d - 2 * r.X + 22 ≤ -(3 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact245 {r : Register} (b0 : Pos r 2) :
    -2 < 3 * r.d - r.Y + 6 ∨ 4 * r.d - 2 * r.X + 22 ≤ -(2 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact246 {r : Register} (b0 : Pos r 2) :
    -1 < 3 * r.d - r.Y + 6 ∨ 4 * r.d - 2 * r.X + 22 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact247 {r : Register} (b0 : Pos r 2) :
    0 < 3 * r.d - r.Y + 6 ∨ 4 * r.d - 2 * r.X + 22 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact248 {r : Register} (b0 : Pos r 2) :
    7 < 2 + (-(2 * r.d) + r.X) ∨ 2 * (r.d + 1) + (-(4 * r.d) + 2 * r.Y) ≤ 6 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact249 {r : Register} (b0 : Pos r 2) :
    -12 ≤ 4 * r.d - r.X + 11 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact250 {r : Register} (b0 : Pos r 2) :
    -4 < 4 * r.d - r.X + 11 ∨ 4 * r.d - 2 * r.Y + 16 ≤ -(4 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact251 {r : Register} (b0 : Neg r 9 2) :
    r.X ≤ r.d + 15 := by
  normalize_fact b0 0

private theorem fact252 {r : Register} (b0 : Neg r 9 2) :
    -r.d + r.X - 3 < 6 ∨ 4 * r.d + 6 * (2 * r.d + 3) < 4 * r.Y := by
  normalize_fact b0 19

private theorem fact253 {r : Register} (b0 : Pos r 2) :
    2 * r.d < r.Y ∨ 4 * (2 * r.d + 2) + (-(4 * r.d) + 2 * r.X) ≤ 14 := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact254 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 9 ≤ 12 := by
  normalize_fact b0 0

private theorem fact255 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 9 < -4 ∨ -(4 * (2 * r.d + 3)) < 4 * r.d - 4 * r.Y + 24 := by
  normalize_fact b0 9

private theorem fact256 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 9 < -2 ∨ -(2 * (2 * r.d + 3)) < 4 * r.d - 4 * r.Y + 24 := by
  normalize_fact b0 11

private theorem fact257 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 9 < 0 ∨ 0 < 4 * r.d - 4 * r.Y + 24 := by
  normalize_fact b0 13

private theorem fact258 {r : Register} (b0 : Pos r 2) :
    0 < 4 * r.d - r.X + 11 ∨ 4 * r.d - 2 * r.Y + 16 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 13

private theorem fact259 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 < 4 ∨ 4 * (3 * r.d + 4) < 3 * r.X + 3 := by
  normalize_fact b0 17

private theorem fact260 {r : Register} (b0 : Pos r 3) :
    1 < 3 + r.Y ∨ 3 * (r.d + 2) + (-(2 * r.d) + r.X) ≤ 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact261 {r : Register} (b0 : Pos r 3) :
    0 < r.Y ∨ -(2 * r.d) + r.X - 1 + r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact262 {r : Register} (b0 : Pos r 3) :
    1 < r.Y ∨ r.X ≤ 2 * r.d + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact263 {r : Register} (b0 : Pos r 3) :
    1 < r.Y - 1 ∨ r.X ≤ 2 * r.d + (r.d + 2 + 1) := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact264 {r : Register} (b0 : Pos r 3) :
    1 ≤ -(2 * r.d) + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact265 {r : Register} (b0 : Pos r 3) :
    1 < 2 + (-(2 * r.d) + r.X) ∨ 2 * r.Y ≤ -(2 * (r.d + 2)) := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact266 {r : Register} (b0 : Pos r 3) :
    2 * r.d + 1 < r.X ∨ 2 * r.Y ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact267 {r : Register} (b0 : Pos r 3) :
    -4 < 3 * r.d - r.X + 5 ∨ 8 + 4 * (r.d + 2) ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact268 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 3 < 0 ∨ 3 * r.X < 15 := by
  normalize_fact b0 13

private theorem fact269 {r : Register} (b0 : Pos r 3) :
    -3 < r.d - r.Y + 4 ∨ 2 * r.d - r.X + 5 ≤ -(3 * (r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact270 {r : Register} (b0 : Pos r 3) :
    -12 ≤ 3 * r.d - r.X + 5 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact271 {r : Register} (b0 : Pos r 3) :
    2 < -(2 * r.d) + r.X - 1 ∨ r.Y ≤ r.d + 2 := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact272 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 5 < -2 ∨ 4 * r.Y < 16 + 2 * (2 * r.d + 3) := by
  normalize_fact b0 11

private theorem fact273 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 5 < 0 ∨ 4 * r.Y < 16 := by
  normalize_fact b0 13

private theorem fact274 {r : Register} (b0 : Pos r 3) :
    1 < 2 + r.Y ∨ 2 * (r.d + 2) + (-(2 * r.d) + r.X) ≤ 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact275 {r : Register} (b0 : Pos r 3) :
    -2 < 3 * r.d - r.X + 5 ∨ 8 + 2 * (r.d + 2) ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact276 {r : Register} (b0 : Pos r 3) :
    0 < 3 * r.d - r.X + 5 ∨ 8 ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 13

private theorem fact277 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y - 1 < 3 ∨ 3 * (3 * r.d + 4) < -(3 * r.d) + 3 * r.X - 9 := by
  normalize_fact b0 16

private theorem fact278 {r : Register} (b0 : Pos r 4) :
    r.d < r.Y ∨ 3 * (r.d + 2) + (-(3 * r.d) + r.X) ≤ 5 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact279 {r : Register} (b0 : Pos r 4) :
    3 < 1 + (-r.d + r.Y) ∨ -(3 * r.d) + r.X - 5 + r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact280 {r : Register} (b0 : Pos r 4) :
    r.d + 3 < r.Y ∨ r.X ≤ 3 * r.d + 5 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact281 {r : Register} (b0 : Pos r 4) :
    1 < -r.d + r.Y - 3 ∨ r.X ≤ 3 * r.d + (r.d + 2 + 5) := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact282 {r : Register} (b0 : Pos r 4) :
    5 ≤ -(3 * r.d) + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact283 {r : Register} (b0 : Pos r 4) :
    5 < 2 + (-(3 * r.d) + r.X) ∨ 2 * (r.d + 2) + (-(2 * r.d) + 2 * r.Y) ≤ 4 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact284 {r : Register} (b0 : Pos r 4) :
    3 * r.d + 5 < r.X ∨ 2 * r.Y ≤ 2 * r.d + 4 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact285 {r : Register} (b0 : Pos r 4) :
    -4 < 4 * r.d - r.X + 9 ∨ 2 * r.d - 2 * r.Y + 12 ≤ -(4 * (r.d + 2)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact286 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 5 ≤ 12 := by
  normalize_fact b0 0

private theorem fact287 {r : Register} (b0 : Pos r 4) :
    -3 < 2 * r.d - r.Y + 6 ∨ 3 * r.d - r.X + 9 ≤ -(3 * (r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact288 {r : Register} (b0 : Pos r 4) :
    -12 ≤ 4 * r.d - r.X + 9 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact289 {r : Register} (b0 : Neg r 9 2) :
    -r.d + r.X - 3 < 3 ∨ 4 * r.d + 3 * (2 * r.d + 3) < 4 * r.Y := by
  normalize_fact b0 16

private theorem fact290 {r : Register} (b0 : Pos r 4) :
    2 < -(3 * r.d) + r.X - 5 ∨ 2 * r.Y ≤ 2 * r.d + (2 * (r.d + 2) + 4) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact291 {r : Register} (b0 : Neg r 9 3) :
    4 * r.d - r.X + 9 < 2 ∨ 2 * (2 * r.d + 3) < 4 * r.d - 4 * r.Y + 24 := by
  normalize_fact b0 15

private theorem fact292 {r : Register} (b0 : Pos r 4) :
    3 < 2 + (-r.d + r.Y) ∨ 2 * (r.d + 2) + (-(3 * r.d) + r.X) ≤ 5 := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact293 {r : Register} (b0 : Pos r 4) :
    -2 < 4 * r.d - r.X + 9 ∨ 2 * r.d - 2 * r.Y + 12 ≤ -(2 * (r.d + 2)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact294 {r : Register} (b0 : Pos r 4) :
    0 < 4 * r.d - r.X + 9 ∨ 2 * r.d - 2 * r.Y + 12 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 13

private theorem fact295 {r : Register} (b0 : Pos r 5) :
    r.d < r.Y + 3 ∨ 3 * (r.d + 2) + r.X ≤ 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact296 {r : Register} (b0 : Pos r 5) :
    1 ≤ r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact297 {r : Register} (b0 : Pos r 5) :
    -2 < r.d - r.X + 5 ∨ 2 * r.d - 2 * r.Y + 6 ≤ -(2 * (r.d + 2)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact298 {r : Register} (b0 : Pos r 5) :
    -3 < 2 * r.d - r.Y + 3 ∨ 5 + 3 * (r.d + 2) ≤ r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact299 {r : Register} (b0 : Pos r 5) :
    -2 < 2 * r.d - r.Y + 3 ∨ 5 + 2 * (r.d + 2) ≤ r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact300 {r : Register} (b0 : Pos r 5) :
    -1 < 2 * r.d - r.Y + 3 ∨ -r.X + 5 + r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact301 {r : Register} (b0 : Pos r 5) :
    0 < 2 * r.d - r.Y + 3 ∨ 5 ≤ r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact302 {r : Register} (b0 : Pos r 5) :
    1 < 2 + r.X ∨ -(2 * r.d) + 2 * r.Y + 2 ≤ -(2 * (r.d + 2)) := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact303 {r : Register} (b0 : Pos r 5) :
    -12 ≤ r.d - r.X + 5 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact304 {r : Register} (b0 : Pos r 5) :
    -4 < r.d - r.X + 5 ∨ 2 * r.d - 2 * r.Y + 6 ≤ -(4 * (r.d + 2)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact305 {r : Register} (b0 : Neg r 0 2) :
    r.X + 1 < 4 ∨ 4 * (2 * r.d + 3) < 4 * r.Y + 8 := by
  normalize_fact b0 17

private theorem fact306 {r : Register} (b0 : Neg r 0 2) :
    r.X + 1 < 6 ∨ 6 * (2 * r.d + 3) < 4 * r.Y + 8 := by
  normalize_fact b0 19

private theorem fact307 {r : Register} (b0 : Pos r 5) :
    r.d < r.Y + 4 ∨ 4 * (r.d + 2) + r.X ≤ 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact308 {r : Register} (b0 : Pos r 5) :
    1 < r.X ∨ -(2 * r.d) + 2 * r.Y + 2 ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact309 {r : Register} (b0 : Pos r 5) :
    2 < r.X - 1 ∨ -(2 * r.d) + 2 * r.Y + 2 ≤ 2 * (r.d + 2) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact310 {r : Register} (b0 : Pos r 5) :
    r.d < r.Y ∨ r.X ≤ 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact311 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y - 1 < 2 ∨ 2 * (3 * r.d + 4) < -(3 * r.d) + 3 * r.X - 9 := by
  normalize_fact b0 15

private theorem fact312 {r : Register} (b0 : Pos r 6) :
    2 < 3 + (-(2 * r.d) + r.Y) ∨ 3 * (r.d + 2) + (-r.d + r.X) ≤ 5 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact313 {r : Register} (b0 : Pos r 6) :
    5 ≤ -r.d + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact314 {r : Register} (b0 : Pos r 6) :
    -2 < 2 * r.d - r.X + 9 ∨ 4 * r.d - 2 * r.Y + 10 ≤ -(2 * (r.d + 2)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact315 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 5 < 1 ∨ 3 * r.d + 4 < 3 * r.d - 3 * r.X + 27 := by
  normalize_fact b0 14

private theorem fact316 {r : Register} (b0 : Pos r 6) :
    -3 < 3 * r.d - r.Y + 5 ∨ r.d - r.X + 9 ≤ -(3 * (r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact317 {r : Register} (b0 : Pos r 6) :
    -2 < 3 * r.d - r.Y + 5 ∨ r.d - r.X + 9 ≤ -(2 * (r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact318 {r : Register} (b0 : Pos r 6) :
    -1 < 3 * r.d - r.Y + 5 ∨ r.d - r.X + 9 + r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact319 {r : Register} (b0 : Pos r 6) :
    0 < 3 * r.d - r.Y + 5 ∨ r.d - r.X + 9 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact320 {r : Register} (b0 : Pos r 6) :
    5 < 2 + (-r.d + r.X) ∨ 2 * (r.d + 2) + (-(4 * r.d) + 2 * r.Y) ≤ 2 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact321 {r : Register} (b0 : Pos r 6) :
    -12 ≤ 2 * r.d - r.X + 9 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact322 {r : Register} (b0 : Pos r 6) :
    -4 < 2 * r.d - r.X + 9 ∨ 4 * r.d - 2 * r.Y + 10 ≤ -(4 * (r.d + 2)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact323 {r : Register} (b0 : Neg r 9 2) :
    -r.d + r.X - 3 < 2 ∨ 4 * r.d + 2 * (2 * r.d + 3) < 4 * r.Y := by
  normalize_fact b0 15

private theorem fact324 {r : Register} (b0 : Neg r 9 2) :
    -r.d + r.X - 3 < 4 ∨ 4 * r.d + 4 * (2 * r.d + 3) < 4 * r.Y := by
  normalize_fact b0 17

private theorem fact325 {r : Register} (b0 : Pos r 6) :
    2 < 4 + (-(2 * r.d) + r.Y) ∨ 4 * (r.d + 2) + (-r.d + r.X) ≤ 5 := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact326 {r : Register} (b0 : Pos r 6) :
    r.d + 5 < r.X ∨ 2 * r.Y ≤ 4 * r.d + 2 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact327 {r : Register} (b0 : Pos r 6) :
    2 < -r.d + r.X - 5 ∨ 2 * r.Y ≤ 4 * r.d + (2 * (r.d + 2) + 2) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact328 {r : Register} (b0 : Pos r 6) :
    2 * r.d + 2 < r.Y ∨ r.X ≤ r.d + 5 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact329 {r : Register} (b0 : Pos r 10) :
    2 ≤ r.X - r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact330 {r : Register} (b0 : Pos r 10) :
    0 ≤ -r.X + r.Y + 2 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact331 {r : Register} (b0 : Pos r 10) :
    r.d + 2 ≤ r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact332 {r : Register} (b0 : Pos r 10) :
    0 ≤ r.d - r.Y + 2 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact333 {r : Register} (b0 : Pos r 11) :
    3 ≤ -r.d + r.X - r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact334 {r : Register} (b0 : Pos r 11) :
    0 ≤ r.d - r.X + r.Y + 3 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact335 {r : Register} (b0 : Pos r 11) :
    2 * r.d + 5 ≤ r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact336 {r : Register} (b0 : Pos r 11) :
    0 ≤ 2 * r.d - r.Y + 5 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact337 {r : Register} (b0 : Pos r 12) :
    2 * r.d + 6 ≤ r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact338 {r : Register} (b0 : Pos r 12) :
    0 ≤ 2 * r.d - r.X + 6 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact339 {r : Register} (b0 : Pos r 13) :
    4 ≤ r.d + r.X - r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact340 {r : Register} (b0 : Pos r 13) :
    0 ≤ 2 * r.d - r.X + r.Y + 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact341 {r : Register} (b0 : Pos r 13) :
    r.d + 2 ≤ r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact342 {r : Register} (b0 : Pos r 13) :
    0 ≤ 3 * r.d - r.X + 7 := by
  normalize_fact b0 ⟨5,by decide⟩ 0

private theorem fact343 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 3 < -2 ∨ 3 * r.X < 15 + 2 * (3 * r.d + 4) := by
  normalize_fact b0 11

private theorem fact344 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 3 < -1 ∨ 3 * r.X + (-4 + -(3 * r.d)) < 15 := by
  normalize_fact b0 12

private theorem fact345 {r : Register} (b0 : Pos r 13) :
    0 ≤ 2 * r.d - r.Y + 5 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact346 {r : Register} (b0 : Pos r 13) :
    r.d + 5 ≤ r.X := by
  normalize_fact b0 ⟨4,by decide⟩ 0

private theorem fact347 {r : Register} (b0 : Pos r 13) :
    3 ≤ r.X - r.Y ∨ 0 ≤ 2 * r.d - r.Y + 3 := by
  normalize_fact b0 ⟨7,by decide⟩ 0

private theorem fact348 {r : Register} (b0 : Neg r 0 2) :
    r.X + 1 < 5 ∨ 5 * (2 * r.d + 3) < 4 * r.Y + 8 := by
  normalize_fact b0 18

private theorem fact349 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 5 < -1 ∨ 4 * r.Y + (-3 + -(2 * r.d)) < 16 := by
  normalize_fact b0 12

private theorem cell0 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 n_3_0
  have f4 := fact4 n_3_0; have f5 := fact5 n_3_0; have f6 := fact6 n_3_0; have f7 := fact7 n_3_0
  have f8 := fact8 p; have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p
  have f12 := fact12 p; have f13 := fact13 p; have f14 := fact14 p; have f15 := fact15 p
  have f16 := fact16 p; have f17 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell1 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact18 n_3_1; have f3 := fact19 n_3_1
  have f4 := fact20 n_3_1; have f5 := fact21 n_4_0; have f6 := fact22 n_4_0; have f7 := fact23 p
  have f8 := fact15 p; have f9 := fact24 p; have f10 := fact25 p; have f11 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell2 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact26 n_2_0; have f2 := fact27 n_2_0; have f3 := fact28 n_2_0
  have f4 := fact29 n_4_1; have f5 := fact30 n_4_1; have f6 := fact31 n_4_1; have f7 := fact32 n_4_1
  have f8 := fact33 p; have f9 := fact16 p; have f10 := fact24 p; have f11 := fact25 p
  have f12 := fact1 h; have f13 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell3 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact19 n_3_1; have f2 := fact20 n_3_1; have f3 := fact34 n_4_2
  have f4 := fact35 n_5_0; have f5 := fact36 n_5_0; have f6 := fact8 p; have f7 := fact37 p
  have f8 := fact14 p; have f9 := fact15 p; have f10 := fact24 p; have f11 := fact1 h
  have f12 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell4 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_5_1 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact26 n_2_0; have f3 := fact27 n_2_0
  have f4 := fact28 n_2_0; have f5 := fact38 n_5_1; have f6 := fact39 n_5_1; have f7 := fact40 n_5_1
  have f8 := fact41 n_5_1; have f9 := fact33 p; have f10 := fact16 p; have f11 := fact24 p
  have f12 := fact25 p; have f13 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell5 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact27 n_2_0; have f3 := fact20 n_3_1
  have f4 := fact42 n_5_2; have f5 := fact43 n_5_2; have f6 := fact44 n_5_2; have f7 := fact8 p
  have f8 := fact14 p; have f9 := fact15 p; have f10 := fact45 p; have f11 := fact46 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell6 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (n_13_0 : Neg r 13 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact27 n_2_0
  have f4 := fact47 n_3_1; have f5 := fact48 n_5_3; have f6 := fact49 n_5_3; have f7 := fact50 n_5_3
  have f8 := fact51 n_13_0; have f9 := fact9 p; have f10 := fact52 p; have f11 := fact53 p
  have f12 := fact54 p; have f13 := fact16 p; have f14 := fact24 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell7 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_13_1 : Neg r 13 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_3_1
  have f4 := fact19 n_3_1; have f5 := fact55 n_13_1; have f6 := fact11 p; have f7 := fact12 p
  have f8 := fact24 p; have f9 := fact25 p; have f10 := fact17 p; have f11 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell8 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (n_13_2 : Neg r 13 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact47 n_3_1; have f3 := fact48 n_5_3
  have f4 := fact57 n_13_2; have f5 := fact9 p; have f6 := fact16 p; have f7 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell9 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_13_3 : Neg r 13 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact28 n_2_0; have f2 := fact58 n_13_3; have f3 := fact37 p
  have f4 := fact53 p; have f5 := fact24 p; have f6 := fact25 p; have f7 := fact17 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell10 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (n_13_4 : Neg r 13 4) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact47 n_3_1; have f3 := fact48 n_5_3
  have f4 := fact50 n_5_3; have f5 := fact59 n_13_4; have f6 := fact9 p; have f7 := fact16 p
  have f8 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell11 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_13_5 : Neg r 13 5) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact28 n_2_0
  have f4 := fact60 n_13_5; have f5 := fact37 p; have f6 := fact24 p; have f7 := fact25 p
  have f8 := fact17 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell12 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_13_6 : Neg r 13 6) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 n_3_1; have f2 := fact61 n_3_1; have f3 := fact62 n_13_6
  have f4 := fact63 n_13_6; have f5 := fact10 p; have f6 := fact11 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell13 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_13_7 : Neg r 13 7) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact27 n_2_0; have f2 := fact64 n_13_7; have f3 := fact65 n_13_7
  have f4 := fact52 p; have f5 := fact66 p; have f6 := fact53 p; have f7 := fact54 p
  have f8 := fact24 p; have f9 := fact1 h; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell14 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact28 n_2_0; have f2 := fact19 n_3_1; have f3 := fact67 n_4_3
  have f4 := fact68 n_4_3; have f5 := fact37 p; have f6 := fact24 p; have f7 := fact25 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell15 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_2 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact69 n_1_0; have f2 := fact70 n_1_0; have f3 := fact71 n_1_0
  have f4 := fact72 n_1_0; have f5 := fact73 n_3_2; have f6 := fact8 p; have f7 := fact9 p
  have f8 := fact10 p; have f9 := fact11 p; have f10 := fact12 p; have f11 := fact14 p
  have f12 := fact15 p; have f13 := fact16 p; have f14 := fact1 h; have f15 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell16 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact74 n_1_1; have f2 := fact75 n_1_1; have f3 := fact76 n_1_1
  have f4 := fact77 n_2_0; have f5 := fact78 n_3_2; have f6 := fact73 n_3_2; have f7 := fact79 n_5_0
  have f8 := fact35 n_5_0; have f9 := fact66 p; have f10 := fact15 p; have f11 := fact17 p
  have f12 := fact1 h; have f13 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell17 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_5_1 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact26 n_2_0; have f2 := fact77 n_2_0; have f3 := fact78 n_3_2
  have f4 := fact38 n_5_1; have f5 := fact40 n_5_1; have f6 := fact41 n_5_1; have f7 := fact66 p
  have f8 := fact16 p; have f9 := fact17 p; have f10 := fact1 h; have f11 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell18 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact76 n_1_1; have f3 := fact27 n_2_0
  have f4 := fact42 n_5_2; have f5 := fact43 n_5_2; have f6 := fact44 n_5_2; have f7 := fact8 p
  have f8 := fact14 p; have f9 := fact15 p; have f10 := fact45 p; have f11 := fact46 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell19 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_5_3 : Neg r 5 3) (n_13_0 : Neg r 13 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact76 n_1_1
  have f4 := fact27 n_2_0; have f5 := fact48 n_5_3; have f6 := fact50 n_5_3; have f7 := fact80 n_5_3
  have f8 := fact51 n_13_0; have f9 := fact9 p; have f10 := fact52 p; have f11 := fact53 p
  have f12 := fact54 p; have f13 := fact16 p; have f14 := fact24 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell20 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_13_1 : Neg r 13 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact78 n_3_2
  have f4 := fact81 n_3_2; have f5 := fact55 n_13_1; have f6 := fact82 p; have f7 := fact11 p
  have f8 := fact12 p; have f9 := fact14 p; have f10 := fact17 p; have f11 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell21 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_5_3 : Neg r 5 3) (n_13_2 : Neg r 13 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact75 n_1_1; have f2 := fact76 n_1_1; have f3 := fact48 n_5_3
  have f4 := fact80 n_5_3; have f5 := fact57 n_13_2; have f6 := fact9 p; have f7 := fact16 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell22 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_13_3 : Neg r 13 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact78 n_3_2; have f2 := fact58 n_13_3; have f3 := fact66 p
  have f4 := fact53 p; have f5 := fact17 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell23 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_5_3 : Neg r 5 3) (n_13_4 : Neg r 13 4) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact76 n_1_1; have f2 := fact48 n_5_3; have f3 := fact80 n_5_3
  have f4 := fact59 n_13_4; have f5 := fact9 p; have f6 := fact16 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell24 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_13_5 : Neg r 13 5) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact78 n_3_2
  have f4 := fact60 n_13_5; have f5 := fact66 p; have f6 := fact17 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell25 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_2 : Neg r 3 2) (n_13_6 : Neg r 13 6) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact75 n_1_1; have f2 := fact81 n_3_2; have f3 := fact62 n_13_6
  have f4 := fact63 n_13_6; have f5 := fact83 p; have f6 := fact10 p; have f7 := fact11 p
  have f8 := fact14 p; have f9 := fact56 p; have f10 := fact1 h; have f11 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell26 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_13_7 : Neg r 13 7) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact27 n_2_0; have f2 := fact78 n_3_2; have f3 := fact64 n_13_7
  have f4 := fact65 n_13_7; have f5 := fact66 p; have f6 := fact53 p; have f7 := fact54 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell27 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact84 n_1_2; have f3 := fact85 n_1_2
  have f4 := fact86 n_1_2; have f5 := fact87 n_1_2; have f6 := fact88 n_1_2; have f7 := fact27 n_2_0
  have f8 := fact89 n_5_0; have f9 := fact79 n_5_0; have f10 := fact8 p; have f11 := fact14 p
  have f12 := fact15 p; have f13 := fact16 p; have f14 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell28 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_5_1 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact84 n_1_2; have f2 := fact88 n_1_2; have f3 := fact27 n_2_0
  have f4 := fact38 n_5_1; have f5 := fact41 n_5_1; have f6 := fact90 p; have f7 := fact16 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell29 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact85 n_1_2; have f3 := fact86 n_1_2
  have f4 := fact88 n_1_2; have f5 := fact27 n_2_0; have f6 := fact42 n_5_2; have f7 := fact43 n_5_2
  have f8 := fact83 p; have f9 := fact14 p; have f10 := fact15 p; have f11 := fact16 p
  have f12 := fact45 p; have f13 := fact46 p; have f14 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell30 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact84 n_1_2; have f3 := fact86 n_1_2
  have f4 := fact88 n_1_2; have f5 := fact27 n_2_0; have f6 := fact48 n_5_3; have f7 := fact80 n_5_3
  have f8 := fact9 p; have f9 := fact16 p; have f10 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell31 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact91 n_1_3; have f3 := fact92 n_1_3
  have f4 := fact93 n_1_3; have f5 := fact77 n_2_0; have f6 := fact78 n_3_2; have f7 := fact94 n_3_2
  have f8 := fact73 n_3_2; have f9 := fact9 p; have f10 := fact66 p; have f11 := fact17 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell32 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact28 n_2_0
  have f4 := fact95 n_3_3; have f5 := fact96 n_3_3; have f6 := fact97 n_3_3; have f7 := fact98 n_3_3
  have f8 := fact11 p; have f9 := fact37 p; have f10 := fact24 p; have f11 := fact25 p
  have f12 := fact17 p; have f13 := fact56 p; have f14 := fact99 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell33 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact100 n_2_1; have f2 := fact101 n_2_1; have f3 := fact102 n_2_1
  have f4 := fact37 p; have f5 := fact66 p; have f6 := fact45 p; have f7 := fact24 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell34 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact103 n_2_2
  have f4 := fact3 n_3_0; have f5 := fact4 n_3_0; have f6 := fact5 n_3_0; have f7 := fact6 n_3_0
  have f8 := fact8 p; have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p
  have f12 := fact12 p; have f13 := fact14 p; have f14 := fact15 p; have f15 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell35 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact104 n_2_2; have f2 := fact105 n_2_2; have f3 := fact20 n_3_1
  have f4 := fact106 n_5_0; have f5 := fact35 n_5_0; have f6 := fact36 n_5_0; have f7 := fact8 p
  have f8 := fact14 p; have f9 := fact15 p; have f10 := fact1 h; have f11 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell36 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_5_1 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact107 n_2_2; have f3 := fact105 n_2_2
  have f4 := fact38 n_5_1; have f5 := fact40 n_5_1; have f6 := fact108 n_5_1
  have f7 := fact41 n_5_1; have f8 := fact37 p; have f9 := fact54 p; have f10 := fact109 p
  have f11 := fact90 p; have f12 := fact16 p; have f13 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell37 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact20 n_3_1; have f3 := fact42 n_5_2
  have f4 := fact43 n_5_2; have f5 := fact44 n_5_2; have f6 := fact8 p; have f7 := fact54 p
  have f8 := fact14 p; have f9 := fact15 p; have f10 := fact45 p; have f11 := fact46 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell38 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (n_6_0 : Neg r 6 0) (n_13_0 : Neg r 13 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact47 n_3_1; have f3 := fact48 n_5_3
  have f4 := fact50 n_5_3; have f5 := fact110 n_6_0; have f6 := fact51 n_13_0; have f7 := fact9 p
  have f8 := fact52 p; have f9 := fact53 p; have f10 := fact54 p; have f11 := fact16 p
  have f12 := fact24 p; have f13 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell39 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_13_1 : Neg r 13 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact107 n_2_2
  have f4 := fact104 n_2_2; have f5 := fact111 n_2_2; have f6 := fact18 n_3_1
  have f7 := fact55 n_13_1; have f8 := fact11 p; have f9 := fact12 p; have f10 := fact37 p
  have f11 := fact25 p; have f12 := fact17 p; have f13 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell40 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_13_3 : Neg r 13 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact107 n_2_2; have f2 := fact105 n_2_2; have f3 := fact58 n_13_3
  have f4 := fact37 p; have f5 := fact53 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell41 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_13_5 : Neg r 13 5) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact107 n_2_2; have f2 := fact105 n_2_2; have f3 := fact60 n_13_5
  have f4 := fact37 p; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell42 {r : Register} (h : Frame r) (n_6_0 : Neg r 6 0) (n_13_7 : Neg r 13 7) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact112 n_6_0; have f2 := fact110 n_6_0; have f3 := fact64 n_13_7
  have f4 := fact65 n_13_7; have f5 := fact66 p; have f6 := fact53 p; have f7 := fact54 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell43 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (n_6_1 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact107 n_2_2
  have f4 := fact105 n_2_2; have f5 := fact47 n_3_1; have f6 := fact50 n_5_3
  have f7 := fact113 n_6_1; have f8 := fact114 n_6_1; have f9 := fact37 p; have f10 := fact45 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell44 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (n_6_2 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact47 n_3_1
  have f4 := fact48 n_5_3; have f5 := fact50 n_5_3; have f6 := fact115 n_6_2
  have f7 := fact116 n_6_2; have f8 := fact9 p; have f9 := fact66 p; have f10 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell45 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact107 n_2_2; have f3 := fact105 n_2_2
  have f4 := fact47 n_3_1; have f5 := fact117 n_6_3; have f6 := fact118 n_6_3; have f7 := fact37 p
  have f8 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell46 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_2 : Neg r 3 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact74 n_1_1; have f2 := fact75 n_1_1; have f3 := fact76 n_1_1
  have f4 := fact78 n_3_2; have f5 := fact119 n_3_2; have f6 := fact79 n_5_0
  have f7 := fact35 n_5_0; have f8 := fact66 p; have f9 := fact15 p; have f10 := fact1 h
  have f11 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell47 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_5_1 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact78 n_3_2; have f2 := fact119 n_3_2; have f3 := fact38 n_5_1
  have f4 := fact40 n_5_1; have f5 := fact108 n_5_1; have f6 := fact41 n_5_1; have f7 := fact66 p
  have f8 := fact54 p; have f9 := fact109 p; have f10 := fact90 p; have f11 := fact16 p
  have f12 := fact1 h; have f13 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell48 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact76 n_1_1; have f3 := fact42 n_5_2
  have f4 := fact43 n_5_2; have f5 := fact44 n_5_2; have f6 := fact8 p; have f7 := fact54 p
  have f8 := fact14 p; have f9 := fact15 p; have f10 := fact45 p; have f11 := fact46 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell49 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_5_3 : Neg r 5 3) (n_6_0 : Neg r 6 0) (n_13_0 : Neg r 13 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact76 n_1_1; have f2 := fact48 n_5_3; have f3 := fact80 n_5_3
  have f4 := fact120 n_6_0; have f5 := fact110 n_6_0; have f6 := fact51 n_13_0; have f7 := fact9 p
  have f8 := fact52 p; have f9 := fact53 p; have f10 := fact54 p; have f11 := fact16 p
  have f12 := fact24 p; have f13 := fact1 h; have f14 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell50 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_2 : Neg r 3 2) (n_13_1 : Neg r 13 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact104 n_2_2
  have f4 := fact111 n_2_2; have f5 := fact78 n_3_2; have f6 := fact55 n_13_1; have f7 := fact82 p
  have f8 := fact11 p; have f9 := fact12 p; have f10 := fact14 p; have f11 := fact17 p
  have f12 := fact56 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell51 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_2 : Neg r 2 2) (n_3_2 : Neg r 3 2) (n_13_6 : Neg r 13 6) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact75 n_1_1; have f3 := fact111 n_2_2
  have f4 := fact121 n_3_2; have f5 := fact62 n_13_6; have f6 := fact63 n_13_6; have f7 := fact83 p
  have f8 := fact10 p; have f9 := fact11 p; have f10 := fact14 p; have f11 := fact56 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell52 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_6_0 : Neg r 6 0) (n_13_7 : Neg r 13 7) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact78 n_3_2; have f2 := fact73 n_3_2; have f3 := fact110 n_6_0
  have f4 := fact64 n_13_7; have f5 := fact65 n_13_7; have f6 := fact66 p; have f7 := fact53 p
  have f8 := fact54 p; have f9 := fact1 h; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell53 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_5_3 : Neg r 5 3) (n_6_1 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact78 n_3_2; have f2 := fact80 n_5_3; have f3 := fact113 n_6_1
  have f4 := fact114 n_6_1; have f5 := fact66 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell54 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_5_3 : Neg r 5 3) (n_6_2 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact76 n_1_1; have f2 := fact48 n_5_3; have f3 := fact49 n_5_3
  have f4 := fact80 n_5_3; have f5 := fact115 n_6_2; have f6 := fact122 n_6_2
  have f7 := fact116 n_6_2; have f8 := fact9 p; have f9 := fact66 p; have f10 := fact16 p
  have f11 := fact1 h; have f12 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell55 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_2 : Neg r 3 2) (n_5_3 : Neg r 5 3) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact123 n_1_1; have f3 := fact78 n_3_2
  have f4 := fact119 n_3_2; have f5 := fact80 n_5_3; have f6 := fact117 n_6_3
  have f7 := fact124 n_6_3; have f8 := fact11 p; have f9 := fact66 p; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell56 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact84 n_1_2; have f3 := fact85 n_1_2
  have f4 := fact86 n_1_2; have f5 := fact87 n_1_2; have f6 := fact88 n_1_2; have f7 := fact89 n_5_0
  have f8 := fact79 n_5_0; have f9 := fact8 p; have f10 := fact54 p; have f11 := fact14 p
  have f12 := fact15 p; have f13 := fact16 p; have f14 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell57 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_5_1 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact84 n_1_2; have f2 := fact88 n_1_2; have f3 := fact38 n_5_1
  have f4 := fact41 n_5_1; have f5 := fact54 p; have f6 := fact90 p; have f7 := fact16 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell58 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact85 n_1_2; have f3 := fact86 n_1_2
  have f4 := fact88 n_1_2; have f5 := fact42 n_5_2; have f6 := fact43 n_5_2; have f7 := fact83 p
  have f8 := fact54 p; have f9 := fact14 p; have f10 := fact15 p; have f11 := fact16 p
  have f12 := fact45 p; have f13 := fact46 p; have f14 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell59 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact84 n_1_2; have f3 := fact86 n_1_2
  have f4 := fact88 n_1_2; have f5 := fact48 n_5_3; have f6 := fact80 n_5_3; have f7 := fact9 p
  have f8 := fact54 p; have f9 := fact16 p; have f10 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell60 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_2 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact91 n_1_3
  have f4 := fact125 n_1_3; have f5 := fact126 n_1_3; have f6 := fact127 n_1_3
  have f7 := fact93 n_1_3; have f8 := fact78 n_3_2; have f9 := fact121 n_3_2
  have f10 := fact81 n_3_2; have f11 := fact119 n_3_2; have f12 := fact9 p; have f13 := fact66 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell61 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact105 n_2_2; have f2 := fact95 n_3_3; have f3 := fact98 n_3_3
  have f4 := fact11 p; have f5 := fact37 p; have f6 := fact24 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell62 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact128 n_2_3; have f3 := fact129 n_2_3
  have f4 := fact12 p; have f5 := fact37 p; have f6 := fact24 p; have f7 := fact25 p
  have f8 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell63 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact69 n_1_0; have f2 := fact130 n_1_0; have f3 := fact131 n_1_0
  have f4 := fact132 p; have f5 := fact133 p; have f6 := fact134 p; have f7 := fact135 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell64 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact136 n_1_1; have f3 := fact137 n_1_1
  have f4 := fact123 n_1_1; have f5 := fact138 n_4_0; have f6 := fact21 n_4_0
  have f7 := fact139 n_4_0; have f8 := fact140 n_4_0; have f9 := fact132 p; have f10 := fact134 p
  have f11 := fact141 p; have f12 := fact142 p; have f13 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell65 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_6_0 : Neg r 6 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact29 n_4_1; have f2 := fact143 n_4_1; have f3 := fact144 n_4_1
  have f4 := fact112 n_6_0; have f5 := fact145 n_6_0; have f6 := fact146 n_6_0; have f7 := fact141 p
  have f8 := fact147 p; have f9 := fact1 h; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell66 {r : Register} (h : Frame r) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact113 n_6_1
  have f4 := fact148 n_6_1; have f5 := fact149 n_6_1; have f6 := fact150 n_6_1
  have f7 := fact114 n_6_1; have f8 := fact151 p; have f9 := fact152 p; have f10 := fact153 p
  have f11 := fact154 p; have f12 := fact155 p; have f13 := fact156 p; have f14 := fact157 p
  have f15 := fact158 p; have f16 := fact147 p; have f17 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell67 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact144 n_4_1
  have f4 := fact115 n_6_2; have f5 := fact116 n_6_2; have f6 := fact159 n_6_2; have f7 := fact132 p
  have f8 := fact154 p; have f9 := fact134 p; have f10 := fact141 p; have f11 := fact160 p
  have f12 := fact161 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell68 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_1 : Neg r 4 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact162 n_2_0
  have f4 := fact77 n_2_0; have f5 := fact163 n_2_0; have f6 := fact143 n_4_1
  have f7 := fact31 n_4_1; have f8 := fact117 n_6_3; have f9 := fact133 p; have f10 := fact157 p
  have f11 := fact147 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell69 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_4_1 : Neg r 4 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact100 n_2_1
  have f4 := fact164 n_2_1; have f5 := fact165 n_2_1; have f6 := fact31 n_4_1
  have f7 := fact166 n_6_3; have f8 := fact167 p; have f9 := fact152 p; have f10 := fact153 p
  have f11 := fact154 p; have f12 := fact157 p; have f13 := fact158 p; have f14 := fact147 p
  have f15 := fact142 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell70 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_1 : Neg r 4 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact107 n_2_2
  have f4 := fact168 n_2_2; have f5 := fact31 n_4_1; have f6 := fact117 n_6_3
  have f7 := fact166 n_6_3; have f8 := fact133 p; have f9 := fact153 p; have f10 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell71 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact128 n_2_3; have f3 := fact169 n_2_3
  have f4 := fact170 n_2_3; have f5 := fact171 n_2_3; have f6 := fact30 n_4_1; have f7 := fact167 p
  have f8 := fact158 p; have f9 := fact147 p; have f10 := fact142 p; have f11 := fact135 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell72 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_0 : Neg r 3 0) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact123 n_1_1; have f2 := fact3 n_3_0; have f3 := fact7 n_3_0
  have f4 := fact34 n_4_2; have f5 := fact132 p; have f6 := fact134 p; have f7 := fact141 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell73 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_0 : Neg r 5 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact61 n_3_1
  have f4 := fact172 n_4_2; have f5 := fact106 n_5_0; have f6 := fact36 n_5_0; have f7 := fact132 p
  have f8 := fact134 p; have f9 := fact141 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell74 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_6_0 : Neg r 6 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact173 n_4_2; have f2 := fact174 n_4_2; have f3 := fact38 n_5_1
  have f4 := fact108 n_5_1; have f5 := fact145 n_6_0; have f6 := fact152 p; have f7 := fact141 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell75 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact173 n_4_2; have f2 := fact174 n_4_2; have f3 := fact113 n_6_1
  have f4 := fact149 n_6_1; have f5 := fact150 n_6_1; have f6 := fact114 n_6_1; have f7 := fact152 p
  have f8 := fact154 p; have f9 := fact155 p; have f10 := fact156 p; have f11 := fact157 p
  have f12 := fact1 h; have f13 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell76 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact108 n_5_1
  have f4 := fact115 n_6_2; have f5 := fact116 n_6_2; have f6 := fact159 n_6_2; have f7 := fact132 p
  have f8 := fact154 p; have f9 := fact134 p; have f10 := fact141 p; have f11 := fact160 p
  have f12 := fact161 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell77 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact28 n_2_0; have f2 := fact61 n_3_1; have f3 := fact173 n_4_2
  have f4 := fact174 n_4_2; have f5 := fact39 n_5_1; have f6 := fact108 n_5_1
  have f7 := fact117 n_6_3; have f8 := fact175 n_6_3; have f9 := fact133 p; have f10 := fact152 p
  have f11 := fact157 p; have f12 := fact1 h; have f13 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell78 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact100 n_2_1; have f2 := fact165 n_2_1; have f3 := fact176 n_2_1
  have f4 := fact61 n_3_1; have f5 := fact173 n_4_2; have f6 := fact174 n_4_2
  have f7 := fact108 n_5_1; have f8 := fact117 n_6_3; have f9 := fact175 n_6_3
  have f10 := fact152 p; have f11 := fact154 p; have f12 := fact155 p; have f13 := fact157 p
  have f14 := fact1 h; have f15 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell79 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact107 n_2_2; have f2 := fact105 n_2_2; have f3 := fact168 n_2_2
  have f4 := fact61 n_3_1; have f5 := fact108 n_5_1; have f6 := fact117 n_6_3
  have f7 := fact177 n_6_3; have f8 := fact175 n_6_3; have f9 := fact133 p; have f10 := fact153 p
  have f11 := fact157 p; have f12 := fact1 h; have f13 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell80 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact128 n_2_3; have f3 := fact178 n_2_3
  have f4 := fact173 n_4_2; have f5 := fact174 n_4_2; have f6 := fact40 n_5_1
  have f7 := fact166 n_6_3; have f8 := fact152 p; have f9 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell81 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact42 n_5_2; have f2 := fact179 n_5_2; have f3 := fact132 p
  have f4 := fact155 p; have f5 := fact134 p; have f6 := fact141 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell82 {r : Register} (h : Frame r) (n_6_0 : Neg r 6 0) (n_13_0 : Neg r 13 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact112 n_6_0
  have f4 := fact110 n_6_0; have f5 := fact51 n_13_0; have f6 := fact180 p; have f7 := fact154 p
  have f8 := fact155 p; have f9 := fact134 p; have f10 := fact141 p; have f11 := fact157 p
  have f12 := fact160 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell83 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_2 : Neg r 4 2) (n_13_1 : Neg r 13 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact137 n_1_1
  have f4 := fact173 n_4_2; have f5 := fact181 n_4_2; have f6 := fact34 n_4_2
  have f7 := fact172 n_4_2; have f8 := fact55 n_13_1; have f9 := fact180 p; have f10 := fact182 p
  have f11 := fact183 p; have f12 := fact134 p; have f13 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell84 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_5_3 : Neg r 5 3) (n_13_2 : Neg r 13 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact123 n_1_1; have f2 := fact48 n_5_3; have f3 := fact57 n_13_2
  have f4 := fact184 p; have f5 := fact182 p; have f6 := fact141 p; have f7 := fact157 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell85 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) (n_13_3 : Neg r 13 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact173 n_4_2; have f2 := fact174 n_4_2; have f3 := fact145 n_6_0
  have f4 := fact58 n_13_3; have f5 := fact152 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell86 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_13_4 : Neg r 13 4) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact123 n_1_1
  have f4 := fact59 n_13_4; have f5 := fact180 p; have f6 := fact134 p; have f7 := fact141 p
  have f8 := fact157 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell87 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) (n_13_5 : Neg r 13 5) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact173 n_4_2; have f2 := fact181 n_4_2; have f3 := fact174 n_4_2
  have f4 := fact145 n_6_0; have f5 := fact60 n_13_5; have f6 := fact152 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell88 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_13_6 : Neg r 13 6) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact137 n_1_1; have f2 := fact62 n_13_6; have f3 := fact63 n_13_6
  have f4 := fact185 p; have f5 := fact133 p; have f6 := fact182 p; have f7 := fact183 p
  have f8 := fact134 p; have f9 := fact1 h; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell89 {r : Register} (h : Frame r) (n_6_0 : Neg r 6 0) (n_13_7 : Neg r 13 7) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact112 n_6_0; have f2 := fact145 n_6_0; have f3 := fact64 n_13_7
  have f4 := fact65 n_13_7; have f5 := fact152 p; have f6 := fact153 p; have f7 := fact154 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell90 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact61 n_3_1
  have f4 := fact173 n_4_2; have f5 := fact174 n_4_2; have f6 := fact50 n_5_3
  have f7 := fact113 n_6_1; have f8 := fact149 n_6_1; have f9 := fact150 n_6_1
  have f10 := fact114 n_6_1; have f11 := fact152 p; have f12 := fact154 p; have f13 := fact155 p
  have f14 := fact156 p; have f15 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell91 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact61 n_3_1
  have f4 := fact50 n_5_3; have f5 := fact115 n_6_2; have f6 := fact116 n_6_2
  have f7 := fact159 n_6_2; have f8 := fact186 p; have f9 := fact154 p; have f10 := fact134 p
  have f11 := fact141 p; have f12 := fact161 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell92 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_6_3 : Neg r 6 3) (n_13_0 : Neg r 13 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact162 n_2_0
  have f4 := fact117 n_6_3; have f5 := fact175 n_6_3; have f6 := fact51 n_13_0; have f7 := fact154 p
  have f8 := fact155 p; have f9 := fact157 p; have f10 := fact160 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell93 {r : Register} (h : Frame r) (n_6_3 : Neg r 6 3) (n_13_2 : Neg r 13 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact117 n_6_3; have f2 := fact57 n_13_2; have f3 := fact133 p
  have f4 := fact182 p; have f5 := fact157 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell94 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (n_13_3 : Neg r 13 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact28 n_2_0; have f2 := fact173 n_4_2; have f3 := fact174 n_4_2
  have f4 := fact187 n_5_3; have f5 := fact58 n_13_3; have f6 := fact152 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell95 {r : Register} (h : Frame r) (n_6_3 : Neg r 6 3) (n_13_4 : Neg r 13 4) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact117 n_6_3
  have f4 := fact59 n_13_4; have f5 := fact133 p; have f6 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell96 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_2 : Neg r 4 2) (n_13_5 : Neg r 13 5) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact136 n_1_1
  have f4 := fact28 n_2_0; have f5 := fact173 n_4_2; have f6 := fact172 n_4_2
  have f7 := fact174 n_4_2; have f8 := fact60 n_13_5; have f9 := fact152 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell97 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_6_3 : Neg r 6 3) (n_13_6 : Neg r 13 6) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact137 n_1_1; have f2 := fact117 n_6_3; have f3 := fact62 n_13_6
  have f4 := fact63 n_13_6; have f5 := fact133 p; have f6 := fact182 p; have f7 := fact183 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell98 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_6_3 : Neg r 6 3) (n_13_7 : Neg r 13 7) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact162 n_2_0; have f2 := fact77 n_2_0; have f3 := fact175 n_6_3
  have f4 := fact64 n_13_7; have f5 := fact65 n_13_7; have f6 := fact153 p; have f7 := fact154 p
  have f8 := fact160 p; have f9 := fact1 h; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell99 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact100 n_2_1; have f2 := fact165 n_2_1; have f3 := fact176 n_2_1
  have f4 := fact61 n_3_1; have f5 := fact173 n_4_2; have f6 := fact174 n_4_2
  have f7 := fact118 n_6_3; have f8 := fact152 p; have f9 := fact154 p; have f10 := fact155 p
  have f11 := fact157 p; have f12 := fact1 h; have f13 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell100 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact107 n_2_2; have f3 := fact105 n_2_2
  have f4 := fact168 n_2_2; have f5 := fact61 n_3_1; have f6 := fact117 n_6_3
  have f7 := fact177 n_6_3; have f8 := fact118 n_6_3; have f9 := fact133 p; have f10 := fact153 p
  have f11 := fact157 p; have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell101 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact128 n_2_3; have f2 := fact188 n_2_3; have f3 := fact19 n_3_1
  have f4 := fact173 n_4_2; have f5 := fact174 n_4_2; have f6 := fact152 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell102 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_6_0 : Neg r 6 0) (n_13_0 : Neg r 13 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact78 n_3_2
  have f4 := fact189 n_3_2; have f5 := fact110 n_6_0; have f6 := fact51 n_13_0; have f7 := fact180 p
  have f8 := fact154 p; have f9 := fact155 p; have f10 := fact134 p; have f11 := fact141 p
  have f12 := fact157 p; have f13 := fact160 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell103 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_2 : Neg r 3 2) (n_4_2 : Neg r 4 2) (n_13_1 : Neg r 13 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact137 n_1_1
  have f4 := fact78 n_3_2; have f5 := fact181 n_4_2; have f6 := fact55 n_13_1; have f7 := fact190 p
  have f8 := fact133 p; have f9 := fact182 p; have f10 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell104 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_13_2 : Neg r 13 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact123 n_1_1; have f2 := fact57 n_13_2; have f3 := fact132 p
  have f4 := fact182 p; have f5 := fact134 p; have f6 := fact141 p; have f7 := fact157 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell105 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_6_0 : Neg r 6 0) (n_13_3 : Neg r 13 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact78 n_3_2; have f2 := fact189 n_3_2; have f3 := fact110 n_6_0
  have f4 := fact58 n_13_3; have f5 := fact154 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell106 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_13_4 : Neg r 13 4) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact123 n_1_1
  have f4 := fact59 n_13_4; have f5 := fact132 p; have f6 := fact134 p; have f7 := fact141 p
  have f8 := fact157 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell107 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_2 : Neg r 4 2) (n_13_5 : Neg r 13 5) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact78 n_3_2
  have f4 := fact172 n_4_2; have f5 := fact60 n_13_5; have f6 := fact154 p
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell108 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_13_6 : Neg r 13 6) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact137 n_1_1; have f2 := fact62 n_13_6; have f3 := fact63 n_13_6
  have f4 := fact190 p; have f5 := fact184 p; have f6 := fact133 p; have f7 := fact182 p
  have f8 := fact183 p; have f9 := fact1 h; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell109 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_6_0 : Neg r 6 0) (n_13_7 : Neg r 13 7) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact189 n_3_2; have f2 := fact112 n_6_0; have f3 := fact110 n_6_0
  have f4 := fact64 n_13_7; have f5 := fact65 n_13_7; have f6 := fact152 p; have f7 := fact153 p
  have f8 := fact154 p; have f9 := fact1 h; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell110 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact78 n_3_2; have f2 := fact189 n_3_2; have f3 := fact113 n_6_1
  have f4 := fact150 n_6_1; have f5 := fact114 n_6_1; have f6 := fact154 p; have f7 := fact155 p
  have f8 := fact156 p; have f9 := fact157 p; have f10 := fact1 h; have f11 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell111 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact123 n_1_1
  have f4 := fact115 n_6_2; have f5 := fact122 n_6_2; have f6 := fact116 n_6_2
  have f7 := fact159 n_6_2; have f8 := fact191 p; have f9 := fact154 p; have f10 := fact134 p
  have f11 := fact141 p; have f12 := fact157 p; have f13 := fact160 p; have f14 := fact161 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell112 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_2 : Neg r 3 2) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact75 n_1_1; have f2 := fact78 n_3_2; have f3 := fact189 n_3_2
  have f4 := fact117 n_6_3; have f5 := fact118 n_6_3; have f6 := fact133 p; have f7 := fact154 p
  have f8 := fact157 p; have f9 := fact1 h; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell113 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact75 n_1_1; have f2 := fact95 n_3_3; have f3 := fact192 n_3_3
  have f4 := fact193 n_3_3; have f5 := fact194 n_3_3; have f6 := fact173 n_4_2
  have f7 := fact181 n_4_2; have f8 := fact34 n_4_2; have f9 := fact174 n_4_2; have f10 := fact133 p
  have f11 := fact152 p; have f12 := fact157 p; have f13 := fact1 h; have f14 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell114 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact137 n_1_1; have f3 := fact67 n_4_3
  have f4 := fact195 n_4_3; have f5 := fact196 n_4_3; have f6 := fact68 n_4_3; have f7 := fact167 p
  have f8 := fact152 p; have f9 := fact158 p; have f10 := fact147 p; have f11 := fact142 p
  have f12 := fact135 p; have f13 := fact197 p; have f14 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell115 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact84 n_1_2; have f2 := fact198 n_1_2; have f3 := fact132 p
  have f4 := fact134 p; have f5 := fact141 p; have f6 := fact161 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell116 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_0 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact91 n_1_3; have f2 := fact3 n_3_0; have f3 := fact199 n_3_0
  have f4 := fact184 p; have f5 := fact135 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell117 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact91 n_1_3; have f3 := fact92 n_1_3
  have f4 := fact19 n_3_1; have f5 := fact138 n_4_0; have f6 := fact140 n_4_0; have f7 := fact184 p
  have f8 := fact142 p; have f9 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell118 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact91 n_1_3
  have f4 := fact92 n_1_3; have f5 := fact162 n_2_0; have f6 := fact77 n_2_0
  have f7 := fact163 n_2_0; have f8 := fact19 n_3_1; have f9 := fact143 n_4_1
  have f10 := fact31 n_4_1; have f11 := fact132 p; have f12 := fact147 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell119 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_2 : Neg r 4 2) (n_13_0 : Neg r 13 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact125 n_1_3
  have f4 := fact200 n_1_3; have f5 := fact173 n_4_2; have f6 := fact51 n_13_0; have f7 := fact191 p
  have f8 := fact152 p; have f9 := fact153 p; have f10 := fact154 p; have f11 := fact155 p
  have f12 := fact134 p; have f13 := fact141 p; have f14 := fact157 p; have f15 := fact160 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell120 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_13_1 : Neg r 13 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact163 n_2_0; have f2 := fact19 n_3_1; have f3 := fact173 n_4_2
  have f4 := fact181 n_4_2; have f5 := fact34 n_4_2; have f6 := fact55 n_13_1; have f7 := fact180 p
  have f8 := fact182 p; have f9 := fact183 p; have f10 := fact134 p; have f11 := fact1 h
  have f12 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell121 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_13_2 : Neg r 13 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact91 n_1_3; have f2 := fact92 n_1_3; have f3 := fact57 n_13_2
  have f4 := fact184 p; have f5 := fact182 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell122 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_2 : Neg r 4 2) (n_13_3 : Neg r 13 3) : False := by
  have f0 := fact0 h; have f1 := fact77 n_2_0; have f2 := fact163 n_2_0; have f3 := fact173 n_4_2
  have f4 := fact34 n_4_2; have f5 := fact58 n_13_3; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell123 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_13_4 : Neg r 13 4) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact91 n_1_3; have f2 := fact92 n_1_3; have f3 := fact59 n_13_4
  have f4 := fact184 p; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell124 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_2 : Neg r 4 2) (n_13_5 : Neg r 13 5) : False := by
  have f0 := fact0 h; have f1 := fact163 n_2_0; have f2 := fact173 n_4_2; have f3 := fact34 n_4_2
  have f4 := fact60 n_13_5; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell125 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_13_6 : Neg r 13 6) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact19 n_3_1; have f2 := fact62 n_13_6; have f3 := fact63 n_13_6
  have f4 := fact185 p; have f5 := fact133 p; have f6 := fact182 p; have f7 := fact183 p
  have f8 := fact134 p; have f9 := fact1 h; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell126 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_13_7 : Neg r 13 7) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact162 n_2_0; have f2 := fact27 n_2_0; have f3 := fact77 n_2_0
  have f4 := fact64 n_13_7; have f5 := fact65 n_13_7; have f6 := fact153 p; have f7 := fact154 p
  have f8 := fact1 h; have f9 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell127 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact162 n_2_0
  have f4 := fact163 n_2_0; have f5 := fact201 n_3_1; have f6 := fact19 n_3_1
  have f7 := fact67 n_4_3; have f8 := fact196 n_4_3; have f9 := fact68 n_4_3; have f10 := fact147 p
  have f11 := fact135 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell128 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_1 : Neg r 2 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact202 n_1_3; have f2 := fact127 n_1_3; have f3 := fact100 n_2_1
  have f4 := fact164 n_2_1; have f5 := fact165 n_2_1; have f6 := fact176 n_2_1
  have f7 := fact203 n_2_1; have f8 := fact204 p; have f9 := fact152 p; have f10 := fact153 p
  have f11 := fact154 p; have f12 := fact155 p; have f13 := fact158 p; have f14 := fact147 p
  have f15 := fact142 p; have f16 := fact1 h; have f17 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell129 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_6_0 : Neg r 6 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact91 n_1_3
  have f4 := fact126 n_1_3; have f5 := fact92 n_1_3; have f6 := fact107 n_2_2
  have f7 := fact205 n_2_2; have f8 := fact168 n_2_2; have f9 := fact19 n_3_1
  have f10 := fact145 n_6_0; have f11 := fact184 p; have f12 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell130 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact92 n_1_3; have f3 := fact107 n_2_2
  have f4 := fact168 n_2_2; have f5 := fact113 n_6_1; have f6 := fact150 n_6_1; have f7 := fact153 p
  have f8 := fact155 p; have f9 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell131 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact91 n_1_3; have f2 := fact92 n_1_3; have f3 := fact115 n_6_2
  have f4 := fact159 n_6_2; have f5 := fact184 p; have f6 := fact154 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell132 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact92 n_1_3; have f3 := fact107 n_2_2
  have f4 := fact103 n_2_2; have f5 := fact168 n_2_2; have f6 := fact19 n_3_1
  have f7 := fact117 n_6_3; have f8 := fact166 n_6_3; have f9 := fact118 n_6_3
  have f10 := fact133 p; have f11 := fact153 p; have f12 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell133 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact128 n_2_3; have f3 := fact169 n_2_3
  have f4 := fact170 n_2_3; have f5 := fact178 n_2_3; have f6 := fact188 n_2_3
  have f7 := fact201 n_3_1; have f8 := fact19 n_3_1; have f9 := fact167 p; have f10 := fact158 p
  have f11 := fact147 p; have f12 := fact142 p; have f13 := fact135 p; have f14 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell134 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_2 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact91 n_1_3; have f3 := fact125 n_1_3
  have f4 := fact92 n_1_3; have f5 := fact78 n_3_2; have f6 := fact73 n_3_2
  have f7 := fact189 n_3_2; have f8 := fact184 p; have f9 := fact154 p; have f10 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell135 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact95 n_3_3; have f2 := fact97 n_3_3; have f3 := fact138 n_4_0
  have f4 := fact22 n_4_0; have f5 := fact140 n_4_0; have f6 := fact133 p; have f7 := fact206 p
  have f8 := fact207 p; have f9 := fact142 p; have f10 := fact1 h; have f11 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell136 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact162 n_2_0
  have f4 := fact28 n_2_0; have f5 := fact163 n_2_0; have f6 := fact95 n_3_3
  have f7 := fact97 n_3_3; have f8 := fact30 n_4_1; have f9 := fact133 p; have f10 := fact157 p
  have f11 := fact147 p; have f12 := fact135 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell137 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_3 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact100 n_2_1; have f3 := fact164 n_2_1
  have f4 := fact165 n_2_1; have f5 := fact97 n_3_3; have f6 := fact167 p; have f7 := fact152 p
  have f8 := fact153 p; have f9 := fact154 p; have f10 := fact158 p; have f11 := fact147 p
  have f12 := fact142 p; have f13 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell138 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact107 n_2_2; have f3 := fact168 n_2_2
  have f4 := fact95 n_3_3; have f5 := fact97 n_3_3; have f6 := fact184 p; have f7 := fact153 p
  have f8 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell139 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact95 n_3_3
  have f4 := fact192 n_3_3; have f5 := fact193 n_3_3; have f6 := fact97 n_3_3
  have f7 := fact173 n_4_2; have f8 := fact181 n_4_2; have f9 := fact34 n_4_2
  have f10 := fact174 n_4_2; have f11 := fact133 p; have f12 := fact152 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell140 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact67 n_4_3; have f3 := fact195 n_4_3
  have f4 := fact196 n_4_3; have f5 := fact68 n_4_3; have f6 := fact183 p; have f7 := fact167 p
  have f8 := fact152 p; have f9 := fact158 p; have f10 := fact147 p; have f11 := fact142 p
  have f12 := fact135 p; have f13 := fact197 p; have f14 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell141 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact208 n_0_0; have f2 := fact209 n_0_0; have f3 := fact210 n_0_0
  have f4 := fact211 n_0_0; have f5 := fact212 p; have f6 := fact213 p; have f7 := fact214 p
  have f8 := fact215 p; have f9 := fact216 p; have f10 := fact217 p; have f11 := fact218 p
  have f12 := fact219 p; have f13 := fact220 p; have f14 := fact1 h; have f15 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell142 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact221 n_0_1; have f2 := fact222 n_0_1; have f3 := fact223 p
  have f4 := fact219 p; have f5 := fact224 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell143 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact225 n_0_2; have f3 := fact226 n_0_2
  have f4 := fact227 n_0_2; have f5 := fact228 n_0_2; have f6 := fact229 p; have f7 := fact230 p
  have f8 := fact217 p; have f9 := fact218 p; have f10 := fact219 p; have f11 := fact231 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell144 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact232 n_0_3; have f2 := fact233 n_0_3; have f3 := fact215 p
  have f4 := fact234 p; have f5 := fact224 p; have f6 := fact220 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell145 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact235 n_9_0; have f2 := fact236 n_9_0; have f3 := fact237 p
  have f4 := fact238 p; have f5 := fact239 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell146 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact240 n_9_1; have f2 := fact241 n_9_1; have f3 := fact242 n_9_1
  have f4 := fact237 p; have f5 := fact243 p; have f6 := fact244 p; have f7 := fact245 p
  have f8 := fact246 p; have f9 := fact247 p; have f10 := fact238 p; have f11 := fact248 p
  have f12 := fact249 p; have f13 := fact250 p; have f14 := fact239 p; have f15 := fact1 h
  have f16 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell147 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact251 n_9_2; have f2 := fact252 n_9_2; have f3 := fact253 p
  have f4 := fact246 p; have f5 := fact238 p; have f6 := fact248 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell148 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact254 n_9_3; have f3 := fact255 n_9_3
  have f4 := fact256 n_9_3; have f5 := fact257 n_9_3; have f6 := fact237 p; have f7 := fact243 p
  have f8 := fact249 p; have f9 := fact250 p; have f10 := fact239 p; have f11 := fact258 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell149 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact208 n_0_0; have f2 := fact211 n_0_0; have f3 := fact259 n_0_0
  have f4 := fact260 p; have f5 := fact261 p; have f6 := fact262 p; have f7 := fact263 p
  have f8 := fact264 p; have f9 := fact265 p; have f10 := fact266 p; have f11 := fact267 p
  have f12 := fact1 h; have f13 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell150 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact221 n_0_1; have f2 := fact268 n_0_1; have f3 := fact269 p
  have f4 := fact265 p; have f5 := fact270 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell151 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact225 n_0_2; have f2 := fact228 n_0_2; have f3 := fact260 p
  have f4 := fact264 p; have f5 := fact265 p; have f6 := fact271 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell152 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact232 n_0_3
  have f4 := fact272 n_0_3; have f5 := fact273 n_0_3; have f6 := fact233 n_0_3; have f7 := fact274 p
  have f8 := fact269 p; have f9 := fact270 p; have f10 := fact267 p; have f11 := fact275 p
  have f12 := fact276 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell153 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact235 n_9_0; have f2 := fact277 n_9_0; have f3 := fact236 n_9_0
  have f4 := fact278 p; have f5 := fact279 p; have f6 := fact280 p; have f7 := fact281 p
  have f8 := fact282 p; have f9 := fact283 p; have f10 := fact284 p; have f11 := fact285 p
  have f12 := fact1 h; have f13 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell154 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact286 n_9_1; have f2 := fact242 n_9_1; have f3 := fact287 p
  have f4 := fact283 p; have f5 := fact288 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell155 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact251 n_9_2; have f2 := fact289 n_9_2; have f3 := fact278 p
  have f4 := fact282 p; have f5 := fact283 p; have f6 := fact290 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell156 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact254 n_9_3; have f3 := fact256 n_9_3
  have f4 := fact257 n_9_3; have f5 := fact291 n_9_3; have f6 := fact292 p; have f7 := fact287 p
  have f8 := fact288 p; have f9 := fact285 p; have f10 := fact293 p; have f11 := fact294 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell157 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact208 n_0_0; have f3 := fact210 n_0_0
  have f4 := fact295 p; have f5 := fact296 p; have f6 := fact297 p; have f7 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell158 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact268 n_0_1; have f2 := fact222 n_0_1; have f3 := fact295 p
  have f4 := fact298 p; have f5 := fact299 p; have f6 := fact300 p; have f7 := fact301 p
  have f8 := fact296 p; have f9 := fact302 p; have f10 := fact303 p; have f11 := fact304 p
  have f12 := fact297 p; have f13 := fact1 h; have f14 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell159 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact225 n_0_2; have f3 := fact227 n_0_2
  have f4 := fact305 n_0_2; have f5 := fact306 n_0_2; have f6 := fact307 p; have f7 := fact299 p
  have f8 := fact296 p; have f9 := fact302 p; have f10 := fact308 p; have f11 := fact309 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell160 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact232 n_0_3; have f2 := fact273 n_0_3; have f3 := fact310 p
  have f4 := fact298 p; have f5 := fact303 p; have f6 := fact304 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell161 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact235 n_9_0; have f3 := fact311 n_9_0
  have f4 := fact312 p; have f5 := fact313 p; have f6 := fact314 p; have f7 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell162 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact242 n_9_1; have f2 := fact315 n_9_1; have f3 := fact312 p
  have f4 := fact316 p; have f5 := fact317 p; have f6 := fact318 p; have f7 := fact319 p
  have f8 := fact313 p; have f9 := fact320 p; have f10 := fact321 p; have f11 := fact322 p
  have f12 := fact314 p; have f13 := fact1 h; have f14 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell163 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact251 n_9_2
  have f4 := fact323 n_9_2; have f5 := fact324 n_9_2; have f6 := fact252 n_9_2; have f7 := fact325 p
  have f8 := fact317 p; have f9 := fact313 p; have f10 := fact320 p; have f11 := fact326 p
  have f12 := fact327 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell164 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact254 n_9_3; have f2 := fact257 n_9_3; have f3 := fact328 p
  have f4 := fact316 p; have f5 := fact321 p; have f6 := fact322 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell165 {r : Register} (h : Frame r) (p : Pos r 10) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact329 p; have f3 := fact330 p
  have f4 := fact331 p; have f5 := fact332 p; have f6 := fact0 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell166 {r : Register} (h : Frame r) (p : Pos r 11) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact333 p; have f3 := fact334 p
  have f4 := fact335 p; have f5 := fact336 p; have f6 := fact0 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell167 {r : Register} (h : Frame r) (p : Pos r 12) : False := by
  have f0 := fact2 h; have f1 := fact337 p; have f2 := fact338 p; have f3 := fact0 h
  have f4 := fact1 h; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell168 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 13) : False := by
  have f0 := fact0 h; have f1 := fact259 n_0_0; have f2 := fact339 p; have f3 := fact340 p
  have f4 := fact341 p; have f5 := fact342 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell169 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 13) : False := by
  have f0 := fact343 n_0_1; have f1 := fact344 n_0_1; have f2 := fact268 n_0_1; have f3 := fact340 p
  have f4 := fact345 p; have f5 := fact346 p; have f6 := fact342 p; have f7 := fact347 p
  have f8 := fact0 h; have f9 := fact1 h; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell170 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 13) : False := by
  have f0 := fact0 h; have f1 := fact225 n_0_2; have f2 := fact348 n_0_2; have f3 := fact339 p
  have f4 := fact346 p; have f5 := fact342 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell171 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 13) : False := by
  have f0 := fact2 h; have f1 := fact272 n_0_3; have f2 := fact349 n_0_3; have f3 := fact273 n_0_3
  have f4 := fact339 p; have f5 := fact340 p; have f6 := fact341 p; have f7 := fact346 p
  have f8 := fact342 p; have f9 := fact0 h; have f10 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cover0 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_13 with n_13_0 | n_13_1 | n_13_2 | n_13_3 | n_13_4 | n_13_5 | n_13_6 | n_13_7
  · exact cell6 h n_2_0 n_3_1 n_5_3 n_13_0 p
  · exact cell7 h n_3_1 n_13_1 p
  · exact cell8 h n_3_1 n_5_3 n_13_2 p
  · exact cell9 h n_2_0 n_13_3 p
  · exact cell10 h n_3_1 n_5_3 n_13_4 p
  · exact cell11 h n_2_0 n_13_5 p
  · exact cell12 h n_3_1 n_13_6 p
  · exact cell13 h n_2_0 n_13_7 p

private theorem cover1 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (o_5 : Outside5 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell3 h n_3_1 n_4_2 n_5_0 p
  · exact cell4 h n_2_0 n_5_1 p
  · exact cell5 h n_2_0 n_3_1 n_5_2 p
  · exact cover0 h n_2_0 n_3_1 n_5_3 o_13 p

private theorem cover2 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell1 h n_3_1 n_4_0 p
  · exact cell2 h n_2_0 n_4_1 p
  · exact cover1 h n_2_0 n_3_1 n_4_2 o_5 o_13 p
  · exact cell14 h n_2_0 n_3_1 n_4_3 p

private theorem cover3 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_5_3 : Neg r 5 3) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_13 with n_13_0 | n_13_1 | n_13_2 | n_13_3 | n_13_4 | n_13_5 | n_13_6 | n_13_7
  · exact cell19 h n_1_1 n_2_0 n_5_3 n_13_0 p
  · exact cell20 h n_3_2 n_13_1 p
  · exact cell21 h n_1_1 n_5_3 n_13_2 p
  · exact cell22 h n_3_2 n_13_3 p
  · exact cell23 h n_1_1 n_5_3 n_13_4 p
  · exact cell24 h n_3_2 n_13_5 p
  · exact cell25 h n_1_1 n_3_2 n_13_6 p
  · exact cell26 h n_2_0 n_3_2 n_13_7 p

private theorem cover4 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (o_5 : Outside5 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell16 h n_1_1 n_2_0 n_3_2 n_5_0 p
  · exact cell17 h n_2_0 n_3_2 n_5_1 p
  · exact cell18 h n_1_1 n_2_0 n_5_2 p
  · exact cover3 h n_1_1 n_2_0 n_3_2 n_5_3 o_13 p

private theorem cover5 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell27 h n_1_2 n_2_0 n_5_0 p
  · exact cell28 h n_1_2 n_2_0 n_5_1 p
  · exact cell29 h n_1_2 n_2_0 n_5_2 p
  · exact cell30 h n_1_2 n_2_0 n_5_3 p

private theorem cover6 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (o_1 : Outside1 r) (o_5 : Outside5 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell15 h n_1_0 n_3_2 p
  · exact cover4 h n_1_1 n_2_0 n_3_2 o_5 o_13 p
  · exact cover5 h n_1_2 n_2_0 o_5 p
  · exact cell31 h n_1_3 n_2_0 n_3_2 p

private theorem cover7 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell0 h n_3_0 p
  · exact cover2 h n_2_0 n_3_1 o_4 o_5 o_13 p
  · exact cover6 h n_2_0 n_3_2 o_1 o_5 o_13 p
  · exact cell32 h n_2_0 n_3_3 p

private theorem cover8 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (n_6_0 : Neg r 6 0) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_13 with n_13_0 | n_13_1 | n_13_2 | n_13_3 | n_13_4 | n_13_5 | n_13_6 | n_13_7
  · exact cell38 h n_3_1 n_5_3 n_6_0 n_13_0 p
  · exact cell39 h n_2_2 n_3_1 n_13_1 p
  · exact cell8 h n_3_1 n_5_3 n_13_2 p
  · exact cell40 h n_2_2 n_13_3 p
  · exact cell10 h n_3_1 n_5_3 n_13_4 p
  · exact cell41 h n_2_2 n_13_5 p
  · exact cell12 h n_3_1 n_13_6 p
  · exact cell42 h n_6_0 n_13_7 p

private theorem cover9 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cover8 h n_2_2 n_3_1 n_5_3 n_6_0 o_13 p
  · exact cell43 h n_2_2 n_3_1 n_5_3 n_6_1 p
  · exact cell44 h n_3_1 n_5_3 n_6_2 p
  · exact cell45 h n_2_2 n_3_1 n_6_3 p

private theorem cover10 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell35 h n_2_2 n_3_1 n_5_0 p
  · exact cell36 h n_2_2 n_5_1 p
  · exact cell37 h n_3_1 n_5_2 p
  · exact cover9 h n_2_2 n_3_1 n_5_3 o_6 o_13 p

private theorem cover11 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_2 : Neg r 2 2) (n_3_2 : Neg r 3 2) (n_5_3 : Neg r 5 3) (n_6_0 : Neg r 6 0) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_13 with n_13_0 | n_13_1 | n_13_2 | n_13_3 | n_13_4 | n_13_5 | n_13_6 | n_13_7
  · exact cell49 h n_1_1 n_5_3 n_6_0 n_13_0 p
  · exact cell50 h n_2_2 n_3_2 n_13_1 p
  · exact cell21 h n_1_1 n_5_3 n_13_2 p
  · exact cell22 h n_3_2 n_13_3 p
  · exact cell23 h n_1_1 n_5_3 n_13_4 p
  · exact cell24 h n_3_2 n_13_5 p
  · exact cell51 h n_1_1 n_2_2 n_3_2 n_13_6 p
  · exact cell52 h n_3_2 n_6_0 n_13_7 p

private theorem cover12 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_2 : Neg r 2 2) (n_3_2 : Neg r 3 2) (n_5_3 : Neg r 5 3) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cover11 h n_1_1 n_2_2 n_3_2 n_5_3 n_6_0 o_13 p
  · exact cell53 h n_3_2 n_5_3 n_6_1 p
  · exact cell54 h n_1_1 n_5_3 n_6_2 p
  · exact cell55 h n_1_1 n_3_2 n_5_3 n_6_3 p

private theorem cover13 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_2 : Neg r 2 2) (n_3_2 : Neg r 3 2) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell46 h n_1_1 n_3_2 n_5_0 p
  · exact cell47 h n_3_2 n_5_1 p
  · exact cell48 h n_1_1 n_5_2 p
  · exact cover12 h n_1_1 n_2_2 n_3_2 n_5_3 o_6 o_13 p

private theorem cover14 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell56 h n_1_2 n_5_0 p
  · exact cell57 h n_1_2 n_5_1 p
  · exact cell58 h n_1_2 n_5_2 p
  · exact cell59 h n_1_2 n_5_3 p

private theorem cover15 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_2 : Neg r 3 2) (o_1 : Outside1 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell15 h n_1_0 n_3_2 p
  · exact cover13 h n_1_1 n_2_2 n_3_2 o_5 o_6 o_13 p
  · exact cover14 h n_1_2 o_5 p
  · exact cell60 h n_1_3 n_3_2 p

private theorem cover16 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell34 h n_2_2 n_3_0 p
  · exact cover10 h n_2_2 n_3_1 o_5 o_6 o_13 p
  · exact cover15 h n_2_2 n_3_2 o_1 o_5 o_6 o_13 p
  · exact cell61 h n_2_2 n_3_3 p

private theorem cover17 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cover7 h n_2_0 o_1 o_3 o_4 o_5 o_13 p
  · exact cell33 h n_2_1 p
  · exact cover16 h n_2_2 o_1 o_3 o_5 o_6 o_13 p
  · exact cell62 h n_2_3 p

private theorem cover18 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_6_3 : Neg r 6 3) (o_2 : Outside2 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell68 h n_2_0 n_4_1 n_6_3 p
  · exact cell69 h n_2_1 n_4_1 n_6_3 p
  · exact cell70 h n_2_2 n_4_1 n_6_3 p
  · exact cell71 h n_2_3 n_4_1 p

private theorem cover19 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (o_2 : Outside2 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell65 h n_4_1 n_6_0 p
  · exact cell66 h n_6_1 p
  · exact cell67 h n_4_1 n_6_2 p
  · exact cover18 h n_4_1 n_6_3 o_2 p

private theorem cover20 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (o_2 : Outside2 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell77 h n_2_0 n_3_1 n_4_2 n_5_1 n_6_3 p
  · exact cell78 h n_2_1 n_3_1 n_4_2 n_5_1 n_6_3 p
  · exact cell79 h n_2_2 n_3_1 n_5_1 n_6_3 p
  · exact cell80 h n_2_3 n_4_2 n_5_1 n_6_3 p

private theorem cover21 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (o_2 : Outside2 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell74 h n_4_2 n_5_1 n_6_0 p
  · exact cell75 h n_4_2 n_6_1 p
  · exact cell76 h n_5_1 n_6_2 p
  · exact cover20 h n_3_1 n_4_2 n_5_1 n_6_3 o_2 p

private theorem cover22 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (n_6_0 : Neg r 6 0) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_13 with n_13_0 | n_13_1 | n_13_2 | n_13_3 | n_13_4 | n_13_5 | n_13_6 | n_13_7
  · exact cell82 h n_6_0 n_13_0 p
  · exact cell83 h n_1_1 n_4_2 n_13_1 p
  · exact cell84 h n_1_1 n_5_3 n_13_2 p
  · exact cell85 h n_4_2 n_6_0 n_13_3 p
  · exact cell86 h n_1_1 n_13_4 p
  · exact cell87 h n_4_2 n_6_0 n_13_5 p
  · exact cell88 h n_1_1 n_13_6 p
  · exact cell89 h n_6_0 n_13_7 p

private theorem cover23 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (n_6_3 : Neg r 6 3) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_13 with n_13_0 | n_13_1 | n_13_2 | n_13_3 | n_13_4 | n_13_5 | n_13_6 | n_13_7
  · exact cell92 h n_2_0 n_6_3 n_13_0 p
  · exact cell83 h n_1_1 n_4_2 n_13_1 p
  · exact cell93 h n_6_3 n_13_2 p
  · exact cell94 h n_2_0 n_4_2 n_5_3 n_13_3 p
  · exact cell95 h n_6_3 n_13_4 p
  · exact cell96 h n_1_1 n_2_0 n_4_2 n_13_5 p
  · exact cell97 h n_1_1 n_6_3 n_13_6 p
  · exact cell98 h n_2_0 n_6_3 n_13_7 p

private theorem cover24 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (n_6_3 : Neg r 6 3) (o_2 : Outside2 r) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cover23 h n_1_1 n_2_0 n_4_2 n_5_3 n_6_3 o_13 p
  · exact cell99 h n_2_1 n_3_1 n_4_2 n_6_3 p
  · exact cell100 h n_2_2 n_3_1 n_6_3 p
  · exact cell101 h n_2_3 n_3_1 n_4_2 p

private theorem cover25 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (o_2 : Outside2 r) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cover22 h n_1_1 n_4_2 n_5_3 n_6_0 o_13 p
  · exact cell90 h n_3_1 n_4_2 n_5_3 n_6_1 p
  · exact cell91 h n_3_1 n_5_3 n_6_2 p
  · exact cover24 h n_1_1 n_3_1 n_4_2 n_5_3 n_6_3 o_2 o_13 p

private theorem cover26 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (o_2 : Outside2 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell73 h n_3_1 n_4_2 n_5_0 p
  · exact cover21 h n_3_1 n_4_2 n_5_1 o_2 o_6 p
  · exact cell81 h n_5_2 p
  · exact cover25 h n_1_1 n_3_1 n_4_2 n_5_3 o_2 o_6 o_13 p

private theorem cover27 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_2 : Neg r 3 2) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_13 with n_13_0 | n_13_1 | n_13_2 | n_13_3 | n_13_4 | n_13_5 | n_13_6 | n_13_7
  · exact cell102 h n_3_2 n_6_0 n_13_0 p
  · exact cell103 h n_1_1 n_3_2 n_4_2 n_13_1 p
  · exact cell104 h n_1_1 n_13_2 p
  · exact cell105 h n_3_2 n_6_0 n_13_3 p
  · exact cell106 h n_1_1 n_13_4 p
  · exact cell107 h n_3_2 n_4_2 n_13_5 p
  · exact cell108 h n_1_1 n_13_6 p
  · exact cell109 h n_3_2 n_6_0 n_13_7 p

private theorem cover28 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_2 : Neg r 3 2) (n_4_2 : Neg r 4 2) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cover27 h n_1_1 n_3_2 n_4_2 n_6_0 o_13 p
  · exact cell110 h n_3_2 n_6_1 p
  · exact cell111 h n_1_1 n_6_2 p
  · exact cell112 h n_1_1 n_3_2 n_6_3 p

private theorem cover29 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_2 : Neg r 4 2) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell72 h n_1_1 n_3_0 n_4_2 p
  · exact cover26 h n_1_1 n_3_1 n_4_2 o_2 o_5 o_6 o_13 p
  · exact cover28 h n_1_1 n_3_2 n_4_2 o_6 o_13 p
  · exact cell113 h n_1_1 n_3_3 n_4_2 p

private theorem cover30 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell64 h n_1_1 n_4_0 p
  · exact cover19 h n_4_1 o_2 o_6 p
  · exact cover29 h n_1_1 n_4_2 o_2 o_3 o_5 o_6 o_13 p
  · exact cell114 h n_1_1 n_4_3 p

private theorem cover31 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_13 with n_13_0 | n_13_1 | n_13_2 | n_13_3 | n_13_4 | n_13_5 | n_13_6 | n_13_7
  · exact cell119 h n_1_3 n_4_2 n_13_0 p
  · exact cell120 h n_2_0 n_3_1 n_4_2 n_13_1 p
  · exact cell121 h n_1_3 n_13_2 p
  · exact cell122 h n_2_0 n_4_2 n_13_3
  · exact cell123 h n_1_3 n_13_4 p
  · exact cell124 h n_2_0 n_4_2 n_13_5
  · exact cell125 h n_3_1 n_13_6 p
  · exact cell126 h n_2_0 n_13_7 p

private theorem cover32 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell117 h n_1_3 n_3_1 n_4_0 p
  · exact cell118 h n_1_3 n_2_0 n_3_1 n_4_1 p
  · exact cover31 h n_1_3 n_2_0 n_3_1 n_4_2 o_13 p
  · exact cell127 h n_2_0 n_3_1 n_4_3 p

private theorem cover33 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell129 h n_1_3 n_2_2 n_3_1 n_6_0 p
  · exact cell130 h n_1_3 n_2_2 n_6_1 p
  · exact cell131 h n_1_3 n_6_2 p
  · exact cell132 h n_1_3 n_2_2 n_3_1 n_6_3 p

private theorem cover34 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cover32 h n_1_3 n_2_0 n_3_1 o_4 o_13 p
  · exact cell128 h n_1_3 n_2_1 p
  · exact cover33 h n_1_3 n_2_2 n_3_1 o_6 p
  · exact cell133 h n_2_3 n_3_1 p

private theorem cover35 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_1 : Neg r 4 1) (o_2 : Outside2 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell136 h n_2_0 n_3_3 n_4_1 p
  · exact cell137 h n_2_1 n_3_3 p
  · exact cell138 h n_2_2 n_3_3 p
  · exact cell71 h n_2_3 n_4_1 p

private theorem cover36 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (o_2 : Outside2 r) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell135 h n_3_3 n_4_0 p
  · exact cover35 h n_3_3 n_4_1 o_2 p
  · exact cell139 h n_3_3 n_4_2 p
  · exact cell140 h n_4_3 p

private theorem cover37 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell116 h n_1_3 n_3_0 p
  · exact cover34 h n_1_3 n_3_1 o_2 o_4 o_6 o_13 p
  · exact cell134 h n_1_3 n_3_2 p
  · exact cover36 h n_3_3 o_2 o_4 p

private theorem cover38 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_13 : Outside13 r) (p : Pos r 9) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell63 h n_1_0 p
  · exact cover30 h n_1_1 o_2 o_3 o_4 o_5 o_6 o_13 p
  · exact cell115 h n_1_2 p
  · exact cover37 h n_1_3 o_2 o_3 o_4 o_6 o_13 p

private theorem cover39 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 1) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell141 h n_0_0 p
  · exact cell142 h n_0_1 p
  · exact cell143 h n_0_2 p
  · exact cell144 h n_0_3 p

private theorem cover40 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 2) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell145 h n_9_0 p
  · exact cell146 h n_9_1 p
  · exact cell147 h n_9_2 p
  · exact cell148 h n_9_3 p

private theorem cover41 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 3) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell149 h n_0_0 p
  · exact cell150 h n_0_1 p
  · exact cell151 h n_0_2 p
  · exact cell152 h n_0_3 p

private theorem cover42 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 4) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell153 h n_9_0 p
  · exact cell154 h n_9_1 p
  · exact cell155 h n_9_2 p
  · exact cell156 h n_9_3 p

private theorem cover43 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 5) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell157 h n_0_0 p
  · exact cell158 h n_0_1 p
  · exact cell159 h n_0_2 p
  · exact cell160 h n_0_3 p

private theorem cover44 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 6) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell161 h n_9_0 p
  · exact cell162 h n_9_1 p
  · exact cell163 h n_9_2 p
  · exact cell164 h n_9_3 p

private theorem cover45 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 13) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell168 h n_0_0 p
  · exact cell169 h n_0_1 p
  · exact cell170 h n_0_2 p
  · exact cell171 h n_0_3 p

private theorem included0 {r : Register} (h : Frame r) (yes : contains r 0) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 ∨ contains r 10 ∨ contains r 11 ∨ contains r 12 ∨ contains r 13 := by
  by_contra miss
  have p := positive r h 0 yes
  exact cover17 h (outside1 h (by tauto)) (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside5 h (by tauto)) (outside6 h (by tauto)) (outside13 h (by tauto)) p

private theorem included9 {r : Register} (h : Frame r) (yes : contains r 9) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 ∨ contains r 10 ∨ contains r 11 ∨ contains r 12 ∨ contains r 13 := by
  by_contra miss
  have p := positive r h 9 yes
  exact cover38 h (outside1 h (by tauto)) (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside5 h (by tauto)) (outside6 h (by tauto)) (outside13 h (by tauto)) p

private theorem included1 {r : Register} (h : Frame r) (yes : contains r 1) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 1 yes
  exact cover39 h (outside0 h (by tauto)) p

private theorem included2 {r : Register} (h : Frame r) (yes : contains r 2) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 2 yes
  exact cover40 h (outside9 h (by tauto)) p

private theorem included3 {r : Register} (h : Frame r) (yes : contains r 3) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 3 yes
  exact cover41 h (outside0 h (by tauto)) p

private theorem included4 {r : Register} (h : Frame r) (yes : contains r 4) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 4 yes
  exact cover42 h (outside9 h (by tauto)) p

private theorem included5 {r : Register} (h : Frame r) (yes : contains r 5) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 5 yes
  exact cover43 h (outside0 h (by tauto)) p

private theorem included6 {r : Register} (h : Frame r) (yes : contains r 6) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 6 yes
  exact cover44 h (outside9 h (by tauto)) p

private theorem included10 {r : Register} (h : Frame r) (yes : contains r 10) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 10 yes
  exact cell165 h p

private theorem included11 {r : Register} (h : Frame r) (yes : contains r 11) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 11 yes
  exact cell166 h p

private theorem included12 {r : Register} (h : Frame r) (yes : contains r 12) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 12 yes
  exact cell167 h p

private theorem included13 {r : Register} (h : Frame r) (yes : contains r 13) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 13 yes
  exact cover45 h (outside0 h (by tauto)) p

/-- Both inclusions, for all admissible denominators and every site of the specified checkerboard. -/
theorem coverage (r : Register) (h : Frame r) : (contains r 0 ∨ contains r 9) ↔ contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 ∨ contains r 10 ∨ contains r 11 ∨ contains r 12 ∨ contains r 13 := by
  constructor
  · exact fun t => t.elim (included0 h) (included9 h)
  · rintro (t|t|t|t|t|t|t|t|t|t)
    · exact included1 h t
    · exact included2 h t
    · exact included3 h t
    · exact included4 h t
    · exact included5 h t
    · exact included6 h t
    · exact included10 h t
    · exact included11 h t
    · exact included12 h t
    · exact included13 h t

end FLatticePaper.Tiles.BaseMixedThreeOneEvenOddSites
