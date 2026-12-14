import FLatticePaper.Tiles.CorrectedFiniteFaces
import Mathlib.Tactic.ClearExcept

/-! Both inclusions of the odd alternate diagram for base family 3 and exit 1 on even sites. -/

namespace FLatticePaper.Tiles.BaseMixedThreeOneOddEvenSites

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
  | 0, 0 => .line 12 (.sloped (r.Y+1) (3*r.d+4) (3*r.X+6))
  | 0, 1 => .line 12 (.sloped (2*r.d-r.Y+3) (3*r.d+4) (-3*r.X+18))
  | 0, 2 => .line 12 (.sloped (r.X) (2*r.d+3) (4*r.Y))
  | 0, 3 => .line 12 (.sloped (3*r.d-r.X+4) (2*r.d+3) (-4*r.Y+8))
  | 1, 0 => .line 12 (.sloped (r.Y-1) (r.d+2) (-2*r.d+r.X))
  | 1, 1 => .line 12 (.sloped (r.d-r.Y+4) (r.d+2) (2*r.d-r.X+6))
  | 1, 2 => .line 12 (.sloped (-2*r.d+r.X-2) (r.d+2) (2*r.Y-4))
  | 1, 3 => .line 12 (.sloped (3*r.d-r.X+4) (r.d+2) (-2*r.Y+4))
  | 2, 0 => .line 12 (.sloped (-2*r.d+r.Y) (r.d+2) (r.d+r.X))
  | 2, 1 => .line 12 (.sloped (3*r.d-r.Y+3) (r.d+2) (-r.d-r.X+6))
  | 2, 2 => .line 12 (.sloped (r.d+r.X-2) (r.d+2) (-4*r.d+2*r.Y-2))
  | 2, 3 => .line 12 (.sloped (-r.X+4) (r.d+2) (4*r.d-2*r.Y+2))
  | 3, 0 => .line 12 (.sloped (r.Y+1) (2*r.d+2) (2*r.X+4))
  | 3, 1 => .line 12 (.sloped (r.d-r.Y+1) (2*r.d+2) (-2*r.X+8))
  | 3, 2 => .line 12 (.sloped (r.X) (r.d+1) (2*r.Y))
  | 3, 3 => .line 12 (.sloped (2*r.d-r.X+2) (r.d+1) (-2*r.Y+2))
  | 4, 0 => .line 12 (.sloped (-r.d+r.Y+1) (2*r.d+2) (2*r.d+2*r.X+4))
  | 4, 1 => .line 12 (.sloped (2*r.d-r.Y+1) (2*r.d+2) (-2*r.d-2*r.X+8))
  | 4, 2 => .line 12 (.sloped (r.d+r.X) (r.d+1) (-2*r.d+2*r.Y))
  | 4, 3 => .line 12 (.sloped (r.d-r.X+2) (r.d+1) (2*r.d-2*r.Y+2))
  | 5, 0 => .line 12 (.sloped (-r.d+r.Y-2) (2*r.d+2) (-2*r.d+2*r.X-4))
  | 5, 1 => .line 12 (.sloped (2*r.d-r.Y+4) (2*r.d+2) (2*r.d-2*r.X+16))
  | 5, 2 => .line 12 (.sloped (-r.d+r.X-4) (r.d+1) (-2*r.d+2*r.Y-6))
  | 5, 3 => .line 12 (.sloped (3*r.d-r.X+6) (r.d+1) (2*r.d-2*r.Y+8))
  | 6, 0 => .line 12 (.sloped (-2*r.d+r.Y-2) (2*r.d+2) (2*r.X-4))
  | 6, 1 => .line 12 (.sloped (3*r.d-r.Y+4) (2*r.d+2) (-2*r.X+16))
  | 6, 2 => .line 12 (.sloped (r.X-4) (r.d+1) (-4*r.d+2*r.Y-6))
  | 6, 3 => .line 12 (.sloped (2*r.d-r.X+6) (r.d+1) (4*r.d-2*r.Y+8))
  | 9, 0 => .line 12 (.sloped (-r.d+r.Y+1) (3*r.d+4) (3*r.d+3*r.X+6))
  | 9, 1 => .line 12 (.sloped (3*r.d-r.Y+3) (3*r.d+4) (-3*r.d-3*r.X+18))
  | 9, 2 => .line 12 (.sloped (r.d+r.X) (2*r.d+3) (-4*r.d+4*r.Y))
  | 9, 3 => .line 12 (.sloped (2*r.d-r.X+4) (2*r.d+3) (4*r.d-4*r.Y+8))
  | 10, 0 => .boundary (0 ≤ (r.d+r.X-r.Y))
  | 10, 1 => .boundary (0 ≤ (-r.d-r.X+r.Y))
  | 10, 2 => .boundary (0 ≤ (-r.d+r.Y-1))
  | 10, 3 => .boundary (0 ≤ (r.d-r.Y+2))
  | 11, 0 => .boundary (0 ≤ (r.X-r.Y-3))
  | 11, 1 => .boundary (0 ≤ (-r.X+r.Y+3))
  | 11, 2 => .boundary (0 ≤ (-2*r.d+r.Y-3))
  | 11, 3 => .boundary (0 ≤ (2*r.d-r.Y+4))
  | 12, 0 => .boundary (0 ≤ (-r.d+r.X-4))
  | 12, 1 => .boundary (0 ≤ (r.d-r.X+4))
  | 12, 2 => .boundary (0 ≤ (-r.d+r.Y-3))
  | 12, 3 => .boundary (0 ≤ (2*r.d-r.Y+2))
  | 13, 0 => .boundary (0 ≤ (-r.d+r.Y-1))
  | 13, 1 => .boundary (0 ≤ (r.d-r.Y+1))
  | 13, 2 => .boundary (0 ≤ (r.d+r.X-r.Y))
  | 13, 3 => .boundary (0 ≤ (-r.X+r.Y))
  | 14, 0 => .boundary (0 ≤ (-2*r.d+r.Y-4))
  | 14, 1 => .boundary (0 ≤ (2*r.d-r.Y+4))
  | 14, 2 => .boundary (0 ≤ (r.d+r.X-r.Y-3))
  | 14, 3 => .boundary (0 ≤ (-r.X+r.Y+3))
  | 15, 0 => .boundary (0 ≤ (2*r.d+r.X-r.Y-2))
  | 15, 1 => .boundary (0 ≤ (r.d-r.X+r.Y+1))
  | 15, 2 => .boundary (0 ≤ (-r.d+r.Y-2))
  | 15, 3 => .boundary (0 ≤ (2*r.d-r.Y+3))
  | 15, 4 => .boundary (0 ≤ (r.X-3))
  | 15, 5 => .boundary (0 ≤ (2*r.d-r.X+5))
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
  | 10 => 4
  | 11 => 4
  | 12 => 4
  | 13 => 4
  | 14 => 4
  | 15 => 6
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

private theorem valid14 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 14 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem valid15 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 26) :
    (test r 15 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2⟩ := h
  fin_cases j <;> valid_case

private theorem ok (r : Register) (h : Frame r) (i : Fin 16) (j : Fin 12) (k : Fin 26) :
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
  · exact valid14 r h j k
  · exact valid15 r h j k

private theorem positive (r : Register) (h : Frame r) (i : Fin 16) (hit : contains r i.val) : Pos r i.val := by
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

private abbrev Outside10 (r : Register) := Neg r 10 0 ∨ Neg r 10 1 ∨ Neg r 10 2 ∨ Neg r 10 3
private theorem outside10 {r : Register} (h : Frame r) (miss : ¬contains r 10) : Outside10 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 10 j.val := fun k =>
    Test.bounds _ false _ (ok r h 10 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside10 <;> tauto

private abbrev Outside11 (r : Register) := Neg r 11 0 ∨ Neg r 11 1 ∨ Neg r 11 2 ∨ Neg r 11 3
private theorem outside11 {r : Register} (h : Frame r) (miss : ¬contains r 11) : Outside11 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 11 j.val := fun k =>
    Test.bounds _ false _ (ok r h 11 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside11 <;> tauto

private abbrev Outside12 (r : Register) := Neg r 12 0 ∨ Neg r 12 1 ∨ Neg r 12 2 ∨ Neg r 12 3
private theorem outside12 {r : Register} (h : Frame r) (miss : ¬contains r 12) : Outside12 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 12 j.val := fun k =>
    Test.bounds _ false _ (ok r h 12 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside12 <;> tauto

private abbrev Outside13 (r : Register) := Neg r 13 0 ∨ Neg r 13 1 ∨ Neg r 13 2 ∨ Neg r 13 3
private theorem outside13 {r : Register} (h : Frame r) (miss : ¬contains r 13) : Outside13 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 13 j.val := fun k =>
    Test.bounds _ false _ (ok r h 13 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside13 <;> tauto

private abbrev Outside14 (r : Register) := Neg r 14 0 ∨ Neg r 14 1 ∨ Neg r 14 2 ∨ Neg r 14 3
private theorem outside14 {r : Register} (h : Frame r) (miss : ¬contains r 14) : Outside14 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 14 j.val := fun k =>
    Test.bounds _ false _ (ok r h 14 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside14 <;> tauto

private abbrev Outside15 (r : Register) := Neg r 15 0 ∨ Neg r 15 1 ∨ Neg r 15 2 ∨ Neg r 15 3 ∨ Neg r 15 4 ∨ Neg r 15 5
private theorem outside15 {r : Register} (h : Frame r) (miss : ¬contains r 15) : Outside15 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 15 j.val := fun k =>
    Test.bounds _ false _ (ok r h 15 ⟨j.val,by have hh := j.isLt; change j.val < 6 at hh; omega⟩ k) hj
  change Fin 6 at j
  fin_cases j <;> unfold Outside15 <;> tauto

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [test,Test.bound,fact] at x; exact x))

private theorem fact0 {r : Register} (b0 : Frame r) :
    4 ≤ r.d := by
  normalize_fact b0.f0

private theorem fact1 {r : Register} (b0 : Frame r) :
    r.d % 2 = 0 := by
  normalize_fact b0.f1

private theorem fact2 {r : Register} (b0 : Frame r) :
    r.X % 2 = 0 := by
  normalize_fact b0.f2

private theorem fact3 {r : Register} (b0 : Neg r 1 0) :
    r.Y ≤ 13 := by
  normalize_fact b0 0

private theorem fact4 {r : Register} (b0 : Neg r 1 0) :
    r.Y - 1 < -1 ∨ 2 * r.d + (-2 + -r.d) < r.X := by
  normalize_fact b0 12

private theorem fact5 {r : Register} (b0 : Neg r 1 0) :
    r.Y < 1 ∨ 2 * r.d < r.X := by
  normalize_fact b0 13

private theorem fact6 {r : Register} (b0 : Neg r 1 0) :
    r.Y - 1 < 1 ∨ 2 * r.d + (r.d + 2) < r.X := by
  normalize_fact b0 14

private theorem fact7 {r : Register} (b0 : Neg r 1 0) :
    r.Y - 1 < 2 ∨ 2 * r.d + 2 * (r.d + 2) < r.X := by
  normalize_fact b0 15

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + 1 ∨ 3 * r.X + 6 ≤ -(2 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + 1 ∨ 3 * r.X + 6 ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    0 < r.Y ∨ 3 * r.X + 6 ≤ 3 * r.d + 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    2 < r.Y + 1 ∨ 3 * r.X + 6 ≤ 2 * (3 * r.d + 4) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    3 < r.Y + 1 ∨ 3 * r.X + 6 ≤ 3 * (3 * r.d + 4) := by
  normalize_fact b0 ⟨0,by decide⟩ 16

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    -12 ≤ r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact14 {r : Register} (b0 : Pos r 0) :
    -2 < r.X ∨ 4 * r.Y ≤ -(2 * (2 * r.d + 3)) := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact15 {r : Register} (b0 : Pos r 0) :
    -6 < 3 * r.d - r.X + 4 ∨ 8 + 6 * (2 * r.d + 3) ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 7

private theorem fact16 {r : Register} (b0 : Neg r 1 1) :
    r.d - r.Y + 4 < 0 ∨ 0 < 2 * r.d - r.X + 6 := by
  normalize_fact b0 13

private theorem fact17 {r : Register} (b0 : Neg r 1 1) :
    r.d - r.Y + 4 < 1 ∨ r.d + 2 < 2 * r.d - r.X + 6 := by
  normalize_fact b0 14

private theorem fact18 {r : Register} (b0 : Neg r 1 1) :
    r.d - r.Y + 4 < 3 ∨ 3 * (r.d + 2) < 2 * r.d - r.X + 6 := by
  normalize_fact b0 16

private theorem fact19 {r : Register} (b0 : Neg r 2 0) :
    r.Y < 2 * r.d + 4 ∨ 4 * (r.d + 2) < r.d + r.X := by
  normalize_fact b0 17

private theorem fact20 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact21 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y + 1 < 3 ∨ 3 * (2 * r.d + 2) < 2 * r.d + 2 * r.X + 4 := by
  normalize_fact b0 16

private theorem fact22 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y + 1 < 4 ∨ 4 * (2 * r.d + 2) < 2 * r.d + 2 * r.X + 4 := by
  normalize_fact b0 17

private theorem fact23 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y + 1 < 6 ∨ 6 * (2 * r.d + 2) < 2 * r.d + 2 * r.X + 4 := by
  normalize_fact b0 19

private theorem fact24 {r : Register} (b0 : Neg r 2 0) :
    r.Y < 2 * r.d + 2 ∨ 2 * (r.d + 2) < r.d + r.X := by
  normalize_fact b0 15

private theorem fact25 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact26 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 1 < -2 ∨ -(2 * (2 * r.d + 2)) < -(2 * r.d) - 2 * r.X + 8 := by
  normalize_fact b0 11

private theorem fact27 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 1 < 0 ∨ 0 < -(2 * r.d) - 2 * r.X + 8 := by
  normalize_fact b0 13

private theorem fact28 {r : Register} (b0 : Pos r 0) :
    -5 < 2 * r.d - r.Y + 3 ∨ 18 + 5 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact29 {r : Register} (b0 : Pos r 0) :
    -12 ≤ 3 * r.d - r.X + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact30 {r : Register} (b0 : Neg r 4 2) :
    r.d + r.X ≤ 12 := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : Neg r 4 2) :
    r.d + r.X < 2 ∨ 2 * r.d + 2 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 15

private theorem fact32 {r : Register} (b0 : Neg r 1 1) :
    r.d - r.Y + 4 ≤ 12 := by
  normalize_fact b0 0

private theorem fact33 {r : Register} (b0 : Neg r 4 3) :
    r.d - r.X + 2 < 0 ∨ 0 < 2 * r.d - 2 * r.Y + 2 := by
  normalize_fact b0 13

private theorem fact34 {r : Register} (b0 : Neg r 5 0) :
    r.Y ≤ r.d + 14 := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Neg r 5 0) :
    -r.d + r.Y - 2 < 2 ∨ 2 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X - 4 := by
  normalize_fact b0 15

private theorem fact36 {r : Register} (b0 : Neg r 5 0) :
    -r.d + r.Y - 2 < 3 ∨ 3 * (2 * r.d + 2) < -(2 * r.d) + 2 * r.X - 4 := by
  normalize_fact b0 16

private theorem fact37 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 4 < 1 ∨ 2 * r.d + 2 < 2 * r.d - 2 * r.X + 16 := by
  normalize_fact b0 14

private theorem fact38 {r : Register} (b0 : Neg r 4 3) :
    r.d - r.X + 2 ≤ 12 := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Neg r 12 0) :
    r.X < r.d + 4 := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + 1 ∨ 3 * r.X + 6 ≤ -(3 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact41 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + 1 ∨ 3 * r.X + 6 + 3 * r.d ≤ -4 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact42 {r : Register} (b0 : Neg r 5 2) :
    r.X ≤ r.d + 16 := by
  normalize_fact b0 0

private theorem fact43 {r : Register} (b0 : Neg r 5 2) :
    -r.d + r.X - 4 < 2 ∨ 2 * (r.d + 1) < -(2 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 15

private theorem fact44 {r : Register} (b0 : Neg r 12 1) :
    r.d - r.X + 4 < 0 := by
  normalize_fact b0 0

private theorem fact45 {r : Register} (b0 : Neg r 1 1) :
    r.d - r.Y + 4 < 2 ∨ 2 * (r.d + 2) < 2 * r.d - r.X + 6 := by
  normalize_fact b0 15

private theorem fact46 {r : Register} (b0 : Neg r 12 2) :
    r.Y < r.d + 3 := by
  normalize_fact b0 0

private theorem fact47 {r : Register} (b0 : Pos r 0) :
    -2 < 3 * r.d - r.X + 4 ∨ 8 + 2 * (2 * r.d + 3) ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact48 {r : Register} (b0 : Neg r 2 0) :
    r.Y < 2 * r.d + 3 ∨ 3 * (r.d + 2) < r.d + r.X := by
  normalize_fact b0 16

private theorem fact49 {r : Register} (b0 : Neg r 12 3) :
    2 * r.d - r.Y + 2 < 0 := by
  normalize_fact b0 0

private theorem fact50 {r : Register} (b0 : Pos r 0) :
    0 < 2 * r.d - r.Y + 3 ∨ 18 ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact51 {r : Register} (b0 : Neg r 5 3) :
    3 * r.d - r.X + 6 ≤ 12 := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Neg r 5 3) :
    3 * r.d - r.X + 6 < 0 ∨ 0 < 2 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 13

private theorem fact53 {r : Register} (b0 : Neg r 5 3) :
    3 * r.d - r.X + 6 < 1 ∨ r.d + 1 < 2 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 14

private theorem fact54 {r : Register} (b0 : Pos r 0) :
    -4 < 3 * r.d - r.X + 4 ∨ 8 + 4 * (2 * r.d + 3) ≤ 4 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact55 {r : Register} (b0 : Neg r 1 2) :
    -(2 * r.d) + r.X - 2 < 3 ∨ 3 * (r.d + 2) < 2 * r.Y - 4 := by
  normalize_fact b0 16

private theorem fact56 {r : Register} (b0 : Neg r 3 0) :
    r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact57 {r : Register} (b0 : Neg r 3 0) :
    r.Y < 0 ∨ 2 * r.d + 2 < 2 * r.X + 4 := by
  normalize_fact b0 14

private theorem fact58 {r : Register} (b0 : Neg r 3 0) :
    r.Y + 1 < 2 ∨ 2 * (2 * r.d + 2) < 2 * r.X + 4 := by
  normalize_fact b0 15

private theorem fact59 {r : Register} (b0 : Neg r 3 0) :
    r.Y + 1 < 3 ∨ 3 * (2 * r.d + 2) < 2 * r.X + 4 := by
  normalize_fact b0 16

private theorem fact60 {r : Register} (b0 : Neg r 1 2) :
    -(2 * r.d) + r.X - 2 < 4 ∨ 4 * (r.d + 2) < 2 * r.Y - 4 := by
  normalize_fact b0 17

private theorem fact61 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 1 < -1 ∨ 2 * r.X + (-2 + -(2 * r.d)) < 8 := by
  normalize_fact b0 12

private theorem fact62 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 1 < 0 ∨ 2 * r.X < 8 := by
  normalize_fact b0 13

private theorem fact63 {r : Register} (b0 : Neg r 3 1) :
    r.d < r.Y ∨ 2 * r.X + (2 * r.d + 2) < 8 := by
  normalize_fact b0 14

private theorem fact64 {r : Register} (b0 : Neg r 4 0) :
    -r.d + r.Y + 1 < 2 ∨ 2 * (2 * r.d + 2) < 2 * r.d + 2 * r.X + 4 := by
  normalize_fact b0 15

private theorem fact65 {r : Register} (b0 : Neg r 1 2) :
    r.X ≤ 2 * r.d + 14 := by
  normalize_fact b0 0

private theorem fact66 {r : Register} (b0 : Pos r 0) :
    -4 < 2 * r.d - r.Y + 3 ∨ 18 + 4 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact67 {r : Register} (b0 : Neg r 15 0) :
    2 * r.d + r.X - r.Y < 2 := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Pos r 0) :
    -7 < 2 * r.d - r.Y + 3 ∨ 18 + 7 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 6

private theorem fact69 {r : Register} (b0 : Pos r 0) :
    -1 < 2 * r.d - r.Y + 3 ∨ -(3 * r.X) + 18 + 3 * r.d ≤ -4 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact70 {r : Register} (b0 : Pos r 0) :
    0 < r.X ∨ 4 * r.Y ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact71 {r : Register} (b0 : Pos r 0) :
    2 < r.X ∨ 4 * r.Y ≤ 2 * (2 * r.d + 3) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact72 {r : Register} (b0 : Neg r 15 1) :
    r.d - r.X + r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact73 {r : Register} (b0 : Pos r 0) :
    -6 < r.Y + 1 ∨ 3 * r.X + 6 ≤ -(6 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨0,by decide⟩ 7

private theorem fact74 {r : Register} (b0 : Neg r 1 2) :
    -(2 * r.d) + r.X - 2 < 2 ∨ 2 * (r.d + 2) < 2 * r.Y - 4 := by
  normalize_fact b0 15

private theorem fact75 {r : Register} (b0 : Neg r 15 2) :
    r.Y < r.d + 2 := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Neg r 15 3) :
    2 * r.d - r.Y + 3 < 0 := by
  normalize_fact b0 0

private theorem fact77 {r : Register} (b0 : Neg r 15 4) :
    r.X < 3 := by
  normalize_fact b0 0

private theorem fact78 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + 1 ∨ 3 * r.X + 6 ≤ -(4 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact79 {r : Register} (b0 : Neg r 15 5) :
    2 * r.d - r.X + 5 < 0 := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Neg r 3 2) :
    r.X ≤ 12 := by
  normalize_fact b0 0

private theorem fact81 {r : Register} (b0 : Neg r 3 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 13

private theorem fact82 {r : Register} (b0 : Neg r 3 2) :
    r.X < 2 ∨ r.d + 1 < r.Y := by
  normalize_fact b0 15

private theorem fact83 {r : Register} (b0 : Neg r 3 2) :
    r.X < 4 ∨ 4 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 17

private theorem fact84 {r : Register} (b0 : Neg r 1 2) :
    r.X < 2 * r.d + 2 ∨ 4 < 2 * r.Y := by
  normalize_fact b0 13

private theorem fact85 {r : Register} (b0 : Neg r 3 3) :
    2 * r.d - r.X + 2 ≤ 12 := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Neg r 3 3) :
    2 * r.d - r.X + 2 < -2 ∨ 2 * r.Y < 2 + 2 * (r.d + 1) := by
  normalize_fact b0 11

private theorem fact87 {r : Register} (b0 : Neg r 3 3) :
    2 * r.d - r.X + 2 < 0 ∨ r.Y < 1 := by
  normalize_fact b0 13

private theorem fact88 {r : Register} (b0 : Neg r 3 3) :
    2 * r.d - r.X + 2 < 1 ∨ 2 * r.Y + (r.d + 1) < 2 := by
  normalize_fact b0 14

private theorem fact89 {r : Register} (b0 : Neg r 1 3) :
    3 * r.d - r.X + 4 ≤ 12 := by
  normalize_fact b0 0

private theorem fact90 {r : Register} (b0 : Neg r 1 3) :
    3 * r.d - r.X + 4 < -2 ∨ 2 * r.Y < 4 + 2 * (r.d + 2) := by
  normalize_fact b0 11

private theorem fact91 {r : Register} (b0 : Neg r 1 3) :
    3 * r.d - r.X + 4 < 0 ∨ 2 * r.Y < 4 := by
  normalize_fact b0 13

private theorem fact92 {r : Register} (b0 : Neg r 1 3) :
    3 * r.d - r.X + 4 < 1 ∨ 2 * r.Y + (r.d + 2) < 4 := by
  normalize_fact b0 14

private theorem fact93 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 3 ≤ 12 := by
  normalize_fact b0 0

private theorem fact94 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 3 < 0 ∨ 0 < -r.d - r.X + 6 := by
  normalize_fact b0 13

private theorem fact95 {r : Register} (b0 : Neg r 2 2) :
    r.d + r.X ≤ 14 := by
  normalize_fact b0 0

private theorem fact96 {r : Register} (b0 : Neg r 2 2) :
    r.d + r.X - 2 < 1 ∨ r.d + 2 < -(4 * r.d) + 2 * r.Y - 2 := by
  normalize_fact b0 14

private theorem fact97 {r : Register} (b0 : Neg r 2 3) :
    4 ≤ r.X + 12 := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Neg r 2 3) :
    0 < r.X ∨ 4 * (r.d + 2) < 4 * r.d - 2 * r.Y + 2 := by
  normalize_fact b0 17

private theorem fact99 {r : Register} (b0 : Neg r 5 0) :
    -r.d + r.Y - 2 < 1 ∨ 2 * r.d + 2 < -(2 * r.d) + 2 * r.X - 4 := by
  normalize_fact b0 14

private theorem fact100 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Pos r 0) :
    -4 < r.X ∨ 4 * r.Y ≤ -(4 * (2 * r.d + 3)) := by
  normalize_fact b0 ⟨2,by decide⟩ 9

private theorem fact102 {r : Register} (b0 : Neg r 2 3) :
    4 < r.X + 2 ∨ 2 * (r.d + 2) < 4 * r.d - 2 * r.Y + 2 := by
  normalize_fact b0 15

private theorem fact103 {r : Register} (b0 : Neg r 3 2) :
    r.X < 3 ∨ 3 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 16

private theorem fact104 {r : Register} (b0 : Neg r 3 3) :
    2 * r.d - r.X + 2 < -1 ∨ 2 * r.Y + (-1 + -r.d) < 2 := by
  normalize_fact b0 12

private theorem fact105 {r : Register} (b0 : Neg r 2 3) :
    4 < r.X + 3 ∨ 3 * (r.d + 2) < 4 * r.d - 2 * r.Y + 2 := by
  normalize_fact b0 16

private theorem fact106 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 4 ≤ 12 := by
  normalize_fact b0 0

private theorem fact107 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 4 < -1 ∨ -2 < 2 * r.d - 2 * r.X + 16 + 2 * r.d := by
  normalize_fact b0 12

private theorem fact108 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 4 < 0 ∨ 0 < 2 * r.d - 2 * r.X + 16 := by
  normalize_fact b0 13

private theorem fact109 {r : Register} (b0 : Neg r 5 1) :
    2 * r.d - r.Y + 4 < 2 ∨ 2 * (2 * r.d + 2) < 2 * r.d - 2 * r.X + 16 := by
  normalize_fact b0 15

private theorem fact110 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 2 < 1 ∨ 2 * r.d + 2 < 2 * r.X - 4 := by
  normalize_fact b0 14

private theorem fact111 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 2 < 4 ∨ 4 * (2 * r.d + 2) < 2 * r.X - 4 := by
  normalize_fact b0 17

private theorem fact112 {r : Register} (b0 : Pos r 0) :
    -2 < 2 * r.d - r.Y + 3 ∨ 18 + 2 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact113 {r : Register} (b0 : Pos r 0) :
    -8 < 2 * r.d - r.Y + 3 ∨ 18 + 8 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact114 {r : Register} (b0 : Neg r 5 2) :
    -r.d + r.X - 4 < -2 ∨ 6 < 2 * (r.d + 1) + (-(2 * r.d) + 2 * r.Y) := by
  normalize_fact b0 11

private theorem fact115 {r : Register} (b0 : Neg r 5 2) :
    r.X < r.d + 4 ∨ 2 * r.d + 6 < 2 * r.Y := by
  normalize_fact b0 13

private theorem fact116 {r : Register} (b0 : Neg r 5 2) :
    -r.d + r.X - 4 < 3 ∨ 3 * (r.d + 1) < -(2 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 16

private theorem fact117 {r : Register} (b0 : Pos r 0) :
    -3 < 2 * r.d - r.Y + 3 ∨ 18 + 3 * (3 * r.d + 4) ≤ 3 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact118 {r : Register} (b0 : Neg r 2 3) :
    4 < r.X ∨ 0 < 4 * r.d - 2 * r.Y + 2 := by
  normalize_fact b0 13

private theorem fact119 {r : Register} (b0 : Neg r 3 2) :
    r.X < 5 ∨ 5 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 18

private theorem fact120 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 2 < 2 ∨ 2 * (2 * r.d + 2) < 2 * r.X - 4 := by
  normalize_fact b0 15

private theorem fact121 {r : Register} (b0 : Neg r 5 3) :
    3 * r.d - r.X + 6 < -2 ∨ -(2 * (r.d + 1)) < 2 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 11

private theorem fact122 {r : Register} (b0 : Neg r 5 3) :
    3 * r.d - r.X + 6 < 2 ∨ 2 * (r.d + 1) < 2 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 15

private theorem fact123 {r : Register} (b0 : Neg r 5 3) :
    3 * r.d - r.X + 6 < 3 ∨ 3 * (r.d + 1) < 2 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 16

private theorem fact124 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 4 ≤ 12 := by
  normalize_fact b0 0

private theorem fact125 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 4 < 1 ∨ 2 * r.X + (2 * r.d + 2) < 16 := by
  normalize_fact b0 14

private theorem fact126 {r : Register} (b0 : Neg r 6 2) :
    r.X ≤ 16 := by
  normalize_fact b0 0

private theorem fact127 {r : Register} (b0 : Neg r 6 2) :
    r.X - 4 < -2 ∨ 6 < 2 * (r.d + 1) + (-(4 * r.d) + 2 * r.Y) := by
  normalize_fact b0 11

private theorem fact128 {r : Register} (b0 : Neg r 6 2) :
    r.X < 4 ∨ 4 * r.d + 6 < 2 * r.Y := by
  normalize_fact b0 13

private theorem fact129 {r : Register} (b0 : Neg r 6 2) :
    r.X - 4 < 1 ∨ r.d + 1 < -(4 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 14

private theorem fact130 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 6 ≤ 12 := by
  normalize_fact b0 0

private theorem fact131 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 6 < 5 ∨ 5 * (r.d + 1) < 4 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 18

private theorem fact132 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 6 < 2 ∨ 2 * (r.d + 1) < 4 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 15

private theorem fact133 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 6 < 4 ∨ 4 * (r.d + 1) < 4 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 17

private theorem fact134 {r : Register} (b0 : Neg r 5 2) :
    -r.d + r.X - 4 < 1 ∨ r.d + 1 < -(2 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 14

private theorem fact135 {r : Register} (b0 : Pos r 9) :
    -2 < -r.d + r.Y + 1 ∨ 3 * r.d + 3 * r.X + 6 ≤ -(2 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact136 {r : Register} (b0 : Pos r 9) :
    -12 ≤ r.d + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact137 {r : Register} (b0 : Pos r 9) :
    -4 < 2 * r.d - r.X + 4 ∨ 4 * r.d - 4 * r.Y + 8 ≤ -(4 * (2 * r.d + 3)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact138 {r : Register} (b0 : Pos r 9) :
    -2 < r.d + r.X ∨ 4 * r.Y + 2 * (2 * r.d + 3) ≤ 4 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact139 {r : Register} (b0 : Neg r 2 0) :
    r.Y ≤ 2 * r.d + 12 := by
  normalize_fact b0 0

private theorem fact140 {r : Register} (b0 : Neg r 2 0) :
    r.Y < 2 * r.d + 1 ∨ 2 < r.X := by
  normalize_fact b0 14

private theorem fact141 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d < r.Y ∨ 2 * r.d + 2 < -(2 * r.d) - 2 * r.X + 8 := by
  normalize_fact b0 14

private theorem fact142 {r : Register} (b0 : Pos r 9) :
    -6 < 2 * r.d - r.X + 4 ∨ 4 * r.d - 4 * r.Y + 8 ≤ -(6 * (2 * r.d + 3)) := by
  normalize_fact b0 ⟨3,by decide⟩ 7

private theorem fact143 {r : Register} (b0 : Pos r 9) :
    0 < r.d + r.X ∨ r.Y ≤ r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact144 {r : Register} (b0 : Neg r 4 3) :
    r.d - r.X + 2 < -1 ∨ -1 < 2 * r.d - 2 * r.Y + 2 + r.d := by
  normalize_fact b0 12

private theorem fact145 {r : Register} (b0 : Pos r 9) :
    -1 < -r.d + r.Y + 1 ∨ 3 * r.d + 3 * r.X + 6 + 3 * r.d ≤ -4 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact146 {r : Register} (b0 : Pos r 9) :
    -5 < 3 * r.d - r.Y + 3 ∨ -(3 * r.d) - 3 * r.X + 18 ≤ -(5 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨1,by decide⟩ 8

private theorem fact147 {r : Register} (b0 : Pos r 9) :
    -4 < 3 * r.d - r.Y + 3 ∨ -(3 * r.d) - 3 * r.X + 18 ≤ -(4 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact148 {r : Register} (b0 : Pos r 9) :
    -3 < 3 * r.d - r.Y + 3 ∨ -(3 * r.d) - 3 * r.X + 18 ≤ -(3 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact149 {r : Register} (b0 : Pos r 9) :
    -2 < 3 * r.d - r.Y + 3 ∨ -(3 * r.d) - 3 * r.X + 18 ≤ -(2 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact150 {r : Register} (b0 : Pos r 9) :
    -12 ≤ 2 * r.d - r.X + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact151 {r : Register} (b0 : Pos r 9) :
    -4 < -r.d + r.Y + 1 ∨ 3 * r.d + 3 * r.X + 6 ≤ -(4 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact152 {r : Register} (b0 : Pos r 9) :
    2 < -r.d + r.Y + 1 ∨ 3 * r.d + 3 * r.X + 6 ≤ 2 * (3 * r.d + 4) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact153 {r : Register} (b0 : Pos r 9) :
    3 < -r.d + r.Y + 1 ∨ 3 * r.d + 3 * r.X + 6 ≤ 3 * (3 * r.d + 4) := by
  normalize_fact b0 ⟨0,by decide⟩ 16

private theorem fact154 {r : Register} (b0 : Pos r 9) :
    -2 < 2 * r.d - r.X + 4 ∨ 4 * r.d - 4 * r.Y + 8 ≤ -(2 * (2 * r.d + 3)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact155 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 3 < -2 ∨ -(2 * (r.d + 2)) < -r.d - r.X + 6 := by
  normalize_fact b0 11

private theorem fact156 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 3 < -1 ∨ -2 < -r.d - r.X + 6 + r.d := by
  normalize_fact b0 12

private theorem fact157 {r : Register} (b0 : Neg r 2 1) :
    3 * r.d - r.Y + 3 < 1 ∨ r.d + 2 < -r.d - r.X + 6 := by
  normalize_fact b0 14

private theorem fact158 {r : Register} (b0 : Pos r 9) :
    -1 < 3 * r.d - r.Y + 3 ∨ -(3 * r.d) - 3 * r.X + 18 + 3 * r.d ≤ -4 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact159 {r : Register} (b0 : Pos r 9) :
    0 < 3 * r.d - r.Y + 3 ∨ -(3 * r.d) - 3 * r.X + 18 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact160 {r : Register} (b0 : Neg r 2 2) :
    r.d + r.X < 2 ∨ 4 * r.d + 2 < 2 * r.Y := by
  normalize_fact b0 13

private theorem fact161 {r : Register} (b0 : Neg r 2 2) :
    r.d + r.X - 2 < 2 ∨ 2 * (r.d + 2) < -(4 * r.d) + 2 * r.Y - 2 := by
  normalize_fact b0 15

private theorem fact162 {r : Register} (b0 : Neg r 2 2) :
    r.d + r.X - 2 < 3 ∨ 3 * (r.d + 2) < -(4 * r.d) + 2 * r.Y - 2 := by
  normalize_fact b0 16

private theorem fact163 {r : Register} (b0 : Pos r 9) :
    2 < r.d + r.X ∨ 4 * r.Y ≤ 4 * r.d + 2 * (2 * r.d + 3) := by
  normalize_fact b0 ⟨2,by decide⟩ 15

private theorem fact164 {r : Register} (b0 : Neg r 5 0) :
    r.Y < r.d + 2 ∨ 2 * r.d + 4 < 2 * r.X := by
  normalize_fact b0 13

private theorem fact165 {r : Register} (b0 : Neg r 6 0) :
    r.Y ≤ 2 * r.d + 14 := by
  normalize_fact b0 0

private theorem fact166 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.d) + r.Y - 2 < 3 ∨ 3 * (2 * r.d + 2) < 2 * r.X - 4 := by
  normalize_fact b0 16

private theorem fact167 {r : Register} (b0 : Pos r 9) :
    -5 < -r.d + r.Y + 1 ∨ 3 * r.d + 3 * r.X + 6 ≤ -(5 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨0,by decide⟩ 8

private theorem fact168 {r : Register} (b0 : Pos r 9) :
    -4 < r.d + r.X ∨ 4 * r.Y + 4 * (2 * r.d + 3) ≤ 4 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 9

private theorem fact169 {r : Register} (b0 : Neg r 2 3) :
    4 < r.X + 1 ∨ r.d < 4 * r.d - 2 * r.Y := by
  normalize_fact b0 14

private theorem fact170 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 4 < -1 ∨ 2 * r.X + (-2 + -(2 * r.d)) < 16 := by
  normalize_fact b0 12

private theorem fact171 {r : Register} (b0 : Neg r 6 1) :
    3 * r.d - r.Y + 4 < 0 ∨ 2 * r.X < 16 := by
  normalize_fact b0 13

private theorem fact172 {r : Register} (b0 : Neg r 2 3) :
    6 < r.X ∨ -(2 * (r.d + 2)) < 4 * r.d - 2 * r.Y + 2 := by
  normalize_fact b0 11

private theorem fact173 {r : Register} (b0 : Neg r 6 2) :
    r.X - 4 < 2 ∨ 2 * (r.d + 1) < -(4 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 15

private theorem fact174 {r : Register} (b0 : Neg r 6 2) :
    r.X - 4 < 3 ∨ 3 * (r.d + 1) < -(4 * r.d) + 2 * r.Y - 6 := by
  normalize_fact b0 16

private theorem fact175 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 6 < -2 ∨ -(2 * (r.d + 1)) < 4 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 11

private theorem fact176 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 6 < 0 ∨ 0 < 4 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 13

private theorem fact177 {r : Register} (b0 : Neg r 3 1) :
    r.d - r.Y + 1 < 2 ∨ 2 * r.X + 2 * (2 * r.d + 2) < 8 := by
  normalize_fact b0 15

private theorem fact178 {r : Register} (b0 : Neg r 4 0) :
    r.Y < r.d ∨ 2 * r.d + 2 < 2 * r.d + 2 * r.X + 4 := by
  normalize_fact b0 14

private theorem fact179 {r : Register} (b0 : Pos r 9) :
    r.d < r.Y ∨ 3 * r.d + 3 * r.X + 6 ≤ 3 * r.d + 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact180 {r : Register} (b0 : Neg r 1 2) :
    -(2 * r.d) + r.X - 2 < 6 ∨ 6 * (r.d + 2) < 2 * r.Y - 4 := by
  normalize_fact b0 19

private theorem fact181 {r : Register} (b0 : Neg r 4 1) :
    2 * r.d - r.Y + 1 < -1 ∨ -2 < -(2 * r.d) - 2 * r.X + 8 + 2 * r.d := by
  normalize_fact b0 12

private theorem fact182 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 6 < 1 ∨ r.d + 1 < 4 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 14

private theorem fact183 {r : Register} (b0 : Neg r 4 2) :
    r.d + r.X < 0 ∨ r.d < r.Y := by
  normalize_fact b0 13

private theorem fact184 {r : Register} (b0 : Neg r 4 2) :
    r.d + r.X < 4 ∨ 2 * r.d + 4 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 17

private theorem fact185 {r : Register} (b0 : Neg r 4 2) :
    r.d + r.X < 5 ∨ 2 * r.d + 5 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 18

private theorem fact186 {r : Register} (b0 : Neg r 4 3) :
    r.d - r.X + 2 < -4 ∨ -(4 * (r.d + 1)) < 2 * r.d - 2 * r.Y + 2 := by
  normalize_fact b0 9

private theorem fact187 {r : Register} (b0 : Neg r 4 3) :
    r.d - r.X + 2 < -2 ∨ -(2 * (r.d + 1)) < 2 * r.d - 2 * r.Y + 2 := by
  normalize_fact b0 11

private theorem fact188 {r : Register} (b0 : Neg r 4 3) :
    r.d - r.X + 2 < 1 ∨ r.d + 1 < 2 * r.d - 2 * r.Y + 2 := by
  normalize_fact b0 14

private theorem fact189 {r : Register} (b0 : Pos r 9) :
    -9 < -r.d + r.Y + 1 ∨ 3 * r.d + 3 * r.X + 6 ≤ -(9 * (3 * r.d + 4)) := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact190 {r : Register} (b0 : Neg r 6 3) :
    2 * r.d - r.X + 6 < 3 ∨ 3 * (r.d + 1) < 4 * r.d - 2 * r.Y + 8 := by
  normalize_fact b0 16

private theorem fact191 {r : Register} (b0 : Neg r 3 2) :
    r.X < 6 ∨ 6 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 19

private theorem fact192 {r : Register} (b0 : Pos r 9) :
    0 < -r.d + r.Y + 1 ∨ 3 * r.d + 3 * r.X + 6 ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact193 {r : Register} (b0 : Neg r 3 2) :
    r.X < 7 ∨ 7 * (r.d + 1) < 2 * r.Y := by
  normalize_fact b0 20

private theorem fact194 {r : Register} (b0 : Neg r 3 3) :
    2 * r.d - r.X + 2 < -4 ∨ 2 * r.Y < 2 + 4 * (r.d + 1) := by
  normalize_fact b0 9

private theorem fact195 {r : Register} (b0 : Neg r 1 3) :
    3 * r.d - r.X + 4 < -1 ∨ 2 * r.Y + (-2 + -r.d) < 4 := by
  normalize_fact b0 12

private theorem fact196 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact197 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 < 3 ∨ 3 * (3 * r.d + 4) < 3 * r.X + 6 := by
  normalize_fact b0 16

private theorem fact198 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 < 4 ∨ 4 * (3 * r.d + 4) < 3 * r.X + 6 := by
  normalize_fact b0 17

private theorem fact199 {r : Register} (b0 : Pos r 1) :
    1 < 2 + r.Y ∨ r.X + 2 * (r.d + 2) ≤ 2 * r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact200 {r : Register} (b0 : Pos r 1) :
    1 < r.Y ∨ r.X ≤ 2 * r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact201 {r : Register} (b0 : Pos r 1) :
    1 < r.Y - 1 ∨ r.X ≤ 2 * r.d + (r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact202 {r : Register} (b0 : Pos r 1) :
    2 ≤ -(2 * r.d) + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact203 {r : Register} (b0 : Pos r 1) :
    2 * r.d < r.X ∨ 2 * (r.d + 2) + 2 * r.Y ≤ 4 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact204 {r : Register} (b0 : Pos r 1) :
    -4 < 3 * r.d - r.X + 4 ∨ 4 + 4 * (r.d + 2) ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact205 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 3 < 0 ∨ 3 * r.X < 18 := by
  normalize_fact b0 13

private theorem fact206 {r : Register} (b0 : Pos r 1) :
    -3 < r.d - r.Y + 4 ∨ 2 * r.d - r.X + 6 ≤ -(3 * (r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact207 {r : Register} (b0 : Pos r 1) :
    -12 ≤ 3 * r.d - r.X + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact208 {r : Register} (b0 : Neg r 0 2) :
    r.X ≤ 12 := by
  normalize_fact b0 0

private theorem fact209 {r : Register} (b0 : Neg r 0 2) :
    r.X < 3 ∨ 3 * (2 * r.d + 3) < 4 * r.Y := by
  normalize_fact b0 16

private theorem fact210 {r : Register} (b0 : Pos r 1) :
    1 < 3 + r.Y ∨ r.X + 3 * (r.d + 2) ≤ 2 * r.d := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact211 {r : Register} (b0 : Pos r 1) :
    0 < r.d - r.Y + 4 ∨ 2 * r.d - r.X + 6 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact212 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 4 ≤ 12 := by
  normalize_fact b0 0

private theorem fact213 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 4 < -2 ∨ 4 * r.Y < 8 + 2 * (2 * r.d + 3) := by
  normalize_fact b0 11

private theorem fact214 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 4 < 0 ∨ 4 * r.Y < 8 := by
  normalize_fact b0 13

private theorem fact215 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 4 < 1 ∨ 4 * r.Y + (2 * r.d + 3) < 8 := by
  normalize_fact b0 14

private theorem fact216 {r : Register} (b0 : Pos r 1) :
    -2 < 3 * r.d - r.X + 4 ∨ 4 + 2 * (r.d + 2) ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact217 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y + 1 ≤ 12 := by
  normalize_fact b0 0

private theorem fact218 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y + 1 < 3 ∨ 3 * (3 * r.d + 4) < 3 * r.d + 3 * r.X + 6 := by
  normalize_fact b0 16

private theorem fact219 {r : Register} (b0 : Pos r 2) :
    2 * r.d < r.Y + 2 ∨ r.d + r.X ≤ -(2 * (r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 11

private theorem fact220 {r : Register} (b0 : Pos r 2) :
    2 ≤ r.d + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact221 {r : Register} (b0 : Pos r 2) :
    r.X < 8 ∨ 4 * r.d - 2 * r.Y + 2 ≤ -(4 * (r.d + 2)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact222 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < 0 ∨ 0 < -(3 * r.d) - 3 * r.X + 18 := by
  normalize_fact b0 13

private theorem fact223 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < 1 ∨ 3 * r.d + 4 < -(3 * r.d) - 3 * r.X + 18 := by
  normalize_fact b0 14

private theorem fact224 {r : Register} (b0 : Pos r 2) :
    -3 < 3 * r.d - r.Y + 3 ∨ -r.d - r.X + 6 ≤ -(3 * (r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 10

private theorem fact225 {r : Register} (b0 : Pos r 2) :
    -1 < 3 * r.d - r.Y + 3 ∨ -r.d - r.X + 6 + r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact226 {r : Register} (b0 : Pos r 2) :
    0 < 3 * r.d - r.Y + 3 ∨ -r.d - r.X + 6 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact227 {r : Register} (b0 : Pos r 2) :
    0 < r.d + r.X ∨ 2 * (r.d + 2) + (-(4 * r.d) + 2 * r.Y) ≤ 2 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact228 {r : Register} (b0 : Pos r 2) :
    r.X ≤ 16 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact229 {r : Register} (b0 : Neg r 9 2) :
    r.d + r.X ≤ 12 := by
  normalize_fact b0 0

private theorem fact230 {r : Register} (b0 : Neg r 9 2) :
    r.d + r.X < 2 ∨ 4 * r.d + 2 * (2 * r.d + 3) < 4 * r.Y := by
  normalize_fact b0 15

private theorem fact231 {r : Register} (b0 : Neg r 9 2) :
    r.d + r.X < 4 ∨ 4 * r.d + 4 * (2 * r.d + 3) < 4 * r.Y := by
  normalize_fact b0 17

private theorem fact232 {r : Register} (b0 : Neg r 9 2) :
    r.d + r.X < 5 ∨ 4 * r.d + 5 * (2 * r.d + 3) < 4 * r.Y := by
  normalize_fact b0 18

private theorem fact233 {r : Register} (b0 : Pos r 2) :
    2 * r.d < r.Y + 4 ∨ r.d + r.X ≤ -(4 * (r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact234 {r : Register} (b0 : Pos r 2) :
    -2 < 3 * r.d - r.Y + 3 ∨ -r.d - r.X + 6 ≤ -(2 * (r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact235 {r : Register} (b0 : Pos r 2) :
    2 < r.d + r.X ∨ 2 * r.Y ≤ 4 * r.d + 2 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact236 {r : Register} (b0 : Neg r 9 3) :
    2 * r.d - r.X + 4 ≤ 12 := by
  normalize_fact b0 0

private theorem fact237 {r : Register} (b0 : Neg r 9 3) :
    2 * r.d - r.X + 4 < -1 ∨ -3 < 4 * r.d - 4 * r.Y + 8 + 2 * r.d := by
  normalize_fact b0 12

private theorem fact238 {r : Register} (b0 : Pos r 2) :
    2 * r.d < r.Y ∨ r.d + r.X ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact239 {r : Register} (b0 : Neg r 0 0) :
    r.Y < 0 ∨ 3 * r.d + 4 < 3 * r.X + 6 := by
  normalize_fact b0 14

private theorem fact240 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 < 2 ∨ 2 * (3 * r.d + 4) < 3 * r.X + 6 := by
  normalize_fact b0 15

private theorem fact241 {r : Register} (b0 : Pos r 3) :
    -3 < r.Y + 1 ∨ 2 * r.X + 4 ≤ -(3 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact242 {r : Register} (b0 : Pos r 3) :
    0 < r.Y + 1 ∨ 2 * r.X + 4 ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact243 {r : Register} (b0 : Pos r 3) :
    0 < r.Y ∨ 2 * r.X + 4 ≤ 2 * r.d + 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact244 {r : Register} (b0 : Pos r 3) :
    2 < r.Y + 1 ∨ 2 * r.X + 4 ≤ 2 * (2 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact245 {r : Register} (b0 : Pos r 3) :
    -4 < r.d - r.Y + 1 ∨ 8 + 4 * (2 * r.d + 2) ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact246 {r : Register} (b0 : Pos r 3) :
    -12 ≤ r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact247 {r : Register} (b0 : Pos r 3) :
    -2 < r.X ∨ 2 * r.Y ≤ -(2 * (r.d + 1)) := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact248 {r : Register} (b0 : Pos r 3) :
    -12 ≤ 2 * r.d - r.X + 2 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact249 {r : Register} (b0 : Pos r 3) :
    -4 < 2 * r.d - r.X + 2 ∨ 2 + 4 * (r.d + 1) ≤ 2 * r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact250 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 3 ≤ 12 := by
  normalize_fact b0 0

private theorem fact251 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 3 < 2 ∨ 3 * r.X + 2 * (3 * r.d + 4) < 18 := by
  normalize_fact b0 15

private theorem fact252 {r : Register} (b0 : Neg r 0 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 13

private theorem fact253 {r : Register} (b0 : Neg r 0 2) :
    r.X < 2 ∨ 2 * (2 * r.d + 3) < 4 * r.Y := by
  normalize_fact b0 15

private theorem fact254 {r : Register} (b0 : Pos r 3) :
    -4 < r.Y + 1 ∨ 2 * r.X + 4 ≤ -(4 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact255 {r : Register} (b0 : Pos r 3) :
    -2 < r.d - r.Y + 1 ∨ 8 + 2 * (2 * r.d + 2) ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact256 {r : Register} (b0 : Pos r 3) :
    0 < r.d - r.Y + 1 ∨ 8 ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact257 {r : Register} (b0 : Pos r 3) :
    0 < r.X ∨ 2 * r.Y ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact258 {r : Register} (b0 : Neg r 9 0) :
    r.Y < r.d ∨ 3 * r.d + 4 < 3 * r.d + 3 * r.X + 6 := by
  normalize_fact b0 14

private theorem fact259 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y + 1 < 2 ∨ 2 * (3 * r.d + 4) < 3 * r.d + 3 * r.X + 6 := by
  normalize_fact b0 15

private theorem fact260 {r : Register} (b0 : Pos r 4) :
    -3 < -r.d + r.Y + 1 ∨ 2 * r.d + 2 * r.X + 4 ≤ -(3 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact261 {r : Register} (b0 : Pos r 4) :
    0 < -r.d + r.Y + 1 ∨ 2 * r.d + 2 * r.X + 4 ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 13

private theorem fact262 {r : Register} (b0 : Pos r 4) :
    r.d < r.Y ∨ 2 * r.d + 2 * r.X + 4 ≤ 2 * r.d + 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 14

private theorem fact263 {r : Register} (b0 : Pos r 4) :
    2 < -r.d + r.Y + 1 ∨ 2 * r.d + 2 * r.X + 4 ≤ 2 * (2 * r.d + 2) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact264 {r : Register} (b0 : Pos r 4) :
    -4 < 2 * r.d - r.Y + 1 ∨ -(2 * r.d) - 2 * r.X + 8 ≤ -(4 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact265 {r : Register} (b0 : Pos r 4) :
    -12 ≤ r.d + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact266 {r : Register} (b0 : Pos r 4) :
    -2 < r.d + r.X ∨ 2 * r.Y + 2 * (r.d + 1) ≤ 2 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact267 {r : Register} (b0 : Pos r 4) :
    -12 ≤ r.d - r.X + 2 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact268 {r : Register} (b0 : Pos r 4) :
    -4 < r.d - r.X + 2 ∨ 2 * r.d - 2 * r.Y + 2 ≤ -(4 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact269 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 ≤ 12 := by
  normalize_fact b0 0

private theorem fact270 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < 2 ∨ 2 * (3 * r.d + 4) < -(3 * r.d) - 3 * r.X + 18 := by
  normalize_fact b0 15

private theorem fact271 {r : Register} (b0 : Neg r 9 2) :
    r.d + r.X < 0 ∨ r.d < r.Y := by
  normalize_fact b0 13

private theorem fact272 {r : Register} (b0 : Neg r 9 2) :
    r.d + r.X < 3 ∨ 4 * r.d + 3 * (2 * r.d + 3) < 4 * r.Y := by
  normalize_fact b0 16

private theorem fact273 {r : Register} (b0 : Pos r 4) :
    -4 < -r.d + r.Y + 1 ∨ 2 * r.d + 2 * r.X + 4 ≤ -(4 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact274 {r : Register} (b0 : Pos r 4) :
    -2 < 2 * r.d - r.Y + 1 ∨ -(2 * r.d) - 2 * r.X + 8 ≤ -(2 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact275 {r : Register} (b0 : Pos r 4) :
    0 < 2 * r.d - r.Y + 1 ∨ -(2 * r.d) - 2 * r.X + 8 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact276 {r : Register} (b0 : Pos r 4) :
    0 < r.d + r.X ∨ r.Y ≤ r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 13

private theorem fact277 {r : Register} (b0 : Neg r 9 3) :
    2 * r.d - r.X + 4 < 1 ∨ 2 * r.d + 3 < 4 * r.d - 4 * r.Y + 8 := by
  normalize_fact b0 14

private theorem fact278 {r : Register} (b0 : Pos r 5) :
    2 < 3 + (-r.d + r.Y) ∨ 3 * (2 * r.d + 2) + (-(2 * r.d) + 2 * r.X) ≤ 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact279 {r : Register} (b0 : Pos r 5) :
    4 ≤ -r.d + r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact280 {r : Register} (b0 : Pos r 5) :
    -2 < 3 * r.d - r.X + 6 ∨ 2 * r.d - 2 * r.Y + 8 ≤ -(2 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact281 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 3 < -2 ∨ 3 * r.X < 18 + 2 * (3 * r.d + 4) := by
  normalize_fact b0 11

private theorem fact282 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 3 < -1 ∨ 3 * r.X + (-4 + -(3 * r.d)) < 18 := by
  normalize_fact b0 12

private theorem fact283 {r : Register} (b0 : Pos r 5) :
    -4 < 2 * r.d - r.Y + 4 ∨ 2 * r.d - 2 * r.X + 16 ≤ -(4 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact284 {r : Register} (b0 : Pos r 5) :
    -2 < 2 * r.d - r.Y + 4 ∨ 2 * r.d - 2 * r.X + 16 ≤ -(2 * (2 * r.d + 2)) := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact285 {r : Register} (b0 : Pos r 5) :
    -1 < 2 * r.d - r.Y + 4 ∨ 2 * r.d - 2 * r.X + 16 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact286 {r : Register} (b0 : Pos r 5) :
    0 < 2 * r.d - r.Y + 4 ∨ 2 * r.d - 2 * r.X + 16 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact287 {r : Register} (b0 : Pos r 5) :
    4 < 2 + (-r.d + r.X) ∨ 2 * (r.d + 1) + (-(2 * r.d) + 2 * r.Y) ≤ 6 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact288 {r : Register} (b0 : Pos r 5) :
    -12 ≤ 3 * r.d - r.X + 6 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact289 {r : Register} (b0 : Pos r 5) :
    -4 < 3 * r.d - r.X + 6 ∨ 2 * r.d - 2 * r.Y + 8 ≤ -(4 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact290 {r : Register} (b0 : Neg r 0 2) :
    r.X < 5 ∨ 5 * (2 * r.d + 3) < 4 * r.Y := by
  normalize_fact b0 18

private theorem fact291 {r : Register} (b0 : Pos r 5) :
    2 < 4 + (-r.d + r.Y) ∨ 4 * (2 * r.d + 2) + (-(2 * r.d) + 2 * r.X) ≤ 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact292 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 4 < -4 ∨ 4 * r.Y < 8 + 4 * (2 * r.d + 3) := by
  normalize_fact b0 9

private theorem fact293 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 4 < -1 ∨ 4 * r.Y + (-3 + -(2 * r.d)) < 8 := by
  normalize_fact b0 12

private theorem fact294 {r : Register} (b0 : Pos r 5) :
    2 < 1 + (-r.d + r.Y) ∨ -(2 * r.d) + 2 * r.X - 4 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact295 {r : Register} (b0 : Pos r 5) :
    2 < -r.d + r.Y - 2 ∨ 2 * r.X ≤ 2 * r.d + (2 * (2 * r.d + 2) + 4) := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact296 {r : Register} (b0 : Neg r 9 0) :
    -r.d + r.Y + 1 < 4 ∨ 4 * (3 * r.d + 4) < 3 * r.d + 3 * r.X + 6 := by
  normalize_fact b0 17

private theorem fact297 {r : Register} (b0 : Pos r 6) :
    2 < 3 + (-(2 * r.d) + r.Y) ∨ 3 * (2 * r.d + 2) + 2 * r.X ≤ 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 10

private theorem fact298 {r : Register} (b0 : Pos r 6) :
    4 ≤ r.X + 12 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact299 {r : Register} (b0 : Pos r 6) :
    -2 < 2 * r.d - r.X + 6 ∨ 4 * r.d - 2 * r.Y + 8 ≤ -(2 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 11

private theorem fact300 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < -2 ∨ -(2 * (3 * r.d + 4)) < -(3 * r.d) - 3 * r.X + 18 := by
  normalize_fact b0 11

private theorem fact301 {r : Register} (b0 : Neg r 9 1) :
    3 * r.d - r.Y + 3 < -1 ∨ -4 < -(3 * r.d) - 3 * r.X + 18 + 3 * r.d := by
  normalize_fact b0 12

private theorem fact302 {r : Register} (b0 : Pos r 6) :
    -4 < 3 * r.d - r.Y + 4 ∨ 16 + 4 * (2 * r.d + 2) ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 9

private theorem fact303 {r : Register} (b0 : Pos r 6) :
    -2 < 3 * r.d - r.Y + 4 ∨ 16 + 2 * (2 * r.d + 2) ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 11

private theorem fact304 {r : Register} (b0 : Pos r 6) :
    -1 < 3 * r.d - r.Y + 4 ∨ -(2 * r.X) + 16 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨1,by decide⟩ 12

private theorem fact305 {r : Register} (b0 : Pos r 6) :
    0 < 3 * r.d - r.Y + 4 ∨ 16 ≤ 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 13

private theorem fact306 {r : Register} (b0 : Pos r 6) :
    4 < 2 + r.X ∨ 2 * (r.d + 1) + (-(4 * r.d) + 2 * r.Y) ≤ 6 := by
  normalize_fact b0 ⟨2,by decide⟩ 11

private theorem fact307 {r : Register} (b0 : Pos r 6) :
    -12 ≤ 2 * r.d - r.X + 6 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact308 {r : Register} (b0 : Pos r 6) :
    -4 < 2 * r.d - r.X + 6 ∨ 4 * r.d - 2 * r.Y + 8 ≤ -(4 * (r.d + 1)) := by
  normalize_fact b0 ⟨3,by decide⟩ 9

private theorem fact309 {r : Register} (b0 : Pos r 6) :
    2 < 4 + (-(2 * r.d) + r.Y) ∨ 4 * (2 * r.d + 2) + 2 * r.X ≤ 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 9

private theorem fact310 {r : Register} (b0 : Neg r 9 3) :
    2 * r.d - r.X + 4 < -4 ∨ -(4 * (2 * r.d + 3)) < 4 * r.d - 4 * r.Y + 8 := by
  normalize_fact b0 9

private theorem fact311 {r : Register} (b0 : Neg r 9 3) :
    2 * r.d - r.X + 4 < -2 ∨ -(2 * (2 * r.d + 3)) < 4 * r.d - 4 * r.Y + 8 := by
  normalize_fact b0 11

private theorem fact312 {r : Register} (b0 : Pos r 6) :
    2 < 1 + (-(2 * r.d) + r.Y) ∨ 2 * r.X - 4 + 2 * r.d ≤ -2 := by
  normalize_fact b0 ⟨0,by decide⟩ 12

private theorem fact313 {r : Register} (b0 : Pos r 6) :
    2 < -(2 * r.d) + r.Y - 2 ∨ 2 * r.X ≤ 2 * (2 * r.d + 2) + 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 15

private theorem fact314 {r : Register} (b0 : Pos r 10) :
    0 ≤ -r.d - r.X + r.Y := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact315 {r : Register} (b0 : Pos r 10) :
    r.d + 1 ≤ r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact316 {r : Register} (b0 : Pos r 10) :
    0 ≤ r.d - r.Y + 2 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact317 {r : Register} (b0 : Pos r 10) :
    r.Y ≤ r.d + r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact318 {r : Register} (b0 : Neg r 9 2) :
    r.d + r.X < 1 ∨ 4 * r.d + (2 * r.d + 3) < 4 * r.Y := by
  normalize_fact b0 14

private theorem fact319 {r : Register} (b0 : Neg r 9 3) :
    2 * r.d - r.X + 4 < 0 ∨ 0 < 4 * r.d - 4 * r.Y + 8 := by
  normalize_fact b0 13

private theorem fact320 {r : Register} (b0 : Pos r 11) :
    0 ≤ -r.X + r.Y + 3 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact321 {r : Register} (b0 : Pos r 11) :
    2 * r.d + 3 ≤ r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact322 {r : Register} (b0 : Pos r 11) :
    3 ≤ r.X - r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact323 {r : Register} (b0 : Pos r 11) :
    0 ≤ 2 * r.d - r.Y + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact324 {r : Register} (b0 : Neg r 0 3) :
    3 * r.d - r.X + 4 < -3 ∨ 4 * r.Y < 8 + 3 * (2 * r.d + 3) := by
  normalize_fact b0 10

private theorem fact325 {r : Register} (b0 : Pos r 12) :
    0 ≤ r.d - r.X + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact326 {r : Register} (b0 : Pos r 12) :
    r.d + 3 ≤ r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact327 {r : Register} (b0 : Pos r 12) :
    0 ≤ 2 * r.d - r.Y + 2 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact328 {r : Register} (b0 : Pos r 12) :
    r.d + 4 ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact329 {r : Register} (b0 : Neg r 0 2) :
    r.X < 4 ∨ 2 * r.d + 3 < r.Y := by
  normalize_fact b0 17

private theorem fact330 {r : Register} (b0 : Pos r 13) :
    r.d + 1 ≤ r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact331 {r : Register} (b0 : Pos r 13) :
    0 ≤ r.d - r.Y + 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact332 {r : Register} (b0 : Pos r 13) :
    r.Y ≤ r.d + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact333 {r : Register} (b0 : Pos r 13) :
    r.X ≤ r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact334 {r : Register} (b0 : Neg r 0 1) :
    2 * r.d - r.Y + 3 < 1 ∨ 3 * r.X + (3 * r.d + 4) < 18 := by
  normalize_fact b0 14

private theorem fact335 {r : Register} (b0 : Pos r 14) :
    2 * r.d + 4 ≤ r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact336 {r : Register} (b0 : Pos r 14) :
    0 ≤ 2 * r.d - r.Y + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact337 {r : Register} (b0 : Pos r 14) :
    3 ≤ r.d + r.X - r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact338 {r : Register} (b0 : Pos r 14) :
    0 ≤ -r.X + r.Y + 3 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact339 {r : Register} (b0 : Pos r 15) :
    2 ≤ 2 * r.d + r.X - r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact340 {r : Register} (b0 : Pos r 15) :
    0 ≤ r.d - r.X + r.Y + 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact341 {r : Register} (b0 : Pos r 15) :
    r.d + 2 ≤ r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact342 {r : Register} (b0 : Pos r 15) :
    0 ≤ 2 * r.d - r.X + 5 := by
  normalize_fact b0 ⟨5,by decide⟩ 0

private theorem fact343 {r : Register} (b0 : Pos r 15) :
    0 ≤ 2 * r.d - r.Y + 3 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact344 {r : Register} (b0 : Pos r 15) :
    3 ≤ r.X := by
  normalize_fact b0 ⟨4,by decide⟩ 0

private theorem cell0 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 n_1_0
  have f4 := fact4 n_1_0; have f5 := fact5 n_1_0; have f6 := fact6 n_1_0; have f7 := fact7 n_1_0
  have f8 := fact8 p; have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p
  have f12 := fact12 p; have f13 := fact13 p; have f14 := fact14 p; have f15 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell1 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact16 n_1_1
  have f4 := fact17 n_1_1; have f5 := fact18 n_1_1; have f6 := fact19 n_2_0; have f7 := fact20 n_4_0
  have f8 := fact21 n_4_0; have f9 := fact22 n_4_0; have f10 := fact23 n_4_0; have f11 := fact8 p
  have f12 := fact13 p; have f13 := fact14 p; have f14 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell2 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 n_2_0
  have f4 := fact19 n_2_0; have f5 := fact25 n_4_1; have f6 := fact26 n_4_1; have f7 := fact27 n_4_1
  have f8 := fact28 p; have f9 := fact14 p; have f10 := fact29 p; have f11 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell3 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact24 n_2_0; have f5 := fact30 n_4_2; have f6 := fact31 n_4_2; have f7 := fact8 p
  have f8 := fact13 p; have f9 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell4 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_3 : Neg r 4 3) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact32 n_1_1
  have f4 := fact16 n_1_1; have f5 := fact17 n_1_1; have f6 := fact18 n_1_1; have f7 := fact19 n_2_0
  have f8 := fact33 n_4_3; have f9 := fact34 n_5_0; have f10 := fact35 n_5_0
  have f11 := fact36 n_5_0; have f12 := fact14 p; have f13 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell5 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_3 : Neg r 4 3) (n_5_1 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact32 n_1_1
  have f4 := fact18 n_1_1; have f5 := fact19 n_2_0; have f6 := fact33 n_4_3; have f7 := fact37 n_5_1
  have f8 := fact28 p; have f9 := fact14 p; have f10 := fact29 p; have f11 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell6 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_3 : Neg r 4 3) (n_12_0 : Neg r 12 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact24 n_2_0; have f5 := fact38 n_4_3; have f6 := fact33 n_4_3
  have f7 := fact39 n_12_0; have f8 := fact40 p; have f9 := fact41 p; have f10 := fact13 p
  have f11 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell7 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_5_2 : Neg r 5 2) (n_12_1 : Neg r 12 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 n_2_0
  have f4 := fact42 n_5_2; have f5 := fact43 n_5_2; have f6 := fact44 n_12_1
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell8 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (n_12_2 : Neg r 12 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact45 n_1_1; have f2 := fact18 n_1_1; have f3 := fact38 n_4_3
  have f4 := fact33 n_4_3; have f5 := fact46 n_12_2; have f6 := fact41 p; have f7 := fact14 p
  have f8 := fact47 p; have f9 := fact1 h; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell9 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_5_2 : Neg r 5 2) (n_12_3 : Neg r 12 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact48 n_2_0; have f2 := fact19 n_2_0; have f3 := fact42 n_5_2
  have f4 := fact43 n_5_2; have f5 := fact49 n_12_3; have f6 := fact50 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell10 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact16 n_1_1
  have f4 := fact45 n_1_1; have f5 := fact19 n_2_0; have f6 := fact51 n_5_3; have f7 := fact52 n_5_3
  have f8 := fact53 n_5_3; have f9 := fact28 p; have f10 := fact29 p; have f11 := fact15 p
  have f12 := fact54 p; have f13 := fact47 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell11 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact55 n_1_2; have f2 := fact56 n_3_0; have f3 := fact57 n_3_0
  have f4 := fact58 n_3_0; have f5 := fact59 n_3_0; have f6 := fact8 p; have f7 := fact9 p
  have f8 := fact10 p; have f9 := fact11 p; have f10 := fact13 p; have f11 := fact14 p
  have f12 := fact1 h; have f13 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell12 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact60 n_1_2
  have f4 := fact19 n_2_0; have f5 := fact61 n_3_1; have f6 := fact62 n_3_1; have f7 := fact63 n_3_1
  have f8 := fact20 n_4_0; have f9 := fact64 n_4_0; have f10 := fact21 n_4_0
  have f11 := fact22 n_4_0; have f12 := fact8 p; have f13 := fact13 p; have f14 := fact14 p
  have f15 := fact15 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell13 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact65 n_1_2
  have f4 := fact24 n_2_0; have f5 := fact19 n_2_0; have f6 := fact25 n_4_1; have f7 := fact26 n_4_1
  have f8 := fact27 n_4_1; have f9 := fact66 p; have f10 := fact14 p; have f11 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell14 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact24 n_2_0; have f2 := fact30 n_4_2; have f3 := fact31 n_4_2
  have f4 := fact40 p; have f5 := fact13 p; have f6 := fact14 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell15 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_15_0 : Neg r 15 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact38 n_4_3; have f3 := fact67 n_15_0
  have f4 := fact68 p; have f5 := fact69 p; have f6 := fact50 p; have f7 := fact70 p
  have f8 := fact71 p; have f9 := fact29 p; have f10 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell16 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_15_1 : Neg r 15 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact65 n_1_2
  have f4 := fact60 n_1_2; have f5 := fact19 n_2_0; have f6 := fact61 n_3_1; have f7 := fact62 n_3_1
  have f8 := fact72 n_15_1; have f9 := fact73 p; have f10 := fact9 p; have f11 := fact10 p
  have f12 := fact66 p; have f13 := fact13 p; have f14 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell17 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_15_2 : Neg r 15 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact74 n_1_2; have f3 := fact62 n_3_1
  have f4 := fact63 n_3_1; have f5 := fact38 n_4_3; have f6 := fact33 n_4_3
  have f7 := fact75 n_15_2; have f8 := fact41 p; have f9 := fact14 p; have f10 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell18 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_15_3 : Neg r 15 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact65 n_1_2
  have f4 := fact19 n_2_0; have f5 := fact76 n_15_3; have f6 := fact66 p; have f7 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell19 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_15_4 : Neg r 15 4) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact63 n_3_1; have f2 := fact33 n_4_3; have f3 := fact77 n_15_4
  have f4 := fact78 p; have f5 := fact13 p; have f6 := fact14 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell20 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_15_5 : Neg r 15 5) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact65 n_1_2
  have f4 := fact60 n_1_2; have f5 := fact19 n_2_0; have f6 := fact79 n_15_5; have f7 := fact66 p
  have f8 := fact15 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell21 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact48 n_2_0; have f3 := fact80 n_3_2
  have f4 := fact81 n_3_2; have f5 := fact82 n_3_2; have f6 := fact83 n_3_2; have f7 := fact8 p
  have f8 := fact13 p; have f9 := fact14 p; have f10 := fact70 p; have f11 := fact71 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell22 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact65 n_1_2
  have f4 := fact84 n_1_2; have f5 := fact74 n_1_2; have f6 := fact60 n_1_2; have f7 := fact19 n_2_0
  have f8 := fact85 n_3_3; have f9 := fact86 n_3_3; have f10 := fact87 n_3_3
  have f11 := fact88 n_3_3; have f12 := fact41 p; have f13 := fact66 p; have f14 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell23 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_0 : Neg r 2 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact89 n_1_3
  have f4 := fact90 n_1_3; have f5 := fact91 n_1_3; have f6 := fact92 n_1_3; have f7 := fact19 n_2_0
  have f8 := fact10 p; have f9 := fact12 p; have f10 := fact28 p; have f11 := fact29 p
  have f12 := fact15 p; have f13 := fact54 p; have f14 := fact47 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell24 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact93 n_2_1; have f3 := fact94 n_2_1
  have f4 := fact28 p; have f5 := fact70 p; have f6 := fact29 p; have f7 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell25 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact95 n_2_2; have f2 := fact96 n_2_2; have f3 := fact40 p
  have f4 := fact69 p; have f5 := fact13 p; have f6 := fact14 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell26 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_2_3 : Neg r 2 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 n_1_0
  have f4 := fact4 n_1_0; have f5 := fact5 n_1_0; have f6 := fact6 n_1_0; have f7 := fact7 n_1_0
  have f8 := fact97 n_2_3; have f9 := fact98 n_2_3; have f10 := fact8 p; have f11 := fact9 p
  have f12 := fact10 p; have f13 := fact11 p; have f14 := fact12 p; have f15 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell27 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_3 : Neg r 2 3) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact16 n_1_1; have f3 := fact17 n_1_1
  have f4 := fact45 n_1_1; have f5 := fact98 n_2_3; have f6 := fact34 n_5_0; have f7 := fact99 n_5_0
  have f8 := fact35 n_5_0; have f9 := fact36 n_5_0; have f10 := fact8 p; have f11 := fact13 p
  have f12 := fact71 p; have f13 := fact15 p; have f14 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell28 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_0 : Neg r 3 0) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact74 n_1_2; have f2 := fact97 n_2_3; have f3 := fact98 n_2_3
  have f4 := fact56 n_3_0; have f5 := fact57 n_3_0; have f6 := fact58 n_3_0; have f7 := fact59 n_3_0
  have f8 := fact36 n_5_0; have f9 := fact8 p; have f10 := fact9 p; have f11 := fact10 p
  have f12 := fact11 p; have f13 := fact54 p; have f14 := fact1 h; have f15 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell29 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_15_0 : Neg r 15 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact65 n_1_2; have f3 := fact100 n_3_1
  have f4 := fact67 n_15_0; have f5 := fact68 p; have f6 := fact69 p; have f7 := fact50 p
  have f8 := fact101 p; have f9 := fact14 p; have f10 := fact70 p; have f11 := fact71 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell30 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_5_0 : Neg r 5 0) (n_15_1 : Neg r 15 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact74 n_1_2; have f3 := fact62 n_3_1
  have f4 := fact34 n_5_0; have f5 := fact36 n_5_0; have f6 := fact72 n_15_1; have f7 := fact73 p
  have f8 := fact9 p; have f9 := fact10 p; have f10 := fact13 p; have f11 := fact15 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell31 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_15_2 : Neg r 15 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact97 n_2_3; have f3 := fact102 n_2_3
  have f4 := fact98 n_2_3; have f5 := fact62 n_3_1; have f6 := fact63 n_3_1
  have f7 := fact75 n_15_2; have f8 := fact8 p; have f9 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell32 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_5_0 : Neg r 5 0) (n_15_3 : Neg r 15 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact65 n_1_2; have f2 := fact36 n_5_0; have f3 := fact76 n_15_3
  have f4 := fact66 p; have f5 := fact15 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell33 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_15_4 : Neg r 15 4) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact97 n_2_3; have f2 := fact102 n_2_3; have f3 := fact98 n_2_3
  have f4 := fact63 n_3_1; have f5 := fact77 n_15_4; have f6 := fact8 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell34 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_5_0 : Neg r 5 0) (n_15_5 : Neg r 15 5) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact74 n_1_2; have f2 := fact34 n_5_0; have f3 := fact36 n_5_0
  have f4 := fact79 n_15_5; have f5 := fact15 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell35 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact97 n_2_3; have f3 := fact98 n_2_3
  have f4 := fact80 n_3_2; have f5 := fact82 n_3_2; have f6 := fact103 n_3_2
  have f7 := fact35 n_5_0; have f8 := fact8 p; have f9 := fact71 p; have f10 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell36 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_3 : Neg r 3 3) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact74 n_1_2; have f3 := fact98 n_2_3
  have f4 := fact85 n_3_3; have f5 := fact104 n_3_3; have f6 := fact87 n_3_3
  have f7 := fact88 n_3_3; have f8 := fact34 n_5_0; have f9 := fact36 n_5_0; have f10 := fact41 p
  have f11 := fact9 p; have f12 := fact10 p; have f13 := fact15 p; have f14 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell37 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact89 n_1_3
  have f4 := fact90 n_1_3; have f5 := fact91 n_1_3; have f6 := fact92 n_1_3; have f7 := fact34 n_5_0
  have f8 := fact36 n_5_0; have f9 := fact10 p; have f10 := fact12 p; have f11 := fact15 p
  have f12 := fact54 p; have f13 := fact47 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell38 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_5_1 : Neg r 5 1) (n_6_0 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact105 n_2_3; have f2 := fact106 n_5_1; have f3 := fact107 n_5_1
  have f4 := fact108 n_5_1; have f5 := fact37 n_5_1; have f6 := fact109 n_5_1
  have f7 := fact110 n_6_0; have f8 := fact111 n_6_0; have f9 := fact28 p; have f10 := fact112 p
  have f11 := fact69 p; have f12 := fact29 p; have f13 := fact15 p; have f14 := fact1 h
  have f15 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell39 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_0 : Neg r 3 0) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact97 n_2_3; have f3 := fact98 n_2_3
  have f4 := fact56 n_3_0; have f5 := fact57 n_3_0; have f6 := fact58 n_3_0; have f7 := fact43 n_5_2
  have f8 := fact8 p; have f9 := fact9 p; have f10 := fact10 p; have f11 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell40 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_15_0 : Neg r 15 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact97 n_2_3; have f3 := fact67 n_15_0
  have f4 := fact113 p; have f5 := fact69 p; have f6 := fact50 p; have f7 := fact14 p
  have f8 := fact70 p; have f9 := fact71 p; have f10 := fact29 p; have f11 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell41 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (n_15_1 : Neg r 15 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact42 n_5_2; have f3 := fact114 n_5_2
  have f4 := fact115 n_5_2; have f5 := fact43 n_5_2; have f6 := fact116 n_5_2
  have f7 := fact72 n_15_1; have f8 := fact73 p; have f9 := fact9 p; have f10 := fact10 p
  have f11 := fact117 p; have f12 := fact13 p; have f13 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell42 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (n_15_3 : Neg r 15 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact42 n_5_2; have f2 := fact116 n_5_2; have f3 := fact76 n_15_3
  have f4 := fact117 p; have f5 := fact69 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell43 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (n_15_5 : Neg r 15 5) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact42 n_5_2; have f2 := fact116 n_5_2; have f3 := fact79 n_15_5
  have f4 := fact117 p; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell44 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_6_0 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact97 n_2_3; have f3 := fact118 n_2_3
  have f4 := fact98 n_2_3; have f5 := fact80 n_3_2; have f6 := fact82 n_3_2; have f7 := fact83 n_3_2
  have f8 := fact119 n_3_2; have f9 := fact120 n_6_0; have f10 := fact8 p; have f11 := fact71 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell45 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_3 : Neg r 3 3) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact98 n_2_3; have f2 := fact85 n_3_3; have f3 := fact104 n_3_3
  have f4 := fact87 n_3_3; have f5 := fact88 n_3_3; have f6 := fact42 n_5_2
  have f7 := fact116 n_5_2; have f8 := fact41 p; have f9 := fact9 p; have f10 := fact10 p
  have f11 := fact117 p; have f12 := fact1 h; have f13 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell46 {r : Register} (h : Frame r) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact51 n_5_3
  have f4 := fact121 n_5_3; have f5 := fact52 n_5_3; have f6 := fact122 n_5_3
  have f7 := fact123 n_5_3; have f8 := fact10 p; have f9 := fact12 p; have f10 := fact28 p
  have f11 := fact29 p; have f12 := fact15 p; have f13 := fact54 p; have f14 := fact47 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell47 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_6_1 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact102 n_2_3; have f2 := fact124 n_6_1; have f3 := fact125 n_6_1
  have f4 := fact28 p; have f5 := fact29 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell48 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_6_2 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact97 n_2_3; have f3 := fact118 n_2_3
  have f4 := fact98 n_2_3; have f5 := fact126 n_6_2; have f6 := fact127 n_6_2
  have f7 := fact128 n_6_2; have f8 := fact129 n_6_2; have f9 := fact8 p; have f10 := fact112 p
  have f11 := fact71 p; have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell49 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 n_1_0; have f3 := fact6 n_1_0
  have f4 := fact7 n_1_0; have f5 := fact130 n_6_3; have f6 := fact131 n_6_3; have f7 := fact9 p
  have f8 := fact11 p; have f9 := fact12 p; have f10 := fact15 p; have f11 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell50 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_5_0 : Neg r 5 0) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact16 n_1_1; have f3 := fact17 n_1_1
  have f4 := fact34 n_5_0; have f5 := fact36 n_5_0; have f6 := fact130 n_6_3
  have f7 := fact132 n_6_3; have f8 := fact131 n_6_3; have f9 := fact9 p; have f10 := fact15 p
  have f11 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell51 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_5_0 : Neg r 5 0) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact84 n_1_2; have f3 := fact74 n_1_2
  have f4 := fact34 n_5_0; have f5 := fact36 n_5_0; have f6 := fact130 n_6_3
  have f7 := fact133 n_6_3; have f8 := fact131 n_6_3; have f9 := fact9 p; have f10 := fact15 p
  have f11 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell52 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact106 n_5_1; have f2 := fact107 n_5_1; have f3 := fact108 n_5_1
  have f4 := fact37 n_5_1; have f5 := fact131 n_6_3; have f6 := fact28 p; have f7 := fact117 p
  have f8 := fact112 p; have f9 := fact69 p; have f10 := fact29 p; have f11 := fact15 p
  have f12 := fact1 h; have f13 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell53 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact42 n_5_2; have f2 := fact134 n_5_2; have f3 := fact43 n_5_2
  have f4 := fact116 n_5_2; have f5 := fact130 n_6_3; have f6 := fact131 n_6_3; have f7 := fact9 p
  have f8 := fact117 p; have f9 := fact112 p; have f10 := fact1 h; have f11 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell54 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 n_1_0; have f3 := fact6 n_1_0
  have f4 := fact135 p; have f5 := fact136 p; have f6 := fact137 p; have f7 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell55 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact17 n_1_1
  have f4 := fact18 n_1_1; have f5 := fact20 n_4_0; have f6 := fact21 n_4_0; have f7 := fact22 n_4_0
  have f8 := fact135 p; have f9 := fact136 p; have f10 := fact138 p; have f11 := fact137 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell56 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact139 n_2_0; have f5 := fact140 n_2_0; have f6 := fact24 n_2_0
  have f7 := fact19 n_2_0; have f8 := fact26 n_4_1; have f9 := fact27 n_4_1
  have f10 := fact141 n_4_1; have f11 := fact135 p; have f12 := fact136 p; have f13 := fact138 p
  have f14 := fact142 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell57 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact24 n_2_0; have f5 := fact30 n_4_2; have f6 := fact31 n_4_2; have f7 := fact135 p
  have f8 := fact136 p; have f9 := fact138 p; have f10 := fact143 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell58 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_3 : Neg r 4 3) (n_15_0 : Neg r 15 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact24 n_2_0; have f5 := fact38 n_4_3; have f6 := fact144 n_4_3
  have f7 := fact33 n_4_3; have f8 := fact67 n_15_0; have f9 := fact145 p; have f10 := fact146 p
  have f11 := fact147 p; have f12 := fact148 p; have f13 := fact149 p; have f14 := fact138 p
  have f15 := fact150 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell59 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_15_1 : Neg r 15 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact139 n_2_0; have f3 := fact72 n_15_1
  have f4 := fact151 p; have f5 := fact152 p; have f6 := fact153 p; have f7 := fact136 p
  have f8 := fact142 p; have f9 := fact137 p; have f10 := fact154 p; have f11 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell60 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (n_15_2 : Neg r 15 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact38 n_4_3; have f5 := fact75 n_15_2; have f6 := fact145 p; have f7 := fact138 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell61 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_15_3 : Neg r 15 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact139 n_2_0; have f2 := fact19 n_2_0; have f3 := fact76 n_15_3
  have f4 := fact142 p; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell62 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (n_15_4 : Neg r 15 4) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact38 n_4_3; have f5 := fact33 n_4_3; have f6 := fact77 n_15_4; have f7 := fact145 p
  have f8 := fact138 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell63 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_15_5 : Neg r 15 5) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact139 n_2_0; have f2 := fact19 n_2_0; have f3 := fact79 n_15_5
  have f4 := fact142 p; have f5 := fact154 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell64 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact93 n_2_1
  have f4 := fact155 n_2_1; have f5 := fact156 n_2_1; have f6 := fact94 n_2_1
  have f7 := fact157 n_2_1; have f8 := fact146 p; have f9 := fact148 p; have f10 := fact149 p
  have f11 := fact158 p; have f12 := fact159 p; have f13 := fact138 p; have f14 := fact150 p
  have f15 := fact142 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell65 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_2 : Neg r 2 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact95 n_2_2; have f5 := fact160 n_2_2; have f6 := fact161 n_2_2
  have f7 := fact162 n_2_2; have f8 := fact135 p; have f9 := fact149 p; have f10 := fact159 p
  have f11 := fact136 p; have f12 := fact138 p; have f13 := fact143 p; have f14 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell66 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_3 : Neg r 2 3) (n_5_0 : Neg r 5 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact17 n_1_1
  have f4 := fact18 n_1_1; have f5 := fact97 n_2_3; have f6 := fact34 n_5_0
  have f7 := fact164 n_5_0; have f8 := fact35 n_5_0; have f9 := fact145 p; have f10 := fact138 p
  have f11 := fact142 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell67 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_3 : Neg r 2 3) (n_5_1 : Neg r 5 1) (n_6_0 : Neg r 6 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact97 n_2_3; have f5 := fact102 n_2_3; have f6 := fact108 n_5_1
  have f7 := fact37 n_5_1; have f8 := fact109 n_5_1; have f9 := fact165 n_6_0
  have f10 := fact110 n_6_0; have f11 := fact120 n_6_0; have f12 := fact166 n_6_0
  have f13 := fact145 p; have f14 := fact138 p; have f15 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell68 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_3 : Neg r 2 3) (n_5_2 : Neg r 5 2) (n_6_0 : Neg r 6 0) (n_15_0 : Neg r 15 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact97 n_2_3; have f5 := fact102 n_2_3; have f6 := fact42 n_5_2
  have f7 := fact110 n_6_0; have f8 := fact120 n_6_0; have f9 := fact67 n_15_0
  have f10 := fact145 p; have f11 := fact147 p; have f12 := fact148 p; have f13 := fact149 p
  have f14 := fact138 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell69 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (n_15_1 : Neg r 15 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact42 n_5_2; have f3 := fact72 n_15_1
  have f4 := fact167 p; have f5 := fact152 p; have f6 := fact153 p; have f7 := fact136 p
  have f8 := fact137 p; have f9 := fact154 p; have f10 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell70 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_3 : Neg r 2 3) (n_15_2 : Neg r 15 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact32 n_1_1
  have f4 := fact18 n_1_1; have f5 := fact97 n_2_3; have f6 := fact75 n_15_2; have f7 := fact145 p
  have f8 := fact152 p; have f9 := fact168 p; have f10 := fact138 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell71 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_5_2 : Neg r 5 2) (n_6_0 : Neg r 6 0) (n_15_3 : Neg r 15 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact118 n_2_3; have f3 := fact43 n_5_2
  have f4 := fact165 n_6_0; have f5 := fact120 n_6_0; have f6 := fact166 n_6_0
  have f7 := fact76 n_15_3; have f8 := fact142 p; have f9 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell72 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_3 : Neg r 2 3) (n_15_4 : Neg r 15 4) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact97 n_2_3; have f5 := fact102 n_2_3; have f6 := fact77 n_15_4; have f7 := fact145 p
  have f8 := fact138 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell73 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (n_6_0 : Neg r 6 0) (n_15_5 : Neg r 15 5) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact43 n_5_2; have f2 := fact165 n_6_0; have f3 := fact166 n_6_0
  have f4 := fact79 n_15_5; have f5 := fact142 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell74 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_5_3 : Neg r 5 3) (n_6_0 : Neg r 6 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact45 n_1_1; have f2 := fact51 n_5_3; have f3 := fact53 n_5_3
  have f4 := fact165 n_6_0; have f5 := fact142 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell75 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_3 : Neg r 2 3) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact169 n_2_3; have f5 := fact124 n_6_1; have f6 := fact170 n_6_1
  have f7 := fact171 n_6_1; have f8 := fact125 n_6_1; have f9 := fact146 p; have f10 := fact148 p
  have f11 := fact149 p; have f12 := fact158 p; have f13 := fact138 p; have f14 := fact150 p
  have f15 := fact142 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell76 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_3 : Neg r 2 3) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact18 n_1_1
  have f4 := fact172 n_2_3; have f5 := fact118 n_2_3; have f6 := fact102 n_2_3
  have f7 := fact126 n_6_2; have f8 := fact128 n_6_2; have f9 := fact173 n_6_2
  have f10 := fact174 n_6_2; have f11 := fact151 p; have f12 := fact148 p; have f13 := fact136 p
  have f14 := fact138 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell77 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact45 n_1_1; have f3 := fact130 n_6_3
  have f4 := fact175 n_6_3; have f5 := fact176 n_6_3; have f6 := fact132 n_6_3; have f7 := fact146 p
  have f8 := fact150 p; have f9 := fact142 p; have f10 := fact137 p; have f11 := fact154 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell78 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact56 n_3_0; have f2 := fact59 n_3_0; have f3 := fact135 p
  have f4 := fact136 p; have f5 := fact154 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell79 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact61 n_3_1; have f3 := fact177 n_3_1
  have f4 := fact20 n_4_0; have f5 := fact178 n_4_0; have f6 := fact64 n_4_0
  have f7 := fact21 n_4_0; have f8 := fact22 n_4_0; have f9 := fact135 p; have f10 := fact179 p
  have f11 := fact152 p; have f12 := fact136 p; have f13 := fact138 p; have f14 := fact137 p
  have f15 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell80 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact65 n_1_2; have f3 := fact180 n_1_2
  have f4 := fact140 n_2_0; have f5 := fact24 n_2_0; have f6 := fact48 n_2_0
  have f7 := fact181 n_4_1; have f8 := fact27 n_4_1; have f9 := fact141 n_4_1; have f10 := fact135 p
  have f11 := fact147 p; have f12 := fact136 p; have f13 := fact138 p; have f14 := fact154 p
  have f15 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell81 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_1 : Neg r 2 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact65 n_1_2
  have f4 := fact180 n_1_2; have f5 := fact93 n_2_1; have f6 := fact155 n_2_1
  have f7 := fact156 n_2_1; have f8 := fact94 n_2_1; have f9 := fact157 n_2_1; have f10 := fact147 p
  have f11 := fact148 p; have f12 := fact149 p; have f13 := fact158 p; have f14 := fact159 p
  have f15 := fact138 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell82 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact95 n_2_2
  have f4 := fact160 n_2_2; have f5 := fact161 n_2_2; have f6 := fact162 n_2_2
  have f7 := fact141 n_4_1; have f8 := fact135 p; have f9 := fact149 p; have f10 := fact159 p
  have f11 := fact136 p; have f12 := fact138 p; have f13 := fact143 p; have f14 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell83 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_4_1 : Neg r 4 1) (n_6_0 : Neg r 6 0) (n_15_0 : Neg r 15 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact65 n_1_2
  have f4 := fact97 n_2_3; have f5 := fact118 n_2_3; have f6 := fact141 n_4_1
  have f7 := fact120 n_6_0; have f8 := fact67 n_15_0; have f9 := fact145 p; have f10 := fact147 p
  have f11 := fact148 p; have f12 := fact149 p; have f13 := fact138 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell84 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_15_1 : Neg r 15 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact65 n_1_2; have f3 := fact72 n_15_1
  have f4 := fact167 p; have f5 := fact152 p; have f6 := fact153 p; have f7 := fact136 p
  have f8 := fact137 p; have f9 := fact154 p; have f10 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell85 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_1 : Neg r 4 1) (n_15_2 : Neg r 15 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact97 n_2_3; have f3 := fact25 n_4_1
  have f4 := fact141 n_4_1; have f5 := fact75 n_15_2; have f6 := fact145 p; have f7 := fact152 p
  have f8 := fact168 p; have f9 := fact138 p; have f10 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell86 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_6_0 : Neg r 6 0) (n_15_3 : Neg r 15 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact65 n_1_2; have f3 := fact60 n_1_2
  have f4 := fact180 n_1_2; have f5 := fact120 n_6_0; have f6 := fact166 n_6_0
  have f7 := fact76 n_15_3; have f8 := fact147 p; have f9 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell87 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_1 : Neg r 4 1) (n_15_4 : Neg r 15 4) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact97 n_2_3; have f2 := fact118 n_2_3; have f3 := fact141 n_4_1
  have f4 := fact77 n_15_4; have f5 := fact145 p; have f6 := fact138 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell88 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_6_0 : Neg r 6 0) (n_15_5 : Neg r 15 5) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact65 n_1_2; have f3 := fact60 n_1_2
  have f4 := fact180 n_1_2; have f5 := fact166 n_6_0; have f6 := fact79 n_15_5; have f7 := fact147 p
  have f8 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell89 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_4_1 : Neg r 4 1) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact65 n_1_2; have f2 := fact180 n_1_2; have f3 := fact118 n_2_3
  have f4 := fact141 n_4_1; have f5 := fact124 n_6_1; have f6 := fact170 n_6_1
  have f7 := fact171 n_6_1; have f8 := fact125 n_6_1; have f9 := fact147 p; have f10 := fact148 p
  have f11 := fact149 p; have f12 := fact158 p; have f13 := fact138 p; have f14 := fact1 h
  have f15 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell90 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_4_1 : Neg r 4 1) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact180 n_1_2; have f3 := fact118 n_2_3
  have f4 := fact141 n_4_1; have f5 := fact126 n_6_2; have f6 := fact173 n_6_2
  have f7 := fact174 n_6_2; have f8 := fact167 p; have f9 := fact148 p; have f10 := fact149 p
  have f11 := fact136 p; have f12 := fact138 p; have f13 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell91 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_1 : Neg r 4 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact65 n_1_2; have f3 := fact180 n_1_2
  have f4 := fact27 n_4_1; have f5 := fact130 n_6_3; have f6 := fact176 n_6_3
  have f7 := fact182 n_6_3; have f8 := fact147 p; have f9 := fact154 p; have f10 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell92 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact30 n_4_2
  have f4 := fact183 n_4_2; have f5 := fact31 n_4_2; have f6 := fact184 n_4_2
  have f7 := fact185 n_4_2; have f8 := fact151 p; have f9 := fact149 p; have f10 := fact159 p
  have f11 := fact136 p; have f12 := fact138 p; have f13 := fact143 p; have f14 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell93 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_15_0 : Neg r 15 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact65 n_1_2; have f3 := fact177 n_3_1
  have f4 := fact38 n_4_3; have f5 := fact186 n_4_3; have f6 := fact187 n_4_3
  have f7 := fact33 n_4_3; have f8 := fact188 n_4_3; have f9 := fact67 n_15_0; have f10 := fact145 p
  have f11 := fact147 p; have f12 := fact148 p; have f13 := fact149 p; have f14 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell94 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_15_1 : Neg r 15 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact65 n_1_2; have f3 := fact72 n_15_1
  have f4 := fact189 p; have f5 := fact179 p; have f6 := fact152 p; have f7 := fact153 p
  have f8 := fact136 p; have f9 := fact137 p; have f10 := fact154 p; have f11 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell95 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_15_2 : Neg r 15 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact177 n_3_1; have f2 := fact38 n_4_3; have f3 := fact188 n_4_3
  have f4 := fact75 n_15_2; have f5 := fact152 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell96 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_15_4 : Neg r 15 4) : False := by
  have f0 := fact0 h; have f1 := fact177 n_3_1; have f2 := fact38 n_4_3; have f3 := fact188 n_4_3
  have f4 := fact77 n_15_4; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell97 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_3 : Neg r 4 3) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact65 n_1_2; have f2 := fact180 n_1_2; have f3 := fact188 n_4_3
  have f4 := fact124 n_6_1; have f5 := fact170 n_6_1; have f6 := fact171 n_6_1
  have f7 := fact125 n_6_1; have f8 := fact147 p; have f9 := fact148 p; have f10 := fact149 p
  have f11 := fact158 p; have f12 := fact1 h; have f13 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell98 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact180 n_1_2; have f2 := fact177 n_3_1; have f3 := fact38 n_4_3
  have f4 := fact188 n_4_3; have f5 := fact126 n_6_2; have f6 := fact173 n_6_2
  have f7 := fact174 n_6_2; have f8 := fact148 p; have f9 := fact149 p; have f10 := fact1 h
  have f11 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell99 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact65 n_1_2; have f3 := fact74 n_1_2
  have f4 := fact180 n_1_2; have f5 := fact130 n_6_3; have f6 := fact176 n_6_3
  have f7 := fact132 n_6_3; have f8 := fact190 n_6_3; have f9 := fact179 p; have f10 := fact147 p
  have f11 := fact154 p; have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell100 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact191 n_3_2; have f3 := fact20 n_4_0
  have f4 := fact178 n_4_0; have f5 := fact64 n_4_0; have f6 := fact135 p; have f7 := fact192 p
  have f8 := fact179 p; have f9 := fact136 p; have f10 := fact138 p; have f11 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell101 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact140 n_2_0; have f3 := fact24 n_2_0
  have f4 := fact80 n_3_2; have f5 := fact83 n_3_2; have f6 := fact193 n_3_2
  have f7 := fact141 n_4_1; have f8 := fact135 p; have f9 := fact149 p; have f10 := fact136 p
  have f11 := fact138 p; have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell102 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_2 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact93 n_2_1; have f3 := fact94 n_2_1
  have f4 := fact157 n_2_1; have f5 := fact80 n_3_2; have f6 := fact193 n_3_2; have f7 := fact149 p
  have f8 := fact158 p; have f9 := fact159 p; have f10 := fact138 p; have f11 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell103 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact172 n_2_3; have f3 := fact118 n_2_3
  have f4 := fact80 n_3_2; have f5 := fact191 n_3_2; have f6 := fact193 n_3_2
  have f7 := fact141 n_4_1; have f8 := fact151 p; have f9 := fact149 p; have f10 := fact136 p
  have f11 := fact138 p; have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell104 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact30 n_4_2
  have f4 := fact183 n_4_2; have f5 := fact31 n_4_2; have f6 := fact184 n_4_2
  have f7 := fact185 n_4_2; have f8 := fact167 p; have f9 := fact149 p; have f10 := fact159 p
  have f11 := fact136 p; have f12 := fact138 p; have f13 := fact143 p; have f14 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell105 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact80 n_3_2; have f2 := fact193 n_3_2; have f3 := fact38 n_4_3
  have f4 := fact144 n_4_3; have f5 := fact33 n_4_3; have f6 := fact188 n_4_3; have f7 := fact145 p
  have f8 := fact192 p; have f9 := fact179 p; have f10 := fact149 p; have f11 := fact138 p
  have f12 := fact1 h; have f13 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell106 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_3 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact65 n_1_2; have f3 := fact74 n_1_2
  have f4 := fact180 n_1_2; have f5 := fact85 n_3_3; have f6 := fact194 n_3_3
  have f7 := fact86 n_3_3; have f8 := fact104 n_3_3; have f9 := fact192 p; have f10 := fact147 p
  have f11 := fact154 p; have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell107 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact89 n_1_3; have f2 := fact195 n_1_3; have f3 := fact179 p
  have f4 := fact146 p; have f5 := fact150 p; have f6 := fact142 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell108 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact196 n_0_0; have f2 := fact197 n_0_0; have f3 := fact198 n_0_0
  have f4 := fact199 p; have f5 := fact200 p; have f6 := fact201 p; have f7 := fact202 p
  have f8 := fact203 p; have f9 := fact204 p; have f10 := fact1 h; have f11 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell109 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact205 n_0_1; have f2 := fact199 p; have f3 := fact206 p
  have f4 := fact202 p; have f5 := fact203 p; have f6 := fact207 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell110 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact208 n_0_2; have f2 := fact209 n_0_2; have f3 := fact210 p
  have f4 := fact211 p; have f5 := fact202 p; have f6 := fact203 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell111 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact212 n_0_3
  have f4 := fact213 n_0_3; have f5 := fact214 n_0_3; have f6 := fact215 n_0_3; have f7 := fact199 p
  have f8 := fact201 p; have f9 := fact206 p; have f10 := fact207 p; have f11 := fact204 p
  have f12 := fact216 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell112 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact217 n_9_0; have f2 := fact218 n_9_0; have f3 := fact219 p
  have f4 := fact220 p; have f5 := fact221 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell113 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact222 n_9_1; have f2 := fact223 n_9_1; have f3 := fact219 p
  have f4 := fact224 p; have f5 := fact225 p; have f6 := fact226 p; have f7 := fact220 p
  have f8 := fact227 p; have f9 := fact228 p; have f10 := fact221 p; have f11 := fact1 h
  have f12 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell114 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact229 n_9_2
  have f4 := fact230 n_9_2; have f5 := fact231 n_9_2; have f6 := fact232 n_9_2; have f7 := fact233 p
  have f8 := fact234 p; have f9 := fact226 p; have f10 := fact220 p; have f11 := fact227 p
  have f12 := fact235 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell115 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact236 n_9_3; have f2 := fact237 n_9_3; have f3 := fact238 p
  have f4 := fact224 p; have f5 := fact228 p; have f6 := fact221 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell116 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact239 n_0_0; have f2 := fact240 n_0_0; have f3 := fact197 n_0_0
  have f4 := fact241 p; have f5 := fact242 p; have f6 := fact243 p; have f7 := fact244 p
  have f8 := fact245 p; have f9 := fact246 p; have f10 := fact247 p; have f11 := fact248 p
  have f12 := fact249 p; have f13 := fact1 h; have f14 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell117 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact250 n_0_1; have f2 := fact251 n_0_1; have f3 := fact245 p
  have f4 := fact247 p; have f5 := fact248 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell118 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact208 n_0_2
  have f4 := fact252 n_0_2; have f5 := fact253 n_0_2; have f6 := fact209 n_0_2; have f7 := fact254 p
  have f8 := fact255 p; have f9 := fact256 p; have f10 := fact246 p; have f11 := fact247 p
  have f12 := fact257 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell119 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact212 n_0_3; have f2 := fact215 n_0_3; have f3 := fact243 p
  have f4 := fact245 p; have f5 := fact248 p; have f6 := fact249 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell120 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact258 n_9_0; have f2 := fact259 n_9_0; have f3 := fact218 n_9_0
  have f4 := fact260 p; have f5 := fact261 p; have f6 := fact262 p; have f7 := fact263 p
  have f8 := fact264 p; have f9 := fact265 p; have f10 := fact266 p; have f11 := fact267 p
  have f12 := fact268 p; have f13 := fact1 h; have f14 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell121 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact269 n_9_1; have f2 := fact270 n_9_1; have f3 := fact264 p
  have f4 := fact266 p; have f5 := fact267 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell122 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact229 n_9_2
  have f4 := fact271 n_9_2; have f5 := fact230 n_9_2; have f6 := fact272 n_9_2; have f7 := fact273 p
  have f8 := fact274 p; have f9 := fact275 p; have f10 := fact265 p; have f11 := fact266 p
  have f12 := fact276 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell123 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact236 n_9_3; have f2 := fact277 n_9_3; have f3 := fact262 p
  have f4 := fact264 p; have f5 := fact267 p; have f6 := fact268 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell124 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact196 n_0_0; have f2 := fact198 n_0_0; have f3 := fact278 p
  have f4 := fact279 p; have f5 := fact280 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell125 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact281 n_0_1; have f2 := fact282 n_0_1; have f3 := fact205 n_0_1
  have f4 := fact278 p; have f5 := fact283 p; have f6 := fact284 p; have f7 := fact285 p
  have f8 := fact286 p; have f9 := fact279 p; have f10 := fact287 p; have f11 := fact288 p
  have f12 := fact289 p; have f13 := fact1 h; have f14 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell126 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact208 n_0_2; have f2 := fact290 n_0_2; have f3 := fact291 p
  have f4 := fact285 p; have f5 := fact279 p; have f6 := fact287 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell127 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact212 n_0_3
  have f4 := fact292 n_0_3; have f5 := fact213 n_0_3; have f6 := fact293 n_0_3; have f7 := fact294 p
  have f8 := fact295 p; have f9 := fact283 p; have f10 := fact288 p; have f11 := fact289 p
  have f12 := fact280 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell128 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact217 n_9_0; have f2 := fact296 n_9_0; have f3 := fact297 p
  have f4 := fact298 p; have f5 := fact299 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell129 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact300 n_9_1; have f2 := fact301 n_9_1; have f3 := fact222 n_9_1
  have f4 := fact297 p; have f5 := fact302 p; have f6 := fact303 p; have f7 := fact304 p
  have f8 := fact305 p; have f9 := fact298 p; have f10 := fact306 p; have f11 := fact307 p
  have f12 := fact308 p; have f13 := fact1 h; have f14 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell130 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact229 n_9_2; have f2 := fact232 n_9_2; have f3 := fact309 p
  have f4 := fact304 p; have f5 := fact298 p; have f6 := fact306 p; have f7 := fact1 h
  have f8 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell131 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact236 n_9_3; have f3 := fact310 n_9_3
  have f4 := fact311 n_9_3; have f5 := fact237 n_9_3; have f6 := fact312 p; have f7 := fact313 p
  have f8 := fact302 p; have f9 := fact307 p; have f10 := fact308 p; have f11 := fact299 p
  have f12 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell132 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 10) : False := by
  have f0 := fact0 h; have f1 := fact259 n_9_0; have f2 := fact314 p; have f3 := fact315 p
  have f4 := fact316 p; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell133 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 10) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact222 n_9_1; have f3 := fact317 p
  have f4 := fact315 p; have f5 := fact316 p; have f6 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell134 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 10) : False := by
  have f0 := fact0 h; have f1 := fact318 n_9_2; have f2 := fact317 p; have f3 := fact315 p
  have f4 := fact316 p; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell135 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 10) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact319 n_9_3; have f3 := fact317 p
  have f4 := fact314 p; have f5 := fact315 p; have f6 := fact316 p; have f7 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell136 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 11) : False := by
  have f0 := fact0 h; have f1 := fact196 n_0_0; have f2 := fact197 n_0_0; have f3 := fact320 p
  have f4 := fact321 p; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell137 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 11) : False := by
  have f0 := fact0 h; have f1 := fact282 n_0_1; have f2 := fact322 p; have f3 := fact321 p
  have f4 := fact323 p; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell138 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 11) : False := by
  have f0 := fact0 h; have f1 := fact208 n_0_2; have f2 := fact322 p; have f3 := fact321 p
  have f4 := fact1 h; have f5 := fact2 h; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell139 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 11) : False := by
  have f0 := fact0 h; have f1 := fact324 n_0_3; have f2 := fact320 p; have f3 := fact321 p
  have f4 := fact323 p; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell140 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 12) : False := by
  have f0 := fact0 h; have f1 := fact240 n_0_0; have f2 := fact325 p; have f3 := fact326 p
  have f4 := fact327 p; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell141 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 12) : False := by
  have f0 := fact0 h; have f1 := fact205 n_0_1; have f2 := fact328 p; have f3 := fact327 p
  have f4 := fact1 h; have f5 := fact2 h; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell142 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 12) : False := by
  have f0 := fact0 h; have f1 := fact329 n_0_2; have f2 := fact328 p; have f3 := fact327 p
  have f4 := fact1 h; have f5 := fact2 h; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell143 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 12) : False := by
  have f0 := fact0 h; have f1 := fact293 n_0_3; have f2 := fact325 p; have f3 := fact326 p
  have f4 := fact327 p; have f5 := fact1 h; have f6 := fact2 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell144 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 13) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact240 n_0_0; have f3 := fact330 p
  have f4 := fact331 p; have f5 := fact332 p; have f6 := fact333 p; have f7 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell145 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 13) : False := by
  have f0 := fact0 h; have f1 := fact334 n_0_1; have f2 := fact330 p; have f3 := fact331 p
  have f4 := fact332 p; have f5 := fact333 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell146 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 13) : False := by
  have f0 := fact2 h; have f1 := fact253 n_0_2; have f2 := fact330 p; have f3 := fact331 p
  have f4 := fact332 p; have f5 := fact0 h; have f6 := fact1 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell147 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 13) : False := by
  have f0 := fact0 h; have f1 := fact293 n_0_3; have f2 := fact330 p; have f3 := fact331 p
  have f4 := fact332 p; have f5 := fact333 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell148 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 14) : False := by
  have f0 := fact0 h; have f1 := fact196 n_0_0; have f2 := fact335 p; have f3 := fact1 h
  have f4 := fact2 h; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell149 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 14) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact282 n_0_1; have f3 := fact335 p
  have f4 := fact336 p; have f5 := fact337 p; have f6 := fact0 h; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell150 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 14) : False := by
  have f0 := fact2 h; have f1 := fact290 n_0_2; have f2 := fact335 p; have f3 := fact336 p
  have f4 := fact337 p; have f5 := fact338 p; have f6 := fact0 h; have f7 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell151 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 14) : False := by
  have f0 := fact0 h; have f1 := fact324 n_0_3; have f2 := fact335 p; have f3 := fact336 p
  have f4 := fact337 p; have f5 := fact338 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell152 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 15) : False := by
  have f0 := fact0 h; have f1 := fact197 n_0_0; have f2 := fact339 p; have f3 := fact340 p
  have f4 := fact341 p; have f5 := fact342 p; have f6 := fact1 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell153 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 15) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact205 n_0_1; have f3 := fact334 n_0_1
  have f4 := fact339 p; have f5 := fact343 p; have f6 := fact344 p; have f7 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell154 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 15) : False := by
  have f0 := fact2 h; have f1 := fact329 n_0_2; have f2 := fact343 p; have f3 := fact344 p
  have f4 := fact0 h; have f5 := fact1 h; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell155 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 15) : False := by
  have f0 := fact1 h; have f1 := fact293 n_0_3; have f2 := fact339 p; have f3 := fact340 p
  have f4 := fact341 p; have f5 := fact343 p; have f6 := fact0 h; have f7 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cover0 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_3 : Neg r 4 3) (n_5_2 : Neg r 5 2) (o_12 : Outside12 r) (p : Pos r 0) : False := by
  rcases o_12 with n_12_0 | n_12_1 | n_12_2 | n_12_3
  · exact cell6 h n_1_1 n_2_0 n_4_3 n_12_0 p
  · exact cell7 h n_2_0 n_5_2 n_12_1
  · exact cell8 h n_1_1 n_4_3 n_12_2 p
  · exact cell9 h n_2_0 n_5_2 n_12_3 p

private theorem cover1 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_3 : Neg r 4 3) (o_5 : Outside5 r) (o_12 : Outside12 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell4 h n_1_1 n_2_0 n_4_3 n_5_0 p
  · exact cell5 h n_1_1 n_2_0 n_4_3 n_5_1 p
  · exact cover0 h n_1_1 n_2_0 n_4_3 n_5_2 o_12 p
  · exact cell10 h n_1_1 n_2_0 n_5_3 p

private theorem cover2 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_12 : Outside12 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell1 h n_1_1 n_2_0 n_4_0 p
  · exact cell2 h n_2_0 n_4_1 p
  · exact cell3 h n_1_1 n_2_0 n_4_2 p
  · exact cover1 h n_1_1 n_2_0 n_4_3 o_5 o_12 p

private theorem cover3 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_15 with n_15_0 | n_15_1 | n_15_2 | n_15_3 | n_15_4 | n_15_5
  · exact cell15 h n_4_3 n_15_0 p
  · exact cell16 h n_1_2 n_2_0 n_3_1 n_15_1 p
  · exact cell17 h n_1_2 n_3_1 n_4_3 n_15_2 p
  · exact cell18 h n_1_2 n_2_0 n_15_3 p
  · exact cell19 h n_3_1 n_4_3 n_15_4 p
  · exact cell20 h n_1_2 n_2_0 n_15_5 p

private theorem cover4 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell12 h n_1_2 n_2_0 n_3_1 n_4_0 p
  · exact cell13 h n_1_2 n_2_0 n_4_1 p
  · exact cell14 h n_2_0 n_4_2 p
  · exact cover3 h n_1_2 n_2_0 n_3_1 n_4_3 o_15 p

private theorem cover5 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_0 : Neg r 2 0) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell11 h n_1_2 n_3_0 p
  · exact cover4 h n_1_2 n_2_0 n_3_1 o_4 o_15 p
  · exact cell21 h n_2_0 n_3_2 p
  · exact cell22 h n_1_2 n_2_0 n_3_3 p

private theorem cover6 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_12 : Outside12 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell0 h n_1_0 p
  · exact cover2 h n_1_1 n_2_0 o_4 o_5 o_12 p
  · exact cover5 h n_1_2 n_2_0 o_3 o_4 o_15 p
  · exact cell23 h n_1_3 n_2_0 p

private theorem cover7 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_5_0 : Neg r 5 0) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_15 with n_15_0 | n_15_1 | n_15_2 | n_15_3 | n_15_4 | n_15_5
  · exact cell29 h n_1_2 n_3_1 n_15_0 p
  · exact cell30 h n_1_2 n_3_1 n_5_0 n_15_1 p
  · exact cell31 h n_2_3 n_3_1 n_15_2 p
  · exact cell32 h n_1_2 n_5_0 n_15_3 p
  · exact cell33 h n_2_3 n_3_1 n_15_4 p
  · exact cell34 h n_1_2 n_5_0 n_15_5 p

private theorem cover8 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_5_0 : Neg r 5 0) (o_3 : Outside3 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell28 h n_1_2 n_2_3 n_3_0 n_5_0 p
  · exact cover7 h n_1_2 n_2_3 n_3_1 n_5_0 o_15 p
  · exact cell35 h n_2_3 n_3_2 n_5_0 p
  · exact cell36 h n_1_2 n_2_3 n_3_3 n_5_0 p

private theorem cover9 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_5_0 : Neg r 5 0) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell26 h n_1_0 n_2_3 p
  · exact cell27 h n_1_1 n_2_3 n_5_0 p
  · exact cover8 h n_1_2 n_2_3 n_5_0 o_3 o_15 p
  · exact cell37 h n_1_3 n_5_0 p

private theorem cover10 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_5_2 : Neg r 5 2) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_15 with n_15_0 | n_15_1 | n_15_2 | n_15_3 | n_15_4 | n_15_5
  · exact cell40 h n_2_3 n_15_0 p
  · exact cell41 h n_5_2 n_15_1 p
  · exact cell31 h n_2_3 n_3_1 n_15_2 p
  · exact cell42 h n_5_2 n_15_3 p
  · exact cell33 h n_2_3 n_3_1 n_15_4 p
  · exact cell43 h n_5_2 n_15_5 p

private theorem cover11 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_5_2 : Neg r 5 2) (n_6_0 : Neg r 6 0) (o_3 : Outside3 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell39 h n_2_3 n_3_0 n_5_2 p
  · exact cover10 h n_2_3 n_3_1 n_5_2 o_15 p
  · exact cell44 h n_2_3 n_3_2 n_6_0 p
  · exact cell45 h n_2_3 n_3_3 n_5_2 p

private theorem cover12 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_6_0 : Neg r 6 0) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_5 : Outside5 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cover9 h n_2_3 n_5_0 o_1 o_3 o_15 p
  · exact cell38 h n_2_3 n_5_1 n_6_0 p
  · exact cover11 h n_2_3 n_5_2 n_6_0 o_3 o_15 p
  · exact cell46 h n_5_3 p

private theorem cover13 {r : Register} (h : Frame r) (n_5_0 : Neg r 5 0) (n_6_3 : Neg r 6 3) (o_1 : Outside1 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell49 h n_1_0 n_6_3 p
  · exact cell50 h n_1_1 n_5_0 n_6_3 p
  · exact cell51 h n_1_2 n_5_0 n_6_3 p
  · exact cell37 h n_1_3 n_5_0 p

private theorem cover14 {r : Register} (h : Frame r) (n_6_3 : Neg r 6 3) (o_1 : Outside1 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cover13 h n_5_0 n_6_3 o_1 p
  · exact cell52 h n_5_1 n_6_3 p
  · exact cell53 h n_5_2 n_6_3 p
  · exact cell46 h n_5_3 p

private theorem cover15 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cover12 h n_2_3 n_6_0 o_1 o_3 o_5 o_15 p
  · exact cell47 h n_2_3 n_6_1 p
  · exact cell48 h n_2_3 n_6_2 p
  · exact cover14 h n_6_3 o_1 o_5 p

private theorem cover16 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_12 : Outside12 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cover6 h n_2_0 o_1 o_3 o_4 o_5 o_12 o_15 p
  · exact cell24 h n_2_1 p
  · exact cell25 h n_2_2 p
  · exact cover15 h n_2_3 o_1 o_3 o_5 o_6 o_15 p

private theorem cover17 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (n_4_3 : Neg r 4 3) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_15 with n_15_0 | n_15_1 | n_15_2 | n_15_3 | n_15_4 | n_15_5
  · exact cell58 h n_1_1 n_2_0 n_4_3 n_15_0 p
  · exact cell59 h n_2_0 n_15_1 p
  · exact cell60 h n_1_1 n_4_3 n_15_2 p
  · exact cell61 h n_2_0 n_15_3 p
  · exact cell62 h n_1_1 n_4_3 n_15_4 p
  · exact cell63 h n_2_0 n_15_5 p

private theorem cover18 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_0 : Neg r 2 0) (o_4 : Outside4 r) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell55 h n_1_1 n_4_0 p
  · exact cell56 h n_1_1 n_2_0 n_4_1 p
  · exact cell57 h n_1_1 n_2_0 n_4_2 p
  · exact cover17 h n_1_1 n_2_0 n_4_3 o_15 p

private theorem cover19 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_3 : Neg r 2 3) (n_5_2 : Neg r 5 2) (n_6_0 : Neg r 6 0) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_15 with n_15_0 | n_15_1 | n_15_2 | n_15_3 | n_15_4 | n_15_5
  · exact cell68 h n_1_1 n_2_3 n_5_2 n_6_0 n_15_0 p
  · exact cell69 h n_5_2 n_15_1 p
  · exact cell70 h n_1_1 n_2_3 n_15_2 p
  · exact cell71 h n_2_3 n_5_2 n_6_0 n_15_3 p
  · exact cell72 h n_1_1 n_2_3 n_15_4 p
  · exact cell73 h n_5_2 n_6_0 n_15_5 p

private theorem cover20 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_3 : Neg r 2 3) (n_6_0 : Neg r 6 0) (o_5 : Outside5 r) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell66 h n_1_1 n_2_3 n_5_0 p
  · exact cell67 h n_1_1 n_2_3 n_5_1 n_6_0 p
  · exact cover19 h n_1_1 n_2_3 n_5_2 n_6_0 o_15 p
  · exact cell74 h n_1_1 n_5_3 n_6_0 p

private theorem cover21 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_3 : Neg r 2 3) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cover20 h n_1_1 n_2_3 n_6_0 o_5 o_15 p
  · exact cell75 h n_1_1 n_2_3 n_6_1 p
  · exact cell76 h n_1_1 n_2_3 n_6_2 p
  · exact cell77 h n_1_1 n_6_3 p

private theorem cover22 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cover18 h n_1_1 n_2_0 o_4 o_15 p
  · exact cell64 h n_2_1 p
  · exact cell65 h n_1_1 n_2_2 p
  · exact cover21 h n_1_1 n_2_3 o_5 o_6 o_15 p

private theorem cover23 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_4_1 : Neg r 4 1) (n_6_0 : Neg r 6 0) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_15 with n_15_0 | n_15_1 | n_15_2 | n_15_3 | n_15_4 | n_15_5
  · exact cell83 h n_1_2 n_2_3 n_4_1 n_6_0 n_15_0 p
  · exact cell84 h n_1_2 n_15_1 p
  · exact cell85 h n_2_3 n_4_1 n_15_2 p
  · exact cell86 h n_1_2 n_6_0 n_15_3 p
  · exact cell87 h n_2_3 n_4_1 n_15_4 p
  · exact cell88 h n_1_2 n_6_0 n_15_5 p

private theorem cover24 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_4_1 : Neg r 4 1) (o_6 : Outside6 r) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cover23 h n_1_2 n_2_3 n_4_1 n_6_0 o_15 p
  · exact cell89 h n_1_2 n_2_3 n_4_1 n_6_1 p
  · exact cell90 h n_1_2 n_2_3 n_4_1 n_6_2 p
  · exact cell91 h n_1_2 n_4_1 n_6_3 p

private theorem cover25 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_1 : Neg r 4 1) (o_2 : Outside2 r) (o_6 : Outside6 r) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell80 h n_1_2 n_2_0 n_4_1 p
  · exact cell81 h n_1_2 n_2_1 p
  · exact cell82 h n_2_2 n_4_1 p
  · exact cover24 h n_1_2 n_2_3 n_4_1 o_6 o_15 p

private theorem cover26 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_6_0 : Neg r 6 0) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_15 with n_15_0 | n_15_1 | n_15_2 | n_15_3 | n_15_4 | n_15_5
  · exact cell93 h n_1_2 n_3_1 n_4_3 n_15_0 p
  · exact cell94 h n_1_2 n_15_1 p
  · exact cell95 h n_3_1 n_4_3 n_15_2 p
  · exact cell86 h n_1_2 n_6_0 n_15_3 p
  · exact cell96 h n_3_1 n_4_3 n_15_4
  · exact cell88 h n_1_2 n_6_0 n_15_5 p

private theorem cover27 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (o_6 : Outside6 r) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cover26 h n_1_2 n_3_1 n_4_3 n_6_0 o_15 p
  · exact cell97 h n_1_2 n_4_3 n_6_1 p
  · exact cell98 h n_1_2 n_3_1 n_4_3 n_6_2 p
  · exact cell99 h n_1_2 n_6_3 p

private theorem cover28 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell79 h n_3_1 n_4_0 p
  · exact cover25 h n_1_2 n_4_1 o_2 o_6 o_15 p
  · exact cell92 h n_4_2 p
  · exact cover27 h n_1_2 n_3_1 n_4_3 o_6 o_15 p

private theorem cover29 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_1 : Neg r 4 1) (o_2 : Outside2 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell101 h n_2_0 n_3_2 n_4_1 p
  · exact cell102 h n_2_1 n_3_2 p
  · exact cell82 h n_2_2 n_4_1 p
  · exact cell103 h n_2_3 n_3_2 n_4_1 p

private theorem cover30 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (o_2 : Outside2 r) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell100 h n_3_2 n_4_0 p
  · exact cover29 h n_3_2 n_4_1 o_2 p
  · exact cell104 h n_4_2 p
  · exact cell105 h n_3_2 n_4_3 p

private theorem cover31 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell78 h n_3_0 p
  · exact cover28 h n_1_2 n_3_1 o_2 o_4 o_6 o_15 p
  · exact cover30 h n_3_2 o_2 o_4 p
  · exact cell106 h n_1_2 n_3_3 p

private theorem cover32 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_15 : Outside15 r) (p : Pos r 9) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell54 h n_1_0 p
  · exact cover22 h n_1_1 o_2 o_4 o_5 o_6 o_15 p
  · exact cover31 h n_1_2 o_2 o_3 o_4 o_6 o_15 p
  · exact cell107 h n_1_3 p

private theorem cover33 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 1) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell108 h n_0_0 p
  · exact cell109 h n_0_1 p
  · exact cell110 h n_0_2 p
  · exact cell111 h n_0_3 p

private theorem cover34 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 2) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell112 h n_9_0 p
  · exact cell113 h n_9_1 p
  · exact cell114 h n_9_2 p
  · exact cell115 h n_9_3 p

private theorem cover35 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 3) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell116 h n_0_0 p
  · exact cell117 h n_0_1 p
  · exact cell118 h n_0_2 p
  · exact cell119 h n_0_3 p

private theorem cover36 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 4) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell120 h n_9_0 p
  · exact cell121 h n_9_1 p
  · exact cell122 h n_9_2 p
  · exact cell123 h n_9_3 p

private theorem cover37 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 5) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell124 h n_0_0 p
  · exact cell125 h n_0_1 p
  · exact cell126 h n_0_2 p
  · exact cell127 h n_0_3 p

private theorem cover38 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 6) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell128 h n_9_0 p
  · exact cell129 h n_9_1 p
  · exact cell130 h n_9_2 p
  · exact cell131 h n_9_3 p

private theorem cover39 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 10) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell132 h n_9_0 p
  · exact cell133 h n_9_1 p
  · exact cell134 h n_9_2 p
  · exact cell135 h n_9_3 p

private theorem cover40 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 11) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell136 h n_0_0 p
  · exact cell137 h n_0_1 p
  · exact cell138 h n_0_2 p
  · exact cell139 h n_0_3 p

private theorem cover41 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 12) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell140 h n_0_0 p
  · exact cell141 h n_0_1 p
  · exact cell142 h n_0_2 p
  · exact cell143 h n_0_3 p

private theorem cover42 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 13) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell144 h n_0_0 p
  · exact cell145 h n_0_1 p
  · exact cell146 h n_0_2 p
  · exact cell147 h n_0_3 p

private theorem cover43 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 14) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell148 h n_0_0 p
  · exact cell149 h n_0_1 p
  · exact cell150 h n_0_2 p
  · exact cell151 h n_0_3 p

private theorem cover44 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 15) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell152 h n_0_0 p
  · exact cell153 h n_0_1 p
  · exact cell154 h n_0_2 p
  · exact cell155 h n_0_3 p

private theorem included0 {r : Register} (h : Frame r) (yes : contains r 0) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 ∨ contains r 10 ∨ contains r 11 ∨ contains r 12 ∨ contains r 13 ∨ contains r 14 ∨ contains r 15 := by
  by_contra miss
  have p := positive r h 0 yes
  exact cover16 h (outside1 h (by tauto)) (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside5 h (by tauto)) (outside6 h (by tauto)) (outside12 h (by tauto)) (outside15 h (by tauto)) p

private theorem included9 {r : Register} (h : Frame r) (yes : contains r 9) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 ∨ contains r 10 ∨ contains r 11 ∨ contains r 12 ∨ contains r 13 ∨ contains r 14 ∨ contains r 15 := by
  by_contra miss
  have p := positive r h 9 yes
  exact cover32 h (outside1 h (by tauto)) (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside5 h (by tauto)) (outside6 h (by tauto)) (outside15 h (by tauto)) p

private theorem included1 {r : Register} (h : Frame r) (yes : contains r 1) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 1 yes
  exact cover33 h (outside0 h (by tauto)) p

private theorem included2 {r : Register} (h : Frame r) (yes : contains r 2) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 2 yes
  exact cover34 h (outside9 h (by tauto)) p

private theorem included3 {r : Register} (h : Frame r) (yes : contains r 3) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 3 yes
  exact cover35 h (outside0 h (by tauto)) p

private theorem included4 {r : Register} (h : Frame r) (yes : contains r 4) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 4 yes
  exact cover36 h (outside9 h (by tauto)) p

private theorem included5 {r : Register} (h : Frame r) (yes : contains r 5) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 5 yes
  exact cover37 h (outside0 h (by tauto)) p

private theorem included6 {r : Register} (h : Frame r) (yes : contains r 6) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 6 yes
  exact cover38 h (outside9 h (by tauto)) p

private theorem included10 {r : Register} (h : Frame r) (yes : contains r 10) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 10 yes
  exact cover39 h (outside9 h (by tauto)) p

private theorem included11 {r : Register} (h : Frame r) (yes : contains r 11) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 11 yes
  exact cover40 h (outside0 h (by tauto)) p

private theorem included12 {r : Register} (h : Frame r) (yes : contains r 12) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 12 yes
  exact cover41 h (outside0 h (by tauto)) p

private theorem included13 {r : Register} (h : Frame r) (yes : contains r 13) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 13 yes
  exact cover42 h (outside0 h (by tauto)) p

private theorem included14 {r : Register} (h : Frame r) (yes : contains r 14) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 14 yes
  exact cover43 h (outside0 h (by tauto)) p

private theorem included15 {r : Register} (h : Frame r) (yes : contains r 15) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 15 yes
  exact cover44 h (outside0 h (by tauto)) p

/-- Both inclusions, for all admissible denominators and every site of the specified checkerboard. -/
theorem coverage (r : Register) (h : Frame r) : (contains r 0 ∨ contains r 9) ↔ contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 ∨ contains r 10 ∨ contains r 11 ∨ contains r 12 ∨ contains r 13 ∨ contains r 14 ∨ contains r 15 := by
  constructor
  · exact fun t => t.elim (included0 h) (included9 h)
  · rintro (t|t|t|t|t|t|t|t|t|t|t|t)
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
    · exact included14 h t
    · exact included15 h t

end FLatticePaper.Tiles.BaseMixedThreeOneOddEvenSites
