import FLatticePaper.Tiles.CorrectedFiniteFaces
import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! Both inclusions of the elongated corrected diagram for base family 2 and exit 1 on odd sites. -/

namespace FLatticePaper.Tiles.BaseCorrectedRootOneLongOddSites

open CorrectedFiniteFaces CorrectedLevelTests Lean

abbrev Register := CorrectedRegisterDiagram.Register

structure Frame (r : Register) : Prop where
  f0 : 0 ≤ (r.d-2)
  f1 : 0 ≤ (-r.d+r.n+1)
  f2 : 0 ≤ (r.d-r.n-1)
  f3 : 0 ≤ (-2*r.d+r.f+1)
  f4 : 0 ≤ (2*r.d-r.f-1)
  f5 : 0 ≤ (-2*r.d+r.g+3)
  f6 : 0 ≤ (2*r.d-r.g-3)
  f7 : 0 ≤ (-r.M+r.T+r.d)
  f8 : 0 ≤ (r.M-r.T-r.d)
  f9 : 0 ≤ (r.M-5*r.d+3)
  f10 : 0 ≤ (-r.M+r.S)
  f11 : r.M%2=1
  f12 : 0 ≤ (r.d-2)
  f13 : 0 ≤ (-r.d+2)
  f14 : 0 ≤ (r.M-7)
  f15 : 0 ≤ (-r.M+7)

/-- The four levels of each polygon and the explicit boundary conditions on each component of the alternate parent. -/
def test (r : Register) : ℕ → ℕ → Test
  | 0, 0 => .line 4 (.sloped (r.d-r.n+r.Y) (r.M+r.T+r.S) (-r.S-r.d-r.X))
  | 0, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.Y) (r.M+r.T+r.S) (r.S+r.X+1))
  | 0, 2 => .line 4 (.sloped (r.S+r.d-r.n+r.X) (r.M+2*r.T+2*r.S) (-2*r.d-r.Y))
  | 0, 3 => .line 4 (.sloped (r.M+r.T-r.n-r.X) (r.M+2*r.T+2*r.S) (-r.d-r.n+r.Y+1))
  | 1, 0 => .line 4 (.sloped (-r.M+r.d-r.n+r.Y) (r.T+r.S) (-r.S-r.d-r.X))
  | 1, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.Y) (r.T+r.S) (r.S+r.X+1))
  | 1, 2 => .line 4 (.sloped (r.S+r.d-r.n+r.X) (2*r.T+2*r.S) (r.M-2*r.d-r.Y))
  | 1, 3 => .line 4 (.sloped (r.T-r.n-r.X) (2*r.T+2*r.S) (-r.M-r.d-r.n+r.Y+1))
  | 2, 0 => .line 4 (.sloped (-r.M+r.d-r.n+r.Y+1) (r.T+r.S) (r.M+r.T-r.d-r.X))
  | 2, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.Y-1) (r.T+r.S) (-r.M-r.T+r.X+1))
  | 2, 2 => .line 4 (.sloped (-r.M-r.T+r.d-r.n+r.X) (2*r.T+2*r.S) (r.M-2*r.d-r.Y-1))
  | 2, 3 => .line 4 (.sloped (r.M+2*r.T+r.S-r.n-r.X) (2*r.T+2*r.S) (-r.M-r.d-r.n+r.Y+2))
  | 3, 0 => .line 4 (.flat (r.d-r.n+r.Y))
  | 3, 1 => .line 4 (.flat (r.M-r.Y))
  | 3, 2 => .line 4 (.flat (r.S+r.d-r.n+r.X))
  | 3, 3 => .line 4 (.flat (r.M-r.n-r.X))
  | 4, 0 => .line 4 (.flat (-r.M-2*r.T-2*r.S+r.d-r.n+r.Y+2))
  | 4, 1 => .line 4 (.flat (2*r.M+2*r.T+2*r.S-r.Y-2))
  | 4, 2 => .line 4 (.flat (-2*r.T+r.d-r.n+r.X+1))
  | 4, 3 => .line 4 (.flat (r.M+2*r.T+r.S-r.n-r.X-1))
  | 5, 0 => .line 4 (.sloped (r.d-r.n+r.Y) (r.T) (r.M-r.d-r.X))
  | 5, 1 => .line 4 (.sloped (2*r.T-r.Y) (r.T) (-r.M+r.X+1))
  | 5, 2 => .line 4 (.sloped (-r.M+r.d-r.n+r.X) (2*r.T) (-2*r.d-r.Y))
  | 5, 3 => .line 4 (.sloped (r.M+r.T-r.n-r.X) (2*r.T) (-r.d-r.n+r.Y+1))
  | 6, 0 => .line 4 (.sloped (-2*r.M-2*r.S+r.d-r.n+r.Y+1) (r.T) (r.T-r.d-r.X))
  | 6, 1 => .line 4 (.sloped (2*r.M+2*r.T+2*r.S-r.Y-1) (r.T) (-r.T+r.X+1))
  | 6, 2 => .line 4 (.sloped (-r.T+r.d-r.n+r.X) (2*r.T) (2*r.M+2*r.S-2*r.d-r.Y-1))
  | 6, 3 => .line 4 (.sloped (2*r.T-r.n-r.X) (2*r.T) (-2*r.M-2*r.S-r.d-r.n+r.Y+2))
  | 7, 0 => .line 4 (.sloped (-r.M+r.d-r.n+r.Y+1) (r.T) (r.T-r.d-r.X))
  | 7, 1 => .line 4 (.sloped (2*r.M+2*r.S-r.Y-1) (r.T) (-r.T+r.X))
  | 7, 2 => .line 4 (.flat (-r.T+r.d-r.n+r.X))
  | 7, 3 => .line 4 (.flat (2*r.T-r.n-r.X))
  | 8, 0 => .line 4 (.sloped (-2*r.T+r.d-r.n+r.Y) (r.T) (r.M-r.d-r.X-1))
  | 8, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.Y) (r.T) (-r.M+r.X+1))
  | 8, 2 => .line 4 (.flat (-r.M+r.d-r.n+r.X+1))
  | 8, 3 => .line 4 (.flat (r.M+r.T-r.n-r.X-1))
  | 9, 0 => .line 4 (.sloped (-r.M+r.d-r.n+r.Y+1) (r.M+r.T+r.S) (r.T-r.d-r.X))
  | 9, 1 => .line 4 (.sloped (2*r.M+2*r.T+2*r.S-r.Y-1) (r.M+r.T+r.S) (-r.T+r.X+1))
  | 9, 2 => .line 4 (.sloped (-r.T+r.d-r.n+r.X) (r.M+2*r.T+2*r.S) (r.M-2*r.d-r.Y-1))
  | 9, 3 => .line 4 (.sloped (r.M+2*r.T+r.S-r.n-r.X) (r.M+2*r.T+2*r.S) (-r.M-r.d-r.n+r.Y+2))
  | 10, 0 => .boundary (0 ≤ (-2*r.T+r.d+r.n+2*r.X))
  | 10, 1 => .boundary (0 ≤ (2*r.T+r.d-r.n-2*r.X-2))
  | 10, 2 => .boundary (0 ≤ (-2*r.M-r.n+r.Y+1))
  | 10, 3 => .boundary (0 ≤ (3*r.M+2*r.S+r.n-r.Y-2))
  | 11, 0 => .boundary (0 ≤ (-2*r.M-2*r.T+3*r.d-r.n+2*r.X))
  | 11, 1 => .boundary (0 ≤ (2*r.M+2*r.T-r.d+r.n-2*r.X-2))
  | 11, 2 => .boundary (0 ≤ (-r.M+2*r.d-r.n+r.Y+1))
  | 11, 3 => .boundary (0 ≤ (2*r.M+2*r.S-2*r.d+r.n-r.Y-2))
  | _, _ => .boundary True

def arity : ℕ → ℕ
  | 0 => 4
  | 1 => 4
  | 2 => 4
  | 3 => 4
  | 4 => 4
  | 5 => 4
  | 6 => 4
  | 7 => 4
  | 8 => 4
  | 9 => 4
  | 10 => 4
  | 11 => 4
  | _ => 0

def contains (r : Register) (i : ℕ) : Prop := ∀ j : Fin (arity i), (test r i j.val).holds

private abbrev Pos (r : Register) (i : ℕ) := ∀ j : Fin (arity i), ∀ k : Fin 10, (test r i j.val).bound true k.val
private abbrev Neg (r : Register) (i j : ℕ) := ∀ k : Fin 10, (test r i j).bound false k.val


/-- Unfold one test by evaluation and close its validity condition. -/
local macro "valid_case" : tactic =>
  `(tactic| (whnf <;> (try simp only [Line.valid, true_and]) <;> (first | trivial | omega)))

private theorem valid0 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 0 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  fin_cases j <;> valid_case

private theorem valid1 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 1 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  fin_cases j <;> valid_case

private theorem valid2 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 2 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  fin_cases j <;> valid_case

private theorem valid3 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 3 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  fin_cases j <;> valid_case

private theorem valid4 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 4 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  fin_cases j <;> valid_case

private theorem valid5 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 5 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  fin_cases j <;> valid_case

private theorem valid6 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 6 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  fin_cases j <;> valid_case

private theorem valid7 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 7 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  fin_cases j <;> valid_case

private theorem valid8 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 8 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  fin_cases j <;> valid_case

private theorem valid9 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 9 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  fin_cases j <;> valid_case

private theorem valid10 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 10 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  fin_cases j <;> valid_case

private theorem valid11 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 11 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  fin_cases j <;> valid_case

private theorem ok (r : Register) (h : Frame r) (i : Fin 12) (j : Fin 12) (k : Fin 10) :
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

private theorem positive (r : Register) (h : Frame r) (i : Fin 12) (hit : contains r i.val) : Pos r i.val := by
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

private abbrev Outside7 (r : Register) := Neg r 7 0 ∨ Neg r 7 1 ∨ Neg r 7 2 ∨ Neg r 7 3
private theorem outside7 {r : Register} (h : Frame r) (miss : ¬contains r 7) : Outside7 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 7 j.val := fun k =>
    Test.bounds _ false _ (ok r h 7 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside7 <;> tauto

private abbrev Outside8 (r : Register) := Neg r 8 0 ∨ Neg r 8 1 ∨ Neg r 8 2 ∨ Neg r 8 3
private theorem outside8 {r : Register} (h : Frame r) (miss : ¬contains r 8) : Outside8 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 8 j.val := fun k =>
    Test.bounds _ false _ (ok r h 8 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside8 <;> tauto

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

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [test,Test.bound,fact] at x; exact x))

private theorem fact0 {r : Register} (b0 : Frame r) :
    0 ≤ -r.d + r.n + 1 := by
  normalize_fact b0.f1

private theorem fact1 {r : Register} (b0 : Frame r) :
    0 ≤ -r.M + r.T + r.d := by
  normalize_fact b0.f7

private theorem fact2 {r : Register} (b0 : Frame r) :
    r.M ≤ r.S := by
  normalize_fact b0.f10

private theorem fact3 {r : Register} (b0 : Frame r) :
    r.d ≤ 2 := by
  normalize_fact b0.f13

private theorem fact4 {r : Register} (b0 : Frame r) :
    7 ≤ r.M := by
  normalize_fact b0.f14

private theorem fact5 {r : Register} (b0 : Neg r 3 0) :
    r.d - r.n + r.Y < 0 := by
  normalize_fact b0 0

private theorem fact6 {r : Register} (b0 : Neg r 5 0) :
    r.d - r.n + r.Y < -1 ∨ r.X < r.T + (r.M - r.d) := by
  normalize_fact b0 4

private theorem fact7 {r : Register} (b0 : Pos r 0) :
    -2 < r.d - r.n + r.Y ∨ 2 * (r.M + r.T + r.S) + (-r.S - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    -1 < r.d - r.n + r.Y ∨ r.S + (-r.S - r.d - r.X) + r.M ≤ -r.T := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    r.X ≤ r.M + r.T - r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact10 {r : Register} (b0 : Frame r) :
    2 ≤ r.d := by
  normalize_fact b0.f0

private theorem fact11 {r : Register} (b0 : Frame r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.f2

private theorem fact12 {r : Register} (b0 : Frame r) :
    0 ≤ -(2 * r.d) + r.f + 1 := by
  normalize_fact b0.f3

private theorem fact13 {r : Register} (b0 : Frame r) :
    1 ≤ 2 * r.d - r.f := by
  normalize_fact b0.f4

private theorem fact14 {r : Register} (b0 : Frame r) :
    0 ≤ -(2 * r.d) + r.g + 3 := by
  normalize_fact b0.f5

private theorem fact15 {r : Register} (b0 : Frame r) :
    3 ≤ 2 * r.d - r.g := by
  normalize_fact b0.f6

private theorem fact16 {r : Register} (b0 : Frame r) :
    r.d ≤ r.M - r.T := by
  normalize_fact b0.f8

private theorem fact17 {r : Register} (b0 : Frame r) :
    0 ≤ r.M - 5 * r.d + 3 := by
  normalize_fact b0.f9

private theorem fact18 {r : Register} (b0 : Frame r) :
    r.M % 2 = 1 := by
  normalize_fact b0.f11

private theorem fact19 {r : Register} (b0 : Frame r) :
    2 ≤ r.d := by
  normalize_fact b0.f12

private theorem fact20 {r : Register} (b0 : Frame r) :
    r.M ≤ 7 := by
  normalize_fact b0.f15

private theorem fact21 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact22 {r : Register} (b0 : Neg r 5 2) :
    -r.M + r.d - r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact23 {r : Register} (b0 : Neg r 5 2) :
    -r.M + r.d - r.n + r.X < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact24 {r : Register} (b0 : Neg r 5 3) :
    r.M + r.T - r.n < r.X ∨ 0 < -r.d - r.n + r.Y + 1 := by
  normalize_fact b0 5

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    r.X < 1 + (r.M + r.T - r.n) ∨ 2 * r.S + (-r.d - r.n + r.Y + 1) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact26 {r : Register} (b0 : Neg r 2 0) :
    -r.M + r.d - r.n + r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact27 {r : Register} (b0 : Neg r 2 0) :
    -r.M + r.d - r.n + r.Y + 1 < 2 ∨ 2 * (r.T + r.S) < r.M + r.T - r.d - r.X := by
  normalize_fact b0 7

private theorem fact28 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Pos r 0) :
    r.Y ≤ r.M + 2 * r.T + 2 * r.S + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact30 {r : Register} (b0 : Pos r 0) :
    -4 < r.S + r.d - r.n + r.X ∨ 4 * (r.M + 2 * r.T + 2 * r.S) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 1

private theorem fact31 {r : Register} (b0 : Neg r 3 2) :
    r.S + r.d - r.n + r.X < 0 := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.S + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact33 {r : Register} (b0 : Pos r 0) :
    -1 < r.S + r.d - r.n + r.X ∨ 2 * r.S + (-(2 * r.d) - r.Y) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact34 {r : Register} (b0 : Neg r 3 3) :
    r.M - r.n < r.X := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Neg r 5 0) :
    r.d - r.n + r.Y < 0 ∨ r.X < r.M - r.d := by
  normalize_fact b0 5

private theorem fact36 {r : Register} (b0 : Neg r 2 0) :
    -r.M + r.d - r.n + r.Y + 1 < 0 ∨ r.X < r.M + r.T - r.d := by
  normalize_fact b0 5

private theorem fact37 {r : Register} (b0 : Neg r 2 0) :
    -r.M + r.d - r.n + r.Y < 0 ∨ r.T + r.S < r.M + r.T - r.d - r.X := by
  normalize_fact b0 6

private theorem fact38 {r : Register} (b0 : Neg r 5 3) :
    r.M + r.T ≤ 4 + r.X + r.n := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Neg r 5 3) :
    r.M + r.T - r.n - r.X < 1 ∨ 2 * r.T < -r.d - r.n + r.Y + 1 := by
  normalize_fact b0 6

private theorem fact40 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact41 {r : Register} (b0 : Pos r 0) :
    r.X < r.M + r.T - r.n ∨ -r.d - r.n + r.Y + 1 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 5

private theorem fact42 {r : Register} (b0 : Neg r 2 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 5 + r.Y := by
  normalize_fact b0 0

private theorem fact43 {r : Register} (b0 : Neg r 2 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y - 1 < -1 ∨ -r.S < -r.M - r.T + r.X + 1 + r.T := by
  normalize_fact b0 4

private theorem fact44 {r : Register} (b0 : Neg r 2 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ 0 < -r.M - r.T + r.X + 1 := by
  normalize_fact b0 5

private theorem fact45 {r : Register} (b0 : Pos r 0) :
    r.Y < 1 + (r.M + 2 * r.T + 2 * r.S) ∨ r.S + (r.S + r.X + 1) + r.M ≤ -r.T := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    r.Y < r.M + 2 * r.T + 2 * r.S ∨ r.S + r.X + 1 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact47 {r : Register} (b0 : Neg r 2 2) :
    -r.M - r.T + r.d - r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact48 {r : Register} (b0 : Neg r 4 0) :
    -r.M - 2 * r.T - 2 * r.S + r.d - r.n + r.Y + 2 < 0 := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : Pos r 0) :
    -4 < r.d - r.n + r.Y ∨ 4 * (r.M + r.T + r.S) + (-r.S - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 1

private theorem fact50 {r : Register} (b0 : Pos r 0) :
    -3 < r.d - r.n + r.Y ∨ 3 * (r.M + r.T + r.S) + (-r.S - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 2

private theorem fact51 {r : Register} (b0 : Neg r 1 0) :
    -r.M + r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Neg r 1 0) :
    -r.M + r.d - r.n + r.Y < 0 ∨ r.X < -r.S - r.d := by
  normalize_fact b0 5

private theorem fact53 {r : Register} (b0 : Pos r 0) :
    -3 < r.S + r.d - r.n + r.X ∨ 3 * (r.M + 2 * r.T + 2 * r.S) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 2

private theorem fact54 {r : Register} (b0 : Pos r 0) :
    -2 < r.S + r.d - r.n + r.X ∨ 2 * (r.M + 2 * r.T + 2 * r.S) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 3

private theorem fact55 {r : Register} (b0 : Neg r 1 0) :
    -r.M + r.d - r.n + r.Y < -1 ∨ -r.S < -r.S - r.d - r.X + r.T := by
  normalize_fact b0 4

private theorem fact56 {r : Register} (b0 : Pos r 0) :
    r.X < 2 + (r.M + r.T - r.n) ∨ -r.d - r.n + r.Y + 1 ≤ -(2 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨3,by decide⟩ 3

private theorem fact57 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ r.T + r.S < r.S + r.X + 1 := by
  normalize_fact b0 6

private theorem fact59 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 2 ∨ 2 * (r.T + r.S) < r.S + r.X + 1 := by
  normalize_fact b0 7

private theorem fact60 {r : Register} (b0 : Neg r 2 2) :
    -r.M - r.T + r.d - r.n + r.X < -1 ∨ -(2 * r.S) < r.M - 2 * r.d - r.Y - 1 + 2 * r.T := by
  normalize_fact b0 4

private theorem fact61 {r : Register} (b0 : Pos r 0) :
    r.X < 4 + (r.M + r.T - r.n) ∨ -r.d - r.n + r.Y + 1 ≤ -(4 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨3,by decide⟩ 1

private theorem fact62 {r : Register} (b0 : Neg r 1 2) :
    r.S + r.d - r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Neg r 1 2) :
    r.S + r.d - r.n + r.X < -1 ∨ -(2 * r.S) < r.M - 2 * r.d - r.Y + 2 * r.T := by
  normalize_fact b0 4

private theorem fact64 {r : Register} (b0 : Neg r 1 2) :
    r.S + r.d - r.n + r.X < 0 ∨ r.Y < r.M - 2 * r.d := by
  normalize_fact b0 5

private theorem fact65 {r : Register} (b0 : Neg r 1 3) :
    r.T - r.n - r.X < 1 ∨ 2 * r.T + 2 * r.S < -r.M - r.d - r.n + r.Y + 1 := by
  normalize_fact b0 6

private theorem fact66 {r : Register} (b0 : Neg r 10 0) :
    -(2 * r.T) + r.d + r.n + 2 * r.X < 0 := by
  normalize_fact b0 0

private theorem fact67 {r : Register} (b0 : Neg r 8 0) :
    -(2 * r.T) + r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Neg r 10 1) :
    2 * r.T + r.d - r.n - 2 * r.X < 2 := by
  normalize_fact b0 0

private theorem fact69 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - r.Y < 1 ∨ r.T < -r.M + r.X + 1 := by
  normalize_fact b0 6

private theorem fact70 {r : Register} (b0 : Neg r 8 0) :
    -(2 * r.T) + r.d - r.n + r.Y < 0 ∨ 1 < r.M - r.d - r.X := by
  normalize_fact b0 5

private theorem fact71 {r : Register} (b0 : Neg r 5 2) :
    -r.M + r.d - r.n + r.X < -1 ∨ r.Y + 2 * r.d < 2 * r.T := by
  normalize_fact b0 4

private theorem fact72 {r : Register} (b0 : Neg r 8 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact73 {r : Register} (b0 : Neg r 8 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ r.T < -r.M + r.X + 1 := by
  normalize_fact b0 6

private theorem fact74 {r : Register} (b0 : Neg r 8 2) :
    -r.M + r.d - r.n + r.X + 1 < 0 := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : Neg r 8 3) :
    r.M + r.T - r.n - r.X < 1 := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Neg r 1 3) :
    r.T - r.n < r.X ∨ 0 < -r.M - r.d - r.n + r.Y + 1 := by
  normalize_fact b0 5

private theorem fact77 {r : Register} (b0 : Neg r 7 0) :
    -r.M + r.d - r.n + r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact78 {r : Register} (b0 : Neg r 7 0) :
    -r.M + r.d - r.n + r.Y + 1 < 0 ∨ r.X < r.T - r.d := by
  normalize_fact b0 5

private theorem fact79 {r : Register} (b0 : Neg r 10 2) :
    -(2 * r.M) - r.n + r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Neg r 1 3) :
    r.T ≤ 4 + r.X + r.n := by
  normalize_fact b0 0

private theorem fact81 {r : Register} (b0 : Neg r 7 1) :
    2 * r.M + 2 * r.S ≤ 5 + r.Y := by
  normalize_fact b0 0

private theorem fact82 {r : Register} (b0 : Neg r 7 2) :
    -r.T + r.d - r.n + r.X < 0 := by
  normalize_fact b0 0

private theorem fact83 {r : Register} (b0 : Neg r 7 3) :
    2 * r.T - r.n < r.X := by
  normalize_fact b0 0

private theorem fact84 {r : Register} (b0 : Neg r 8 0) :
    -(2 * r.T) + r.d - r.n + r.Y < -1 ∨ 1 < r.T + (r.M - r.d - r.X) := by
  normalize_fact b0 4

private theorem fact85 {r : Register} (b0 : Neg r 10 3) :
    3 * r.M + 2 * r.S + r.n - r.Y < 2 := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Neg r 4 1) :
    2 * r.M + 2 * r.T + 2 * r.S - r.Y < 2 := by
  normalize_fact b0 0

private theorem fact87 {r : Register} (b0 : Neg r 4 2) :
    -(2 * r.T) + r.d - r.n + r.X + 1 < 0 := by
  normalize_fact b0 0

private theorem fact88 {r : Register} (b0 : Neg r 7 0) :
    -r.M + r.d - r.n + r.Y < 0 ∨ r.T < r.T - r.d - r.X := by
  normalize_fact b0 6

private theorem fact89 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.M) - 2 * r.S + r.d - r.n + r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact90 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.M) - 2 * r.S + r.d - r.n + r.Y < 0 ∨ r.T < r.T - r.d - r.X := by
  normalize_fact b0 6

private theorem fact91 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.M) - 2 * r.S + r.d - r.n + r.Y + 1 < 3 ∨ 3 * r.T < r.T - r.d - r.X := by
  normalize_fact b0 8

private theorem fact92 {r : Register} (b0 : Neg r 7 1) :
    2 * r.M + 2 * r.S - r.Y - 1 < -3 ∨ r.T < r.X + 3 * r.T := by
  normalize_fact b0 2

private theorem fact93 {r : Register} (b0 : Neg r 7 1) :
    2 * r.M + 2 * r.S - r.Y - 1 < -1 ∨ 0 < r.X := by
  normalize_fact b0 4

private theorem fact94 {r : Register} (b0 : Neg r 7 1) :
    2 * r.M + 2 * r.S - r.Y - 1 < 1 ∨ r.T + r.T < r.X := by
  normalize_fact b0 6

private theorem fact95 {r : Register} (b0 : Neg r 6 1) :
    2 * r.M + 2 * r.T + 2 * r.S ≤ 5 + r.Y := by
  normalize_fact b0 0

private theorem fact96 {r : Register} (b0 : Pos r 0) :
    r.Y < 2 + (r.M + 2 * r.T + 2 * r.S) ∨ r.S + r.X + 1 ≤ -(2 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact97 {r : Register} (b0 : Neg r 6 2) :
    -r.T + r.d - r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Neg r 5 0) :
    r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact99 {r : Register} (b0 : Neg r 8 0) :
    -(2 * r.T) + r.d - r.n + r.Y < 1 ∨ r.T < r.M - r.d - r.X - 1 := by
  normalize_fact b0 6

private theorem fact100 {r : Register} (b0 : Neg r 6 2) :
    -r.T + r.d - r.n + r.X < 0 ∨ 1 < 2 * r.M + 2 * r.S - 2 * r.d - r.Y := by
  normalize_fact b0 5

private theorem fact101 {r : Register} (b0 : Neg r 8 1) :
    r.M + 2 * r.T + 2 * r.S < r.Y ∨ 0 < -r.M + r.X + 1 := by
  normalize_fact b0 5

private theorem fact102 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S < r.Y ∨ 0 < r.S + r.X + 1 := by
  normalize_fact b0 5

private theorem fact103 {r : Register} (b0 : Pos r 0) :
    r.Y < 4 + (r.M + 2 * r.T + 2 * r.S) ∨ r.S + r.X + 1 ≤ -(4 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 1

private theorem fact104 {r : Register} (b0 : Pos r 0) :
    r.Y < 3 + (r.M + 2 * r.T + 2 * r.S) ∨ r.S + r.X + 1 ≤ -(3 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 2

private theorem fact105 {r : Register} (b0 : Neg r 6 3) :
    2 * r.T - r.n - r.X < 1 ∨ 2 * r.T < -(2 * r.M) - 2 * r.S - r.d - r.n + r.Y + 2 := by
  normalize_fact b0 6

private theorem fact106 {r : Register} (b0 : Neg r 4 3) :
    r.M + 2 * r.T + r.S - r.n - r.X < 1 := by
  normalize_fact b0 0

private theorem fact107 {r : Register} (b0 : Neg r 2 3) :
    r.M + 2 * r.T + r.S ≤ 4 + r.X + r.n := by
  normalize_fact b0 0

private theorem fact108 {r : Register} (b0 : Neg r 1 0) :
    -r.M + r.d - r.n + r.Y < -2 ∨ r.X < 2 * (r.T + r.S) + (-r.S - r.d) := by
  normalize_fact b0 3

private theorem fact109 {r : Register} (b0 : Pos r 9) :
    -2 < -r.M + r.d - r.n + r.Y + 1 ∨ 2 * (r.M + r.T + r.S) + (r.T - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact110 {r : Register} (b0 : Pos r 9) :
    -1 < -r.M + r.d - r.n + r.Y + 1 ∨ r.S + (r.T - r.d - r.X) + r.M ≤ -r.T := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact111 {r : Register} (b0 : Pos r 9) :
    1 ≤ 2 * r.M + 2 * r.T + 2 * r.S - r.Y + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact112 {r : Register} (b0 : Pos r 9) :
    -4 ≤ -r.T + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact113 {r : Register} (b0 : Pos r 9) :
    -2 < -r.T + r.d - r.n + r.X ∨ 2 * (r.M + 2 * r.T + 2 * r.S) + (r.M - 2 * r.d - r.Y) ≤ 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 3

private theorem fact114 {r : Register} (b0 : Pos r 9) :
    -1 < -r.T + r.d - r.n + r.X ∨ 2 * r.S + (r.M - 2 * r.d - r.Y - 1) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact115 {r : Register} (b0 : Pos r 9) :
    r.X ≤ r.M + 2 * r.T + r.S - r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact116 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 3 ∨ 3 * (r.T + r.S) < r.S + r.X + 1 := by
  normalize_fact b0 8

private theorem fact117 {r : Register} (b0 : Neg r 6 1) :
    2 * r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ 0 < -r.T + r.X + 1 := by
  normalize_fact b0 5

private theorem fact118 {r : Register} (b0 : Pos r 9) :
    r.Y < 2 * r.M + 2 * r.T + 2 * r.S ∨ r.S + (-r.T + r.X + 1) + r.M ≤ -r.T := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact119 {r : Register} (b0 : Pos r 9) :
    1 < 2 * r.M + 2 * r.T + 2 * r.S - r.Y ∨ -r.T + r.X + 1 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact120 {r : Register} (b0 : Neg r 6 2) :
    -r.T + r.d - r.n + r.X < -1 ∨ 1 < 2 * r.T + (2 * r.M + 2 * r.S - 2 * r.d - r.Y) := by
  normalize_fact b0 4

private theorem fact121 {r : Register} (b0 : Neg r 6 3) :
    2 * r.T ≤ 4 + r.X + r.n := by
  normalize_fact b0 0

private theorem fact122 {r : Register} (b0 : Neg r 6 0) :
    -(2 * r.M) - 2 * r.S + r.d - r.n + r.Y + 1 < 0 ∨ r.X < r.T - r.d := by
  normalize_fact b0 5

private theorem fact123 {r : Register} (b0 : Neg r 6 1) :
    2 * r.M + 2 * r.T + 2 * r.S - r.Y - 1 < 1 ∨ r.T < -r.T + r.X + 1 := by
  normalize_fact b0 6

private theorem fact124 {r : Register} (b0 : Pos r 9) :
    r.X < r.M + 2 * r.T + r.S - r.n ∨ -r.M - r.d - r.n + r.Y + 2 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 5

private theorem fact125 {r : Register} (b0 : Pos r 9) :
    -4 ≤ -r.M + r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact126 {r : Register} (b0 : Pos r 9) :
    -4 < -r.T + r.d - r.n + r.X ∨ 4 * (r.M + 2 * r.T + 2 * r.S) + (r.M - 2 * r.d - r.Y) ≤ 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 1

private theorem fact127 {r : Register} (b0 : Neg r 2 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y - 1 < 1 ∨ r.T + r.S < -r.M - r.T + r.X + 1 := by
  normalize_fact b0 6

private theorem fact128 {r : Register} (b0 : Pos r 9) :
    -3 < -r.T + r.d - r.n + r.X ∨ 3 * (r.M + 2 * r.T + 2 * r.S) + (r.M - 2 * r.d - r.Y) ≤ 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 2

private theorem fact129 {r : Register} (b0 : Neg r 11 0) :
    -(2 * r.M) - 2 * r.T + 3 * r.d - r.n + 2 * r.X < 0 := by
  normalize_fact b0 0

private theorem fact130 {r : Register} (b0 : Pos r 9) :
    1 < 4 + (2 * r.M + 2 * r.T + 2 * r.S - r.Y) ∨ -r.T + r.X + 1 ≤ -(4 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 1

private theorem fact131 {r : Register} (b0 : Pos r 9) :
    1 < 3 + (2 * r.M + 2 * r.T + 2 * r.S - r.Y) ∨ -r.T + r.X + 1 ≤ -(3 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 2

private theorem fact132 {r : Register} (b0 : Pos r 9) :
    1 < 2 + (2 * r.M + 2 * r.T + 2 * r.S - r.Y) ∨ -r.T + r.X + 1 ≤ -(2 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact133 {r : Register} (b0 : Neg r 6 3) :
    2 * r.T - r.n < r.X ∨ 0 < -(2 * r.M) - 2 * r.S - r.d - r.n + r.Y + 2 := by
  normalize_fact b0 5

private theorem fact134 {r : Register} (b0 : Neg r 2 2) :
    -r.M - r.T + r.d - r.n + r.X < 0 ∨ 1 < r.M - 2 * r.d - r.Y := by
  normalize_fact b0 5

private theorem fact135 {r : Register} (b0 : Neg r 11 1) :
    2 * r.M + 2 * r.T - r.d + r.n - 2 * r.X < 2 := by
  normalize_fact b0 0

private theorem fact136 {r : Register} (b0 : Neg r 11 2) :
    -r.M + 2 * r.d - r.n + r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact137 {r : Register} (b0 : Neg r 11 3) :
    2 * r.M + 2 * r.S - 2 * r.d + r.n - r.Y < 2 := by
  normalize_fact b0 0

private theorem fact138 {r : Register} (b0 : Neg r 2 3) :
    r.M + 2 * r.T + r.S - r.n < r.X ∨ 0 < -r.M - r.d - r.n + r.Y + 2 := by
  normalize_fact b0 5

private theorem fact139 {r : Register} (b0 : Neg r 2 3) :
    r.M + 2 * r.T + r.S - r.n - r.X < 1 ∨ 2 * r.T + 2 * r.S < -r.M - r.d - r.n + r.Y + 2 := by
  normalize_fact b0 6

private theorem fact140 {r : Register} (b0 : Pos r 9) :
    r.X < 4 + (r.M + 2 * r.T + r.S - r.n) ∨ -r.M - r.d - r.n + r.Y + 2 ≤ -(4 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨3,by decide⟩ 1

private theorem fact141 {r : Register} (b0 : Pos r 9) :
    r.X < 3 + (r.M + 2 * r.T + r.S - r.n) ∨ -r.M - r.d - r.n + r.Y + 2 ≤ -(3 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨3,by decide⟩ 2

private theorem fact142 {r : Register} (b0 : Pos r 9) :
    r.X < 2 + (r.M + 2 * r.T + r.S - r.n) ∨ -r.M - r.d - r.n + r.Y + 2 ≤ -(2 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨3,by decide⟩ 3

private theorem fact143 {r : Register} (b0 : Pos r 9) :
    r.X < 1 + (r.M + 2 * r.T + r.S - r.n) ∨ 2 * r.S + (-r.M - r.d - r.n + r.Y + 2) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact144 {r : Register} (b0 : Neg r 7 0) :
    -r.M + r.d - r.n + r.Y + 1 < -4 ∨ r.X < 4 * r.T + (r.T - r.d) := by
  normalize_fact b0 1

private theorem fact145 {r : Register} (b0 : Neg r 7 0) :
    -r.M + r.d - r.n + r.Y + 1 < -3 ∨ r.X < 3 * r.T + (r.T - r.d) := by
  normalize_fact b0 2

private theorem fact146 {r : Register} (b0 : Neg r 7 0) :
    -r.M + r.d - r.n + r.Y + 1 < -2 ∨ r.X < 2 * r.T + (r.T - r.d) := by
  normalize_fact b0 3

private theorem fact147 {r : Register} (b0 : Neg r 7 0) :
    -r.M + r.d - r.n + r.Y + 1 < -1 ∨ r.X < r.T + (r.T - r.d) := by
  normalize_fact b0 4

private theorem fact148 {r : Register} (b0 : Neg r 7 1) :
    2 * r.M + 2 * r.S - r.Y - 1 < 2 ∨ r.T + 2 * r.T < r.X := by
  normalize_fact b0 7

private theorem fact149 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - r.Y < 2 ∨ 2 * r.T < -r.M + r.X + 1 := by
  normalize_fact b0 7

private theorem fact150 {r : Register} (b0 : Neg r 2 0) :
    -r.M + r.d - r.n + r.Y + 1 < -1 ∨ -r.S < r.M + r.T - r.d - r.X + r.T := by
  normalize_fact b0 4

private theorem fact151 {r : Register} (b0 : Pos r 9) :
    -4 < -r.M + r.d - r.n + r.Y + 1 ∨ 4 * (r.M + r.T + r.S) + (r.T - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 1

private theorem fact152 {r : Register} (b0 : Pos r 9) :
    -3 < -r.M + r.d - r.n + r.Y + 1 ∨ 3 * (r.M + r.T + r.S) + (r.T - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 2

private theorem fact153 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact154 {r : Register} (b0 : Pos r 1) :
    -3 < -r.M + r.d - r.n + r.Y ∨ 3 * (r.T + r.S) + (-r.S - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 2

private theorem fact155 {r : Register} (b0 : Pos r 1) :
    r.X ≤ r.T - r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact156 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact157 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S < r.Y ∨ 0 < r.S + r.X + 1 := by
  normalize_fact b0 5

private theorem fact158 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ r.M + r.T + r.S < r.S + r.X + 1 := by
  normalize_fact b0 6

private theorem fact159 {r : Register} (b0 : Pos r 1) :
    r.Y < 1 + (r.M + 2 * r.T + 2 * r.S) ∨ r.S + r.X + 1 + r.T ≤ -r.S := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact160 {r : Register} (b0 : Pos r 1) :
    r.Y < r.M + 2 * r.T + 2 * r.S ∨ r.S + r.X + 1 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact161 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.S + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact162 {r : Register} (b0 : Pos r 1) :
    r.X < r.T - r.n ∨ -r.M - r.d - r.n + r.Y + 1 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 5

private theorem fact163 {r : Register} (b0 : Neg r 0 2) :
    r.S + r.d - r.n + r.X < -1 ∨ -(2 * r.T) < 2 * r.S + (-(2 * r.d) - r.Y) + r.M := by
  normalize_fact b0 4

private theorem fact164 {r : Register} (b0 : Neg r 0 2) :
    r.S + r.d - r.n + r.X < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact165 {r : Register} (b0 : Pos r 1) :
    -4 ≤ -r.M + r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact166 {r : Register} (b0 : Pos r 1) :
    -2 < r.S + r.d - r.n + r.X ∨ 2 * (2 * r.T + 2 * r.S) + (r.M - 2 * r.d) ≤ r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 3

private theorem fact167 {r : Register} (b0 : Pos r 1) :
    -1 < r.S + r.d - r.n + r.X ∨ r.M - 2 * r.d - r.Y + 2 * r.T ≤ -(2 * r.S) := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact168 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T ≤ 4 + r.X + r.n := by
  normalize_fact b0 0

private theorem fact169 {r : Register} (b0 : Pos r 1) :
    -2 < -r.M + r.d - r.n + r.Y ∨ 2 * (r.T + r.S) + (-r.S - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact170 {r : Register} (b0 : Pos r 1) :
    r.X < 3 + (r.T - r.n) ∨ -r.M - r.d - r.n + r.Y + 1 ≤ -(3 * (2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨3,by decide⟩ 2

private theorem fact171 {r : Register} (b0 : Neg r 9 0) :
    -r.M + r.d - r.n + r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact172 {r : Register} (b0 : Neg r 9 0) :
    -r.M + r.d - r.n + r.Y + 1 < -1 ∨ -r.T < r.S + (r.T - r.d - r.X) + r.M := by
  normalize_fact b0 4

private theorem fact173 {r : Register} (b0 : Neg r 9 0) :
    -r.M + r.d - r.n + r.Y + 1 < 0 ∨ r.X < r.T - r.d := by
  normalize_fact b0 5

private theorem fact174 {r : Register} (b0 : Pos r 2) :
    -2 < -r.M + r.d - r.n + r.Y + 1 ∨ 2 * (r.T + r.S) + (r.M + r.T - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact175 {r : Register} (b0 : Pos r 2) :
    -1 < -r.M + r.d - r.n + r.Y + 1 ∨ r.M + r.T - r.d - r.X + r.T ≤ -r.S := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact176 {r : Register} (b0 : Pos r 2) :
    1 ≤ r.M + 2 * r.T + 2 * r.S - r.Y + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact177 {r : Register} (b0 : Pos r 2) :
    -2 < -r.M - r.T + r.d - r.n + r.X ∨ 2 * (2 * r.T + 2 * r.S) + (r.M - 2 * r.d - r.Y) ≤ 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 3

private theorem fact178 {r : Register} (b0 : Pos r 2) :
    -1 < -r.M - r.T + r.d - r.n + r.X ∨ r.M - 2 * r.d - r.Y - 1 + 2 * r.T ≤ -(2 * r.S) := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact179 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.M + 2 * r.T + r.S - r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact180 {r : Register} (b0 : Neg r 9 1) :
    2 * r.M + 2 * r.T + 2 * r.S ≤ 5 + r.Y := by
  normalize_fact b0 0

private theorem fact181 {r : Register} (b0 : Pos r 2) :
    1 < 3 + (r.M + 2 * r.T + 2 * r.S - r.Y) ∨ -r.M - r.T + r.X + 1 ≤ -(3 * (r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 2

private theorem fact182 {r : Register} (b0 : Pos r 2) :
    -4 ≤ -r.M - r.T + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact183 {r : Register} (b0 : Neg r 9 2) :
    -r.T + r.d - r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact184 {r : Register} (b0 : Pos r 2) :
    r.Y < r.M + 2 * r.T + 2 * r.S ∨ -r.M - r.T + r.X + 1 + r.T ≤ -r.S := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact185 {r : Register} (b0 : Pos r 2) :
    -3 < -r.M - r.T + r.d - r.n + r.X ∨ 3 * (2 * r.T + 2 * r.S) + (r.M - 2 * r.d - r.Y) ≤ 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 2

private theorem fact186 {r : Register} (b0 : Neg r 9 3) :
    r.M + 2 * r.T + r.S ≤ 4 + r.X + r.n := by
  normalize_fact b0 0

private theorem fact187 {r : Register} (b0 : Neg r 9 3) :
    r.M + 2 * r.T + r.S - r.n < r.X ∨ 0 < -r.M - r.d - r.n + r.Y + 2 := by
  normalize_fact b0 5

private theorem fact188 {r : Register} (b0 : Neg r 9 3) :
    r.M + 2 * r.T + r.S - r.n - r.X < 1 ∨ r.M + 2 * r.T + 2 * r.S < -r.M - r.d - r.n + r.Y + 2 := by
  normalize_fact b0 6

private theorem fact189 {r : Register} (b0 : Pos r 2) :
    1 < r.M + 2 * r.T + 2 * r.S - r.Y ∨ -r.M - r.T + r.X + 1 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact190 {r : Register} (b0 : Pos r 2) :
    r.X < 1 + (r.M + 2 * r.T + r.S - r.n) ∨ -r.M - r.d - r.n + r.Y + 2 + 2 * r.T ≤ -(2 * r.S) := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact191 {r : Register} (b0 : Pos r 2) :
    r.X < r.M + 2 * r.T + r.S - r.n ∨ -r.M - r.d - r.n + r.Y + 2 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 5

private theorem fact192 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y < 0 ∨ r.X < -r.S - r.d := by
  normalize_fact b0 5

private theorem fact193 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact194 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.S + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact195 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact196 {r : Register} (b0 : Pos r 3) :
    r.X ≤ r.M - r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact197 {r : Register} (b0 : Pos r 4) :
    0 ≤ -r.M - 2 * r.T - 2 * r.S + r.d - r.n + r.Y + 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact198 {r : Register} (b0 : Neg r 9 1) :
    2 * r.M + 2 * r.T + 2 * r.S - r.Y - 1 < 1 ∨ r.M + r.T + r.S < -r.T + r.X + 1 := by
  normalize_fact b0 6

private theorem fact199 {r : Register} (b0 : Pos r 4) :
    2 ≤ 2 * r.M + 2 * r.T + 2 * r.S - r.Y := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact200 {r : Register} (b0 : Pos r 4) :
    1 ≤ r.M + 2 * r.T + r.S - r.n - r.X := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact201 {r : Register} (b0 : Neg r 9 2) :
    -r.T + r.d - r.n + r.X < 0 ∨ 1 < r.M - 2 * r.d - r.Y := by
  normalize_fact b0 5

private theorem fact202 {r : Register} (b0 : Pos r 4) :
    0 ≤ -(2 * r.T) + r.d - r.n + r.X + 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact203 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y < -1 ∨ -r.T < r.S + (-r.S - r.d - r.X) + r.M := by
  normalize_fact b0 4

private theorem fact204 {r : Register} (b0 : Pos r 5) :
    -3 < r.d - r.n + r.Y ∨ 3 * r.T + (r.M - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 2

private theorem fact205 {r : Register} (b0 : Pos r 5) :
    -2 < r.d - r.n + r.Y ∨ 2 * r.T + (r.M - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact206 {r : Register} (b0 : Pos r 5) :
    -1 < r.d - r.n + r.Y ∨ r.T + (r.M - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact207 {r : Register} (b0 : Pos r 5) :
    -1 < -r.M + r.d - r.n + r.X ∨ 2 * r.T ≤ r.Y + 2 * r.d := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact208 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.M + r.T - r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact209 {r : Register} (b0 : Pos r 5) :
    r.X < 1 + (r.M + r.T - r.n) ∨ -r.d - r.n + r.Y + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact210 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact211 {r : Register} (b0 : Neg r 0 2) :
    r.S + r.d - r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact212 {r : Register} (b0 : Pos r 5) :
    -4 ≤ -r.M + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact213 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - r.n < r.X ∨ 0 < -r.d - r.n + r.Y + 1 := by
  normalize_fact b0 5

private theorem fact214 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - r.n - r.X < 1 ∨ r.M + 2 * r.T + 2 * r.S < -r.d - r.n + r.Y + 1 := by
  normalize_fact b0 6

private theorem fact215 {r : Register} (b0 : Pos r 5) :
    r.Y < 2 * r.T ∨ -r.M + r.X + 1 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact216 {r : Register} (b0 : Pos r 5) :
    r.X < r.M + r.T - r.n ∨ -r.d - r.n + r.Y + 1 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 5

private theorem fact217 {r : Register} (b0 : Pos r 6) :
    -4 ≤ -(2 * r.M) - 2 * r.S + r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact218 {r : Register} (b0 : Neg r 9 1) :
    2 * r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ 0 < -r.T + r.X + 1 := by
  normalize_fact b0 5

private theorem fact219 {r : Register} (b0 : Pos r 6) :
    1 ≤ 2 * r.M + 2 * r.T + 2 * r.S - r.Y + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact220 {r : Register} (b0 : Pos r 6) :
    r.Y < 2 * r.M + 2 * r.T + 2 * r.S ∨ -r.T + r.X + 1 ≤ -r.T := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact221 {r : Register} (b0 : Pos r 6) :
    1 < 2 * r.M + 2 * r.T + 2 * r.S - r.Y ∨ -r.T + r.X + 1 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact222 {r : Register} (b0 : Pos r 6) :
    -4 ≤ -r.T + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact223 {r : Register} (b0 : Pos r 6) :
    -2 < -r.T + r.d - r.n + r.X ∨ 2 * (2 * r.T) + (2 * r.M + 2 * r.S - 2 * r.d - r.Y) ≤ 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 3

private theorem fact224 {r : Register} (b0 : Pos r 6) :
    r.X < 1 + (2 * r.T - r.n) ∨ -(2 * r.M) - 2 * r.S - r.d - r.n + r.Y + 2 ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact225 {r : Register} (b0 : Pos r 6) :
    r.X < 2 * r.T - r.n ∨ -(2 * r.M) - 2 * r.S - r.d - r.n + r.Y + 2 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 5

private theorem fact226 {r : Register} (b0 : Neg r 9 2) :
    -r.T + r.d - r.n + r.X < -1 ∨ -(2 * r.T) < 2 * r.S + (r.M - 2 * r.d - r.Y - 1) + r.M := by
  normalize_fact b0 4

private theorem fact227 {r : Register} (b0 : Pos r 6) :
    -2 < -(2 * r.M) - 2 * r.S + r.d - r.n + r.Y + 1 ∨ 2 * r.T + (r.T - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact228 {r : Register} (b0 : Pos r 6) :
    -1 < -r.T + r.d - r.n + r.X ∨ 2 * r.T + (2 * r.M + 2 * r.S - 2 * r.d - r.Y) ≤ 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact229 {r : Register} (b0 : Pos r 6) :
    r.X ≤ 2 * r.T - r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact230 {r : Register} (b0 : Pos r 7) :
    -2 < -r.M + r.d - r.n + r.Y + 1 ∨ 2 * r.T + (r.T - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact231 {r : Register} (b0 : Pos r 7) :
    0 ≤ -r.T + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact232 {r : Register} (b0 : Pos r 7) :
    r.X ≤ 2 * r.T - r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact233 {r : Register} (b0 : Pos r 7) :
    r.Y < 2 * r.M + 2 * r.S ∨ r.X ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact234 {r : Register} (b0 : Pos r 7) :
    1 < 2 * r.M + 2 * r.S - r.Y ∨ r.X ≤ r.T := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact235 {r : Register} (b0 : Pos r 8) :
    -4 ≤ -(2 * r.T) + r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact236 {r : Register} (b0 : Pos r 8) :
    -2 < -(2 * r.T) + r.d - r.n + r.Y ∨ 2 * r.T + (r.M - r.d - r.X) ≤ 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact237 {r : Register} (b0 : Pos r 8) :
    0 ≤ -r.M + r.d - r.n + r.X + 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact238 {r : Register} (b0 : Pos r 8) :
    1 ≤ r.M + r.T - r.n - r.X := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact239 {r : Register} (b0 : Pos r 8) :
    r.Y < 2 + (r.M + 2 * r.T + 2 * r.S) ∨ -r.M + r.X + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact240 {r : Register} (b0 : Pos r 8) :
    -1 < -(2 * r.T) + r.d - r.n + r.Y ∨ r.T + (r.M - r.d - r.X) ≤ 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact241 {r : Register} (b0 : Pos r 10) :
    0 ≤ -(2 * r.T) + r.d + r.n + 2 * r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact242 {r : Register} (b0 : Pos r 10) :
    2 ≤ 2 * r.T + r.d - r.n - 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact243 {r : Register} (b0 : Pos r 10) :
    0 ≤ -(2 * r.M) - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact244 {r : Register} (b0 : Pos r 10) :
    2 ≤ 3 * r.M + 2 * r.S + r.n - r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact245 {r : Register} (b0 : Pos r 11) :
    0 ≤ -(2 * r.M) - 2 * r.T + 3 * r.d - r.n + 2 * r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact246 {r : Register} (b0 : Pos r 11) :
    0 ≤ -r.M + 2 * r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact247 {r : Register} (b0 : Pos r 11) :
    2 ≤ 2 * r.M + 2 * r.S - 2 * r.d + r.n - r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact248 {r : Register} (b0 : Pos r 11) :
    2 ≤ 2 * r.M + 2 * r.T - r.d + r.n - 2 * r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem cell0 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n_3_0; have f6 := fact6 n_5_0; have f7 := fact7 p; have f8 := fact8 p
  have f9 := fact9 p; have f10 := fact10 h; have f11 := fact11 h; have f12 := fact12 h
  have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h; have f16 := fact16 h
  have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h; have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell1 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_5_1 : Neg r 5 1) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact5 n_3_0; have f5 := fact21 n_5_1; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell2 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 n_3_0; have f6 := fact22 n_5_2; have f7 := fact23 n_5_2
  have f8 := fact7 p; have f9 := fact8 p; have f10 := fact9 p; have f11 := fact10 h
  have f12 := fact0 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell3 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 n_3_0; have f7 := fact24 n_5_3
  have f8 := fact7 p; have f9 := fact9 p; have f10 := fact25 p; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell4 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact26 n_2_0; have f6 := fact27 n_2_0; have f7 := fact28 n_3_1
  have f8 := fact29 p; have f9 := fact30 p; have f10 := fact10 h; have f11 := fact0 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell5 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact26 n_2_0; have f5 := fact31 n_3_2; have f6 := fact32 p; have f7 := fact33 p
  have f8 := fact9 p; have f9 := fact10 h; have f10 := fact0 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell6 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact34 n_3_3; have f5 := fact6 n_5_0; have f6 := fact35 n_5_0; have f7 := fact7 p
  have f8 := fact8 p; have f9 := fact9 p; have f10 := fact10 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact1 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact3 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell7 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (n_5_1 : Neg r 5 1) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact26 n_2_0; have f6 := fact36 n_2_0; have f7 := fact37 n_2_0
  have f8 := fact34 n_3_3; have f9 := fact21 n_5_1; have f10 := fact10 h; have f11 := fact0 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell8 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact34 n_3_3; have f6 := fact22 n_5_2; have f7 := fact23 n_5_2
  have f8 := fact7 p; have f9 := fact9 p; have f10 := fact0 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact1 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell9 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact37 n_2_0; have f6 := fact34 n_3_3; have f7 := fact38 n_5_3; have f8 := fact24 n_5_3
  have f9 := fact39 n_5_3; have f10 := fact40 p; have f11 := fact7 p; have f12 := fact32 p
  have f13 := fact9 p; have f14 := fact25 p; have f15 := fact41 p; have f16 := fact10 h
  have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h; have f20 := fact14 h
  have f21 := fact15 h; have f22 := fact16 h; have f23 := fact17 h; have f24 := fact18 h
  have f25 := fact19 h; have f26 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell10 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact42 n_2_1; have f7 := fact43 n_2_1
  have f8 := fact44 n_2_1; have f9 := fact45 p; have f10 := fact46 p; have f11 := fact32 p
  have f12 := fact9 p; have f13 := fact41 p; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h; have f19 := fact16 h
  have f20 := fact17 h; have f21 := fact18 h; have f22 := fact19 h; have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell11 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_0 : Neg r 3 0) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact47 n_2_2; have f5 := fact5 n_3_0; have f6 := fact6 n_5_0; have f7 := fact7 p
  have f8 := fact8 p; have f9 := fact9 p; have f10 := fact10 h; have f11 := fact0 h
  have f12 := fact11 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact16 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact3 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell12 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_0 : Neg r 3 0) (n_4_0 : Neg r 4 0) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact47 n_2_2; have f5 := fact5 n_3_0; have f6 := fact48 n_4_0; have f7 := fact22 n_5_2
  have f8 := fact23 n_5_2; have f9 := fact40 p; have f10 := fact49 p; have f11 := fact50 p
  have f12 := fact7 p; have f13 := fact8 p; have f14 := fact9 p; have f15 := fact10 h
  have f16 := fact0 h; have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h
  have f20 := fact15 h; have f21 := fact16 h; have f22 := fact17 h; have f23 := fact2 h
  have f24 := fact18 h; have f25 := fact19 h; have f26 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell13 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_0 : Neg r 3 0) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact47 n_2_2; have f6 := fact5 n_3_0; have f7 := fact48 n_4_0
  have f8 := fact24 n_5_3; have f9 := fact7 p; have f10 := fact9 p; have f11 := fact25 p
  have f12 := fact0 h; have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact15 h; have f18 := fact16 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact3 h; have f22 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell14 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact17 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact20 h; have f9 := fact51 n_1_0; have f10 := fact52 n_1_0; have f11 := fact28 n_3_1
  have f12 := fact48 n_4_0; have f13 := fact32 p; have f14 := fact30 p; have f15 := fact53 p
  have f16 := fact54 p; have f17 := fact33 p; have f18 := fact9 p; have f19 := fact12 h
  have f20 := fact13 h; have f21 := fact14 h; have f22 := fact15 h; have f23 := fact16 h
  have f24 := fact18 h; have f25 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell15 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_2 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact51 n_1_0; have f5 := fact31 n_3_2; have f6 := fact32 p; have f7 := fact33 p
  have f8 := fact9 p; have f9 := fact10 h; have f10 := fact0 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell16 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact47 n_2_2; have f5 := fact34 n_3_3; have f6 := fact6 n_5_0; have f7 := fact35 n_5_0
  have f8 := fact7 p; have f9 := fact8 p; have f10 := fact9 p; have f11 := fact10 h
  have f12 := fact0 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact1 h; have f18 := fact16 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact3 h; have f22 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell17 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_3 : Neg r 3 3) (n_5_1 : Neg r 5 1) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact51 n_1_0; have f5 := fact55 n_1_0; have f6 := fact34 n_3_3; have f7 := fact21 n_5_1
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell18 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact34 n_3_3; have f7 := fact22 n_5_2
  have f8 := fact23 n_5_2; have f9 := fact7 p; have f10 := fact9 p; have f11 := fact0 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact1 h; have f17 := fact16 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell19 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact20 h; have f7 := fact55 n_1_0
  have f8 := fact47 n_2_2; have f9 := fact34 n_3_3; have f10 := fact48 n_4_0
  have f11 := fact38 n_5_3; have f12 := fact24 n_5_3; have f13 := fact39 n_5_3; have f14 := fact7 p
  have f15 := fact9 p; have f16 := fact56 p; have f17 := fact25 p; have f18 := fact41 p
  have f19 := fact10 h; have f20 := fact0 h; have f21 := fact12 h; have f22 := fact13 h
  have f23 := fact14 h; have f24 := fact15 h; have f25 := fact16 h; have f26 := fact18 h
  have f27 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell20 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact57 n_1_1; have f7 := fact58 n_1_1
  have f8 := fact59 n_1_1; have f9 := fact60 n_2_2; have f10 := fact48 n_4_0; have f11 := fact40 p
  have f12 := fact29 p; have f13 := fact30 p; have f14 := fact54 p; have f15 := fact61 p
  have f16 := fact25 p; have f17 := fact41 p; have f18 := fact0 h; have f19 := fact12 h
  have f20 := fact13 h; have f21 := fact14 h; have f22 := fact15 h; have f23 := fact16 h
  have f24 := fact17 h; have f25 := fact18 h; have f26 := fact19 h; have f27 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell21 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact62 n_1_2; have f5 := fact5 n_3_0; have f6 := fact8 p; have f7 := fact9 p
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact16 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell22 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact20 h
  have f4 := fact63 n_1_2; have f5 := fact64 n_1_2; have f6 := fact28 n_3_1; have f7 := fact48 n_4_0
  have f8 := fact32 p; have f9 := fact30 p; have f10 := fact53 p; have f11 := fact54 p
  have f12 := fact33 p; have f13 := fact9 p; have f14 := fact0 h; have f15 := fact11 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  have f20 := fact1 h; have f21 := fact16 h; have f22 := fact17 h; have f23 := fact2 h
  have f24 := fact18 h; have f25 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell23 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact63 n_1_2; have f5 := fact31 n_3_2; have f6 := fact48 n_4_0; have f7 := fact32 p
  have f8 := fact54 p; have f9 := fact33 p; have f10 := fact9 p; have f11 := fact10 h
  have f12 := fact0 h; have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact15 h; have f18 := fact16 h; have f19 := fact17 h
  have f20 := fact18 h; have f21 := fact19 h; have f22 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell24 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_3 : Neg r 3 3) : False := by
  have f0 := fact11 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact62 n_1_2; have f5 := fact34 n_3_3; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell25 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_0 : Neg r 4 0) (n_10_0 : Neg r 10 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact65 n_1_3; have f3 := fact48 n_4_0
  have f4 := fact66 n_10_0; have f5 := fact0 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact4 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell26 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_5_0 : Neg r 5 0) (n_8_0 : Neg r 8 0) (n_10_1 : Neg r 10 1) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact47 n_2_2; have f7 := fact48 n_4_0
  have f8 := fact6 n_5_0; have f9 := fact35 n_5_0; have f10 := fact67 n_8_0
  have f11 := fact68 n_10_1; have f12 := fact40 p; have f13 := fact49 p; have f14 := fact50 p
  have f15 := fact7 p; have f16 := fact8 p; have f17 := fact9 p; have f18 := fact10 h
  have f19 := fact0 h; have f20 := fact12 h; have f21 := fact13 h; have f22 := fact14 h
  have f23 := fact15 h; have f24 := fact16 h; have f25 := fact18 h; have f26 := fact19 h
  have f27 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell27 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (n_8_0 : Neg r 8 0) (n_10_1 : Neg r 10 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact21 n_5_1; have f7 := fact69 n_5_1
  have f8 := fact70 n_8_0; have f9 := fact68 n_10_1; have f10 := fact41 p; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell28 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_0 : Neg r 3 0) (n_4_0 : Neg r 4 0) (n_5_2 : Neg r 5 2) (n_8_0 : Neg r 8 0) (n_10_1 : Neg r 10 1) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact47 n_2_2; have f7 := fact5 n_3_0
  have f8 := fact48 n_4_0; have f9 := fact22 n_5_2; have f10 := fact23 n_5_2
  have f11 := fact67 n_8_0; have f12 := fact68 n_10_1; have f13 := fact40 p; have f14 := fact49 p
  have f15 := fact50 p; have f16 := fact7 p; have f17 := fact8 p; have f18 := fact9 p
  have f19 := fact10 h; have f20 := fact0 h; have f21 := fact12 h; have f22 := fact13 h
  have f23 := fact14 h; have f24 := fact15 h; have f25 := fact16 h; have f26 := fact18 h
  have f27 := fact19 h; have f28 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28
  all_goals omega

private theorem cell29 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_2 : Neg r 5 2) (n_8_0 : Neg r 8 0) (n_10_1 : Neg r 10 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact16 h
  have f4 := fact20 h; have f5 := fact28 n_3_1; have f6 := fact71 n_5_2; have f7 := fact70 n_8_0
  have f8 := fact68 n_10_1; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact4 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell30 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_8_0 : Neg r 8 0) (n_10_1 : Neg r 10 1) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact2 h; have f2 := fact31 n_3_2; have f3 := fact48 n_4_0
  have f4 := fact67 n_8_0; have f5 := fact68 n_10_1; have f6 := fact40 p; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact1 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact4 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell31 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (n_8_0 : Neg r 8 0) (n_10_1 : Neg r 10 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact47 n_2_2
  have f8 := fact48 n_4_0; have f9 := fact24 n_5_3; have f10 := fact39 n_5_3
  have f11 := fact67 n_8_0; have f12 := fact70 n_8_0; have f13 := fact68 n_10_1
  have f14 := fact40 p; have f15 := fact49 p; have f16 := fact50 p; have f17 := fact7 p
  have f18 := fact9 p; have f19 := fact25 p; have f20 := fact41 p; have f21 := fact0 h
  have f22 := fact12 h; have f23 := fact13 h; have f24 := fact14 h; have f25 := fact15 h
  have f26 := fact16 h; have f27 := fact18 h; have f28 := fact19 h; have f29 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
  all_goals omega

private theorem cell32 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_8_1 : Neg r 8 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact60 n_2_2; have f3 := fact48 n_4_0
  have f4 := fact72 n_8_1; have f5 := fact73 n_8_1; have f6 := fact0 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact1 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact3 h; have f18 := fact4 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell33 {r : Register} (h : Frame r) (n_8_2 : Neg r 8 2) (n_10_1 : Neg r 10 1) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact74 n_8_2
  have f4 := fact68 n_10_1; have f5 := fact10 h; have f6 := fact0 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact4 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell34 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_5_0 : Neg r 5 0) (n_8_3 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact47 n_2_2; have f6 := fact6 n_5_0; have f7 := fact75 n_8_3
  have f8 := fact7 p; have f9 := fact9 p; have f10 := fact10 h; have f11 := fact0 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact3 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell35 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (n_8_3 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact21 n_5_1; have f5 := fact75 n_8_3; have f6 := fact41 p; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell36 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (n_8_3 : Neg r 8 3) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact22 n_5_2; have f5 := fact75 n_8_3; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell37 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (n_8_3 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact47 n_2_2; have f5 := fact48 n_4_0; have f6 := fact24 n_5_3; have f7 := fact75 n_8_3
  have f8 := fact7 p; have f9 := fact9 p; have f10 := fact25 p; have f11 := fact41 p
  have f12 := fact10 h; have f13 := fact0 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h; have f19 := fact16 h
  have f20 := fact18 h; have f21 := fact19 h; have f22 := fact3 h; have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell38 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_5_0 : Neg r 5 0) (n_7_0 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact76 n_1_3
  have f8 := fact47 n_2_2; have f9 := fact6 n_5_0; have f10 := fact35 n_5_0
  have f11 := fact77 n_7_0; have f12 := fact7 p; have f13 := fact8 p; have f14 := fact9 p
  have f15 := fact0 h; have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h
  have f19 := fact15 h; have f20 := fact16 h; have f21 := fact18 h; have f22 := fact19 h
  have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell39 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_5_1 : Neg r 5 1) (n_7_0 : Neg r 7 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact76 n_1_3; have f6 := fact21 n_5_1; have f7 := fact77 n_7_0
  have f8 := fact78 n_7_0; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell40 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_0 : Neg r 3 0) (n_4_0 : Neg r 4 0) (n_5_2 : Neg r 5 2) (n_10_2 : Neg r 10 2) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact47 n_2_2; have f6 := fact5 n_3_0; have f7 := fact48 n_4_0
  have f8 := fact22 n_5_2; have f9 := fact23 n_5_2; have f10 := fact79 n_10_2; have f11 := fact40 p
  have f12 := fact49 p; have f13 := fact50 p; have f14 := fact7 p; have f15 := fact8 p
  have f16 := fact9 p; have f17 := fact10 h; have f18 := fact0 h; have f19 := fact12 h
  have f20 := fact13 h; have f21 := fact14 h; have f22 := fact15 h; have f23 := fact16 h
  have f24 := fact2 h; have f25 := fact18 h; have f26 := fact19 h; have f27 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell41 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_7_0 : Neg r 7 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact76 n_1_3; have f3 := fact28 n_3_1
  have f4 := fact77 n_7_0; have f5 := fact78 n_7_0; have f6 := fact0 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact1 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact3 h; have f18 := fact4 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell42 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_2 : Neg r 3 2) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact80 n_1_3; have f6 := fact31 n_3_2; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell43 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_5_3 : Neg r 5 3) (n_7_0 : Neg r 7 0) (n_10_2 : Neg r 10 2) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact47 n_2_2; have f6 := fact38 n_5_3; have f7 := fact24 n_5_3
  have f8 := fact39 n_5_3; have f9 := fact78 n_7_0; have f10 := fact79 n_10_2; have f11 := fact7 p
  have f12 := fact9 p; have f13 := fact25 p; have f14 := fact41 p; have f15 := fact10 h
  have f16 := fact0 h; have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h
  have f20 := fact15 h; have f21 := fact16 h; have f22 := fact18 h; have f23 := fact19 h
  have f24 := fact3 h; have f25 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell44 {r : Register} (h : Frame r) (n_7_1 : Neg r 7 1) (n_10_2 : Neg r 10 2) : False := by
  have f0 := fact11 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact81 n_7_1; have f5 := fact79 n_10_2; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell45 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_7_2 : Neg r 7 2) (n_10_2 : Neg r 10 2) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact76 n_1_3; have f6 := fact65 n_1_3; have f7 := fact82 n_7_2
  have f8 := fact79 n_10_2; have f9 := fact8 p; have f10 := fact9 p; have f11 := fact10 h
  have f12 := fact0 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell46 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_5_0 : Neg r 5 0) (n_7_3 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact47 n_2_2; have f7 := fact6 n_5_0
  have f8 := fact83 n_7_3; have f9 := fact7 p; have f10 := fact9 p; have f11 := fact10 h
  have f12 := fact0 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact16 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell47 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (n_7_3 : Neg r 7 3) (n_8_0 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact21 n_5_1; have f7 := fact69 n_5_1
  have f8 := fact83 n_7_3; have f9 := fact84 n_8_0; have f10 := fact41 p; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell48 {r : Register} (h : Frame r) (n_8_1 : Neg r 8 1) (n_10_2 : Neg r 10 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact72 n_8_1; have f5 := fact79 n_10_2; have f6 := fact32 p; have f7 := fact9 p
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact16 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell49 {r : Register} (h : Frame r) (n_7_3 : Neg r 7 3) (n_8_2 : Neg r 8 2) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact83 n_7_3; have f5 := fact74 n_8_2; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell50 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_5_2 : Neg r 5 2) (n_7_3 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact20 h; have f6 := fact80 n_1_3; have f7 := fact47 n_2_2
  have f8 := fact48 n_4_0; have f9 := fact22 n_5_2; have f10 := fact71 n_5_2
  have f11 := fact23 n_5_2; have f12 := fact83 n_7_3; have f13 := fact40 p; have f14 := fact49 p
  have f15 := fact50 p; have f16 := fact7 p; have f17 := fact9 p; have f18 := fact10 h
  have f19 := fact0 h; have f20 := fact12 h; have f21 := fact13 h; have f22 := fact14 h
  have f23 := fact15 h; have f24 := fact16 h; have f25 := fact2 h; have f26 := fact18 h
  have f27 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell51 {r : Register} (h : Frame r) (n_5_3 : Neg r 5 3) (n_7_3 : Neg r 7 3) (n_8_0 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact24 n_5_3; have f6 := fact39 n_5_3; have f7 := fact83 n_7_3
  have f8 := fact84 n_8_0; have f9 := fact40 p; have f10 := fact25 p; have f11 := fact41 p
  have f12 := fact10 h; have f13 := fact0 h; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact15 h; have f18 := fact16 h; have f19 := fact17 h
  have f20 := fact18 h; have f21 := fact19 h; have f22 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell52 {r : Register} (h : Frame r) (n_5_3 : Neg r 5 3) (n_8_2 : Neg r 8 2) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact38 n_5_3; have f5 := fact74 n_8_2; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell53 {r : Register} (h : Frame r) (n_5_3 : Neg r 5 3) (n_8_3 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact24 n_5_3; have f5 := fact75 n_8_3; have f6 := fact40 p; have f7 := fact25 p
  have f8 := fact41 p; have f9 := fact10 h; have f10 := fact0 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell54 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_10_3 : Neg r 10 3) : False := by
  have f0 := fact10 h; have f1 := fact16 h; have f2 := fact48 n_4_0; have f3 := fact85 n_10_3
  have f4 := fact0 h; have f5 := fact11 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact17 h
  have f12 := fact2 h; have f13 := fact18 h; have f14 := fact19 h; have f15 := fact3 h
  have f16 := fact4 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell55 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact4 h; have f1 := fact86 n_4_1; have f2 := fact29 p; have f3 := fact10 h
  have f4 := fact0 h; have f5 := fact11 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell56 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact16 h; have f2 := fact5 n_3_0; have f3 := fact87 n_4_2
  have f4 := fact8 p; have f5 := fact10 h; have f6 := fact0 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact1 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact4 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell57 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_1 : Neg r 3 1) (n_7_0 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact51 n_1_0; have f7 := fact52 n_1_0
  have f8 := fact28 n_3_1; have f9 := fact77 n_7_0; have f10 := fact29 p; have f11 := fact30 p
  have f12 := fact33 p; have f13 := fact9 p; have f14 := fact0 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h; have f19 := fact16 h
  have f20 := fact17 h; have f21 := fact18 h; have f22 := fact19 h; have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell58 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_7_0 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact57 n_1_1; have f5 := fact77 n_7_0; have f6 := fact32 p; have f7 := fact9 p
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell59 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_7_0 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact64 n_1_2; have f7 := fact28 n_3_1
  have f8 := fact87 n_4_2; have f9 := fact77 n_7_0; have f10 := fact29 p; have f11 := fact53 p
  have f12 := fact54 p; have f13 := fact33 p; have f14 := fact9 p; have f15 := fact0 h
  have f16 := fact11 h; have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h
  have f20 := fact15 h; have f21 := fact16 h; have f22 := fact18 h; have f23 := fact19 h
  have f24 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell60 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_7_0 : Neg r 7 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact80 n_1_3; have f5 := fact28 n_3_1; have f6 := fact88 n_7_0; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell61 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_0 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact31 n_3_2; have f5 := fact77 n_7_0; have f6 := fact32 p; have f7 := fact33 p
  have f8 := fact9 p; have f9 := fact10 h; have f10 := fact0 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell62 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact16 h; have f2 := fact34 n_3_3; have f3 := fact87 n_4_2
  have f4 := fact35 n_5_0; have f5 := fact8 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact3 h; have f18 := fact4 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell63 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_7_0 : Neg r 7 0) : False := by
  have f0 := fact11 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact34 n_3_3
  have f4 := fact87 n_4_2; have f5 := fact21 n_5_1; have f6 := fact77 n_7_0; have f7 := fact78 n_7_0
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact1 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell64 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact34 n_3_3; have f5 := fact87 n_4_2; have f6 := fact22 n_5_2; have f7 := fact23 n_5_2
  have f8 := fact8 p; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact1 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell65 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (n_7_0 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact16 h; have f3 := fact4 h
  have f4 := fact87 n_4_2; have f5 := fact38 n_5_3; have f6 := fact39 n_5_3; have f7 := fact78 n_7_0
  have f8 := fact8 p; have f9 := fact10 h; have f10 := fact0 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact3 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell66 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact87 n_4_2; have f3 := fact89 n_6_0
  have f4 := fact90 n_6_0; have f5 := fact91 n_6_0; have f6 := fact92 n_7_1; have f7 := fact93 n_7_1
  have f8 := fact94 n_7_1; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact1 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact3 h; have f21 := fact4 h; have f22 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell67 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_7_2 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact3 h; have f1 := fact4 h; have f2 := fact5 n_3_0; have f3 := fact82 n_7_2
  have f4 := fact8 p; have f5 := fact9 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact1 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell68 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact17 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact51 n_1_0; have f9 := fact52 n_1_0; have f10 := fact28 n_3_1
  have f11 := fact87 n_4_2; have f12 := fact29 p; have f13 := fact53 p; have f14 := fact54 p
  have f15 := fact33 p; have f16 := fact9 p; have f17 := fact12 h; have f18 := fact13 h
  have f19 := fact14 h; have f20 := fact15 h; have f21 := fact16 h; have f22 := fact18 h
  have f23 := fact19 h; have f24 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell69 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_7_2 : Neg r 7 2) : False := by
  have f0 := fact11 h; have f1 := fact16 h; have f2 := fact34 n_3_3; have f3 := fact82 n_7_2
  have f4 := fact10 h; have f5 := fact0 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact17 h
  have f12 := fact2 h; have f13 := fact18 h; have f14 := fact19 h; have f15 := fact3 h
  have f16 := fact4 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell70 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_6_0 : Neg r 6 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact57 n_1_1; have f5 := fact58 n_1_1; have f6 := fact89 n_6_0; have f7 := fact90 n_6_0
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell71 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact63 n_1_2; have f6 := fact64 n_1_2; have f7 := fact28 n_3_1
  have f8 := fact87 n_4_2; have f9 := fact29 p; have f10 := fact53 p; have f11 := fact54 p
  have f12 := fact33 p; have f13 := fact0 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h; have f19 := fact1 h
  have f20 := fact16 h; have f21 := fact18 h; have f22 := fact19 h; have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell72 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_2 : Neg r 3 2) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact63 n_1_2
  have f4 := fact31 n_3_2; have f5 := fact87 n_4_2; have f6 := fact29 p; have f7 := fact32 p
  have f8 := fact54 p; have f9 := fact33 p; have f10 := fact10 h; have f11 := fact0 h
  have f12 := fact11 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact1 h; have f18 := fact16 h; have f19 := fact17 h
  have f20 := fact18 h; have f21 := fact19 h; have f22 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell73 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_6_0 : Neg r 6 0) (n_7_2 : Neg r 7 2) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact80 n_1_3; have f5 := fact65 n_1_3; have f6 := fact90 n_6_0; have f7 := fact82 n_7_2
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell74 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_7_3 : Neg r 7 3) : False := by
  have f0 := fact11 h; have f1 := fact3 h; have f2 := fact87 n_4_2; have f3 := fact83 n_7_3
  have f4 := fact10 h; have f5 := fact0 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact4 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell75 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_1 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact87 n_4_2
  have f4 := fact95 n_6_1; have f5 := fact96 p; have f6 := fact32 p; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact1 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell76 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_6_2 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 n_3_0
  have f4 := fact97 n_6_2; have f5 := fact8 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell77 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_1 : Neg r 3 1) (n_8_0 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact51 n_1_0; have f7 := fact52 n_1_0
  have f8 := fact28 n_3_1; have f9 := fact67 n_8_0; have f10 := fact29 p; have f11 := fact30 p
  have f12 := fact33 p; have f13 := fact9 p; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact15 h; have f18 := fact1 h; have f19 := fact16 h
  have f20 := fact17 h; have f21 := fact18 h; have f22 := fact19 h; have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell78 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact11 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact57 n_1_1
  have f4 := fact67 n_8_0; have f5 := fact10 h; have f6 := fact0 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact1 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell79 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_8_0 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact64 n_1_2; have f7 := fact28 n_3_1
  have f8 := fact67 n_8_0; have f9 := fact29 p; have f10 := fact53 p; have f11 := fact54 p
  have f12 := fact33 p; have f13 := fact9 p; have f14 := fact0 h; have f15 := fact11 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  have f20 := fact1 h; have f21 := fact18 h; have f22 := fact19 h; have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell80 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_0 : Neg r 5 0) : False := by
  have f0 := fact11 h; have f1 := fact4 h; have f2 := fact28 n_3_1; have f3 := fact98 n_5_0
  have f4 := fact10 h; have f5 := fact0 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell81 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_5_1 : Neg r 5 1) (n_6_2 : Neg r 6 2) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact80 n_1_3; have f5 := fact69 n_5_1; have f6 := fact97 n_6_2; have f7 := fact99 n_8_0
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell82 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_5_2 : Neg r 5 2) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact16 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact20 h; have f7 := fact80 n_1_3
  have f8 := fact76 n_1_3; have f9 := fact28 n_3_1; have f10 := fact71 n_5_2
  have f11 := fact99 n_8_0; have f12 := fact0 h; have f13 := fact12 h; have f14 := fact13 h
  have f15 := fact14 h; have f16 := fact15 h; have f17 := fact17 h; have f18 := fact2 h
  have f19 := fact18 h; have f20 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell83 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (n_6_2 : Neg r 6 2) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact28 n_3_1; have f5 := fact38 n_5_3; have f6 := fact39 n_5_3; have f7 := fact97 n_6_2
  have f8 := fact67 n_8_0; have f9 := fact70 n_8_0; have f10 := fact0 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact1 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact2 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell84 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_8_0 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact31 n_3_2; have f5 := fact67 n_8_0; have f6 := fact32 p; have f7 := fact33 p
  have f8 := fact9 p; have f9 := fact10 h; have f10 := fact0 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact1 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell85 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_0 : Neg r 5 0) (n_6_2 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact34 n_3_3
  have f4 := fact35 n_5_0; have f5 := fact97 n_6_2; have f6 := fact8 p; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact1 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell86 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_1 : Neg r 5 1) (n_6_2 : Neg r 6 2) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact11 h; have f1 := fact4 h; have f2 := fact34 n_3_3; have f3 := fact69 n_5_1
  have f4 := fact97 n_6_2; have f5 := fact70 n_8_0; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell87 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_2 : Neg r 5 2) (n_6_2 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact34 n_3_3; have f5 := fact22 n_5_2; have f6 := fact23 n_5_2; have f7 := fact97 n_6_2
  have f8 := fact8 p; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact1 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell88 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_3 : Neg r 5 3) (n_6_2 : Neg r 6 2) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact34 n_3_3; have f5 := fact39 n_5_3; have f6 := fact97 n_6_2; have f7 := fact70 n_8_0
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact1 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell89 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) (n_8_1 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact16 h; have f5 := fact2 h; have f6 := fact4 h; have f7 := fact87 n_4_2
  have f8 := fact100 n_6_2; have f9 := fact72 n_8_1; have f10 := fact101 n_8_1; have f11 := fact45 p
  have f12 := fact32 p; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact3 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell90 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_8_2 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 n_3_0
  have f4 := fact74 n_8_2; have f5 := fact8 p; have f6 := fact9 p; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell91 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_1 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact51 n_1_0
  have f8 := fact52 n_1_0; have f9 := fact28 n_3_1; have f10 := fact29 p; have f11 := fact30 p
  have f12 := fact33 p; have f13 := fact9 p; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact15 h; have f18 := fact16 h; have f19 := fact17 h
  have f20 := fact18 h; have f21 := fact19 h; have f22 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell92 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) (n_8_2 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact57 n_1_1; have f5 := fact102 n_1_1; have f6 := fact58 n_1_1
  have f7 := fact28 n_3_1; have f8 := fact87 n_4_2; have f9 := fact100 n_6_2
  have f10 := fact74 n_8_2; have f11 := fact103 p; have f12 := fact104 p; have f13 := fact96 p
  have f14 := fact45 p; have f15 := fact46 p; have f16 := fact32 p; have f17 := fact10 h
  have f18 := fact12 h; have f19 := fact13 h; have f20 := fact14 h; have f21 := fact15 h
  have f22 := fact16 h; have f23 := fact17 h; have f24 := fact2 h; have f25 := fact18 h
  have f26 := fact19 h; have f27 := fact3 h; have f28 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28
  all_goals omega

private theorem cell93 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_8_2 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact63 n_1_2; have f5 := fact64 n_1_2; have f6 := fact28 n_3_1; have f7 := fact87 n_4_2
  have f8 := fact74 n_8_2; have f9 := fact103 p; have f10 := fact104 p; have f11 := fact32 p
  have f12 := fact54 p; have f13 := fact33 p; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h; have f19 := fact1 h
  have f20 := fact16 h; have f21 := fact17 h; have f22 := fact2 h; have f23 := fact18 h
  have f24 := fact19 h; have f25 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell94 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_7_0 : Neg r 7 0) (n_8_2 : Neg r 8 2) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact76 n_1_3; have f5 := fact77 n_7_0; have f6 := fact74 n_8_2; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact4 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell95 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_6_2 : Neg r 6 2) (n_7_1 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact80 n_1_3; have f7 := fact65 n_1_3
  have f8 := fact100 n_6_2; have f9 := fact81 n_7_1; have f10 := fact46 p; have f11 := fact32 p
  have f12 := fact0 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell96 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_7_2 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact80 n_1_3; have f7 := fact65 n_1_3
  have f8 := fact82 n_7_2; have f9 := fact46 p; have f10 := fact32 p; have f11 := fact0 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell97 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_2 : Neg r 3 2) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact51 n_1_0; have f5 := fact31 n_3_2; have f6 := fact87 n_4_2; have f7 := fact29 p
  have f8 := fact32 p; have f9 := fact54 p; have f10 := fact33 p; have f11 := fact9 p
  have f12 := fact10 h; have f13 := fact0 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h; have f19 := fact16 h
  have f20 := fact17 h; have f21 := fact18 h; have f22 := fact19 h; have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell98 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_2 : Neg r 3 2) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact102 n_1_1; have f5 := fact31 n_3_2; have f6 := fact87 n_4_2; have f7 := fact45 p
  have f8 := fact32 p; have f9 := fact10 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact1 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact3 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell99 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_2 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact63 n_1_2; have f5 := fact31 n_3_2; have f6 := fact29 p; have f7 := fact54 p
  have f8 := fact33 p; have f9 := fact10 h; have f10 := fact0 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell100 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_2 : Neg r 3 2) (n_4_2 : Neg r 4 2) : False := by
  have f0 := fact11 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact80 n_1_3; have f5 := fact31 n_3_2; have f6 := fact87 n_4_2; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact1 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell101 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_8_2 : Neg r 8 2) : False := by
  have f0 := fact11 h; have f1 := fact3 h; have f2 := fact34 n_3_3; have f3 := fact74 n_8_2
  have f4 := fact10 h; have f5 := fact0 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact4 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell102 {r : Register} (h : Frame r) (n_6_2 : Neg r 6 2) (n_8_3 : Neg r 8 3) : False := by
  have f0 := fact11 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact97 n_6_2
  have f4 := fact75 n_8_3; have f5 := fact10 h; have f6 := fact0 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact1 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell103 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact87 n_4_2; have f6 := fact105 n_6_3; have f7 := fact29 p
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell104 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact106 n_4_3; have f5 := fact9 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell105 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact107 n_2_3; have f5 := fact9 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell106 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact51 n_1_0
  have f8 := fact108 n_1_0; have f9 := fact55 n_1_0; have f10 := fact109 p; have f11 := fact110 p
  have f12 := fact111 p; have f13 := fact112 p; have f14 := fact113 p; have f15 := fact114 p
  have f16 := fact115 p; have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h
  have f20 := fact14 h; have f21 := fact15 h; have f22 := fact16 h; have f23 := fact18 h
  have f24 := fact19 h; have f25 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell107 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact57 n_1_1; have f5 := fact116 n_1_1; have f6 := fact48 n_4_0; have f7 := fact115 p
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell108 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_6_0 : Neg r 6 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact86 n_4_1; have f5 := fact89 n_6_0; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell109 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact86 n_4_1; have f6 := fact117 n_6_1; have f7 := fact118 p; have f8 := fact119 p
  have f9 := fact112 p; have f10 := fact10 h; have f11 := fact11 h; have f12 := fact12 h
  have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h; have f16 := fact16 h
  have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h; have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell110 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact86 n_4_1; have f7 := fact120 n_6_2
  have f8 := fact118 p; have f9 := fact112 p; have f10 := fact113 p; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell111 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact86 n_4_1; have f5 := fact121 n_6_3; have f6 := fact119 p; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell112 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact20 h; have f6 := fact57 n_1_1; have f7 := fact58 n_1_1
  have f8 := fact59 n_1_1; have f9 := fact87 n_4_2; have f10 := fact89 n_6_0
  have f11 := fact122 n_6_0; have f12 := fact114 p; have f13 := fact10 h; have f14 := fact0 h
  have f15 := fact12 h; have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h
  have f19 := fact16 h; have f20 := fact17 h; have f21 := fact18 h; have f22 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell113 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact87 n_4_2; have f5 := fact117 n_6_1; have f6 := fact123 n_6_1; have f7 := fact118 p
  have f8 := fact119 p; have f9 := fact112 p; have f10 := fact10 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact1 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact3 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell114 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact59 n_1_1; have f7 := fact87 n_4_2
  have f8 := fact120 n_6_2; have f9 := fact100 n_6_2; have f10 := fact111 p; have f11 := fact118 p
  have f12 := fact112 p; have f13 := fact113 p; have f14 := fact114 p; have f15 := fact10 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  have f20 := fact16 h; have f21 := fact17 h; have f22 := fact18 h; have f23 := fact19 h
  have f24 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell115 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact87 n_4_2; have f6 := fact121 n_6_3; have f7 := fact105 n_6_3
  have f8 := fact119 p; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell116 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact57 n_1_1; have f5 := fact106 n_4_3; have f6 := fact112 p; have f7 := fact115 p
  have f8 := fact124 p; have f9 := fact10 h; have f10 := fact0 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell117 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact62 n_1_2; have f5 := fact112 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell118 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact4 h; have f1 := fact5 n_3_0; have f2 := fact125 p; have f3 := fact10 h
  have f4 := fact0 h; have f5 := fact11 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell119 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact76 n_1_3; have f7 := fact26 n_2_0
  have f8 := fact36 n_2_0; have f9 := fact37 n_2_0; have f10 := fact28 n_3_1; have f11 := fact111 p
  have f12 := fact126 p; have f13 := fact114 p; have f14 := fact115 p; have f15 := fact0 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  have f20 := fact16 h; have f21 := fact17 h; have f22 := fact18 h; have f23 := fact19 h
  have f24 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell120 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact42 n_2_1; have f7 := fact127 n_2_1
  have f8 := fact48 n_4_0; have f9 := fact112 p; have f10 := fact115 p; have f11 := fact124 p
  have f12 := fact0 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell121 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_1 : Neg r 4 1) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact80 n_1_3; have f5 := fact86 n_4_1; have f6 := fact117 n_6_1; have f7 := fact118 p
  have f8 := fact119 p; have f9 := fact112 p; have f10 := fact10 h; have f11 := fact0 h
  have f12 := fact11 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact16 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact3 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell122 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact80 n_1_3; have f6 := fact28 n_3_1; have f7 := fact86 n_4_1
  have f8 := fact120 n_6_2; have f9 := fact118 p; have f10 := fact112 p; have f11 := fact113 p
  have f12 := fact0 h; have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact15 h; have f18 := fact16 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact3 h; have f22 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell123 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact42 n_2_1; have f5 := fact44 n_2_1; have f6 := fact87 n_4_2; have f7 := fact89 n_6_0
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell124 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_2 : Neg r 4 2) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact80 n_1_3; have f5 := fact87 n_4_2; have f6 := fact117 n_6_1
  have f7 := fact123 n_6_1; have f8 := fact118 p; have f9 := fact119 p; have f10 := fact112 p
  have f11 := fact10 h; have f12 := fact0 h; have f13 := fact12 h; have f14 := fact13 h
  have f15 := fact14 h; have f16 := fact15 h; have f17 := fact1 h; have f18 := fact16 h
  have f19 := fact18 h; have f20 := fact19 h; have f21 := fact3 h; have f22 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell125 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact20 h; have f7 := fact80 n_1_3
  have f8 := fact44 n_2_1; have f9 := fact28 n_3_1; have f10 := fact87 n_4_2
  have f11 := fact97 n_6_2; have f12 := fact120 n_6_2; have f13 := fact100 n_6_2
  have f14 := fact118 p; have f15 := fact112 p; have f16 := fact128 p; have f17 := fact113 p
  have f18 := fact114 p; have f19 := fact10 h; have f20 := fact0 h; have f21 := fact12 h
  have f22 := fact13 h; have f23 := fact14 h; have f24 := fact15 h; have f25 := fact16 h
  have f26 := fact18 h; have f27 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell126 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact42 n_2_1; have f5 := fact106 n_4_3; have f6 := fact112 p; have f7 := fact115 p
  have f8 := fact124 p; have f9 := fact10 h; have f10 := fact0 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell127 {r : Register} (h : Frame r) (n_6_0 : Neg r 6 0) (n_7_1 : Neg r 7 1) (n_11_0 : Neg r 11 0) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact89 n_6_0; have f7 := fact122 n_6_0
  have f8 := fact94 n_7_1; have f9 := fact129 n_11_0; have f10 := fact114 p; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell128 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_6_1 : Neg r 6 1) (n_7_1 : Neg r 7 1) (n_11_0 : Neg r 11 0) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact80 n_1_3; have f6 := fact28 n_3_1; have f7 := fact117 n_6_1
  have f8 := fact123 n_6_1; have f9 := fact81 n_7_1; have f10 := fact129 n_11_0
  have f11 := fact111 p; have f12 := fact130 p; have f13 := fact131 p; have f14 := fact132 p
  have f15 := fact118 p; have f16 := fact119 p; have f17 := fact112 p; have f18 := fact10 h
  have f19 := fact0 h; have f20 := fact12 h; have f21 := fact13 h; have f22 := fact14 h
  have f23 := fact15 h; have f24 := fact16 h; have f25 := fact17 h; have f26 := fact18 h
  have f27 := fact19 h; have f28 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28
  all_goals omega

private theorem cell129 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_6_2 : Neg r 6 2) (n_7_1 : Neg r 7 1) (n_11_0 : Neg r 11 0) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact80 n_1_3
  have f8 := fact28 n_3_1; have f9 := fact120 n_6_2; have f10 := fact100 n_6_2
  have f11 := fact81 n_7_1; have f12 := fact94 n_7_1; have f13 := fact129 n_11_0
  have f14 := fact111 p; have f15 := fact130 p; have f16 := fact131 p; have f17 := fact132 p
  have f18 := fact118 p; have f19 := fact112 p; have f20 := fact113 p; have f21 := fact114 p
  have f22 := fact0 h; have f23 := fact12 h; have f24 := fact13 h; have f25 := fact14 h
  have f26 := fact15 h; have f27 := fact16 h; have f28 := fact18 h; have f29 := fact19 h
  have f30 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30
  all_goals omega

private theorem cell130 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_6_3 : Neg r 6 3) (n_7_1 : Neg r 7 1) (n_11_0 : Neg r 11 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact16 h
  have f4 := fact20 h; have f5 := fact48 n_4_0; have f6 := fact133 n_6_3; have f7 := fact94 n_7_1
  have f8 := fact129 n_11_0; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact4 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell131 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_7_1 : Neg r 7 1) (n_11_0 : Neg r 11 0) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact106 n_4_3
  have f4 := fact81 n_7_1; have f5 := fact129 n_11_0; have f6 := fact111 p; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact1 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell132 {r : Register} (h : Frame r) (n_6_0 : Neg r 6 0) (n_7_2 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact89 n_6_0; have f5 := fact82 n_7_2; have f6 := fact114 p; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell133 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_6_1 : Neg r 6 1) (n_7_2 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact80 n_1_3; have f6 := fact117 n_6_1; have f7 := fact82 n_7_2
  have f8 := fact118 p; have f9 := fact112 p; have f10 := fact10 h; have f11 := fact0 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell134 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_6_2 : Neg r 6 2) (n_7_2 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact80 n_1_3; have f6 := fact28 n_3_1; have f7 := fact120 n_6_2
  have f8 := fact82 n_7_2; have f9 := fact118 p; have f10 := fact112 p; have f11 := fact113 p
  have f12 := fact114 p; have f13 := fact10 h; have f14 := fact0 h; have f15 := fact11 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  have f20 := fact16 h; have f21 := fact18 h; have f22 := fact19 h; have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell135 {r : Register} (h : Frame r) (n_6_3 : Neg r 6 3) (n_7_2 : Neg r 7 2) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact121 n_6_3; have f5 := fact82 n_7_2; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell136 {r : Register} (h : Frame r) (n_7_3 : Neg r 7 3) (n_11_0 : Neg r 11 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact83 n_7_3
  have f4 := fact129 n_11_0; have f5 := fact10 h; have f6 := fact0 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact4 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell137 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_11_1 : Neg r 11 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact134 n_2_2; have f3 := fact28 n_3_1
  have f4 := fact135 n_11_1; have f5 := fact0 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact4 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell138 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_11_2 : Neg r 11 2) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact28 n_3_1; have f3 := fact136 n_11_2
  have f4 := fact0 h; have f5 := fact12 h; have f6 := fact13 h; have f7 := fact14 h
  have f8 := fact15 h; have f9 := fact1 h; have f10 := fact16 h; have f11 := fact17 h
  have f12 := fact2 h; have f13 := fact18 h; have f14 := fact19 h; have f15 := fact3 h
  have f16 := fact4 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell139 {r : Register} (h : Frame r) (n_7_0 : Neg r 7 0) (n_11_3 : Neg r 11 3) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact77 n_7_0
  have f4 := fact137 n_11_3; have f5 := fact10 h; have f6 := fact0 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell140 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_6_0 : Neg r 6 0) (n_7_1 : Neg r 7 1) (n_11_3 : Neg r 11 3) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact134 n_2_2
  have f8 := fact89 n_6_0; have f9 := fact122 n_6_0; have f10 := fact81 n_7_1
  have f11 := fact94 n_7_1; have f12 := fact137 n_11_3; have f13 := fact114 p; have f14 := fact12 h
  have f15 := fact13 h; have f16 := fact14 h; have f17 := fact15 h; have f18 := fact16 h
  have f19 := fact17 h; have f20 := fact18 h; have f21 := fact19 h; have f22 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell141 {r : Register} (h : Frame r) (n_6_0 : Neg r 6 0) (n_8_0 : Neg r 8 0) (n_11_3 : Neg r 11 3) : False := by
  have f0 := fact16 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact89 n_6_0
  have f4 := fact67 n_8_0; have f5 := fact137 n_11_3; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact1 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact3 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell142 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_7_3 : Neg r 7 3) (n_8_1 : Neg r 8 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact60 n_2_2; have f5 := fact83 n_7_3; have f6 := fact72 n_8_1; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact4 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell143 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_6_0 : Neg r 6 0) (n_8_3 : Neg r 8 3) (n_11_3 : Neg r 11 3) : False := by
  have f0 := fact11 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact47 n_2_2; have f5 := fact134 n_2_2; have f6 := fact89 n_6_0
  have f7 := fact75 n_8_3; have f8 := fact137 n_11_3; have f9 := fact10 h; have f10 := fact0 h
  have f11 := fact12 h; have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h
  have f15 := fact1 h; have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h
  have f19 := fact19 h; have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell144 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_6_1 : Neg r 6 1) (n_11_3 : Neg r 11 3) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact80 n_1_3
  have f8 := fact60 n_2_2; have f9 := fact28 n_3_1; have f10 := fact95 n_6_1
  have f11 := fact117 n_6_1; have f12 := fact123 n_6_1; have f13 := fact137 n_11_3
  have f14 := fact111 p; have f15 := fact130 p; have f16 := fact131 p; have f17 := fact132 p
  have f18 := fact118 p; have f19 := fact119 p; have f20 := fact112 p; have f21 := fact0 h
  have f22 := fact12 h; have f23 := fact13 h; have f24 := fact14 h; have f25 := fact15 h
  have f26 := fact16 h; have f27 := fact18 h; have f28 := fact19 h; have f29 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
  all_goals omega

private theorem cell145 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_6_2 : Neg r 6 2) (n_11_3 : Neg r 11 3) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact80 n_1_3
  have f8 := fact28 n_3_1; have f9 := fact120 n_6_2; have f10 := fact100 n_6_2
  have f11 := fact137 n_11_3; have f12 := fact111 p; have f13 := fact130 p; have f14 := fact131 p
  have f15 := fact132 p; have f16 := fact118 p; have f17 := fact112 p; have f18 := fact113 p
  have f19 := fact114 p; have f20 := fact11 h; have f21 := fact12 h; have f22 := fact13 h
  have f23 := fact14 h; have f24 := fact15 h; have f25 := fact16 h; have f26 := fact18 h
  have f27 := fact19 h; have f28 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28
  all_goals omega

private theorem cell146 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_6_3 : Neg r 6 3) (n_8_0 : Neg r 8 0) (n_11_3 : Neg r 11 3) : False := by
  have f0 := fact11 h; have f1 := fact16 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact47 n_2_2; have f5 := fact121 n_6_3; have f6 := fact67 n_8_0
  have f7 := fact137 n_11_3; have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h
  have f11 := fact13 h; have f12 := fact14 h; have f13 := fact15 h; have f14 := fact1 h
  have f15 := fact17 h; have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h
  have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell147 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_6_3 : Neg r 6 3) (n_8_1 : Neg r 8 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact16 h
  have f4 := fact3 h; have f5 := fact20 h; have f6 := fact60 n_2_2; have f7 := fact48 n_4_0
  have f8 := fact133 n_6_3; have f9 := fact72 n_8_1; have f10 := fact0 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact4 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell148 {r : Register} (h : Frame r) (n_6_3 : Neg r 6 3) (n_8_2 : Neg r 8 2) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact121 n_6_3; have f5 := fact74 n_8_2; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell149 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_6_3 : Neg r 6 3) (n_8_3 : Neg r 8 3) (n_11_3 : Neg r 11 3) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact47 n_2_2; have f5 := fact134 n_2_2; have f6 := fact121 n_6_3
  have f7 := fact75 n_8_3; have f8 := fact137 n_11_3; have f9 := fact111 p; have f10 := fact10 h
  have f11 := fact0 h; have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h
  have f15 := fact15 h; have f16 := fact1 h; have f17 := fact16 h; have f18 := fact17 h
  have f19 := fact18 h; have f20 := fact19 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell150 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_3 : Neg r 4 3) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact47 n_2_2; have f6 := fact106 n_4_3; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell151 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact138 n_2_3
  have f4 := fact139 n_2_3; have f5 := fact28 n_3_1; have f6 := fact48 n_4_0; have f7 := fact112 p
  have f8 := fact115 p; have f9 := fact140 p; have f10 := fact141 p; have f11 := fact142 p
  have f12 := fact143 p; have f13 := fact124 p; have f14 := fact0 h; have f15 := fact11 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  have f20 := fact1 h; have f21 := fact16 h; have f22 := fact17 h; have f23 := fact2 h
  have f24 := fact18 h; have f25 := fact19 h; have f26 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell152 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact107 n_2_3; have f5 := fact86 n_4_1; have f6 := fact119 p; have f7 := fact112 p
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact16 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell153 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_2 : Neg r 4 2) : False := by
  have f0 := fact11 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact107 n_2_3; have f5 := fact87 n_4_2; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell154 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact138 n_2_3; have f6 := fact28 n_3_1; have f7 := fact106 n_4_3
  have f8 := fact125 p; have f9 := fact111 p; have f10 := fact130 p; have f11 := fact131 p
  have f12 := fact132 p; have f13 := fact118 p; have f14 := fact119 p; have f15 := fact112 p
  have f16 := fact140 p; have f17 := fact143 p; have f18 := fact124 p; have f19 := fact10 h
  have f20 := fact0 h; have f21 := fact11 h; have f22 := fact12 h; have f23 := fact13 h
  have f24 := fact14 h; have f25 := fact15 h; have f26 := fact16 h; have f27 := fact18 h
  have f28 := fact19 h; have f29 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
  all_goals omega

private theorem cell155 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact31 n_3_2; have f5 := fact112 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell156 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_0 : Neg r 5 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact34 n_3_3
  have f4 := fact98 n_5_0; have f5 := fact109 p; have f6 := fact115 p; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact1 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell157 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (n_7_0 : Neg r 7 0) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact20 h; have f6 := fact21 n_5_1; have f7 := fact69 n_5_1
  have f8 := fact77 n_7_0; have f9 := fact144 n_7_0; have f10 := fact145 n_7_0
  have f11 := fact146 n_7_0; have f12 := fact147 n_7_0; have f13 := fact125 p; have f14 := fact0 h
  have f15 := fact12 h; have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h
  have f19 := fact16 h; have f20 := fact17 h; have f21 := fact2 h; have f22 := fact18 h
  have f23 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell158 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact11 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact26 n_2_0
  have f4 := fact81 n_7_1; have f5 := fact10 h; have f6 := fact0 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact1 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell159 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_7_1 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact42 n_2_1; have f6 := fact127 n_2_1; have f7 := fact34 n_3_3
  have f8 := fact48 n_4_0; have f9 := fact81 n_7_1; have f10 := fact125 p; have f11 := fact112 p
  have f12 := fact115 p; have f13 := fact143 p; have f14 := fact124 p; have f15 := fact0 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  have f20 := fact1 h; have f21 := fact16 h; have f22 := fact17 h; have f23 := fact18 h
  have f24 := fact19 h; have f25 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell160 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_6_0 : Neg r 6 0) (n_7_1 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact16 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact47 n_2_2; have f7 := fact34 n_3_3
  have f8 := fact122 n_6_0; have f9 := fact148 n_7_1; have f10 := fact112 p; have f11 := fact0 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell161 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_6_1 : Neg r 6 1) : False := by
  have f0 := fact11 h; have f1 := fact4 h; have f2 := fact48 n_4_0; have f3 := fact95 n_6_1
  have f4 := fact10 h; have f5 := fact0 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell162 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_6_2 : Neg r 6 2) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact16 h; have f3 := fact4 h
  have f4 := fact34 n_3_3; have f5 := fact48 n_4_0; have f6 := fact97 n_6_2
  have f7 := fact100 n_6_2; have f8 := fact81 n_7_1; have f9 := fact94 n_7_1; have f10 := fact0 h
  have f11 := fact12 h; have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h
  have f15 := fact1 h; have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h
  have f19 := fact19 h; have f20 := fact3 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell163 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_6_3 : Neg r 6 3) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact16 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact20 h; have f7 := fact47 n_2_2
  have f8 := fact60 n_2_2; have f9 := fact48 n_4_0; have f10 := fact133 n_6_3
  have f11 := fact148 n_7_1; have f12 := fact0 h; have f13 := fact12 h; have f14 := fact13 h
  have f15 := fact14 h; have f16 := fact15 h; have f17 := fact17 h; have f18 := fact2 h
  have f19 := fact18 h; have f20 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell164 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_7_1 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact16 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact139 n_2_3; have f6 := fact34 n_3_3; have f7 := fact48 n_4_0
  have f8 := fact81 n_7_1; have f9 := fact125 p; have f10 := fact112 p; have f11 := fact115 p
  have f12 := fact143 p; have f13 := fact124 p; have f14 := fact0 h; have f15 := fact11 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  have f20 := fact1 h; have f21 := fact17 h; have f22 := fact18 h; have f23 := fact19 h
  have f24 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell165 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact16 h; have f2 := fact34 n_3_3; have f3 := fact86 n_4_1
  have f4 := fact119 p; have f5 := fact10 h; have f6 := fact0 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact1 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact4 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell166 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) (n_7_1 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact16 h; have f3 := fact34 n_3_3
  have f4 := fact87 n_4_2; have f5 := fact122 n_6_0; have f6 := fact94 n_7_1; have f7 := fact112 p
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact1 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact4 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell167 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact16 h; have f2 := fact34 n_3_3; have f3 := fact87 n_4_2
  have f4 := fact123 n_6_1; have f5 := fact119 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact3 h; have f18 := fact4 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell168 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact16 h; have f3 := fact34 n_3_3
  have f4 := fact87 n_4_2; have f5 := fact100 n_6_2; have f6 := fact94 n_7_1; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact3 h; have f18 := fact4 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell169 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact34 n_3_3; have f5 := fact87 n_4_2; have f6 := fact21 n_5_1
  have f7 := fact121 n_6_3; have f8 := fact105 n_6_3; have f9 := fact125 p; have f10 := fact111 p
  have f11 := fact130 p; have f12 := fact131 p; have f13 := fact132 p; have f14 := fact112 p
  have f15 := fact115 p; have f16 := fact0 h; have f17 := fact12 h; have f18 := fact13 h
  have f19 := fact14 h; have f20 := fact15 h; have f21 := fact1 h; have f22 := fact16 h
  have f23 := fact17 h; have f24 := fact2 h; have f25 := fact18 h; have f26 := fact19 h
  have f27 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell170 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_7_1 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact16 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact106 n_4_3; have f5 := fact81 n_7_1; have f6 := fact112 p; have f7 := fact115 p
  have f8 := fact124 p; have f9 := fact10 h; have f10 := fact0 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact1 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell171 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_5_1 : Neg r 5 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact26 n_2_0; have f6 := fact36 n_2_0; have f7 := fact21 n_5_1
  have f8 := fact69 n_5_1; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell172 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact42 n_2_1; have f7 := fact127 n_2_1
  have f8 := fact34 n_3_3; have f9 := fact48 n_4_0; have f10 := fact125 p; have f11 := fact112 p
  have f12 := fact115 p; have f13 := fact143 p; have f14 := fact124 p; have f15 := fact0 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  have f20 := fact16 h; have f21 := fact17 h; have f22 := fact18 h; have f23 := fact19 h
  have f24 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell173 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_5_1 : Neg r 5 1) (n_7_3 : Neg r 7 3) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact20 h; have f5 := fact47 n_2_2; have f6 := fact34 n_3_3; have f7 := fact149 n_5_1
  have f8 := fact83 n_7_3; have f9 := fact84 n_8_0; have f10 := fact10 h; have f11 := fact0 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact2 h; have f19 := fact18 h
  have f20 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell174 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_5_1 : Neg r 5 1) (n_8_3 : Neg r 8 3) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact47 n_2_2; have f5 := fact134 n_2_2; have f6 := fact149 n_5_1
  have f7 := fact75 n_8_3; have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h
  have f11 := fact13 h; have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h
  have f15 := fact17 h; have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h
  have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell175 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact138 n_2_3; have f5 := fact139 n_2_3; have f6 := fact34 n_3_3
  have f7 := fact48 n_4_0; have f8 := fact125 p; have f9 := fact115 p; have f10 := fact143 p
  have f11 := fact124 p; have f12 := fact0 h; have f13 := fact11 h; have f14 := fact12 h
  have f15 := fact13 h; have f16 := fact14 h; have f17 := fact15 h; have f18 := fact1 h
  have f19 := fact16 h; have f20 := fact17 h; have f21 := fact18 h; have f22 := fact19 h
  have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell176 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_1 : Neg r 4 1) (n_7_3 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact3 h; have f1 := fact4 h; have f2 := fact34 n_3_3; have f3 := fact86 n_4_1
  have f4 := fact83 n_7_3; have f5 := fact119 p; have f6 := fact112 p; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact1 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell177 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_3 : Neg r 4 3) (n_5_1 : Neg r 5 1) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact150 n_2_0; have f5 := fact106 n_4_3; have f6 := fact21 n_5_1; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell178 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact138 n_2_3; have f5 := fact106 n_4_3; have f6 := fact125 p; have f7 := fact143 p
  have f8 := fact124 p; have f9 := fact10 h; have f10 := fact0 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell179 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_2 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact34 n_3_3; have f6 := fact23 n_5_2; have f7 := fact125 p
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell180 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_3 : Neg r 5 3) (n_7_0 : Neg r 7 0) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact16 h; have f5 := fact2 h; have f6 := fact4 h; have f7 := fact34 n_3_3
  have f8 := fact39 n_5_3; have f9 := fact77 n_7_0; have f10 := fact147 n_7_0; have f11 := fact109 p
  have f12 := fact115 p; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact3 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell181 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_5_3 : Neg r 5 3) (n_6_0 : Neg r 6 0) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact47 n_2_2; have f5 := fact38 n_5_3; have f6 := fact122 n_6_0
  have f7 := fact148 n_7_1; have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h
  have f11 := fact13 h; have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h
  have f15 := fact17 h; have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h
  have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell182 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (n_6_2 : Neg r 6 2) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact48 n_4_0; have f5 := fact38 n_5_3; have f6 := fact97 n_6_2
  have f7 := fact100 n_6_2; have f8 := fact81 n_7_1; have f9 := fact94 n_7_1; have f10 := fact0 h
  have f11 := fact12 h; have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h
  have f15 := fact1 h; have f16 := fact16 h; have f17 := fact17 h; have f18 := fact2 h
  have f19 := fact18 h; have f20 := fact19 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell183 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_5_3 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact86 n_4_1
  have f4 := fact38 n_5_3; have f5 := fact119 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell184 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (n_6_0 : Neg r 6 0) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact11 h; have f1 := fact4 h; have f2 := fact87 n_4_2; have f3 := fact38 n_5_3
  have f4 := fact122 n_6_0; have f5 := fact94 n_7_1; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell185 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (n_6_1 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact87 n_4_2
  have f4 := fact38 n_5_3; have f5 := fact123 n_6_1; have f6 := fact119 p; have f7 := fact10 h
  have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact1 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell186 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (n_6_2 : Neg r 6 2) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact87 n_4_2; have f5 := fact38 n_5_3; have f6 := fact100 n_6_2
  have f7 := fact94 n_7_1; have f8 := fact0 h; have f9 := fact12 h; have f10 := fact13 h
  have f11 := fact14 h; have f12 := fact15 h; have f13 := fact1 h; have f14 := fact16 h
  have f15 := fact17 h; have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h
  have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell187 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (n_6_3 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact87 n_4_2; have f5 := fact38 n_5_3; have f6 := fact121 n_6_3
  have f7 := fact105 n_6_3; have f8 := fact119 p; have f9 := fact0 h; have f10 := fact12 h
  have f11 := fact13 h; have f12 := fact14 h; have f13 := fact15 h; have f14 := fact1 h
  have f15 := fact16 h; have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h
  have f19 := fact19 h; have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell188 {r : Register} (h : Frame r) (n_5_3 : Neg r 5 3) (n_7_2 : Neg r 7 2) : False := by
  have f0 := fact11 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact38 n_5_3
  have f4 := fact82 n_7_2; have f5 := fact10 h; have f6 := fact0 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact1 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell189 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact26 n_2_0; have f5 := fact150 n_2_0; have f6 := fact36 n_2_0
  have f7 := fact48 n_4_0; have f8 := fact39 n_5_3; have f9 := fact125 p; have f10 := fact151 p
  have f11 := fact152 p; have f12 := fact109 p; have f13 := fact110 p; have f14 := fact115 p
  have f15 := fact10 h; have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h
  have f19 := fact15 h; have f20 := fact16 h; have f21 := fact17 h; have f22 := fact2 h
  have f23 := fact18 h; have f24 := fact19 h; have f25 := fact3 h; have f26 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell190 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_5_3 : Neg r 5 3) (n_7_3 : Neg r 7 3) (n_8_0 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact20 h
  have f8 := fact47 n_2_2; have f9 := fact134 n_2_2; have f10 := fact34 n_3_3
  have f11 := fact39 n_5_3; have f12 := fact83 n_7_3; have f13 := fact84 n_8_0
  have f14 := fact110 p; have f15 := fact115 p; have f16 := fact12 h; have f17 := fact13 h
  have f18 := fact14 h; have f19 := fact15 h; have f20 := fact16 h; have f21 := fact17 h
  have f22 := fact18 h; have f23 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell191 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_8_3 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact47 n_2_2; have f7 := fact134 n_2_2
  have f8 := fact75 n_8_3; have f9 := fact110 p; have f10 := fact115 p; have f11 := fact0 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell192 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact138 n_2_3; have f5 := fact139 n_2_3; have f6 := fact48 n_4_0; have f7 := fact125 p
  have f8 := fact151 p; have f9 := fact152 p; have f10 := fact115 p; have f11 := fact143 p
  have f12 := fact124 p; have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact15 h; have f18 := fact1 h; have f19 := fact16 h
  have f20 := fact17 h; have f21 := fact2 h; have f22 := fact18 h; have f23 := fact19 h
  have f24 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell193 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact150 n_2_0; have f5 := fact34 n_3_3; have f6 := fact106 n_4_3; have f7 := fact109 p
  have f8 := fact115 p; have f9 := fact10 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact1 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact3 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell194 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact138 n_2_3; have f5 := fact106 n_4_3; have f6 := fact125 p; have f7 := fact143 p
  have f8 := fact124 p; have f9 := fact10 h; have f10 := fact0 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact3 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell195 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact153 n_0_0; have f6 := fact154 p; have f7 := fact155 p; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h; have f16 := fact18 h
  have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell196 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact156 n_0_1; have f7 := fact157 n_0_1
  have f8 := fact158 n_0_1; have f9 := fact159 p; have f10 := fact160 p; have f11 := fact161 p
  have f12 := fact155 p; have f13 := fact162 p; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h; have f19 := fact16 h
  have f20 := fact17 h; have f21 := fact18 h; have f22 := fact19 h; have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell197 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact163 n_0_2
  have f8 := fact164 n_0_2; have f9 := fact165 p; have f10 := fact159 p; have f11 := fact161 p
  have f12 := fact166 p; have f13 := fact167 p; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h; have f19 := fact16 h
  have f20 := fact18 h; have f21 := fact19 h; have f22 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell198 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact168 n_0_3; have f6 := fact169 p; have f7 := fact155 p; have f8 := fact170 p
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h; have f15 := fact16 h; have f16 := fact17 h
  have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell199 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact171 n_9_0
  have f8 := fact172 n_9_0; have f9 := fact173 n_9_0; have f10 := fact174 p; have f11 := fact175 p
  have f12 := fact176 p; have f13 := fact177 p; have f14 := fact178 p; have f15 := fact179 p
  have f16 := fact11 h; have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h
  have f20 := fact15 h; have f21 := fact16 h; have f22 := fact18 h; have f23 := fact19 h
  have f24 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell200 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact180 n_9_1; have f5 := fact181 p; have f6 := fact182 p; have f7 := fact179 p
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell201 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact183 n_9_2; have f6 := fact184 p; have f7 := fact182 p; have f8 := fact185 p
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h; have f15 := fact16 h; have f16 := fact17 h
  have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell202 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact186 n_9_3
  have f8 := fact187 n_9_3; have f9 := fact188 n_9_3; have f10 := fact174 p; have f11 := fact189 p
  have f12 := fact182 p; have f13 := fact179 p; have f14 := fact190 p; have f15 := fact191 p
  have f16 := fact11 h; have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h
  have f20 := fact15 h; have f21 := fact16 h; have f22 := fact18 h; have f23 := fact19 h
  have f24 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell203 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact192 n_0_0; have f3 := fact193 p
  have f4 := fact194 p; have f5 := fact11 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact4 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell204 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact156 n_0_1; have f5 := fact195 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell205 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact164 n_0_2; have f3 := fact193 p
  have f4 := fact194 p; have f5 := fact11 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact4 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell206 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact168 n_0_3
  have f4 := fact196 p; have f5 := fact10 h; have f6 := fact0 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell207 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact171 n_9_0; have f5 := fact197 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell208 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact198 n_9_1; have f3 := fact199 p
  have f4 := fact200 p; have f5 := fact11 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact4 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell209 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact201 n_9_2; have f6 := fact197 p; have f7 := fact202 p; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h; have f16 := fact18 h
  have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell210 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact188 n_9_3; have f3 := fact199 p
  have f4 := fact200 p; have f5 := fact11 h; have f6 := fact12 h; have f7 := fact13 h
  have f8 := fact14 h; have f9 := fact15 h; have f10 := fact1 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact2 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact4 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell211 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact17 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact153 n_0_0; have f9 := fact203 n_0_0; have f10 := fact192 n_0_0
  have f11 := fact204 p; have f12 := fact205 p; have f13 := fact206 p; have f14 := fact207 p
  have f15 := fact208 p; have f16 := fact209 p; have f17 := fact12 h; have f18 := fact13 h
  have f19 := fact14 h; have f20 := fact15 h; have f21 := fact16 h; have f22 := fact18 h
  have f23 := fact19 h; have f24 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell212 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact2 h; have f1 := fact4 h; have f2 := fact156 n_0_1; have f3 := fact210 p
  have f4 := fact10 h; have f5 := fact0 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact1 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell213 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact2 h; have f1 := fact4 h; have f2 := fact211 n_0_2; have f3 := fact212 p
  have f4 := fact10 h; have f5 := fact0 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact1 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell214 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact17 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact168 n_0_3; have f9 := fact213 n_0_3; have f10 := fact214 n_0_3
  have f11 := fact204 p; have f12 := fact215 p; have f13 := fact208 p; have f14 := fact209 p
  have f15 := fact216 p; have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h
  have f19 := fact15 h; have f20 := fact16 h; have f21 := fact18 h; have f22 := fact19 h
  have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell215 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact2 h; have f1 := fact4 h; have f2 := fact171 n_9_0; have f3 := fact217 p
  have f4 := fact10 h; have f5 := fact0 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact1 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell216 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact180 n_9_1
  have f8 := fact218 n_9_1; have f9 := fact198 n_9_1; have f10 := fact217 p; have f11 := fact219 p
  have f12 := fact220 p; have f13 := fact221 p; have f14 := fact222 p; have f15 := fact223 p
  have f16 := fact224 p; have f17 := fact225 p; have f18 := fact11 h; have f19 := fact12 h
  have f20 := fact13 h; have f21 := fact14 h; have f22 := fact15 h; have f23 := fact16 h
  have f24 := fact18 h; have f25 := fact19 h; have f26 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell217 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact183 n_9_2
  have f8 := fact226 n_9_2; have f9 := fact201 n_9_2; have f10 := fact227 p; have f11 := fact220 p
  have f12 := fact222 p; have f13 := fact223 p; have f14 := fact228 p; have f15 := fact229 p
  have f16 := fact11 h; have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h
  have f20 := fact15 h; have f21 := fact16 h; have f22 := fact18 h; have f23 := fact19 h
  have f24 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell218 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact2 h; have f1 := fact4 h; have f2 := fact186 n_9_3; have f3 := fact229 p
  have f4 := fact10 h; have f5 := fact0 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact1 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact3 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell219 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact153 n_0_0
  have f4 := fact230 p; have f5 := fact231 p; have f6 := fact232 p; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell220 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact156 n_0_1; have f5 := fact158 n_0_1; have f6 := fact233 p; have f7 := fact234 p
  have f8 := fact231 p; have f9 := fact232 p; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact2 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell221 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact211 n_0_2; have f5 := fact231 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell222 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact16 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact168 n_0_3; have f6 := fact214 n_0_3; have f7 := fact234 p
  have f8 := fact231 p; have f9 := fact232 p; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact1 h
  have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell223 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 8) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact171 n_9_0; have f6 := fact173 n_9_0; have f7 := fact235 p
  have f8 := fact236 p; have f9 := fact237 p; have f10 := fact238 p; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact2 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell224 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact180 n_9_1
  have f4 := fact239 p; have f5 := fact237 p; have f6 := fact238 p; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell225 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 8) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact16 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact183 n_9_2
  have f8 := fact201 n_9_2; have f9 := fact240 p; have f10 := fact237 p; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell226 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 8) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact186 n_9_3; have f5 := fact238 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell227 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 10) : False := by
  have f0 := fact4 h; have f1 := fact171 n_9_0; have f2 := fact241 p; have f3 := fact242 p
  have f4 := fact243 p; have f5 := fact10 h; have f6 := fact0 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact3 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell228 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 10) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact218 n_9_1; have f6 := fact242 p; have f7 := fact244 p
  have f8 := fact10 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell229 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 10) : False := by
  have f0 := fact11 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact183 n_9_2
  have f4 := fact201 n_9_2; have f5 := fact241 p; have f6 := fact242 p; have f7 := fact243 p
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact1 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact2 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell230 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 10) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact186 n_9_3; have f5 := fact242 p; have f6 := fact243 p; have f7 := fact244 p
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell231 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 11) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact203 n_0_0
  have f4 := fact245 p; have f5 := fact246 p; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact1 h; have f13 := fact16 h; have f14 := fact17 h; have f15 := fact2 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell232 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 11) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact156 n_0_1; have f5 := fact247 p; have f6 := fact10 h; have f7 := fact0 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact2 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell233 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 11) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact211 n_0_2; have f5 := fact245 p; have f6 := fact246 p; have f7 := fact247 p
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell234 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 11) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact214 n_0_3; have f5 := fact245 p; have f6 := fact248 p; have f7 := fact247 p
  have f8 := fact10 h; have f9 := fact0 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact17 h
  have f16 := fact2 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cover0 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell0 h n_3_0 n_5_0 p
  · exact cell1 h n_3_0 n_5_1
  · exact cell2 h n_3_0 n_5_2 p
  · exact cell3 h n_3_0 n_5_3 p

private theorem cover1 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell6 h n_3_3 n_5_0 p
  · exact cell7 h n_2_0 n_3_3 n_5_1
  · exact cell8 h n_3_3 n_5_2 p
  · exact cell9 h n_2_0 n_3_3 n_5_3 p

private theorem cover2 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (o_3 : Outside3 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cover0 h n_3_0 o_5 p
  · exact cell4 h n_2_0 n_3_1 p
  · exact cell5 h n_2_0 n_3_2 p
  · exact cover1 h n_2_0 n_3_3 o_5 p

private theorem cover3 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_0 : Neg r 3 0) (n_4_0 : Neg r 4 0) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell11 h n_2_2 n_3_0 n_5_0 p
  · exact cell1 h n_3_0 n_5_1
  · exact cell12 h n_2_2 n_3_0 n_4_0 n_5_2 p
  · exact cell13 h n_2_2 n_3_0 n_4_0 n_5_3 p

private theorem cover4 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell16 h n_2_2 n_3_3 n_5_0 p
  · exact cell17 h n_1_0 n_3_3 n_5_1
  · exact cell18 h n_3_3 n_5_2 p
  · exact cell19 h n_1_0 n_2_2 n_3_3 n_4_0 n_5_3 p

private theorem cover5 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (o_3 : Outside3 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cover3 h n_2_2 n_3_0 n_4_0 o_5 p
  · exact cell14 h n_1_0 n_3_1 n_4_0 p
  · exact cell15 h n_1_0 n_3_2 p
  · exact cover4 h n_1_0 n_2_2 n_3_3 n_4_0 o_5 p

private theorem cover6 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_0 : Neg r 4 0) (o_3 : Outside3 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell21 h n_1_2 n_3_0 p
  · exact cell22 h n_1_2 n_3_1 n_4_0 p
  · exact cell23 h n_1_2 n_3_2 n_4_0 p
  · exact cell24 h n_1_2 n_3_3

private theorem cover7 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_5_2 : Neg r 5 2) (n_8_0 : Neg r 8 0) (n_10_1 : Neg r 10 1) (o_3 : Outside3 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell28 h n_2_2 n_3_0 n_4_0 n_5_2 n_8_0 n_10_1 p
  · exact cell29 h n_3_1 n_5_2 n_8_0 n_10_1
  · exact cell30 h n_3_2 n_4_0 n_8_0 n_10_1 p
  · exact cell8 h n_3_3 n_5_2 p

private theorem cover8 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_8_0 : Neg r 8 0) (n_10_1 : Neg r 10 1) (o_3 : Outside3 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell26 h n_2_2 n_4_0 n_5_0 n_8_0 n_10_1 p
  · exact cell27 h n_5_1 n_8_0 n_10_1 p
  · exact cover7 h n_2_2 n_4_0 n_5_2 n_8_0 n_10_1 o_3 p
  · exact cell31 h n_2_2 n_4_0 n_5_3 n_8_0 n_10_1 p

private theorem cover9 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_8_3 : Neg r 8 3) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell34 h n_2_2 n_5_0 n_8_3 p
  · exact cell35 h n_5_1 n_8_3 p
  · exact cell36 h n_5_2 n_8_3
  · exact cell37 h n_2_2 n_4_0 n_5_3 n_8_3 p

private theorem cover10 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_10_1 : Neg r 10 1) (o_3 : Outside3 r) (o_5 : Outside5 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cover8 h n_2_2 n_4_0 n_8_0 n_10_1 o_3 o_5 p
  · exact cell32 h n_2_2 n_4_0 n_8_1
  · exact cell33 h n_8_2 n_10_1
  · exact cover9 h n_2_2 n_4_0 n_8_3 o_5 p

private theorem cover11 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_5_2 : Neg r 5 2) (n_7_0 : Neg r 7 0) (n_10_2 : Neg r 10 2) (o_3 : Outside3 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell40 h n_2_2 n_3_0 n_4_0 n_5_2 n_10_2 p
  · exact cell41 h n_1_3 n_3_1 n_7_0
  · exact cell42 h n_1_3 n_3_2
  · exact cell8 h n_3_3 n_5_2 p

private theorem cover12 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (n_10_2 : Neg r 10 2) (o_3 : Outside3 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell38 h n_1_3 n_2_2 n_5_0 n_7_0 p
  · exact cell39 h n_1_3 n_5_1 n_7_0
  · exact cover11 h n_1_3 n_2_2 n_4_0 n_5_2 n_7_0 n_10_2 o_3 p
  · exact cell43 h n_2_2 n_5_3 n_7_0 n_10_2 p

private theorem cover13 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (n_7_3 : Neg r 7 3) (n_10_2 : Neg r 10 2) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell47 h n_5_1 n_7_3 n_8_0 p
  · exact cell48 h n_8_1 n_10_2 p
  · exact cell49 h n_7_3 n_8_2
  · exact cell35 h n_5_1 n_8_3 p

private theorem cover14 {r : Register} (h : Frame r) (n_5_3 : Neg r 5 3) (n_7_3 : Neg r 7 3) (n_10_2 : Neg r 10 2) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell51 h n_5_3 n_7_3 n_8_0 p
  · exact cell48 h n_8_1 n_10_2 p
  · exact cell52 h n_5_3 n_8_2
  · exact cell53 h n_5_3 n_8_3 p

private theorem cover15 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (n_10_2 : Neg r 10 2) (o_5 : Outside5 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell46 h n_2_2 n_5_0 n_7_3 p
  · exact cover13 h n_5_1 n_7_3 n_10_2 o_8 p
  · exact cell50 h n_1_3 n_2_2 n_4_0 n_5_2 n_7_3 p
  · exact cover14 h n_5_3 n_7_3 n_10_2 o_8 p

private theorem cover16 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_10_2 : Neg r 10 2) (o_3 : Outside3 r) (o_5 : Outside5 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cover12 h n_1_3 n_2_2 n_4_0 n_7_0 n_10_2 o_3 o_5 p
  · exact cell44 h n_7_1 n_10_2
  · exact cell45 h n_1_3 n_7_2 n_10_2 p
  · exact cover15 h n_1_3 n_2_2 n_4_0 n_7_3 n_10_2 o_5 o_8 p

private theorem cover17 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (o_3 : Outside3 r) (o_5 : Outside5 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_10 : Outside10 r) (p : Pos r 0) : False := by
  rcases o_10 with n_10_0 | n_10_1 | n_10_2 | n_10_3
  · exact cell25 h n_1_3 n_4_0 n_10_0
  · exact cover10 h n_2_2 n_4_0 n_10_1 o_3 o_5 o_8 p
  · exact cover16 h n_1_3 n_2_2 n_4_0 n_10_2 o_3 o_5 o_7 o_8 p
  · exact cell54 h n_4_0 n_10_3

private theorem cover18 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_5 : Outside5 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_10 : Outside10 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cover5 h n_1_0 n_2_2 n_4_0 o_3 o_5 p
  · exact cell20 h n_1_1 n_2_2 n_4_0 p
  · exact cover6 h n_1_2 n_4_0 o_3 p
  · exact cover17 h n_1_3 n_2_2 n_4_0 o_3 o_5 o_7 o_8 o_10 p

private theorem cover19 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_7_0 : Neg r 7 0) (o_1 : Outside1 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell57 h n_1_0 n_3_1 n_7_0 p
  · exact cell58 h n_1_1 n_7_0 p
  · exact cell59 h n_1_2 n_3_1 n_4_2 n_7_0 p
  · exact cell60 h n_1_3 n_3_1 n_7_0

private theorem cover20 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_7_0 : Neg r 7 0) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell62 h n_3_3 n_4_2 n_5_0 p
  · exact cell63 h n_3_3 n_4_2 n_5_1 n_7_0
  · exact cell64 h n_3_3 n_4_2 n_5_2 p
  · exact cell65 h n_4_2 n_5_3 n_7_0 p

private theorem cover21 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_7_0 : Neg r 7 0) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell56 h n_3_0 n_4_2 p
  · exact cover19 h n_3_1 n_4_2 n_7_0 o_1 p
  · exact cell61 h n_3_2 n_7_0 p
  · exact cover20 h n_3_3 n_4_2 n_7_0 o_5 p

private theorem cover22 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_4_2 : Neg r 4 2) (n_7_2 : Neg r 7 2) (o_3 : Outside3 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell67 h n_3_0 n_7_2 p
  · exact cell68 h n_1_0 n_3_1 n_4_2 p
  · exact cell15 h n_1_0 n_3_2 p
  · exact cell69 h n_3_3 n_7_2

private theorem cover23 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_2 : Neg r 4 2) (n_7_2 : Neg r 7 2) (o_3 : Outside3 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell67 h n_3_0 n_7_2 p
  · exact cell71 h n_1_2 n_3_1 n_4_2 p
  · exact cell72 h n_1_2 n_3_2 n_4_2 p
  · exact cell24 h n_1_2 n_3_3

private theorem cover24 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) (n_7_2 : Neg r 7 2) (o_1 : Outside1 r) (o_3 : Outside3 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cover22 h n_1_0 n_4_2 n_7_2 o_3 p
  · exact cell70 h n_1_1 n_6_0
  · exact cover23 h n_1_2 n_4_2 n_7_2 o_3 p
  · exact cell73 h n_1_3 n_6_0 n_7_2

private theorem cover25 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_5 : Outside5 r) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cover21 h n_4_2 n_7_0 o_1 o_3 o_5 p
  · exact cell66 h n_4_2 n_6_0 n_7_1
  · exact cover24 h n_4_2 n_6_0 n_7_2 o_1 o_3 p
  · exact cell74 h n_4_2 n_7_3

private theorem cover26 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_6_2 : Neg r 6 2) (n_8_0 : Neg r 8 0) (o_5 : Outside5 r) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell80 h n_3_1 n_5_0
  · exact cell81 h n_1_3 n_5_1 n_6_2 n_8_0
  · exact cell82 h n_1_3 n_3_1 n_5_2 n_8_0
  · exact cell83 h n_3_1 n_5_3 n_6_2 n_8_0

private theorem cover27 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_6_2 : Neg r 6 2) (n_8_0 : Neg r 8 0) (o_1 : Outside1 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell77 h n_1_0 n_3_1 n_8_0 p
  · exact cell78 h n_1_1 n_8_0
  · exact cell79 h n_1_2 n_3_1 n_8_0 p
  · exact cover26 h n_1_3 n_3_1 n_6_2 n_8_0 o_5

private theorem cover28 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_6_2 : Neg r 6 2) (n_8_0 : Neg r 8 0) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell85 h n_3_3 n_5_0 n_6_2 p
  · exact cell86 h n_3_3 n_5_1 n_6_2 n_8_0
  · exact cell87 h n_3_3 n_5_2 n_6_2 p
  · exact cell88 h n_3_3 n_5_3 n_6_2 n_8_0

private theorem cover29 {r : Register} (h : Frame r) (n_6_2 : Neg r 6 2) (n_8_0 : Neg r 8 0) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell76 h n_3_0 n_6_2 p
  · exact cover27 h n_3_1 n_6_2 n_8_0 o_1 o_5 p
  · exact cell84 h n_3_2 n_8_0 p
  · exact cover28 h n_3_3 n_6_2 n_8_0 o_5 p

private theorem cover30 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) (n_8_2 : Neg r 8 2) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cell94 h n_1_3 n_7_0 n_8_2
  · exact cell95 h n_1_3 n_6_2 n_7_1 p
  · exact cell96 h n_1_3 n_7_2 p
  · exact cell74 h n_4_2 n_7_3

private theorem cover31 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) (n_8_2 : Neg r 8 2) (o_1 : Outside1 r) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell91 h n_1_0 n_3_1 p
  · exact cell92 h n_1_1 n_3_1 n_4_2 n_6_2 n_8_2 p
  · exact cell93 h n_1_2 n_3_1 n_4_2 n_8_2 p
  · exact cover30 h n_1_3 n_4_2 n_6_2 n_8_2 o_7 p

private theorem cover32 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_2 : Neg r 4 2) (o_1 : Outside1 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell97 h n_1_0 n_3_2 n_4_2 p
  · exact cell98 h n_1_1 n_3_2 n_4_2 p
  · exact cell99 h n_1_2 n_3_2 p
  · exact cell100 h n_1_3 n_3_2 n_4_2

private theorem cover33 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) (n_8_2 : Neg r 8 2) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell90 h n_3_0 n_8_2 p
  · exact cover31 h n_3_1 n_4_2 n_6_2 n_8_2 o_1 o_7 p
  · exact cover32 h n_3_2 n_4_2 o_1 p
  · exact cell101 h n_3_3 n_8_2

private theorem cover34 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_5 : Outside5 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cover29 h n_6_2 n_8_0 o_1 o_3 o_5 p
  · exact cell89 h n_4_2 n_6_2 n_8_1 p
  · exact cover33 h n_4_2 n_6_2 n_8_2 o_1 o_3 o_7 p
  · exact cell102 h n_6_2 n_8_3

private theorem cover35 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cover25 h n_4_2 n_6_0 o_1 o_3 o_5 o_7 p
  · exact cell75 h n_4_2 n_6_1 p
  · exact cover34 h n_4_2 n_6_2 o_1 o_3 o_5 o_7 o_8 p
  · exact cell103 h n_4_2 n_6_3 p

private theorem cover36 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_10 : Outside10 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover18 h n_2_2 n_4_0 o_1 o_3 o_5 o_7 o_8 o_10 p
  · exact cell55 h n_4_1 p
  · exact cover35 h n_4_2 o_1 o_3 o_5 o_6 o_7 o_8 p
  · exact cell104 h n_4_3 p

private theorem cover37 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_10 : Outside10 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cover2 h n_2_0 o_3 o_5 p
  · exact cell10 h n_2_1 p
  · exact cover36 h n_2_2 o_1 o_3 o_4 o_5 o_6 o_7 o_8 o_10 p
  · exact cell105 h n_2_3 p

private theorem cover38 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell108 h n_4_1 n_6_0
  · exact cell109 h n_4_1 n_6_1 p
  · exact cell110 h n_4_1 n_6_2 p
  · exact cell111 h n_4_1 n_6_3 p

private theorem cover39 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_2 : Neg r 4 2) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell112 h n_1_1 n_4_2 n_6_0 p
  · exact cell113 h n_4_2 n_6_1 p
  · exact cell114 h n_1_1 n_4_2 n_6_2 p
  · exact cell115 h n_4_2 n_6_3 p

private theorem cover40 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (o_4 : Outside4 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell107 h n_1_1 n_4_0 p
  · exact cover38 h n_4_1 o_6 p
  · exact cover39 h n_1_1 n_4_2 o_6 p
  · exact cell116 h n_1_1 n_4_3 p

private theorem cover41 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell108 h n_4_1 n_6_0
  · exact cell121 h n_1_3 n_4_1 n_6_1 p
  · exact cell122 h n_1_3 n_3_1 n_4_1 n_6_2 p
  · exact cell111 h n_4_1 n_6_3 p

private theorem cover42 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell123 h n_2_1 n_4_2 n_6_0
  · exact cell124 h n_1_3 n_4_2 n_6_1 p
  · exact cell125 h n_1_3 n_2_1 n_3_1 n_4_2 n_6_2 p
  · exact cell115 h n_4_2 n_6_3 p

private theorem cover43 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell120 h n_2_1 n_4_0 p
  · exact cover41 h n_1_3 n_3_1 n_4_1 o_6 p
  · exact cover42 h n_1_3 n_2_1 n_3_1 n_4_2 o_6 p
  · exact cell126 h n_2_1 n_4_3 p

private theorem cover44 {r : Register} (h : Frame r) (n_6_3 : Neg r 6 3) (n_7_1 : Neg r 7 1) (n_11_0 : Neg r 11 0) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell130 h n_4_0 n_6_3 n_7_1 n_11_0
  · exact cell111 h n_4_1 n_6_3 p
  · exact cell115 h n_4_2 n_6_3 p
  · exact cell131 h n_4_3 n_7_1 n_11_0 p

private theorem cover45 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_7_1 : Neg r 7 1) (n_11_0 : Neg r 11 0) (o_4 : Outside4 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell127 h n_6_0 n_7_1 n_11_0 p
  · exact cell128 h n_1_3 n_3_1 n_6_1 n_7_1 n_11_0 p
  · exact cell129 h n_1_3 n_3_1 n_6_2 n_7_1 n_11_0 p
  · exact cover44 h n_6_3 n_7_1 n_11_0 o_4 p

private theorem cover46 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_7_2 : Neg r 7 2) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell132 h n_6_0 n_7_2 p
  · exact cell133 h n_1_3 n_6_1 n_7_2 p
  · exact cell134 h n_1_3 n_3_1 n_6_2 n_7_2 p
  · exact cell135 h n_6_3 n_7_2

private theorem cover47 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_11_0 : Neg r 11 0) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (p : Pos r 9) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cell41 h n_1_3 n_3_1 n_7_0
  · exact cover45 h n_1_3 n_3_1 n_7_1 n_11_0 o_4 o_6 p
  · exact cover46 h n_1_3 n_3_1 n_7_2 o_6 p
  · exact cell136 h n_7_3 n_11_0

private theorem cover48 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_6_0 : Neg r 6 0) (n_7_3 : Neg r 7 3) (n_11_3 : Neg r 11 3) (o_8 : Outside8 r) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell141 h n_6_0 n_8_0 n_11_3
  · exact cell142 h n_2_2 n_7_3 n_8_1
  · exact cell49 h n_7_3 n_8_2
  · exact cell143 h n_2_2 n_6_0 n_8_3 n_11_3

private theorem cover49 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_6_0 : Neg r 6 0) (n_11_3 : Neg r 11 3) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cell139 h n_7_0 n_11_3
  · exact cell140 h n_2_2 n_6_0 n_7_1 n_11_3 p
  · exact cell132 h n_6_0 n_7_2 p
  · exact cover48 h n_2_2 n_6_0 n_7_3 n_11_3 o_8

private theorem cover50 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_6_3 : Neg r 6 3) (n_11_3 : Neg r 11 3) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell146 h n_2_2 n_6_3 n_8_0 n_11_3
  · exact cell147 h n_2_2 n_4_0 n_6_3 n_8_1
  · exact cell148 h n_6_3 n_8_2
  · exact cell149 h n_2_2 n_6_3 n_8_3 n_11_3 p

private theorem cover51 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_6_3 : Neg r 6 3) (n_11_3 : Neg r 11 3) (o_4 : Outside4 r) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover50 h n_2_2 n_4_0 n_6_3 n_11_3 o_8 p
  · exact cell111 h n_4_1 n_6_3 p
  · exact cell115 h n_4_2 n_6_3 p
  · exact cell150 h n_2_2 n_4_3

private theorem cover52 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_11_3 : Neg r 11 3) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cover49 h n_2_2 n_6_0 n_11_3 o_7 o_8 p
  · exact cell144 h n_1_3 n_2_2 n_3_1 n_6_1 n_11_3 p
  · exact cell145 h n_1_3 n_3_1 n_6_2 n_11_3 p
  · exact cover51 h n_2_2 n_6_3 n_11_3 o_4 o_8 p

private theorem cover53 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_11 : Outside11 r) (p : Pos r 9) : False := by
  rcases o_11 with n_11_0 | n_11_1 | n_11_2 | n_11_3
  · exact cover47 h n_1_3 n_3_1 n_11_0 o_4 o_6 o_7 p
  · exact cell137 h n_2_2 n_3_1 n_11_1
  · exact cell138 h n_3_1 n_11_2
  · exact cover52 h n_1_3 n_2_2 n_3_1 n_11_3 o_4 o_6 o_7 o_8 p

private theorem cover54 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell151 h n_2_3 n_3_1 n_4_0 p
  · exact cell152 h n_2_3 n_4_1 p
  · exact cell153 h n_2_3 n_4_2
  · exact cell154 h n_2_3 n_3_1 n_4_3 p

private theorem cover55 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_11 : Outside11 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell119 h n_1_3 n_2_0 n_3_1 p
  · exact cover43 h n_1_3 n_2_1 n_3_1 o_4 o_6 p
  · exact cover53 h n_1_3 n_2_2 n_3_1 o_4 o_6 o_7 o_8 o_11 p
  · exact cover54 h n_2_3 n_3_1 o_4 p

private theorem cover56 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_7_1 : Neg r 7 1) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell160 h n_2_2 n_3_3 n_6_0 n_7_1 p
  · exact cell161 h n_4_0 n_6_1
  · exact cell162 h n_3_3 n_4_0 n_6_2 n_7_1
  · exact cell163 h n_2_2 n_4_0 n_6_3 n_7_1

private theorem cover57 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_7_1 : Neg r 7 1) (o_2 : Outside2 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell158 h n_2_0 n_7_1
  · exact cell159 h n_2_1 n_3_3 n_4_0 n_7_1 p
  · exact cover56 h n_2_2 n_3_3 n_4_0 n_7_1 o_6 p
  · exact cell164 h n_2_3 n_3_3 n_4_0 n_7_1 p

private theorem cover58 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_7_1 : Neg r 7 1) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell166 h n_3_3 n_4_2 n_6_0 n_7_1 p
  · exact cell167 h n_3_3 n_4_2 n_6_1 p
  · exact cell168 h n_3_3 n_4_2 n_6_2 n_7_1
  · exact cell169 h n_3_3 n_4_2 n_5_1 n_6_3 p

private theorem cover59 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_1 : Neg r 5 1) (n_7_1 : Neg r 7 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover57 h n_3_3 n_4_0 n_7_1 o_2 o_6 p
  · exact cell165 h n_3_3 n_4_1 p
  · exact cover58 h n_3_3 n_4_2 n_5_1 n_7_1 o_6 p
  · exact cell170 h n_4_3 n_7_1 p

private theorem cover60 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_5_1 : Neg r 5 1) (n_7_3 : Neg r 7 3) (o_8 : Outside8 r) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell173 h n_2_2 n_3_3 n_5_1 n_7_3 n_8_0
  · exact cell142 h n_2_2 n_7_3 n_8_1
  · exact cell101 h n_3_3 n_8_2
  · exact cell174 h n_2_2 n_5_1 n_8_3

private theorem cover61 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_5_1 : Neg r 5 1) (n_7_3 : Neg r 7 3) (o_2 : Outside2 r) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell171 h n_2_0 n_5_1
  · exact cell172 h n_2_1 n_3_3 n_4_0 p
  · exact cover60 h n_2_2 n_3_3 n_5_1 n_7_3 o_8
  · exact cell175 h n_2_3 n_3_3 n_4_0 p

private theorem cover62 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_5_1 : Neg r 5 1) (o_2 : Outside2 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell177 h n_2_0 n_4_3 n_5_1
  · exact cell126 h n_2_1 n_4_3 p
  · exact cell150 h n_2_2 n_4_3
  · exact cell178 h n_2_3 n_4_3 p

private theorem cover63 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_1 : Neg r 5 1) (n_7_3 : Neg r 7 3) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover61 h n_3_3 n_4_0 n_5_1 n_7_3 o_2 o_8 p
  · exact cell176 h n_3_3 n_4_1 n_7_3 p
  · exact cell74 h n_4_2 n_7_3
  · exact cover62 h n_4_3 n_5_1 o_2 p

private theorem cover64 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_1 : Neg r 5 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cell157 h n_5_1 n_7_0 p
  · exact cover59 h n_3_3 n_5_1 n_7_1 o_2 o_4 o_6 p
  · exact cell69 h n_3_3 n_7_2
  · exact cover63 h n_3_3 n_5_1 n_7_3 o_2 o_4 o_8 p

private theorem cover65 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (n_7_1 : Neg r 7 1) (o_6 : Outside6 r) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell181 h n_2_2 n_5_3 n_6_0 n_7_1
  · exact cell161 h n_4_0 n_6_1
  · exact cell182 h n_4_0 n_5_3 n_6_2 n_7_1
  · exact cell163 h n_2_2 n_4_0 n_6_3 n_7_1

private theorem cover66 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (n_7_1 : Neg r 7 1) (o_2 : Outside2 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell158 h n_2_0 n_7_1
  · exact cell159 h n_2_1 n_3_3 n_4_0 n_7_1 p
  · exact cover65 h n_2_2 n_4_0 n_5_3 n_7_1 o_6
  · exact cell164 h n_2_3 n_3_3 n_4_0 n_7_1 p

private theorem cover67 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) (n_7_1 : Neg r 7 1) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell184 h n_4_2 n_5_3 n_6_0 n_7_1
  · exact cell185 h n_4_2 n_5_3 n_6_1 p
  · exact cell186 h n_4_2 n_5_3 n_6_2 n_7_1
  · exact cell187 h n_4_2 n_5_3 n_6_3 p

private theorem cover68 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_3 : Neg r 5 3) (n_7_1 : Neg r 7 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover66 h n_3_3 n_4_0 n_5_3 n_7_1 o_2 o_6 p
  · exact cell183 h n_4_1 n_5_3 p
  · exact cover67 h n_4_2 n_5_3 n_7_1 o_6 p
  · exact cell170 h n_4_3 n_7_1 p

private theorem cover69 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_5_3 : Neg r 5 3) (n_7_3 : Neg r 7 3) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell190 h n_2_2 n_3_3 n_5_3 n_7_3 n_8_0 p
  · exact cell142 h n_2_2 n_7_3 n_8_1
  · exact cell101 h n_3_3 n_8_2
  · exact cell191 h n_2_2 n_8_3 p

private theorem cover70 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (n_7_3 : Neg r 7 3) (o_2 : Outside2 r) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell189 h n_2_0 n_4_0 n_5_3 p
  · exact cell172 h n_2_1 n_3_3 n_4_0 p
  · exact cover69 h n_2_2 n_3_3 n_5_3 n_7_3 o_8 p
  · exact cell192 h n_2_3 n_4_0 p

private theorem cover71 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_3 : Neg r 4 3) (o_2 : Outside2 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell193 h n_2_0 n_3_3 n_4_3 p
  · exact cell126 h n_2_1 n_4_3 p
  · exact cell150 h n_2_2 n_4_3
  · exact cell194 h n_2_3 n_4_3 p

private theorem cover72 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_3 : Neg r 5 3) (n_7_3 : Neg r 7 3) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover70 h n_3_3 n_4_0 n_5_3 n_7_3 o_2 o_8 p
  · exact cell176 h n_3_3 n_4_1 n_7_3 p
  · exact cell74 h n_4_2 n_7_3
  · exact cover71 h n_3_3 n_4_3 o_2 p

private theorem cover73 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_3 : Neg r 5 3) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cell180 h n_3_3 n_5_3 n_7_0 p
  · exact cover68 h n_3_3 n_5_3 n_7_1 o_2 o_4 o_6 p
  · exact cell188 h n_5_3 n_7_2
  · exact cover72 h n_3_3 n_5_3 n_7_3 o_2 o_4 o_8 p

private theorem cover74 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell156 h n_3_3 n_5_0 p
  · exact cover64 h n_3_3 n_5_1 o_2 o_4 o_6 o_7 o_8 p
  · exact cell179 h n_3_3 n_5_2 p
  · exact cover73 h n_3_3 n_5_3 o_2 o_4 o_6 o_7 o_8 p

private theorem cover75 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_11 : Outside11 r) (p : Pos r 9) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell118 h n_3_0 p
  · exact cover55 h n_1_3 n_3_1 o_2 o_4 o_6 o_7 o_8 o_11 p
  · exact cell155 h n_3_2 p
  · exact cover74 h n_3_3 o_2 o_4 o_5 o_6 o_7 o_8 p

private theorem cover76 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_11 : Outside11 r) (p : Pos r 9) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell106 h n_1_0 p
  · exact cover40 h n_1_1 o_4 o_6 p
  · exact cell117 h n_1_2 p
  · exact cover75 h n_1_3 o_2 o_3 o_4 o_5 o_6 o_7 o_8 o_11 p

private theorem cover77 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 1) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell195 h n_0_0 p
  · exact cell196 h n_0_1 p
  · exact cell197 h n_0_2 p
  · exact cell198 h n_0_3 p

private theorem cover78 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 2) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell199 h n_9_0 p
  · exact cell200 h n_9_1 p
  · exact cell201 h n_9_2 p
  · exact cell202 h n_9_3 p

private theorem cover79 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 3) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell203 h n_0_0 p
  · exact cell204 h n_0_1 p
  · exact cell205 h n_0_2 p
  · exact cell206 h n_0_3 p

private theorem cover80 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 4) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell207 h n_9_0 p
  · exact cell208 h n_9_1 p
  · exact cell209 h n_9_2 p
  · exact cell210 h n_9_3 p

private theorem cover81 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 5) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell211 h n_0_0 p
  · exact cell212 h n_0_1 p
  · exact cell213 h n_0_2 p
  · exact cell214 h n_0_3 p

private theorem cover82 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 6) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell215 h n_9_0 p
  · exact cell216 h n_9_1 p
  · exact cell217 h n_9_2 p
  · exact cell218 h n_9_3 p

private theorem cover83 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 7) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell219 h n_0_0 p
  · exact cell220 h n_0_1 p
  · exact cell221 h n_0_2 p
  · exact cell222 h n_0_3 p

private theorem cover84 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 8) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell223 h n_9_0 p
  · exact cell224 h n_9_1 p
  · exact cell225 h n_9_2 p
  · exact cell226 h n_9_3 p

private theorem cover85 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 10) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell227 h n_9_0 p
  · exact cell228 h n_9_1 p
  · exact cell229 h n_9_2 p
  · exact cell230 h n_9_3 p

private theorem cover86 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 11) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell231 h n_0_0 p
  · exact cell232 h n_0_1 p
  · exact cell233 h n_0_2 p
  · exact cell234 h n_0_3 p

private theorem included0 {r : Register} (h : Frame r) (yes : contains r 0) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 ∨ contains r 7 ∨ contains r 8 ∨ contains r 10 ∨ contains r 11 := by
  by_contra miss
  have p := positive r h 0 yes
  exact cover37 h (outside1 h (by tauto)) (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside5 h (by tauto)) (outside6 h (by tauto)) (outside7 h (by tauto)) (outside8 h (by tauto)) (outside10 h (by tauto)) p

private theorem included9 {r : Register} (h : Frame r) (yes : contains r 9) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 ∨ contains r 7 ∨ contains r 8 ∨ contains r 10 ∨ contains r 11 := by
  by_contra miss
  have p := positive r h 9 yes
  exact cover76 h (outside1 h (by tauto)) (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside5 h (by tauto)) (outside6 h (by tauto)) (outside7 h (by tauto)) (outside8 h (by tauto)) (outside11 h (by tauto)) p

private theorem included1 {r : Register} (h : Frame r) (yes : contains r 1) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 1 yes
  exact cover77 h (outside0 h (by tauto)) p

private theorem included2 {r : Register} (h : Frame r) (yes : contains r 2) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 2 yes
  exact cover78 h (outside9 h (by tauto)) p

private theorem included3 {r : Register} (h : Frame r) (yes : contains r 3) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 3 yes
  exact cover79 h (outside0 h (by tauto)) p

private theorem included4 {r : Register} (h : Frame r) (yes : contains r 4) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 4 yes
  exact cover80 h (outside9 h (by tauto)) p

private theorem included5 {r : Register} (h : Frame r) (yes : contains r 5) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 5 yes
  exact cover81 h (outside0 h (by tauto)) p

private theorem included6 {r : Register} (h : Frame r) (yes : contains r 6) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 6 yes
  exact cover82 h (outside9 h (by tauto)) p

private theorem included7 {r : Register} (h : Frame r) (yes : contains r 7) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 7 yes
  exact cover83 h (outside0 h (by tauto)) p

private theorem included8 {r : Register} (h : Frame r) (yes : contains r 8) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 8 yes
  exact cover84 h (outside9 h (by tauto)) p

private theorem included10 {r : Register} (h : Frame r) (yes : contains r 10) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 10 yes
  exact cover85 h (outside9 h (by tauto)) p

private theorem included11 {r : Register} (h : Frame r) (yes : contains r 11) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 11 yes
  exact cover86 h (outside0 h (by tauto)) p

/-- Both inclusions, for all admissible denominators and every site of the specified checkerboard. -/
theorem coverage (r : Register) (h : Frame r) : (contains r 0 ∨ contains r 9) ↔ contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 ∨ contains r 7 ∨ contains r 8 ∨ contains r 10 ∨ contains r 11 := by
  constructor
  · exact fun t => t.elim (included0 h) (included9 h)
  · rintro (t|t|t|t|t|t|t|t|t|t)
    · exact included1 h t
    · exact included2 h t
    · exact included3 h t
    · exact included4 h t
    · exact included5 h t
    · exact included6 h t
    · exact included7 h t
    · exact included8 h t
    · exact included10 h t
    · exact included11 h t

end FLatticePaper.Tiles.BaseCorrectedRootOneLongOddSites
