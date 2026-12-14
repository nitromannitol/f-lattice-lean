import FLatticePaper.Tiles.CorrectedFiniteFaces
import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! Both inclusions of the ordinary corrected diagram for base family 3 and exit 1 on even sites. -/

namespace FLatticePaper.Tiles.BaseCorrectedThreeOneShortEvenSites

open CorrectedFiniteFaces CorrectedLevelTests Lean

abbrev Register := CorrectedRegisterDiagram.Register

structure Frame (r : Register) : Prop where
  f0 : 0 ≤ (r.d-4)
  f1 : r.d%2=0
  f2 : 0 ≤ (r.n-1)
  f3 : 0 ≤ (-r.n+1)
  f4 : 0 ≤ (-r.d+r.f-1)
  f5 : 0 ≤ (r.d-r.f+1)
  f6 : 0 ≤ (r.g-1)
  f7 : 0 ≤ (-r.g+1)
  f8 : 0 ≤ (-r.M+2*r.T-r.d-1)
  f9 : 0 ≤ (r.M-2*r.T+r.d+1)
  f10 : 0 ≤ (r.M-5*r.d-3)
  f11 : 0 ≤ (-r.M+r.S)
  f12 : r.M%2=1
  site0 : (0 ≤ (r.S+r.X-1) ∨ 0 ≤ (-r.S-r.X-1) ∨ 0 ≤ (-r.M-r.Y) ∨ 0 ≤ (r.Y))
  site1 : (0 ≤ (r.S+r.X-1) ∨ 0 ≤ (-r.S-r.X-1) ∨ 0 ≤ (-r.Y) ∨ 0 ≤ (-r.M+r.Y))
  site2 : (0 ≤ (r.d-r.n+r.Y) ∨ 0 ≤ (-r.d+r.n-r.Y-2) ∨ 0 ≤ (r.T-r.d-r.X) ∨ 0 ≤ (-r.M-r.T+r.d+r.X))
  site3 : (0 ≤ (-r.M-2*r.T-r.S-r.n+r.X) ∨ 0 ≤ (r.M+2*r.T+r.S+r.n-r.X-2) ∨ 0 ≤ (2*r.T+2*r.S-r.d-r.n-r.Y-2) ∨ 0 ≤ (-r.M-2*r.T-2*r.S+r.d+r.n+r.Y+2))
  site4 : (0 ≤ (-r.M-2*r.T-r.S-r.n+r.X) ∨ 0 ≤ (r.M+2*r.T+r.S+r.n-r.X-2) ∨ 0 ≤ (r.M+2*r.T+2*r.S-r.d-r.n-r.Y-2) ∨ 0 ≤ (-2*r.M-2*r.T-2*r.S+r.d+r.n+r.Y+2))
  site5 : (0 ≤ (-r.M-2*r.T-2*r.S+2*r.n+r.Y) ∨ 0 ≤ (r.M+2*r.T+2*r.S-2*r.n-r.Y-2) ∨ 0 ≤ (r.T+r.d+r.n-r.X-1) ∨ 0 ≤ (-r.M-r.T-r.d-r.n+r.X+1))

/-- The four levels of each polygon and the explicit boundary conditions on each component of the alternate parent. -/
def test (r : Register) : ℕ → ℕ → Test
  | 0, 0 => .line 4 (.sloped (r.d-r.n+r.Y) (r.M+2*r.T+2*r.S) (-2*r.S-2*r.d-2*r.X))
  | 0, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-2*r.n-r.Y) (r.M+2*r.T+2*r.S) (2*r.S-2*r.d-2*r.n+2*r.X+2))
  | 0, 2 => .line 4 (.sloped (r.S+r.X) (r.M+2*r.T+2*r.S) (-r.Y))
  | 0, 3 => .line 4 (.sloped (r.M+2*r.T+r.S+r.n-r.X) (r.M+2*r.T+2*r.S) (r.d+r.n+r.Y+2))
  | 1, 0 => .line 4 (.sloped (-r.M+r.d-r.n+r.Y) (r.T+r.S) (-r.S-r.d-r.X))
  | 1, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-2*r.n-r.Y) (r.T+r.S) (r.S-r.d-r.n+r.X+1))
  | 1, 2 => .line 4 (.sloped (r.S+r.X) (2*r.T+2*r.S) (r.M-r.Y))
  | 1, 3 => .line 4 (.sloped (r.T+r.n-r.X) (2*r.T+2*r.S) (-r.M+r.d+r.n+r.Y+1))
  | 2, 0 => .line 4 (.sloped (r.d-r.n+r.Y+1) (r.T+r.S) (r.M+r.T-r.d-r.X))
  | 2, 1 => .line 4 (.sloped (2*r.T+2*r.S-2*r.n-r.Y-1) (r.T+r.S) (-r.M-r.T-r.d-r.n+r.X+1))
  | 2, 2 => .line 4 (.sloped (-r.M-r.T+r.X) (2*r.T+2*r.S) (-r.Y-1))
  | 2, 3 => .line 4 (.sloped (r.M+2*r.T+r.S+r.n-r.X) (2*r.T+2*r.S) (r.d+r.n+r.Y+2))
  | 3, 0 => .line 4 (.flat (r.d-r.n+r.Y))
  | 3, 1 => .line 4 (.flat (r.M-2*r.n-r.Y))
  | 3, 2 => .line 4 (.flat (r.S+r.X))
  | 3, 3 => .line 4 (.flat (r.M+r.n-r.X))
  | 4, 0 => .line 4 (.flat (-2*r.T-2*r.S+r.d-r.n+r.Y+2))
  | 4, 1 => .line 4 (.flat (r.M+2*r.T+2*r.S-2*r.n-r.Y-2))
  | 4, 2 => .line 4 (.flat (-2*r.T+r.X+1))
  | 4, 3 => .line 4 (.flat (r.M+2*r.T+r.S+r.n-r.X-1))
  | 5, 0 => .line 4 (.sloped (r.d-r.n+r.Y) (r.T) (r.M-r.d-r.X))
  | 5, 1 => .line 4 (.sloped (2*r.T-2*r.n-r.Y) (r.T) (-r.M-r.d-r.n+r.X+1))
  | 5, 2 => .line 4 (.sloped (-r.M+r.X) (2*r.T) (-r.Y))
  | 5, 3 => .line 4 (.sloped (r.M+r.T+r.n-r.X) (2*r.T) (r.d+r.n+r.Y+1))
  | 6, 0 => .line 4 (.sloped (-r.M-2*r.S+r.d-r.n+r.Y+1) (r.T) (r.T-r.d-r.X))
  | 6, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-2*r.n-r.Y-1) (r.T) (-r.T-r.d-r.n+r.X+1))
  | 6, 2 => .line 4 (.sloped (-r.T+r.X) (2*r.T) (r.M+2*r.S-r.Y-1))
  | 6, 3 => .line 4 (.sloped (2*r.T+r.n-r.X) (2*r.T) (-r.M-2*r.S+r.d+r.n+r.Y+2))
  | 7, 0 => .line 4 (.sloped (-r.M+r.d-r.n+r.Y+1) (r.T) (r.T-r.d-r.X))
  | 7, 1 => .line 4 (.sloped (r.M+2*r.S-2*r.n-r.Y-1) (r.T) (-r.T-r.d-r.n+r.X))
  | 7, 2 => .line 4 (.flat (-r.T+r.X))
  | 7, 3 => .line 4 (.flat (2*r.T+r.n-r.X))
  | 7, 4 => .boundary ((0 ≤ (4*r.T-r.d+r.n-2*r.X-1) ∨ 0 ≤ (-4*r.T+r.d-r.n+2*r.X-1) ∨ 0 ≤ (r.M-r.d-r.Y-3) ∨ 0 ≤ (-r.M+r.d+r.Y+1)))
  | 7, 5 => .boundary ((0 ≤ (2*r.T-r.X-1) ∨ 0 ≤ (-2*r.T+r.X-1) ∨ 0 ≤ (r.M-r.Y-3) ∨ 0 ≤ (-r.M+r.Y+1)))
  | 7, 6 => .boundary ((0 ≤ (2*r.T-r.d-r.n-r.X-1) ∨ 0 ≤ (-2*r.T+r.d+r.n+r.X-1) ∨ 0 ≤ (r.M+2*r.S+2*r.n-r.Y-3) ∨ 0 ≤ (-r.M-2*r.S-2*r.n+r.Y+1)))
  | 7, 7 => .boundary ((0 ≤ (4*r.T-r.d-3*r.n-2*r.X-1) ∨ 0 ≤ (-4*r.T+r.d+3*r.n+2*r.X-1) ∨ 0 ≤ (r.M+2*r.S+r.d+2*r.n-r.Y-3) ∨ 0 ≤ (-r.M-2*r.S-r.d-2*r.n+r.Y+1)))
  | 8, 0 => .line 4 (.sloped (-2*r.T+r.d-r.n+r.Y) (r.T) (r.M-r.d-r.X-1))
  | 8, 1 => .line 4 (.sloped (2*r.T+2*r.S-2*r.n-r.Y) (r.T) (-r.M-r.d-r.n+r.X+1))
  | 8, 2 => .line 4 (.flat (-r.M+r.X+1))
  | 8, 3 => .line 4 (.flat (r.M+r.T+r.n-r.X-1))
  | 8, 4 => .boundary ((0 ≤ (4*r.T-r.d+r.n-2*r.X-1) ∨ 0 ≤ (-4*r.T+r.d-r.n+2*r.X-1) ∨ 0 ≤ (r.M-r.d-r.Y-3) ∨ 0 ≤ (-r.M+r.d+r.Y+1)))
  | 8, 5 => .boundary ((0 ≤ (2*r.T-r.X-1) ∨ 0 ≤ (-2*r.T+r.X-1) ∨ 0 ≤ (r.M-r.Y-3) ∨ 0 ≤ (-r.M+r.Y+1)))
  | 8, 6 => .boundary ((0 ≤ (2*r.T-r.d-r.n-r.X-1) ∨ 0 ≤ (-2*r.T+r.d+r.n+r.X-1) ∨ 0 ≤ (r.M+2*r.S+2*r.n-r.Y-3) ∨ 0 ≤ (-r.M-2*r.S-2*r.n+r.Y+1)))
  | 8, 7 => .boundary ((0 ≤ (4*r.T-r.d-3*r.n-2*r.X-1) ∨ 0 ≤ (-4*r.T+r.d+3*r.n+2*r.X-1) ∨ 0 ≤ (r.M+2*r.S+r.d+2*r.n-r.Y-3) ∨ 0 ≤ (-r.M-2*r.S-r.d-2*r.n+r.Y+1)))
  | _, _ => .boundary True

def arity : ℕ → ℕ
  | 0 => 4
  | 1 => 4
  | 2 => 4
  | 3 => 4
  | 4 => 4
  | 5 => 4
  | 6 => 4
  | 7 => 8
  | 8 => 8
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
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid1 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 1 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid2 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 2 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid3 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 3 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid4 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 4 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid5 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 5 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid6 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 6 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid7 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 7 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid8 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 8 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem ok (r : Register) (h : Frame r) (i : Fin 9) (j : Fin 12) (k : Fin 10) :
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

private theorem positive (r : Register) (h : Frame r) (i : Fin 9) (hit : contains r i.val) : Pos r i.val := by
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

private abbrev Outside7 (r : Register) := Neg r 7 0 ∨ Neg r 7 1 ∨ Neg r 7 2 ∨ Neg r 7 3 ∨ Neg r 7 4 ∨ Neg r 7 5 ∨ Neg r 7 6 ∨ Neg r 7 7
private theorem outside7 {r : Register} (h : Frame r) (miss : ¬contains r 7) : Outside7 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 7 j.val := fun k =>
    Test.bounds _ false _ (ok r h 7 ⟨j.val,by have hh := j.isLt; change j.val < 8 at hh; omega⟩ k) hj
  change Fin 8 at j
  fin_cases j <;> unfold Outside7 <;> tauto

private abbrev Outside8 (r : Register) := Neg r 8 0 ∨ Neg r 8 1 ∨ Neg r 8 2 ∨ Neg r 8 3 ∨ Neg r 8 4 ∨ Neg r 8 5 ∨ Neg r 8 6 ∨ Neg r 8 7
private theorem outside8 {r : Register} (h : Frame r) (miss : ¬contains r 8) : Outside8 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 8 j.val := fun k =>
    Test.bounds _ false _ (ok r h 8 ⟨j.val,by have hh := j.isLt; change j.val < 8 at hh; omega⟩ k) hj
  change Fin 8 at j
  fin_cases j <;> unfold Outside8 <;> tauto

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [test,Test.bound,fact] at x; exact x))

private theorem fact0 {r : Register} (b0 : Frame r) :
    4 ≤ r.d := by
  normalize_fact b0.f0

private theorem fact1 {r : Register} (b0 : Frame r) :
    1 ≤ -r.M + 2 * r.T - r.d := by
  normalize_fact b0.f8

private theorem fact2 {r : Register} (b0 : Frame r) :
    3 ≤ r.M - 5 * r.d := by
  normalize_fact b0.f10

private theorem fact3 {r : Register} (b0 : Frame r) :
    r.M ≤ r.S := by
  normalize_fact b0.f11

private theorem fact4 {r : Register} (b0 : Frame r) :
    0 ≤ r.d - r.n + r.Y ∨ 2 ≤ -r.d + r.n - r.Y ∨ r.X ≤ r.T - r.d ∨ 0 ≤ -r.M - r.T + r.d + r.X := by
  normalize_fact b0.site2

private theorem fact5 {r : Register} (b0 : Neg r 2 0) :
    r.d - r.n + r.Y + 1 < -1 ∨ -r.S < r.M + r.T - r.d - r.X + r.T := by
  normalize_fact b0 4

private theorem fact6 {r : Register} (b0 : Neg r 2 0) :
    r.d - r.n + r.Y + 1 < 0 ∨ r.X < r.M + r.T - r.d := by
  normalize_fact b0 5

private theorem fact7 {r : Register} (b0 : Neg r 3 0) :
    r.d - r.n + r.Y < 0 := by
  normalize_fact b0 0

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    -4 < r.d - r.n + r.Y ∨ 4 * (r.M + 2 * r.T + 2 * r.S) + (-(2 * r.S) - 2 * r.d) ≤ 2 * r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 1

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    -3 < r.d - r.n + r.Y ∨ 3 * (r.M + 2 * r.T + 2 * r.S) + (-(2 * r.S) - 2 * r.d) ≤ 2 * r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 2

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    -2 < r.d - r.n + r.Y ∨ 2 * (r.M + 2 * r.T + 2 * r.S) + (-(2 * r.S) - 2 * r.d) ≤ 2 * r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    -1 < r.d - r.n + r.Y ∨ 2 * r.S + (-(2 * r.S) - 2 * r.d - 2 * r.X) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    r.Y ≤ r.M + 2 * r.T + 2 * r.S - 2 * r.n + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact14 {r : Register} (b0 : Pos r 0) :
    r.X ≤ r.M + 2 * r.T + r.S + r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact15 {r : Register} (b0 : Frame r) :
    r.d % 2 = 0 := by
  normalize_fact b0.f1

private theorem fact16 {r : Register} (b0 : Frame r) :
    1 ≤ r.n := by
  normalize_fact b0.f2

private theorem fact17 {r : Register} (b0 : Frame r) :
    r.n ≤ 1 := by
  normalize_fact b0.f3

private theorem fact18 {r : Register} (b0 : Frame r) :
    r.d + 1 ≤ r.f := by
  normalize_fact b0.f4

private theorem fact19 {r : Register} (b0 : Frame r) :
    0 ≤ r.d - r.f + 1 := by
  normalize_fact b0.f5

private theorem fact20 {r : Register} (b0 : Frame r) :
    1 ≤ r.g := by
  normalize_fact b0.f6

private theorem fact21 {r : Register} (b0 : Frame r) :
    r.g ≤ 1 := by
  normalize_fact b0.f7

private theorem fact22 {r : Register} (b0 : Frame r) :
    0 ≤ r.M - 2 * r.T + r.d + 1 := by
  normalize_fact b0.f9

private theorem fact23 {r : Register} (b0 : Frame r) :
    r.M % 2 = 1 := by
  normalize_fact b0.f12

private theorem fact24 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T + 2 * r.S ≤ 5 + r.Y + 2 * r.n := by
  normalize_fact b0 0

private theorem fact25 {r : Register} (b0 : Neg r 2 2) :
    -r.M - r.T + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact26 {r : Register} (b0 : Neg r 5 0) :
    r.d - r.n + r.Y < -1 ∨ r.X < r.T + (r.M - r.d) := by
  normalize_fact b0 4

private theorem fact27 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + r.Y + 2 * r.n := by
  normalize_fact b0 0

private theorem fact28 {r : Register} (b0 : Neg r 5 2) :
    r.X ≤ r.M + 4 := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Neg r 5 2) :
    r.X < r.M + 1 ∨ 2 * r.T < -r.Y := by
  normalize_fact b0 6

private theorem fact30 {r : Register} (b0 : Neg r 2 2) :
    -r.M - r.T + r.X < 1 ∨ 2 * r.T + 2 * r.S < -r.Y - 1 := by
  normalize_fact b0 6

private theorem fact31 {r : Register} (b0 : Neg r 5 3) :
    r.M + r.T + r.n ≤ 4 + r.X := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Neg r 5 3) :
    r.M + r.T + r.n - r.X < 1 ∨ 2 * r.T < r.d + r.n + r.Y + 1 := by
  normalize_fact b0 6

private theorem fact33 {r : Register} (b0 : Neg r 2 3) :
    r.M + 2 * r.T + r.S + r.n - r.X < 1 ∨ 2 * r.T + 2 * r.S < r.d + r.n + r.Y + 2 := by
  normalize_fact b0 6

private theorem fact34 {r : Register} (b0 : Pos r 0) :
    r.X < r.M + 2 * r.T + r.S + r.n ∨ r.d + r.n + r.Y + 2 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 5

private theorem fact35 {r : Register} (b0 : Neg r 1 0) :
    -r.M + r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : Neg r 1 0) :
    -r.M + r.d - r.n + r.Y < 0 ∨ r.X < -r.S - r.d := by
  normalize_fact b0 5

private theorem fact37 {r : Register} (b0 : Neg r 3 1) :
    r.M - 2 * r.n < r.Y := by
  normalize_fact b0 0

private theorem fact38 {r : Register} (b0 : Pos r 0) :
    -1 < r.S + r.X ∨ 2 * r.S + -r.Y + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact39 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 4 + r.Y + 2 * r.n := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Neg r 4 0) :
    -(2 * r.T) - 2 * r.S + r.d - r.n + r.Y + 2 < 0 := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Frame r) :
    0 ≤ -r.M - 2 * r.T - 2 * r.S + 2 * r.n + r.Y ∨ 2 ≤ r.M + 2 * r.T + 2 * r.S - 2 * r.n - r.Y ∨ 1 ≤ r.T + r.d + r.n - r.X ∨ 0 ≤ -r.M - r.T - r.d - r.n + r.X + 1 := by
  normalize_fact b0.site5

private theorem fact42 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S - 2 * r.n < r.Y ∨ 0 < r.S - r.d - r.n + r.X + 1 := by
  normalize_fact b0 5

private theorem fact43 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S - 2 * r.n - r.Y < 1 ∨ r.T + r.S < r.S - r.d - r.n + r.X + 1 := by
  normalize_fact b0 6

private theorem fact44 {r : Register} (b0 : Neg r 4 1) :
    r.M + 2 * r.T + 2 * r.S - 2 * r.n - r.Y < 2 := by
  normalize_fact b0 0

private theorem fact45 {r : Register} (b0 : Pos r 0) :
    r.Y < 1 + (r.M + 2 * r.T + 2 * r.S - 2 * r.n) ∨ 2 * r.S + (2 * r.S - 2 * r.d - 2 * r.n + 2 * r.X + 2) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    r.Y < r.M + 2 * r.T + 2 * r.S - 2 * r.n ∨ 2 * r.S - 2 * r.d - 2 * r.n + 2 * r.X + 2 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact47 {r : Register} (b0 : Pos r 0) :
    1 < r.M + 2 * r.T + 2 * r.S - 2 * r.n - r.Y ∨ 2 * r.S - 2 * r.d - 2 * r.n + 2 * r.X + 2 ≤ r.M + 2 * r.T + 2 * r.S := by
  normalize_fact b0 ⟨1,by decide⟩ 6

private theorem fact48 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.S + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact49 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S - 2 * r.n - r.Y < 2 ∨ 2 * (r.T + r.S) < r.S - r.d - r.n + r.X + 1 := by
  normalize_fact b0 7

private theorem fact50 {r : Register} (b0 : Neg r 4 2) :
    -(2 * r.T) + r.X + 1 < 0 := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Neg r 4 3) :
    r.M + 2 * r.T + r.S + r.n - r.X < 1 := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Frame r) :
    1 ≤ r.S + r.X ∨ 1 ≤ -r.S - r.X ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact b0.site1

private theorem fact53 {r : Register} (b0 : Neg r 1 2) :
    r.S + r.X < 0 ∨ r.Y < r.M := by
  normalize_fact b0 5

private theorem fact54 {r : Register} (b0 : Neg r 1 2) :
    r.S + r.X < 1 ∨ 2 * r.T + 2 * r.S < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact55 {r : Register} (b0 : Neg r 2 0) :
    r.d - r.n + r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact56 {r : Register} (b0 : Neg r 1 3) :
    r.T + r.n ≤ 4 + r.X := by
  normalize_fact b0 0

private theorem fact57 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T + 2 * r.S - 2 * r.n - r.Y - 1 < 1 ∨ r.T + r.S < -r.M - r.T - r.d - r.n + r.X + 1 := by
  normalize_fact b0 6

private theorem fact58 {r : Register} (b0 : Pos r 0) :
    r.X < 1 + (r.M + 2 * r.T + r.S + r.n) ∨ 2 * r.S + (r.d + r.n + r.Y + 2) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact59 {r : Register} (b0 : Neg r 6 0) :
    -r.M - 2 * r.S + r.d - r.n + r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact60 {r : Register} (b0 : Neg r 6 1) :
    r.M + 2 * r.T + 2 * r.S - 2 * r.n - r.Y < 1 ∨ 0 < -r.T - r.d - r.n + r.X + 1 := by
  normalize_fact b0 5

private theorem fact61 {r : Register} (b0 : Neg r 1 3) :
    r.T + r.n - r.X < 2 ∨ 2 * (2 * r.T + 2 * r.S) < -r.M + r.d + r.n + r.Y + 1 := by
  normalize_fact b0 7

private theorem fact62 {r : Register} (b0 : Neg r 6 2) :
    r.X ≤ r.T + 4 := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Neg r 6 2) :
    r.X < r.T ∨ 1 < r.M + 2 * r.S - r.Y := by
  normalize_fact b0 5

private theorem fact64 {r : Register} (b0 : Neg r 6 3) :
    2 * r.T + r.n ≤ 4 + r.X := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Neg r 6 3) :
    2 * r.T + r.n - r.X < 2 ∨ 2 * (2 * r.T) < -r.M - 2 * r.S + r.d + r.n + r.Y + 2 := by
  normalize_fact b0 7

private theorem fact66 {r : Register} (b0 : Pos r 0) :
    r.Y < 2 + (r.M + 2 * r.T + 2 * r.S - 2 * r.n) ∨ 2 * r.S - 2 * r.d - 2 * r.n + 2 * r.X + 2 ≤ -(2 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact67 {r : Register} (b0 : Neg r 1 3) :
    r.T + r.n - r.X < 1 ∨ 2 * r.T + 2 * r.S < -r.M + r.d + r.n + r.Y + 1 := by
  normalize_fact b0 6

private theorem fact68 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T + 2 * r.S - 2 * r.n - r.Y < 1 ∨ 0 < -r.M - r.T - r.d - r.n + r.X + 1 := by
  normalize_fact b0 5

private theorem fact69 {r : Register} (b0 : Neg r 6 1) :
    r.M + 2 * r.T + 2 * r.S - 2 * r.n - r.Y - 1 < 1 ∨ r.T < -r.T - r.d - r.n + r.X + 1 := by
  normalize_fact b0 6

private theorem fact70 {r : Register} (b0 : Pos r 0) :
    r.Y < 4 + (r.M + 2 * r.T + 2 * r.S - 2 * r.n) ∨ 2 * r.S - 2 * r.d - 2 * r.n + 2 * r.X + 2 ≤ -(4 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 1

private theorem fact71 {r : Register} (b0 : Pos r 0) :
    r.Y < 3 + (r.M + 2 * r.T + 2 * r.S - 2 * r.n) ∨ 2 * r.S - 2 * r.d - 2 * r.n + 2 * r.X + 2 ≤ -(3 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 2

private theorem fact72 {r : Register} (b0 : Neg r 7 0) :
    -r.M + r.d - r.n + r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact73 {r : Register} (b0 : Neg r 7 0) :
    -r.M + r.d - r.n + r.Y + 1 < 0 ∨ r.X < r.T - r.d := by
  normalize_fact b0 5

private theorem fact74 {r : Register} (b0 : Neg r 2 2) :
    -r.M - r.T + r.X < 0 ∨ 1 < -r.Y := by
  normalize_fact b0 5

private theorem fact75 {r : Register} (b0 : Neg r 6 0) :
    -r.M - 2 * r.S + r.d - r.n + r.Y + 1 < 0 ∨ r.X < r.T - r.d := by
  normalize_fact b0 5

private theorem fact76 {r : Register} (b0 : Neg r 7 1) :
    r.M + 2 * r.S ≤ 5 + r.Y + 2 * r.n := by
  normalize_fact b0 0

private theorem fact77 {r : Register} (b0 : Neg r 7 1) :
    r.M + 2 * r.S - 2 * r.n - r.Y - 1 < 2 ∨ 2 * r.T < -r.T - r.d - r.n + r.X := by
  normalize_fact b0 7

private theorem fact78 {r : Register} (b0 : Neg r 6 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 5 + r.Y + 2 * r.n := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Neg r 6 2) :
    r.X < r.T + 1 ∨ 2 * r.T < r.M + 2 * r.S - r.Y - 1 := by
  normalize_fact b0 6

private theorem fact80 {r : Register} (b0 : Neg r 7 1) :
    r.M + 2 * r.S - 2 * r.n - r.Y < 1 ∨ 0 < -r.T - r.d - r.n + r.X := by
  normalize_fact b0 5

private theorem fact81 {r : Register} (b0 : Neg r 8 0) :
    -(2 * r.T) + r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact82 {r : Register} (b0 : Neg r 8 1) :
    2 * r.T + 2 * r.S ≤ 4 + r.Y + 2 * r.n := by
  normalize_fact b0 0

private theorem fact83 {r : Register} (b0 : Neg r 8 1) :
    2 * r.T + 2 * r.S - 2 * r.n - r.Y < 1 ∨ r.T < -r.M - r.d - r.n + r.X + 1 := by
  normalize_fact b0 6

private theorem fact84 {r : Register} (b0 : Neg r 8 2) :
    -r.M + r.X + 1 < 0 := by
  normalize_fact b0 0

private theorem fact85 {r : Register} (b0 : Neg r 8 3) :
    r.M + r.T + r.n - r.X < 1 := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Neg r 8 4) :
    4 * r.T - r.d + r.n - 2 * r.X < 1 ∧ -(4 * r.T) + r.d - r.n + 2 * r.X < 1 ∧ r.M - r.d - r.Y < 3 ∧ -r.M + r.d + r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact87 {r : Register} (b0 : Neg r 8 4) :
    4 * r.T - r.d + r.n - 2 * r.X < 1 ∧ -(4 * r.T) + r.d - r.n + 2 * r.X < 1 ∧ r.M - r.d - r.Y < 3 ∧ -r.M + r.d + r.Y + 1 < 0 := by
  normalize_fact b0 1

private theorem fact88 {r : Register} (b0 : Neg r 8 5) :
    2 * r.T - r.X < 1 ∧ r.X < 2 * r.T + 1 ∧ r.M - r.Y < 3 ∧ -r.M + r.Y + 1 < 0 := by
  normalize_fact b0 3

private theorem fact89 {r : Register} (b0 : Neg r 8 6) :
    2 * r.T - r.d - r.n - r.X < 1 ∧ -(2 * r.T) + r.d + r.n + r.X < 1 ∧ r.M + 2 * r.S + 2 * r.n - r.Y < 3 ∧ -r.M - 2 * r.S - 2 * r.n + r.Y + 1 < 0 := by
  normalize_fact b0 1

private theorem fact90 {r : Register} (b0 : Neg r 8 7) :
    4 * r.T - r.d - 3 * r.n - 2 * r.X < 1 ∧ -(4 * r.T) + r.d + 3 * r.n + 2 * r.X < 1 ∧ r.M + 2 * r.S + r.d + 2 * r.n - r.Y < 3 ∧ -r.M - 2 * r.S - r.d - 2 * r.n + r.Y + 1 < 0 := by
  normalize_fact b0 1

private theorem fact91 {r : Register} (b0 : Neg r 7 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact92 {r : Register} (b0 : Neg r 5 0) :
    r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact93 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - 2 * r.n - r.Y < 1 ∨ r.T < -r.M - r.d - r.n + r.X + 1 := by
  normalize_fact b0 6

private theorem fact94 {r : Register} (b0 : Neg r 7 3) :
    2 * r.T + r.n < r.X := by
  normalize_fact b0 0

private theorem fact95 {r : Register} (b0 : Neg r 8 0) :
    -(2 * r.T) + r.d - r.n + r.Y < 0 ∨ 1 < r.M - r.d - r.X := by
  normalize_fact b0 5

private theorem fact96 {r : Register} (b0 : Neg r 5 3) :
    r.M + r.T + r.n - r.X < 2 ∨ 2 * (2 * r.T) < r.d + r.n + r.Y + 1 := by
  normalize_fact b0 7

private theorem fact97 {r : Register} (b0 : Neg r 8 0) :
    -(2 * r.T) + r.d - r.n + r.Y < -1 ∨ 1 < r.T + (r.M - r.d - r.X) := by
  normalize_fact b0 4

private theorem fact98 {r : Register} (b0 : Neg r 8 4) :
    4 * r.T - r.d + r.n - 2 * r.X < 1 ∧ -(4 * r.T) + r.d - r.n + 2 * r.X < 1 ∧ r.M - r.d - r.Y < 3 ∧ -r.M + r.d + r.Y + 1 < 0 := by
  normalize_fact b0 3

private theorem fact99 {r : Register} (b0 : Neg r 8 5) :
    2 * r.T - r.X < 1 ∧ r.X < 2 * r.T + 1 ∧ r.M - r.Y < 3 ∧ -r.M + r.Y + 1 < 0 := by
  normalize_fact b0 1

private theorem fact100 {r : Register} (b0 : Neg r 7 4) :
    4 * r.T - r.d + r.n - 2 * r.X < 1 ∧ -(4 * r.T) + r.d - r.n + 2 * r.X < 1 ∧ r.M - r.d - r.Y < 3 ∧ -r.M + r.d + r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Neg r 7 4) :
    4 * r.T - r.d + r.n - 2 * r.X < 1 ∧ -(4 * r.T) + r.d - r.n + 2 * r.X < 1 ∧ r.M - r.d - r.Y < 3 ∧ -r.M + r.d + r.Y + 1 < 0 := by
  normalize_fact b0 1

private theorem fact102 {r : Register} (b0 : Neg r 7 5) :
    2 * r.T - r.X < 1 ∧ r.X < 2 * r.T + 1 ∧ r.M - r.Y < 3 ∧ -r.M + r.Y + 1 < 0 := by
  normalize_fact b0 3

private theorem fact103 {r : Register} (b0 : Neg r 7 6) :
    2 * r.T - r.d - r.n - r.X < 1 ∧ -(2 * r.T) + r.d + r.n + r.X < 1 ∧ r.M + 2 * r.S + 2 * r.n - r.Y < 3 ∧ -r.M - 2 * r.S - 2 * r.n + r.Y + 1 < 0 := by
  normalize_fact b0 2

private theorem fact104 {r : Register} (b0 : Neg r 7 7) :
    4 * r.T - r.d - 3 * r.n - 2 * r.X < 1 ∧ -(4 * r.T) + r.d + 3 * r.n + 2 * r.X < 1 ∧ r.M + 2 * r.S + r.d + 2 * r.n - r.Y < 3 ∧ -r.M - 2 * r.S - r.d - 2 * r.n + r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact105 {r : Register} (b0 : Neg r 7 7) :
    4 * r.T - r.d - 3 * r.n - 2 * r.X < 1 ∧ -(4 * r.T) + r.d + 3 * r.n + 2 * r.X < 1 ∧ r.M + 2 * r.S + r.d + 2 * r.n - r.Y < 3 ∧ -r.M - 2 * r.S - r.d - 2 * r.n + r.Y + 1 < 0 := by
  normalize_fact b0 1

private theorem fact106 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - 2 * r.n < r.Y ∨ 0 < -r.M - r.d - r.n + r.X + 1 := by
  normalize_fact b0 5

private theorem fact107 {r : Register} (b0 : Neg r 7 1) :
    r.M + 2 * r.S - 2 * r.n - r.Y - 1 < 1 ∨ r.T < -r.T - r.d - r.n + r.X := by
  normalize_fact b0 6

private theorem fact108 {r : Register} (b0 : Neg r 7 4) :
    4 * r.T - r.d + r.n - 2 * r.X < 1 ∧ -(4 * r.T) + r.d - r.n + 2 * r.X < 1 ∧ r.M - r.d - r.Y < 3 ∧ -r.M + r.d + r.Y + 1 < 0 := by
  normalize_fact b0 3

private theorem fact109 {r : Register} (b0 : Neg r 7 5) :
    2 * r.T - r.X < 1 ∧ r.X < 2 * r.T + 1 ∧ r.M - r.Y < 3 ∧ -r.M + r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact110 {r : Register} (b0 : Neg r 7 6) :
    2 * r.T - r.d - r.n - r.X < 1 ∧ -(2 * r.T) + r.d + r.n + r.X < 1 ∧ r.M + 2 * r.S + 2 * r.n - r.Y < 3 ∧ -r.M - 2 * r.S - 2 * r.n + r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact111 {r : Register} (b0 : Neg r 7 6) :
    2 * r.T - r.d - r.n - r.X < 1 ∧ -(2 * r.T) + r.d + r.n + r.X < 1 ∧ r.M + 2 * r.S + 2 * r.n - r.Y < 3 ∧ -r.M - 2 * r.S - 2 * r.n + r.Y + 1 < 0 := by
  normalize_fact b0 3

private theorem fact112 {r : Register} (b0 : Neg r 7 6) :
    2 * r.T - r.d - r.n - r.X < 1 ∧ -(2 * r.T) + r.d + r.n + r.X < 1 ∧ r.M + 2 * r.S + 2 * r.n - r.Y < 3 ∧ -r.M - 2 * r.S - 2 * r.n + r.Y + 1 < 0 := by
  normalize_fact b0 1

private theorem fact113 {r : Register} (b0 : Neg r 5 2) :
    r.X + 3 < r.M ∨ r.Y < 3 * (2 * r.T) := by
  normalize_fact b0 2

private theorem fact114 {r : Register} (b0 : Neg r 5 2) :
    r.X + 2 < r.M ∨ r.Y < 2 * (2 * r.T) := by
  normalize_fact b0 3

private theorem fact115 {r : Register} (b0 : Frame r) :
    0 ≤ -r.M - 2 * r.T - r.S - r.n + r.X ∨ 2 ≤ r.M + 2 * r.T + r.S + r.n - r.X ∨ 2 ≤ 2 * r.T + 2 * r.S - r.d - r.n - r.Y ∨ 0 ≤ -r.M - 2 * r.T - 2 * r.S + r.d + r.n + r.Y + 2 := by
  normalize_fact b0.site3

private theorem fact116 {r : Register} (b0 : Neg r 2 3) :
    r.M + 2 * r.T + r.S + r.n - r.X < 2 ∨ 2 * (2 * r.T + 2 * r.S) < r.d + r.n + r.Y + 2 := by
  normalize_fact b0 7

private theorem fact117 {r : Register} (b0 : Neg r 2 3) :
    r.M + 2 * r.T + r.S + r.n ≤ 4 + r.X := by
  normalize_fact b0 0

private theorem fact118 {r : Register} (b0 : Neg r 3 2) :
    r.S + r.X < 0 := by
  normalize_fact b0 0

private theorem fact119 {r : Register} (b0 : Neg r 2 0) :
    r.d - r.n + r.Y < 0 ∨ r.T + r.S < r.M + r.T - r.d - r.X := by
  normalize_fact b0 6

private theorem fact120 {r : Register} (b0 : Neg r 3 3) :
    r.M + r.n < r.X := by
  normalize_fact b0 0

private theorem fact121 {r : Register} (b0 : Neg r 6 0) :
    -r.M - 2 * r.S + r.d - r.n + r.Y + 1 < -1 ∨ r.X < r.T + (r.T - r.d) := by
  normalize_fact b0 4

private theorem fact122 {r : Register} (b0 : Neg r 5 0) :
    r.d - r.n + r.Y < 0 ∨ r.X < r.M - r.d := by
  normalize_fact b0 5

private theorem fact123 {r : Register} (b0 : Neg r 8 5) :
    2 * r.T - r.X < 1 ∧ r.X < 2 * r.T + 1 ∧ r.M - r.Y < 3 ∧ -r.M + r.Y + 1 < 0 := by
  normalize_fact b0 2

private theorem fact124 {r : Register} (b0 : Neg r 8 5) :
    2 * r.T - r.X < 1 ∧ r.X < 2 * r.T + 1 ∧ r.M - r.Y < 3 ∧ -r.M + r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact125 {r : Register} (b0 : Neg r 8 6) :
    2 * r.T - r.d - r.n - r.X < 1 ∧ -(2 * r.T) + r.d + r.n + r.X < 1 ∧ r.M + 2 * r.S + 2 * r.n - r.Y < 3 ∧ -r.M - 2 * r.S - 2 * r.n + r.Y + 1 < 0 := by
  normalize_fact b0 2

private theorem fact126 {r : Register} (b0 : Neg r 8 7) :
    4 * r.T - r.d - 3 * r.n - 2 * r.X < 1 ∧ -(4 * r.T) + r.d + 3 * r.n + 2 * r.X < 1 ∧ r.M + 2 * r.S + r.d + 2 * r.n - r.Y < 3 ∧ -r.M - 2 * r.S - r.d - 2 * r.n + r.Y + 1 < 0 := by
  normalize_fact b0 2

private theorem fact127 {r : Register} (b0 : Neg r 6 0) :
    -r.M - 2 * r.S + r.d - r.n + r.Y + 1 < -4 ∨ r.X < 4 * r.T + (r.T - r.d) := by
  normalize_fact b0 1

private theorem fact128 {r : Register} (b0 : Neg r 6 3) :
    2 * r.T + r.n - r.X < -2 ∨ -(2 * (2 * r.T)) < -r.M - 2 * r.S + r.d + r.n + r.Y + 2 := by
  normalize_fact b0 3

private theorem fact129 {r : Register} (b0 : Pos r 0) :
    r.X < 2 + (r.M + 2 * r.T + r.S + r.n) ∨ r.d + r.n + r.Y + 2 ≤ -(2 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨3,by decide⟩ 3

private theorem fact130 {r : Register} (b0 : Neg r 6 3) :
    2 * r.T + r.n - r.X < -1 ∨ -(2 * r.T) < -r.M - 2 * r.S + r.d + r.n + r.Y + 2 := by
  normalize_fact b0 4

private theorem fact131 {r : Register} (b0 : Neg r 6 3) :
    2 * r.T + r.n - r.X < -4 ∨ -(4 * (2 * r.T)) < -r.M - 2 * r.S + r.d + r.n + r.Y + 2 := by
  normalize_fact b0 1

private theorem fact132 {r : Register} (b0 : Neg r 6 3) :
    2 * r.T + r.n - r.X < 1 ∨ 2 * r.T < -r.M - 2 * r.S + r.d + r.n + r.Y + 2 := by
  normalize_fact b0 6

private theorem fact133 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact134 {r : Register} (b0 : Pos r 1) :
    -4 ≤ -r.M + r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact135 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 4 + r.Y + 2 * r.n := by
  normalize_fact b0 0

private theorem fact136 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S - 2 * r.n < r.Y ∨ 0 < 2 * r.S - 2 * r.d - 2 * r.n + 2 * r.X + 2 := by
  normalize_fact b0 5

private theorem fact137 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S - 2 * r.n - r.Y < 1 ∨ r.M + 2 * r.T + 2 * r.S < 2 * r.S - 2 * r.d - 2 * r.n + 2 * r.X + 2 := by
  normalize_fact b0 6

private theorem fact138 {r : Register} (b0 : Pos r 1) :
    r.Y ≤ r.M + 2 * r.T + 2 * r.S - 2 * r.n + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact139 {r : Register} (b0 : Pos r 1) :
    r.Y < 3 + (r.M + 2 * r.T + 2 * r.S - 2 * r.n) ∨ r.S - r.d - r.n + r.X + 1 ≤ -(3 * (r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 2

private theorem fact140 {r : Register} (b0 : Pos r 1) :
    r.Y < 2 + (r.M + 2 * r.T + 2 * r.S - 2 * r.n) ∨ r.S - r.d - r.n + r.X + 1 ≤ -(2 * (r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact141 {r : Register} (b0 : Pos r 1) :
    r.Y < 1 + (r.M + 2 * r.T + 2 * r.S - 2 * r.n) ∨ r.S - r.d - r.n + r.X + 1 + r.T ≤ -r.S := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact142 {r : Register} (b0 : Pos r 1) :
    r.Y < r.M + 2 * r.T + 2 * r.S - 2 * r.n ∨ r.S - r.d - r.n + r.X + 1 ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact143 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.S + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact144 {r : Register} (b0 : Pos r 1) :
    r.X < r.T + r.n ∨ -r.M + r.d + r.n + r.Y + 1 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 5

private theorem fact145 {r : Register} (b0 : Neg r 0 2) :
    r.S + r.X < 0 ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact146 {r : Register} (b0 : Pos r 1) :
    -1 < r.S + r.X ∨ r.M - r.Y + 2 * r.T ≤ -(2 * r.S) := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact147 {r : Register} (b0 : Neg r 0 3) :
    r.M + 2 * r.T + r.S + r.n ≤ 4 + r.X := by
  normalize_fact b0 0

private theorem fact148 {r : Register} (b0 : Pos r 1) :
    r.X ≤ r.T + r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact149 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y < -2 ∨ 2 * r.X < 2 * (r.M + 2 * r.T + 2 * r.S) + (-(2 * r.S) - 2 * r.d) := by
  normalize_fact b0 3

private theorem fact150 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y < -1 ∨ -(2 * r.T) < 2 * r.S + (-(2 * r.S) - 2 * r.d - 2 * r.X) + r.M := by
  normalize_fact b0 4

private theorem fact151 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact152 {r : Register} (b0 : Pos r 2) :
    -4 < r.d - r.n + r.Y + 1 ∨ 4 * (r.T + r.S) + (r.M + r.T - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 1

private theorem fact153 {r : Register} (b0 : Pos r 2) :
    -3 < r.d - r.n + r.Y + 1 ∨ 3 * (r.T + r.S) + (r.M + r.T - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 2

private theorem fact154 {r : Register} (b0 : Pos r 2) :
    -2 < r.d - r.n + r.Y + 1 ∨ 2 * (r.T + r.S) + (r.M + r.T - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact155 {r : Register} (b0 : Pos r 2) :
    -1 < r.d - r.n + r.Y + 1 ∨ r.M + r.T - r.d - r.X + r.T ≤ -r.S := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact156 {r : Register} (b0 : Pos r 2) :
    1 ≤ 2 * r.T + 2 * r.S - 2 * r.n - r.Y + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact157 {r : Register} (b0 : Pos r 2) :
    -1 < -r.M - r.T + r.X ∨ -r.Y - 1 + 2 * r.T ≤ -(2 * r.S) := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact158 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.M + 2 * r.T + r.S + r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact159 {r : Register} (b0 : Neg r 0 2) :
    r.S + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact160 {r : Register} (b0 : Pos r 2) :
    -4 ≤ -r.M - r.T + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact161 {r : Register} (b0 : Neg r 0 3) :
    r.M + 2 * r.T + r.S + r.n - r.X < 1 ∨ r.M + 2 * r.T + 2 * r.S < r.d + r.n + r.Y + 2 := by
  normalize_fact b0 6

private theorem fact162 {r : Register} (b0 : Pos r 2) :
    r.X < r.M + 2 * r.T + r.S + r.n ∨ r.d + r.n + r.Y + 2 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 5

private theorem fact163 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y < 0 ∨ 2 * r.X < -(2 * r.S) - 2 * r.d := by
  normalize_fact b0 5

private theorem fact164 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact165 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.S + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact166 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M - 2 * r.n := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact167 {r : Register} (b0 : Frame r) :
    1 ≤ r.S + r.X ∨ 1 ≤ -r.S - r.X ∨ r.Y ≤ -r.M ∨ 0 ≤ r.Y := by
  normalize_fact b0.site0

private theorem fact168 {r : Register} (b0 : Neg r 0 2) :
    r.S + r.X < 1 ∨ r.M + 2 * r.T + 2 * r.S < -r.Y := by
  normalize_fact b0 6

private theorem fact169 {r : Register} (b0 : Pos r 3) :
    r.X ≤ r.M + r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact170 {r : Register} (b0 : Pos r 4) :
    0 ≤ -(2 * r.T) - 2 * r.S + r.d - r.n + r.Y + 2 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact171 {r : Register} (b0 : Pos r 4) :
    2 ≤ r.M + 2 * r.T + 2 * r.S - 2 * r.n - r.Y := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact172 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S - 2 * r.n - r.Y < 2 ∨ 2 * (r.M + 2 * r.T + 2 * r.S) < 2 * r.S - 2 * r.d - 2 * r.n + 2 * r.X + 2 := by
  normalize_fact b0 7

private theorem fact173 {r : Register} (b0 : Pos r 4) :
    1 ≤ r.M + 2 * r.T + r.S + r.n - r.X := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact174 {r : Register} (b0 : Pos r 4) :
    0 ≤ -(2 * r.T) + r.X + 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact175 {r : Register} (b0 : Frame r) :
    0 ≤ -r.M - 2 * r.T - r.S - r.n + r.X ∨ 2 ≤ r.M + 2 * r.T + r.S + r.n - r.X ∨ 2 ≤ r.M + 2 * r.T + 2 * r.S - r.d - r.n - r.Y ∨ 0 ≤ -(2 * r.M) - 2 * r.T - 2 * r.S + r.d + r.n + r.Y + 2 := by
  normalize_fact b0.site4

private theorem fact176 {r : Register} (b0 : Neg r 0 3) :
    r.M + 2 * r.T + r.S + r.n - r.X < 2 ∨ 2 * (r.M + 2 * r.T + 2 * r.S) < r.d + r.n + r.Y + 2 := by
  normalize_fact b0 7

private theorem fact177 {r : Register} (b0 : Pos r 5) :
    -2 < r.d - r.n + r.Y ∨ 2 * r.T + (r.M - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact178 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ 2 * r.T - 2 * r.n + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact179 {r : Register} (b0 : Pos r 5) :
    r.M < r.X + 1 ∨ 2 * r.T ≤ r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact180 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.M + r.T + r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact181 {r : Register} (b0 : Pos r 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact182 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact183 {r : Register} (b0 : Pos r 6) :
    -4 ≤ -r.M - 2 * r.S + r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact184 {r : Register} (b0 : Pos r 6) :
    r.Y < r.M + 2 * r.T + 2 * r.S - 2 * r.n ∨ -r.T - r.d - r.n + r.X + 1 ≤ -r.T := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact185 {r : Register} (b0 : Pos r 6) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact186 {r : Register} (b0 : Pos r 6) :
    1 < 2 * r.T + r.n - r.X ∨ -r.M - 2 * r.S + r.d + r.n + r.Y + 2 ≤ 2 * r.T := by
  normalize_fact b0 ⟨3,by decide⟩ 6

private theorem fact187 {r : Register} (b0 : Pos r 6) :
    1 ≤ r.M + 2 * r.T + 2 * r.S - 2 * r.n - r.Y + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact188 {r : Register} (b0 : Pos r 6) :
    r.X ≤ 2 * r.T + r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact189 {r : Register} (b0 : Pos r 7) :
    -4 ≤ -r.M + r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact190 {r : Register} (b0 : Pos r 7) :
    1 ≤ r.M + 2 * r.S - 2 * r.n - r.Y + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact191 {r : Register} (b0 : Pos r 7) :
    r.T ≤ r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact192 {r : Register} (b0 : Pos r 7) :
    r.X ≤ 2 * r.T + r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact193 {r : Register} (b0 : Pos r 8) :
    -4 ≤ -(2 * r.T) + r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact194 {r : Register} (b0 : Pos r 8) :
    r.Y ≤ 2 * r.T + 2 * r.S - 2 * r.n + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact195 {r : Register} (b0 : Pos r 8) :
    0 ≤ -r.M + r.X + 1 := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact196 {r : Register} (b0 : Pos r 8) :
    1 ≤ r.M + r.T + r.n - r.X := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem cell0 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n_2_0; have f6 := fact6 n_2_0; have f7 := fact7 n_3_0; have f8 := fact8 p
  have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p; have f12 := fact12 p
  have f13 := fact13 p; have f14 := fact14 p; have f15 := fact15 h; have f16 := fact16 h
  have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h; have f20 := fact20 h
  have f21 := fact21 h; have f22 := fact22 h; have f23 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell1 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_0 : Neg r 3 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact24 n_2_1; have f6 := fact7 n_3_0; have f7 := fact15 h
  have f8 := fact16 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact22 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell2 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_0 : Neg r 3 0) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact25 n_2_2; have f6 := fact7 n_3_0; have f7 := fact26 n_5_0; have f8 := fact11 p
  have f9 := fact12 p; have f10 := fact15 h; have f11 := fact16 h; have f12 := fact17 h
  have f13 := fact18 h; have f14 := fact19 h; have f15 := fact20 h; have f16 := fact21 h
  have f17 := fact22 h; have f18 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell3 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_5_1 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact7 n_3_0; have f5 := fact27 n_5_1; have f6 := fact15 h; have f7 := fact16 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact22 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell4 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact7 n_3_0; have f7 := fact28 n_5_2
  have f8 := fact29 n_5_2; have f9 := fact11 p; have f10 := fact12 p; have f11 := fact15 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h; have f15 := fact20 h
  have f16 := fact21 h; have f17 := fact22 h; have f18 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell5 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_0 : Neg r 3 0) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact25 n_2_2; have f6 := fact30 n_2_2; have f7 := fact7 n_3_0
  have f8 := fact31 n_5_3; have f9 := fact32 n_5_3; have f10 := fact11 p; have f11 := fact13 p
  have f12 := fact15 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact20 h; have f17 := fact21 h; have f18 := fact22 h; have f19 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell6 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact33 n_2_3; have f6 := fact7 n_3_0; have f7 := fact8 p
  have f8 := fact9 p; have f9 := fact10 p; have f10 := fact13 p; have f11 := fact14 p
  have f12 := fact34 p; have f13 := fact15 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h; have f18 := fact21 h; have f19 := fact22 h
  have f20 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell7 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_1 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact35 n_1_0; have f6 := fact36 n_1_0; have f7 := fact37 n_3_1
  have f8 := fact13 p; have f9 := fact38 p; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact18 h; have f13 := fact19 h; have f14 := fact20 h; have f15 := fact21 h
  have f16 := fact22 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell8 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_0 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact39 n_1_1
  have f4 := fact40 n_4_0; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact22 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell9 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact41 h; have f5 := fact42 n_1_1; have f6 := fact43 n_1_1; have f7 := fact44 n_4_1
  have f8 := fact8 p; have f9 := fact13 p; have f10 := fact45 p; have f11 := fact46 p
  have f12 := fact47 p; have f13 := fact48 p; have f14 := fact15 h; have f15 := fact16 h
  have f16 := fact17 h; have f17 := fact18 h; have f18 := fact19 h; have f19 := fact20 h
  have f20 := fact21 h; have f21 := fact22 h; have f22 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell10 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact41 h; have f7 := fact42 n_1_1
  have f8 := fact43 n_1_1; have f9 := fact49 n_1_1; have f10 := fact50 n_4_2; have f11 := fact8 p
  have f12 := fact13 p; have f13 := fact45 p; have f14 := fact46 p; have f15 := fact48 p
  have f16 := fact14 p; have f17 := fact15 h; have f18 := fact17 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact20 h; have f22 := fact21 h; have f23 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell11 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact37 n_3_1; have f3 := fact51 n_4_3
  have f4 := fact8 p; have f5 := fact34 p; have f6 := fact15 h; have f7 := fact16 h
  have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact1 h; have f14 := fact22 h; have f15 := fact3 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell12 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact52 h; have f6 := fact53 n_1_2; have f7 := fact54 n_1_2
  have f8 := fact37 n_3_1; have f9 := fact8 p; have f10 := fact13 p; have f11 := fact45 p
  have f12 := fact48 p; have f13 := fact38 p; have f14 := fact15 h; have f15 := fact17 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h; have f19 := fact21 h
  have f20 := fact22 h; have f21 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell13 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact55 n_2_0
  have f4 := fact37 n_3_1; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact22 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell14 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact56 n_1_3
  have f4 := fact24 n_2_1; have f5 := fact57 n_2_1; have f6 := fact37 n_3_1; have f7 := fact40 n_4_0
  have f8 := fact8 p; have f9 := fact48 p; have f10 := fact14 p; have f11 := fact58 p
  have f12 := fact34 p; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h; have f18 := fact21 h; have f19 := fact1 h
  have f20 := fact22 h; have f21 := fact3 h; have f22 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell15 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_6_0 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact44 n_4_1; have f5 := fact59 n_6_0; have f6 := fact15 h; have f7 := fact16 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact22 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell16 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_1 : Neg r 4 1) (n_6_1 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact41 h; have f5 := fact56 n_1_3; have f6 := fact44 n_4_1; have f7 := fact60 n_6_1
  have f8 := fact46 p; have f9 := fact47 p; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h; have f15 := fact20 h
  have f16 := fact21 h; have f17 := fact22 h; have f18 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell17 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (n_6_2 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact56 n_1_3; have f6 := fact61 n_1_3; have f7 := fact37 n_3_1
  have f8 := fact44 n_4_1; have f9 := fact62 n_6_2; have f10 := fact63 n_6_2; have f11 := fact46 p
  have f12 := fact15 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact20 h; have f17 := fact21 h; have f18 := fact22 h; have f19 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell18 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact23 h; have f7 := fact41 h
  have f8 := fact56 n_1_3; have f9 := fact37 n_3_1; have f10 := fact44 n_4_1
  have f11 := fact64 n_6_3; have f12 := fact65 n_6_3; have f13 := fact8 p; have f14 := fact13 p
  have f15 := fact66 p; have f16 := fact45 p; have f17 := fact46 p; have f18 := fact47 p
  have f19 := fact48 p; have f20 := fact15 h; have f21 := fact17 h; have f22 := fact18 h
  have f23 := fact19 h; have f24 := fact20 h; have f25 := fact21 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell19 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_1 : Neg r 2 1) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact67 n_1_3; have f5 := fact24 n_2_1; have f6 := fact68 n_2_1; have f7 := fact50 n_4_2
  have f8 := fact59 n_6_0; have f9 := fact13 p; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact18 h; have f13 := fact19 h; have f14 := fact20 h; have f15 := fact21 h
  have f16 := fact22 h; have f17 := fact3 h; have f18 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell20 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_6_1 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact22 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact41 h; have f6 := fact56 n_1_3; have f7 := fact61 n_1_3
  have f8 := fact37 n_3_1; have f9 := fact50 n_4_2; have f10 := fact60 n_6_1
  have f11 := fact69 n_6_1; have f12 := fact46 p; have f13 := fact48 p; have f14 := fact15 h
  have f15 := fact17 h; have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  have f19 := fact21 h; have f20 := fact1 h; have f21 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell21 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact1 h
  have f4 := fact22 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact56 n_1_3
  have f8 := fact61 n_1_3; have f9 := fact68 n_2_1; have f10 := fact37 n_3_1
  have f11 := fact50 n_4_2; have f12 := fact63 n_6_2; have f13 := fact46 p; have f14 := fact48 p
  have f15 := fact15 h; have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  have f19 := fact21 h; have f20 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell22 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_1 : Neg r 2 1) (n_4_2 : Neg r 4 2) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact56 n_1_3; have f7 := fact68 n_2_1
  have f8 := fact50 n_4_2; have f9 := fact65 n_6_3; have f10 := fact46 p; have f11 := fact48 p
  have f12 := fact15 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact20 h; have f17 := fact21 h; have f18 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell23 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact1 h
  have f4 := fact22 h; have f5 := fact2 h; have f6 := fact23 h; have f7 := fact24 n_2_1
  have f8 := fact37 n_3_1; have f9 := fact51 n_4_3; have f10 := fact8 p; have f11 := fact13 p
  have f12 := fact70 p; have f13 := fact71 p; have f14 := fact66 p; have f15 := fact45 p
  have f16 := fact46 p; have f17 := fact47 p; have f18 := fact34 p; have f19 := fact15 h
  have f20 := fact18 h; have f21 := fact19 h; have f22 := fact20 h; have f23 := fact21 h
  have f24 := fact3 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell24 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact67 n_1_3
  have f4 := fact37 n_3_1; have f5 := fact40 n_4_0; have f6 := fact72 n_7_0; have f7 := fact73 n_7_0
  have f8 := fact13 p; have f9 := fact15 h; have f10 := fact16 h; have f11 := fact18 h
  have f12 := fact19 h; have f13 := fact20 h; have f14 := fact21 h; have f15 := fact1 h
  have f16 := fact22 h; have f17 := fact3 h; have f18 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell25 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_6_0 : Neg r 6 0) (n_7_1 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact1 h
  have f4 := fact22 h; have f5 := fact2 h; have f6 := fact23 h; have f7 := fact67 n_1_3
  have f8 := fact74 n_2_2; have f9 := fact37 n_3_1; have f10 := fact40 n_4_0
  have f11 := fact59 n_6_0; have f12 := fact75 n_6_0; have f13 := fact76 n_7_1
  have f14 := fact77 n_7_1; have f15 := fact8 p; have f16 := fact13 p; have f17 := fact15 h
  have f18 := fact18 h; have f19 := fact19 h; have f20 := fact20 h; have f21 := fact21 h
  have f22 := fact3 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell26 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_6_1 : Neg r 6 1) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact40 n_4_0
  have f4 := fact78 n_6_1; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact22 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell27 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_6_2 : Neg r 6 2) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact56 n_1_3; have f6 := fact67 n_1_3; have f7 := fact25 n_2_2
  have f8 := fact40 n_4_0; have f9 := fact62 n_6_2; have f10 := fact63 n_6_2
  have f11 := fact79 n_6_2; have f12 := fact80 n_7_1; have f13 := fact15 h; have f14 := fact18 h
  have f15 := fact19 h; have f16 := fact20 h; have f17 := fact21 h; have f18 := fact1 h
  have f19 := fact3 h; have f20 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell28 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_6_3 : Neg r 6 3) (n_7_1 : Neg r 7 1) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact25 n_2_2; have f5 := fact64 n_6_3; have f6 := fact76 n_7_1; have f7 := fact81 n_8_0
  have f8 := fact15 h; have f9 := fact16 h; have f10 := fact18 h; have f11 := fact19 h
  have f12 := fact20 h; have f13 := fact21 h; have f14 := fact1 h; have f15 := fact22 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell29 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_8_1 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact1 h
  have f4 := fact22 h; have f5 := fact2 h; have f6 := fact23 h; have f7 := fact74 n_2_2
  have f8 := fact37 n_3_1; have f9 := fact40 n_4_0; have f10 := fact82 n_8_1
  have f11 := fact83 n_8_1; have f12 := fact8 p; have f13 := fact15 h; have f14 := fact18 h
  have f15 := fact19 h; have f16 := fact20 h; have f17 := fact21 h; have f18 := fact3 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell30 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_6_3 : Neg r 6 3) (n_7_1 : Neg r 7 1) (n_8_2 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact40 n_4_0; have f3 := fact64 n_6_3
  have f4 := fact76 n_7_1; have f5 := fact84 n_8_2; have f6 := fact15 h; have f7 := fact16 h
  have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact22 h; have f14 := fact2 h; have f15 := fact3 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell31 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_8_3 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact22 h; have f3 := fact2 h
  have f4 := fact23 h; have f5 := fact74 n_2_2; have f6 := fact37 n_3_1; have f7 := fact85 n_8_3
  have f8 := fact8 p; have f9 := fact0 h; have f10 := fact15 h; have f11 := fact17 h
  have f12 := fact18 h; have f13 := fact19 h; have f14 := fact20 h; have f15 := fact21 h
  have f16 := fact3 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell32 {r : Register} (h : Frame r) (n_8_4 : Neg r 8 4) : False := by
  have f0 := fact15 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact86 n_8_4
  have f4 := fact87 n_8_4; have f5 := fact0 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell33 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_8_5 : Neg r 8 5) : False := by
  have f0 := fact17 h; have f1 := fact37 n_3_1; have f2 := fact88 n_8_5; have f3 := fact0 h
  have f4 := fact15 h; have f5 := fact16 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell34 {r : Register} (h : Frame r) (n_6_3 : Neg r 6 3) (n_8_6 : Neg r 8 6) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact64 n_6_3; have f3 := fact89 n_8_6
  have f4 := fact15 h; have f5 := fact17 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell35 {r : Register} (h : Frame r) (n_6_3 : Neg r 6 3) (n_8_7 : Neg r 8 7) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact64 n_6_3; have f3 := fact90 n_8_7
  have f4 := fact15 h; have f5 := fact17 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell36 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_0 : Neg r 4 0) (n_7_2 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact2 h; have f3 := fact56 n_1_3
  have f4 := fact67 n_1_3; have f5 := fact40 n_4_0; have f6 := fact91 n_7_2; have f7 := fact15 h
  have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact1 h; have f14 := fact22 h; have f15 := fact3 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell37 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_0 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact37 n_3_1
  have f4 := fact92 n_5_0; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact22 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell38 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_5_1 : Neg r 5 1) (n_7_3 : Neg r 7 3) (n_8_0 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact1 h
  have f4 := fact22 h; have f5 := fact2 h; have f6 := fact23 h; have f7 := fact74 n_2_2
  have f8 := fact37 n_3_1; have f9 := fact27 n_5_1; have f10 := fact93 n_5_1
  have f11 := fact94 n_7_3; have f12 := fact81 n_8_0; have f13 := fact95 n_8_0; have f14 := fact8 p
  have f15 := fact15 h; have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  have f19 := fact21 h; have f20 := fact3 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell39 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_5_2 : Neg r 5 2) (n_7_3 : Neg r 7 3) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact37 n_3_1; have f3 := fact28 n_5_2
  have f4 := fact94 n_7_3; have f5 := fact81 n_8_0; have f6 := fact15 h; have f7 := fact16 h
  have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact22 h; have f14 := fact2 h; have f15 := fact3 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell40 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_5_3 : Neg r 5 3) (n_7_3 : Neg r 7 3) (n_8_0 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact23 h; have f6 := fact74 n_2_2; have f7 := fact37 n_3_1
  have f8 := fact31 n_5_3; have f9 := fact32 n_5_3; have f10 := fact96 n_5_3
  have f11 := fact94 n_7_3; have f12 := fact97 n_8_0; have f13 := fact8 p; have f14 := fact15 h
  have f15 := fact17 h; have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h
  have f19 := fact21 h; have f20 := fact3 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell41 {r : Register} (h : Frame r) (n_7_3 : Neg r 7 3) (n_8_2 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact94 n_7_3
  have f4 := fact84 n_8_2; have f5 := fact15 h; have f6 := fact17 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell42 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_7_3 : Neg r 7 3) (n_8_4 : Neg r 8 4) : False := by
  have f0 := fact0 h; have f1 := fact37 n_3_1; have f2 := fact94 n_7_3; have f3 := fact87 n_8_4
  have f4 := fact98 n_8_4; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact1 h; have f13 := fact22 h; have f14 := fact2 h; have f15 := fact3 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell43 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_7_3 : Neg r 7 3) (n_8_5 : Neg r 8 5) : False := by
  have f0 := fact37 n_3_1; have f1 := fact94 n_7_3; have f2 := fact99 n_8_5; have f3 := fact88 n_8_5
  have f4 := fact0 h; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact1 h; have f13 := fact22 h; have f14 := fact2 h; have f15 := fact3 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell44 {r : Register} (h : Frame r) (n_7_3 : Neg r 7 3) (n_8_6 : Neg r 8 6) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact94 n_7_3; have f3 := fact89 n_8_6
  have f4 := fact15 h; have f5 := fact17 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell45 {r : Register} (h : Frame r) (n_7_3 : Neg r 7 3) (n_8_7 : Neg r 8 7) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact94 n_7_3; have f3 := fact90 n_8_7
  have f4 := fact15 h; have f5 := fact17 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell46 {r : Register} (h : Frame r) (n_7_4 : Neg r 7 4) : False := by
  have f0 := fact15 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact100 n_7_4
  have f4 := fact101 n_7_4; have f5 := fact0 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell47 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_7_5 : Neg r 7 5) : False := by
  have f0 := fact17 h; have f1 := fact37 n_3_1; have f2 := fact102 n_7_5; have f3 := fact0 h
  have f4 := fact15 h; have f5 := fact16 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell48 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_7_6 : Neg r 7 6) : False := by
  have f0 := fact16 h; have f1 := fact22 h; have f2 := fact40 n_4_0; have f3 := fact103 n_7_6
  have f4 := fact0 h; have f5 := fact15 h; have f6 := fact17 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell49 {r : Register} (h : Frame r) (n_7_7 : Neg r 7 7) : False := by
  have f0 := fact15 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact104 n_7_7
  have f4 := fact105 n_7_7; have f5 := fact0 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell50 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_7_0 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact50 n_4_2
  have f4 := fact27 n_5_1; have f5 := fact106 n_5_1; have f6 := fact72 n_7_0; have f7 := fact15 h
  have f8 := fact16 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact22 h; have f14 := fact2 h; have f15 := fact3 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell51 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) (n_7_1 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact67 n_1_3; have f5 := fact50 n_4_2; have f6 := fact59 n_6_0; have f7 := fact75 n_6_0
  have f8 := fact76 n_7_1; have f9 := fact107 n_7_1; have f10 := fact13 p; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact18 h; have f14 := fact19 h; have f15 := fact20 h
  have f16 := fact21 h; have f17 := fact22 h; have f18 := fact3 h; have f19 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell52 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_6_1 : Neg r 6 1) (n_7_1 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact22 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact41 h; have f6 := fact56 n_1_3; have f7 := fact61 n_1_3
  have f8 := fact37 n_3_1; have f9 := fact50 n_4_2; have f10 := fact60 n_6_1
  have f11 := fact69 n_6_1; have f12 := fact76 n_7_1; have f13 := fact46 p; have f14 := fact48 p
  have f15 := fact15 h; have f16 := fact17 h; have f17 := fact18 h; have f18 := fact19 h
  have f19 := fact20 h; have f20 := fact21 h; have f21 := fact1 h; have f22 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell53 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) (n_7_1 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact56 n_1_3; have f6 := fact67 n_1_3; have f7 := fact61 n_1_3
  have f8 := fact37 n_3_1; have f9 := fact50 n_4_2; have f10 := fact62 n_6_2
  have f11 := fact63 n_6_2; have f12 := fact79 n_6_2; have f13 := fact76 n_7_1
  have f14 := fact80 n_7_1; have f15 := fact46 p; have f16 := fact48 p; have f17 := fact15 h
  have f18 := fact17 h; have f19 := fact18 h; have f20 := fact19 h; have f21 := fact20 h
  have f22 := fact21 h; have f23 := fact22 h; have f24 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell54 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact50 n_4_2; have f5 := fact65 n_6_3; have f6 := fact13 p; have f7 := fact15 h
  have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact22 h; have f14 := fact3 h; have f15 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell55 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_2 : Neg r 4 2) (n_7_2 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact56 n_1_3; have f5 := fact67 n_1_3; have f6 := fact61 n_1_3; have f7 := fact50 n_4_2
  have f8 := fact91 n_7_2; have f9 := fact46 p; have f10 := fact48 p; have f11 := fact15 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h; have f15 := fact20 h
  have f16 := fact21 h; have f17 := fact1 h; have f18 := fact22 h; have f19 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell56 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_7_3 : Neg r 7 3) : False := by
  have f0 := fact16 h; have f1 := fact50 n_4_2; have f2 := fact94 n_7_3; have f3 := fact0 h
  have f4 := fact15 h; have f5 := fact17 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell57 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_7_4 : Neg r 7 4) : False := by
  have f0 := fact1 h; have f1 := fact50 n_4_2; have f2 := fact27 n_5_1; have f3 := fact100 n_7_4
  have f4 := fact108 n_7_4; have f5 := fact0 h; have f6 := fact15 h; have f7 := fact16 h
  have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact22 h; have f14 := fact2 h; have f15 := fact3 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell58 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_7_5 : Neg r 7 5) : False := by
  have f0 := fact50 n_4_2; have f1 := fact109 n_7_5; have f2 := fact0 h; have f3 := fact15 h
  have f4 := fact16 h; have f5 := fact17 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell59 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) (n_7_6 : Neg r 7 6) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact50 n_4_2; have f3 := fact75 n_6_0
  have f4 := fact110 n_7_6; have f5 := fact103 n_7_6; have f6 := fact13 p; have f7 := fact0 h
  have f8 := fact15 h; have f9 := fact16 h; have f10 := fact17 h; have f11 := fact18 h
  have f12 := fact19 h; have f13 := fact20 h; have f14 := fact21 h; have f15 := fact22 h
  have f16 := fact3 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell60 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_1 : Neg r 6 1) (n_7_6 : Neg r 7 6) : False := by
  have f0 := fact17 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact50 n_4_2
  have f4 := fact78 n_6_1; have f5 := fact110 n_7_6; have f6 := fact111 n_7_6; have f7 := fact0 h
  have f8 := fact15 h; have f9 := fact16 h; have f10 := fact18 h; have f11 := fact19 h
  have f12 := fact20 h; have f13 := fact21 h; have f14 := fact22 h; have f15 := fact3 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell61 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) (n_7_6 : Neg r 7 6) : False := by
  have f0 := fact17 h; have f1 := fact1 h; have f2 := fact22 h; have f3 := fact2 h
  have f4 := fact23 h; have f5 := fact50 n_4_2; have f6 := fact62 n_6_2; have f7 := fact110 n_7_6
  have f8 := fact0 h; have f9 := fact15 h; have f10 := fact16 h; have f11 := fact18 h
  have f12 := fact19 h; have f13 := fact20 h; have f14 := fact21 h; have f15 := fact3 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell62 {r : Register} (h : Frame r) (n_6_3 : Neg r 6 3) (n_7_6 : Neg r 7 6) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact64 n_6_3; have f3 := fact112 n_7_6
  have f4 := fact15 h; have f5 := fact17 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell63 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_7_0 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact56 n_1_3; have f5 := fact67 n_1_3; have f6 := fact37 n_3_1; have f7 := fact50 n_4_2
  have f8 := fact72 n_7_0; have f9 := fact73 n_7_0; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact18 h; have f13 := fact19 h; have f14 := fact20 h; have f15 := fact21 h
  have f16 := fact1 h; have f17 := fact22 h; have f18 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell64 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_2 : Neg r 4 2) (n_5_2 : Neg r 5 2) (n_6_1 : Neg r 6 1) (n_7_1 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact41 h; have f7 := fact56 n_1_3
  have f8 := fact50 n_4_2; have f9 := fact113 n_5_2; have f10 := fact78 n_6_1
  have f11 := fact60 n_6_1; have f12 := fact69 n_6_1; have f13 := fact76 n_7_1; have f14 := fact46 p
  have f15 := fact48 p; have f16 := fact15 h; have f17 := fact18 h; have f18 := fact19 h
  have f19 := fact20 h; have f20 := fact21 h; have f21 := fact1 h; have f22 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell65 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (n_6_3 : Neg r 6 3) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact28 n_5_2; have f6 := fact114 n_5_2; have f7 := fact64 n_6_3
  have f8 := fact76 n_7_1; have f9 := fact15 h; have f10 := fact17 h; have f11 := fact18 h
  have f12 := fact19 h; have f13 := fact20 h; have f14 := fact21 h; have f15 := fact22 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell66 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_2 : Neg r 5 2) (n_7_4 : Neg r 7 4) : False := by
  have f0 := fact1 h; have f1 := fact37 n_3_1; have f2 := fact50 n_4_2; have f3 := fact28 n_5_2
  have f4 := fact100 n_7_4; have f5 := fact108 n_7_4; have f6 := fact0 h; have f7 := fact15 h
  have f8 := fact16 h; have f9 := fact17 h; have f10 := fact18 h; have f11 := fact19 h
  have f12 := fact20 h; have f13 := fact21 h; have f14 := fact22 h; have f15 := fact2 h
  have f16 := fact3 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell67 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_2 : Neg r 5 2) (n_7_6 : Neg r 7 6) : False := by
  have f0 := fact17 h; have f1 := fact1 h; have f2 := fact22 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact50 n_4_2; have f6 := fact113 n_5_2; have f7 := fact114 n_5_2
  have f8 := fact110 n_7_6; have f9 := fact103 n_7_6; have f10 := fact0 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact18 h; have f14 := fact19 h; have f15 := fact20 h
  have f16 := fact21 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell68 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact22 h; have f3 := fact2 h
  have f4 := fact50 n_4_2; have f5 := fact31 n_5_3; have f6 := fact15 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact1 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell69 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_3 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact25 n_2_2; have f6 := fact51 n_4_3; have f7 := fact15 h
  have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact22 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell70 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact115 h
  have f4 := fact56 n_1_3; have f5 := fact33 n_2_3; have f6 := fact116 n_2_3
  have f7 := fact37 n_3_1; have f8 := fact40 n_4_0; have f9 := fact8 p; have f10 := fact13 p
  have f11 := fact34 p; have f12 := fact15 h; have f13 := fact16 h; have f14 := fact18 h
  have f15 := fact19 h; have f16 := fact20 h; have f17 := fact21 h; have f18 := fact1 h
  have f19 := fact22 h; have f20 := fact3 h; have f21 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell71 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact23 h; have f7 := fact117 n_2_3
  have f8 := fact37 n_3_1; have f9 := fact44 n_4_1; have f10 := fact8 p; have f11 := fact13 p
  have f12 := fact70 p; have f13 := fact71 p; have f14 := fact66 p; have f15 := fact45 p
  have f16 := fact46 p; have f17 := fact47 p; have f18 := fact15 h; have f19 := fact17 h
  have f20 := fact18 h; have f21 := fact19 h; have f22 := fact20 h; have f23 := fact21 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell72 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_2 : Neg r 4 2) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact117 n_2_3; have f5 := fact50 n_4_2; have f6 := fact15 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact1 h; have f13 := fact22 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell73 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact118 n_3_2; have f6 := fact8 p; have f7 := fact13 p
  have f8 := fact45 p; have f9 := fact48 p; have f10 := fact38 p; have f11 := fact15 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h; have f15 := fact20 h
  have f16 := fact21 h; have f17 := fact22 h; have f18 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell74 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 n_2_0
  have f8 := fact6 n_2_0; have f9 := fact119 n_2_0; have f10 := fact120 n_3_3
  have f11 := fact40 n_4_0; have f12 := fact8 p; have f13 := fact9 p; have f14 := fact10 p
  have f15 := fact11 p; have f16 := fact13 p; have f17 := fact48 p; have f18 := fact14 p
  have f19 := fact15 h; have f20 := fact17 h; have f21 := fact18 h; have f22 := fact19 h
  have f23 := fact20 h; have f24 := fact21 h; have f25 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell75 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_3 : Neg r 3 3) (n_6_0 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact1 h
  have f4 := fact22 h; have f5 := fact24 n_2_1; have f6 := fact120 n_3_3; have f7 := fact121 n_6_0
  have f8 := fact15 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact2 h; have f14 := fact3 h; have f15 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell76 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_5_0 : Neg r 5 0) (n_8_0 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact22 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact25 n_2_2; have f7 := fact30 n_2_2
  have f8 := fact120 n_3_3; have f9 := fact40 n_4_0; have f10 := fact26 n_5_0
  have f11 := fact122 n_5_0; have f12 := fact81 n_8_0; have f13 := fact8 p; have f14 := fact9 p
  have f15 := fact10 p; have f16 := fact11 p; have f17 := fact15 h; have f18 := fact17 h
  have f19 := fact18 h; have f20 := fact19 h; have f21 := fact20 h; have f22 := fact21 h
  have f23 := fact1 h; have f24 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell77 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_5_1 : Neg r 5 1) (n_8_0 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact74 n_2_2; have f5 := fact120 n_3_3; have f6 := fact27 n_5_1
  have f7 := fact93 n_5_1; have f8 := fact81 n_8_0; have f9 := fact95 n_8_0; have f10 := fact8 p
  have f11 := fact15 h; have f12 := fact16 h; have f13 := fact18 h; have f14 := fact19 h
  have f15 := fact20 h; have f16 := fact21 h; have f17 := fact22 h; have f18 := fact3 h
  have f19 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell78 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_2 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact120 n_3_3; have f5 := fact29 n_5_2; have f6 := fact8 p; have f7 := fact15 h
  have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact22 h; have f14 := fact3 h; have f15 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell79 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (n_8_0 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact25 n_2_2; have f6 := fact74 n_2_2; have f7 := fact30 n_2_2
  have f8 := fact120 n_3_3; have f9 := fact40 n_4_0; have f10 := fact31 n_5_3
  have f11 := fact32 n_5_3; have f12 := fact96 n_5_3; have f13 := fact81 n_8_0
  have f14 := fact97 n_8_0; have f15 := fact8 p; have f16 := fact9 p; have f17 := fact10 p
  have f18 := fact11 p; have f19 := fact15 h; have f20 := fact17 h; have f21 := fact18 h
  have f22 := fact19 h; have f23 := fact20 h; have f24 := fact21 h; have f25 := fact22 h
  have f26 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell80 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_6_0 : Neg r 6 0) (n_8_1 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact120 n_3_3
  have f4 := fact59 n_6_0; have f5 := fact121 n_6_0; have f6 := fact82 n_8_1; have f7 := fact15 h
  have f8 := fact16 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact22 h; have f14 := fact2 h; have f15 := fact3 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell81 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_8_2 : Neg r 8 2) : False := by
  have f0 := fact16 h; have f1 := fact120 n_3_3; have f2 := fact84 n_8_2; have f3 := fact0 h
  have f4 := fact15 h; have f5 := fact17 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell82 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_8_3 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact25 n_2_2; have f5 := fact74 n_2_2; have f6 := fact30 n_2_2
  have f7 := fact120 n_3_3; have f8 := fact85 n_8_3; have f9 := fact11 p; have f10 := fact14 p
  have f11 := fact15 h; have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  have f15 := fact20 h; have f16 := fact21 h; have f17 := fact1 h; have f18 := fact22 h
  have f19 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell83 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_0 : Neg r 5 0) (n_8_5 : Neg r 8 5) : False := by
  have f0 := fact16 h; have f1 := fact22 h; have f2 := fact2 h; have f3 := fact120 n_3_3
  have f4 := fact92 n_5_0; have f5 := fact99 n_8_5; have f6 := fact123 n_8_5; have f7 := fact0 h
  have f8 := fact15 h; have f9 := fact17 h; have f10 := fact18 h; have f11 := fact19 h
  have f12 := fact20 h; have f13 := fact21 h; have f14 := fact1 h; have f15 := fact3 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell84 {r : Register} (h : Frame r) (n_5_1 : Neg r 5 1) (n_8_5 : Neg r 8 5) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact27 n_5_1
  have f4 := fact88 n_8_5; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell85 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (n_8_5 : Neg r 8 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact28 n_5_2; have f3 := fact124 n_8_5
  have f4 := fact15 h; have f5 := fact16 h; have f6 := fact17 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell86 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_5_3 : Neg r 5 3) (n_8_5 : Neg r 8 5) : False := by
  have f0 := fact16 h; have f1 := fact22 h; have f2 := fact2 h; have f3 := fact23 h
  have f4 := fact120 n_3_3; have f5 := fact31 n_5_3; have f6 := fact99 n_8_5; have f7 := fact0 h
  have f8 := fact15 h; have f9 := fact17 h; have f10 := fact18 h; have f11 := fact19 h
  have f12 := fact20 h; have f13 := fact21 h; have f14 := fact1 h; have f15 := fact3 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell87 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_8_6 : Neg r 8 6) : False := by
  have f0 := fact16 h; have f1 := fact22 h; have f2 := fact40 n_4_0; have f3 := fact125 n_8_6
  have f4 := fact0 h; have f5 := fact15 h; have f6 := fact17 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell88 {r : Register} (h : Frame r) (n_6_0 : Neg r 6 0) (n_8_7 : Neg r 8 7) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact59 n_6_0; have f3 := fact126 n_8_7
  have f4 := fact15 h; have f5 := fact17 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact21 h; have f10 := fact1 h; have f11 := fact22 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell89 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_6_0 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact1 h
  have f4 := fact22 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact117 n_2_3
  have f8 := fact33 n_2_3; have f9 := fact40 n_4_0; have f10 := fact127 n_6_0; have f11 := fact8 p
  have f12 := fact9 p; have f13 := fact10 p; have f14 := fact13 p; have f15 := fact14 p
  have f16 := fact34 p; have f17 := fact15 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h; have f21 := fact21 h; have f22 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell90 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_6_2 : Neg r 6 2) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact22 h; have f3 := fact2 h
  have f4 := fact120 n_3_3; have f5 := fact62 n_6_2; have f6 := fact15 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact1 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell91 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact1 h
  have f4 := fact22 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact55 n_2_0; have f9 := fact5 n_2_0; have f10 := fact6 n_2_0
  have f11 := fact119 n_2_0; have f12 := fact120 n_3_3; have f13 := fact40 n_4_0
  have f14 := fact128 n_6_3; have f15 := fact8 p; have f16 := fact9 p; have f17 := fact10 p
  have f18 := fact11 p; have f19 := fact13 p; have f20 := fact48 p; have f21 := fact14 p
  have f22 := fact15 h; have f23 := fact18 h; have f24 := fact19 h; have f25 := fact20 h
  have f26 := fact21 h; have f27 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell92 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact23 h; have f7 := fact24 n_2_1
  have f8 := fact57 n_2_1; have f9 := fact120 n_3_3; have f10 := fact40 n_4_0; have f11 := fact8 p
  have f12 := fact129 p; have f13 := fact58 p; have f14 := fact34 p; have f15 := fact15 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h; have f19 := fact21 h
  have f20 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell93 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_5_0 : Neg r 5 0) (n_6_3 : Neg r 6 3) (n_8_0 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact25 n_2_2
  have f8 := fact120 n_3_3; have f9 := fact40 n_4_0; have f10 := fact92 n_5_0
  have f11 := fact26 n_5_0; have f12 := fact122 n_5_0; have f13 := fact128 n_6_3
  have f14 := fact81 n_8_0; have f15 := fact8 p; have f16 := fact9 p; have f17 := fact10 p
  have f18 := fact11 p; have f19 := fact15 h; have f20 := fact18 h; have f21 := fact19 h
  have f22 := fact20 h; have f23 := fact21 h; have f24 := fact1 h; have f25 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell94 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact25 n_2_2; have f7 := fact74 n_2_2
  have f8 := fact120 n_3_3; have f9 := fact27 n_5_1; have f10 := fact93 n_5_1
  have f11 := fact130 n_6_3; have f12 := fact81 n_8_0; have f13 := fact95 n_8_0
  have f14 := fact15 h; have f15 := fact16 h; have f16 := fact18 h; have f17 := fact19 h
  have f18 := fact20 h; have f19 := fact21 h; have f20 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell95 {r : Register} (h : Frame r) (n_5_2 : Neg r 5 2) (n_6_3 : Neg r 6 3) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact28 n_5_2; have f6 := fact64 n_6_3; have f7 := fact130 n_6_3
  have f8 := fact81 n_8_0; have f9 := fact15 h; have f10 := fact17 h; have f11 := fact18 h
  have f12 := fact19 h; have f13 := fact20 h; have f14 := fact21 h; have f15 := fact22 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell96 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_5_3 : Neg r 5 3) (n_6_3 : Neg r 6 3) (n_8_0 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact25 n_2_2; have f6 := fact74 n_2_2; have f7 := fact30 n_2_2
  have f8 := fact120 n_3_3; have f9 := fact40 n_4_0; have f10 := fact31 n_5_3
  have f11 := fact32 n_5_3; have f12 := fact96 n_5_3; have f13 := fact64 n_6_3
  have f14 := fact81 n_8_0; have f15 := fact97 n_8_0; have f16 := fact8 p; have f17 := fact9 p
  have f18 := fact10 p; have f19 := fact11 p; have f20 := fact15 h; have f21 := fact17 h
  have f22 := fact18 h; have f23 := fact19 h; have f24 := fact20 h; have f25 := fact21 h
  have f26 := fact22 h; have f27 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell97 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_8_1 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact1 h
  have f4 := fact22 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact23 h
  have f8 := fact74 n_2_2; have f9 := fact40 n_4_0; have f10 := fact82 n_8_1
  have f11 := fact83 n_8_1; have f12 := fact8 p; have f13 := fact15 h; have f14 := fact18 h
  have f15 := fact19 h; have f16 := fact20 h; have f17 := fact21 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell98 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_6_3 : Neg r 6 3) (n_8_5 : Neg r 8 5) : False := by
  have f0 := fact16 h; have f1 := fact22 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact120 n_3_3; have f5 := fact131 n_6_3; have f6 := fact130 n_6_3
  have f7 := fact99 n_8_5; have f8 := fact88 n_8_5; have f9 := fact0 h; have f10 := fact15 h
  have f11 := fact17 h; have f12 := fact18 h; have f13 := fact19 h; have f14 := fact20 h
  have f15 := fact21 h; have f16 := fact1 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell99 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact23 h; have f6 := fact115 h; have f7 := fact33 n_2_3
  have f8 := fact116 n_2_3; have f9 := fact120 n_3_3; have f10 := fact40 n_4_0; have f11 := fact8 p
  have f12 := fact9 p; have f13 := fact10 p; have f14 := fact13 p; have f15 := fact14 p
  have f16 := fact34 p; have f17 := fact15 h; have f18 := fact17 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact20 h; have f22 := fact21 h; have f23 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell100 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact22 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact23 h
  have f4 := fact41 h; have f5 := fact120 n_3_3; have f6 := fact44 n_4_1; have f7 := fact46 p
  have f8 := fact47 p; have f9 := fact14 p; have f10 := fact0 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact20 h; have f17 := fact21 h; have f18 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell101 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_0 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact22 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact23 h; have f6 := fact4 h; have f7 := fact120 n_3_3
  have f8 := fact50 n_4_2; have f9 := fact122 n_5_0; have f10 := fact11 p; have f11 := fact14 p
  have f12 := fact15 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact20 h; have f17 := fact21 h; have f18 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell102 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_7_0 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact120 n_3_3; have f3 := fact50 n_4_2
  have f4 := fact27 n_5_1; have f5 := fact106 n_5_1; have f6 := fact72 n_7_0; have f7 := fact15 h
  have f8 := fact16 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact1 h; have f14 := fact22 h; have f15 := fact2 h
  have f16 := fact3 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell103 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_6_0 : Neg r 6 0) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact22 h; have f3 := fact23 h
  have f4 := fact120 n_3_3; have f5 := fact50 n_4_2; have f6 := fact59 n_6_0
  have f7 := fact121 n_6_0; have f8 := fact76 n_7_1; have f9 := fact107 n_7_1; have f10 := fact15 h
  have f11 := fact16 h; have f12 := fact18 h; have f13 := fact19 h; have f14 := fact20 h
  have f15 := fact21 h; have f16 := fact1 h; have f17 := fact2 h; have f18 := fact3 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell104 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_6_1 : Neg r 6 1) (n_7_1 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact22 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact23 h; have f6 := fact41 h; have f7 := fact120 n_3_3
  have f8 := fact50 n_4_2; have f9 := fact27 n_5_1; have f10 := fact69 n_6_1
  have f11 := fact76 n_7_1; have f12 := fact13 p; have f13 := fact45 p; have f14 := fact46 p
  have f15 := fact48 p; have f16 := fact15 h; have f17 := fact17 h; have f18 := fact18 h
  have f19 := fact19 h; have f20 := fact20 h; have f21 := fact21 h; have f22 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell105 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_6_2 : Neg r 6 2) : False := by
  have f0 := fact16 h; have f1 := fact22 h; have f2 := fact2 h; have f3 := fact120 n_3_3
  have f4 := fact50 n_4_2; have f5 := fact62 n_6_2; have f6 := fact0 h; have f7 := fact15 h
  have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact1 h; have f14 := fact3 h; have f15 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell106 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_6_3 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact22 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact23 h; have f5 := fact120 n_3_3; have f6 := fact50 n_4_2; have f7 := fact27 n_5_1
  have f8 := fact132 n_6_3; have f9 := fact65 n_6_3; have f10 := fact45 p; have f11 := fact46 p
  have f12 := fact48 p; have f13 := fact0 h; have f14 := fact15 h; have f15 := fact17 h
  have f16 := fact18 h; have f17 := fact19 h; have f18 := fact20 h; have f19 := fact21 h
  have f20 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell107 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_7_2 : Neg r 7 2) : False := by
  have f0 := fact16 h; have f1 := fact22 h; have f2 := fact2 h; have f3 := fact120 n_3_3
  have f4 := fact50 n_4_2; have f5 := fact91 n_7_2; have f6 := fact0 h; have f7 := fact15 h
  have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact1 h; have f14 := fact3 h; have f15 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell108 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_7_4 : Neg r 7 4) : False := by
  have f0 := fact120 n_3_3; have f1 := fact50 n_4_2; have f2 := fact27 n_5_1
  have f3 := fact100 n_7_4; have f4 := fact108 n_7_4; have f5 := fact0 h; have f6 := fact15 h
  have f7 := fact16 h; have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h
  have f11 := fact20 h; have f12 := fact21 h; have f13 := fact1 h; have f14 := fact22 h
  have f15 := fact2 h; have f16 := fact3 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell109 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_7_6 : Neg r 7 6) : False := by
  have f0 := fact16 h; have f1 := fact22 h; have f2 := fact120 n_3_3; have f3 := fact112 n_7_6
  have f4 := fact0 h; have f5 := fact15 h; have f6 := fact17 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell110 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_3 : Neg r 5 3) : False := by
  have f0 := fact16 h; have f1 := fact22 h; have f2 := fact2 h; have f3 := fact120 n_3_3
  have f4 := fact50 n_4_2; have f5 := fact31 n_5_3; have f6 := fact0 h; have f7 := fact15 h
  have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact1 h; have f14 := fact3 h; have f15 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell111 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact120 n_3_3; have f6 := fact51 n_4_3; have f7 := fact10 p
  have f8 := fact14 p; have f9 := fact34 p; have f10 := fact15 h; have f11 := fact18 h
  have f12 := fact19 h; have f13 := fact20 h; have f14 := fact21 h; have f15 := fact1 h
  have f16 := fact22 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell112 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact133 n_0_0; have f3 := fact134 p
  have f4 := fact15 h; have f5 := fact16 h; have f6 := fact17 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact22 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell113 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact135 n_0_1; have f5 := fact136 n_0_1; have f6 := fact137 n_0_1; have f7 := fact134 p
  have f8 := fact138 p; have f9 := fact139 p; have f10 := fact140 p; have f11 := fact141 p
  have f12 := fact142 p; have f13 := fact143 p; have f14 := fact144 p; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h; have f21 := fact21 h; have f22 := fact22 h; have f23 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell114 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact145 n_0_2; have f6 := fact134 p; have f7 := fact138 p
  have f8 := fact141 p; have f9 := fact143 p; have f10 := fact146 p; have f11 := fact15 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h; have f15 := fact20 h
  have f16 := fact21 h; have f17 := fact22 h; have f18 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell115 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact147 n_0_3; have f3 := fact134 p
  have f4 := fact138 p; have f5 := fact143 p; have f6 := fact148 p; have f7 := fact15 h
  have f8 := fact16 h; have f9 := fact17 h; have f10 := fact18 h; have f11 := fact19 h
  have f12 := fact20 h; have f13 := fact21 h; have f14 := fact1 h; have f15 := fact22 h
  have f16 := fact3 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell116 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact133 n_0_0; have f5 := fact149 n_0_0; have f6 := fact150 n_0_0; have f7 := fact151 p
  have f8 := fact152 p; have f9 := fact153 p; have f10 := fact154 p; have f11 := fact155 p
  have f12 := fact156 p; have f13 := fact157 p; have f14 := fact158 p; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  have f20 := fact20 h; have f21 := fact21 h; have f22 := fact22 h; have f23 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell117 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact135 n_0_1; have f3 := fact156 p
  have f4 := fact15 h; have f5 := fact16 h; have f6 := fact17 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact22 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell118 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact159 n_0_2; have f3 := fact151 p
  have f4 := fact156 p; have f5 := fact160 p; have f6 := fact158 p; have f7 := fact15 h
  have f8 := fact16 h; have f9 := fact17 h; have f10 := fact18 h; have f11 := fact19 h
  have f12 := fact20 h; have f13 := fact21 h; have f14 := fact1 h; have f15 := fact22 h
  have f16 := fact3 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell119 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact161 n_0_3; have f6 := fact151 p; have f7 := fact152 p
  have f8 := fact153 p; have f9 := fact154 p; have f10 := fact156 p; have f11 := fact158 p
  have f12 := fact162 p; have f13 := fact15 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; have f17 := fact20 h; have f18 := fact21 h; have f19 := fact22 h
  have f20 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell120 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact163 n_0_0; have f2 := fact164 p; have f3 := fact165 p
  have f4 := fact15 h; have f5 := fact16 h; have f6 := fact17 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact22 h; have f13 := fact2 h; have f14 := fact3 h; have f15 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell121 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact135 n_0_1; have f5 := fact164 p; have f6 := fact166 p; have f7 := fact0 h
  have f8 := fact15 h; have f9 := fact17 h; have f10 := fact18 h; have f11 := fact19 h
  have f12 := fact20 h; have f13 := fact21 h; have f14 := fact22 h; have f15 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell122 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact167 h; have f5 := fact145 n_0_2; have f6 := fact168 n_0_2; have f7 := fact164 p
  have f8 := fact166 p; have f9 := fact165 p; have f10 := fact169 p; have f11 := fact0 h
  have f12 := fact15 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact20 h; have f17 := fact21 h; have f18 := fact22 h; have f19 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell123 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact147 n_0_3; have f5 := fact164 p; have f6 := fact166 p; have f7 := fact169 p
  have f8 := fact0 h; have f9 := fact15 h; have f10 := fact17 h; have f11 := fact18 h
  have f12 := fact19 h; have f13 := fact20 h; have f14 := fact21 h; have f15 := fact22 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell124 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact133 n_0_0; have f5 := fact170 p; have f6 := fact171 p; have f7 := fact0 h
  have f8 := fact15 h; have f9 := fact17 h; have f10 := fact18 h; have f11 := fact19 h
  have f12 := fact20 h; have f13 := fact21 h; have f14 := fact22 h; have f15 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell125 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact172 n_0_1; have f2 := fact171 p; have f3 := fact173 p
  have f4 := fact15 h; have f5 := fact16 h; have f6 := fact17 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact22 h; have f13 := fact2 h; have f14 := fact3 h; have f15 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell126 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact159 n_0_2; have f5 := fact170 p; have f6 := fact171 p; have f7 := fact174 p
  have f8 := fact0 h; have f9 := fact15 h; have f10 := fact17 h; have f11 := fact18 h
  have f12 := fact19 h; have f13 := fact20 h; have f14 := fact21 h; have f15 := fact22 h
  have f16 := fact23 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell127 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 4) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact175 h; have f5 := fact161 n_0_3; have f6 := fact176 n_0_3; have f7 := fact170 p
  have f8 := fact171 p; have f9 := fact174 p; have f10 := fact173 p; have f11 := fact0 h
  have f12 := fact15 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  have f16 := fact20 h; have f17 := fact21 h; have f18 := fact22 h; have f19 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell128 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact133 n_0_0; have f6 := fact150 n_0_0; have f7 := fact177 p
  have f8 := fact178 p; have f9 := fact179 p; have f10 := fact180 p; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact18 h; have f14 := fact19 h; have f15 := fact20 h
  have f16 := fact21 h; have f17 := fact3 h; have f18 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell129 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact135 n_0_1
  have f4 := fact178 p; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact1 h; have f13 := fact22 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell130 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact159 n_0_2
  have f4 := fact181 p; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact1 h; have f13 := fact22 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell131 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact147 n_0_3
  have f4 := fact182 p; have f5 := fact178 p; have f6 := fact181 p; have f7 := fact180 p
  have f8 := fact15 h; have f9 := fact16 h; have f10 := fact17 h; have f11 := fact18 h
  have f12 := fact19 h; have f13 := fact20 h; have f14 := fact21 h; have f15 := fact1 h
  have f16 := fact22 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell132 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact133 n_0_0
  have f4 := fact183 p; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact1 h; have f13 := fact22 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell133 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact135 n_0_1; have f6 := fact137 n_0_1; have f7 := fact184 p
  have f8 := fact185 p; have f9 := fact186 p; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact18 h; have f13 := fact19 h; have f14 := fact20 h; have f15 := fact21 h
  have f16 := fact3 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell134 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact159 n_0_2
  have f4 := fact183 p; have f5 := fact187 p; have f6 := fact185 p; have f7 := fact188 p
  have f8 := fact15 h; have f9 := fact16 h; have f10 := fact17 h; have f11 := fact18 h
  have f12 := fact19 h; have f13 := fact20 h; have f14 := fact21 h; have f15 := fact1 h
  have f16 := fact22 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell135 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact147 n_0_3
  have f4 := fact188 p; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact1 h; have f13 := fact22 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell136 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact133 n_0_0; have f3 := fact189 p
  have f4 := fact15 h; have f5 := fact16 h; have f6 := fact17 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact22 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell137 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact135 n_0_1
  have f4 := fact190 p; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact22 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell138 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact159 n_0_2; have f5 := fact191 p; have f6 := fact192 p; have f7 := fact15 h
  have f8 := fact16 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact1 h; have f14 := fact22 h; have f15 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell139 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact147 n_0_3
  have f4 := fact192 p; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact1 h; have f13 := fact22 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell140 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact133 n_0_0
  have f4 := fact193 p; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact22 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell141 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact135 n_0_1; have f3 := fact194 p
  have f4 := fact15 h; have f5 := fact16 h; have f6 := fact17 h; have f7 := fact18 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact1 h
  have f12 := fact22 h; have f13 := fact3 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell142 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact159 n_0_2
  have f4 := fact195 p; have f5 := fact15 h; have f6 := fact16 h; have f7 := fact17 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact20 h; have f11 := fact21 h
  have f12 := fact1 h; have f13 := fact22 h; have f14 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell143 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact147 n_0_3
  have f4 := fact193 p; have f5 := fact194 p; have f6 := fact195 p; have f7 := fact196 p
  have f8 := fact15 h; have f9 := fact16 h; have f10 := fact17 h; have f11 := fact18 h
  have f12 := fact19 h; have f13 := fact20 h; have f14 := fact21 h; have f15 := fact1 h
  have f16 := fact22 h; have f17 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cover0 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_0 : Neg r 3 0) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell2 h n_2_2 n_3_0 n_5_0 p
  · exact cell3 h n_3_0 n_5_1
  · exact cell4 h n_3_0 n_5_2 p
  · exact cell5 h n_2_2 n_3_0 n_5_3 p

private theorem cover1 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (o_2 : Outside2 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell0 h n_2_0 n_3_0 p
  · exact cell1 h n_2_1 n_3_0
  · exact cover0 h n_2_2 n_3_0 o_5 p
  · exact cell6 h n_2_3 n_3_0 p

private theorem cover2 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell8 h n_1_1 n_4_0
  · exact cell9 h n_1_1 n_4_1 p
  · exact cell10 h n_1_1 n_4_2 p
  · exact cell11 h n_3_1 n_4_3 p

private theorem cover3 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (o_6 : Outside6 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell15 h n_4_1 n_6_0
  · exact cell16 h n_1_3 n_4_1 n_6_1 p
  · exact cell17 h n_1_3 n_3_1 n_4_1 n_6_2 p
  · exact cell18 h n_1_3 n_3_1 n_4_1 n_6_3 p

private theorem cover4 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (o_6 : Outside6 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell19 h n_1_3 n_2_1 n_4_2 n_6_0 p
  · exact cell20 h n_1_3 n_3_1 n_4_2 n_6_1 p
  · exact cell21 h n_1_3 n_2_1 n_3_1 n_4_2 n_6_2 p
  · exact cell22 h n_1_3 n_2_1 n_4_2 n_6_3 p

private theorem cover5 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (o_6 : Outside6 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell14 h n_1_3 n_2_1 n_3_1 n_4_0 p
  · exact cover3 h n_1_3 n_3_1 n_4_1 o_6 p
  · exact cover4 h n_1_3 n_2_1 n_3_1 n_4_2 o_6 p
  · exact cell23 h n_2_1 n_3_1 n_4_3 p

private theorem cover6 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_6_3 : Neg r 6 3) (n_7_1 : Neg r 7 1) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3 | n_8_4 | n_8_5 | n_8_6 | n_8_7
  · exact cell28 h n_2_2 n_6_3 n_7_1 n_8_0
  · exact cell29 h n_2_2 n_3_1 n_4_0 n_8_1 p
  · exact cell30 h n_4_0 n_6_3 n_7_1 n_8_2
  · exact cell31 h n_2_2 n_3_1 n_8_3 p
  · exact cell32 h n_8_4
  · exact cell33 h n_3_1 n_8_5
  · exact cell34 h n_6_3 n_8_6
  · exact cell35 h n_6_3 n_8_7

private theorem cover7 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_7_1 : Neg r 7 1) (o_6 : Outside6 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell25 h n_1_3 n_2_2 n_3_1 n_4_0 n_6_0 n_7_1 p
  · exact cell26 h n_4_0 n_6_1
  · exact cell27 h n_1_3 n_2_2 n_4_0 n_6_2 n_7_1
  · exact cover6 h n_2_2 n_3_1 n_4_0 n_6_3 n_7_1 o_8 p

private theorem cover8 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_7_3 : Neg r 7 3) (n_8_0 : Neg r 8 0) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell37 h n_3_1 n_5_0
  · exact cell38 h n_2_2 n_3_1 n_5_1 n_7_3 n_8_0 p
  · exact cell39 h n_3_1 n_5_2 n_7_3 n_8_0
  · exact cell40 h n_2_2 n_3_1 n_5_3 n_7_3 n_8_0 p

private theorem cover9 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (o_5 : Outside5 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3 | n_8_4 | n_8_5 | n_8_6 | n_8_7
  · exact cover8 h n_2_2 n_3_1 n_7_3 n_8_0 o_5 p
  · exact cell29 h n_2_2 n_3_1 n_4_0 n_8_1 p
  · exact cell41 h n_7_3 n_8_2
  · exact cell31 h n_2_2 n_3_1 n_8_3 p
  · exact cell42 h n_3_1 n_7_3 n_8_4
  · exact cell43 h n_3_1 n_7_3 n_8_5
  · exact cell44 h n_7_3 n_8_6
  · exact cell45 h n_7_3 n_8_7

private theorem cover10 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3 | n_7_4 | n_7_5 | n_7_6 | n_7_7
  · exact cell24 h n_1_3 n_3_1 n_4_0 n_7_0 p
  · exact cover7 h n_1_3 n_2_2 n_3_1 n_4_0 n_7_1 o_6 o_8 p
  · exact cell36 h n_1_3 n_4_0 n_7_2
  · exact cover9 h n_2_2 n_3_1 n_4_0 n_7_3 o_5 o_8 p
  · exact cell46 h n_7_4
  · exact cell47 h n_3_1 n_7_5
  · exact cell48 h n_4_0 n_7_6
  · exact cell49 h n_7_7

private theorem cover11 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (o_6 : Outside6 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell15 h n_4_1 n_6_0
  · exact cell16 h n_1_3 n_4_1 n_6_1 p
  · exact cell17 h n_1_3 n_3_1 n_4_1 n_6_2 p
  · exact cell18 h n_1_3 n_3_1 n_4_1 n_6_3 p

private theorem cover12 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_7_1 : Neg r 7 1) (o_6 : Outside6 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell51 h n_1_3 n_4_2 n_6_0 n_7_1 p
  · exact cell52 h n_1_3 n_3_1 n_4_2 n_6_1 n_7_1 p
  · exact cell53 h n_1_3 n_3_1 n_4_2 n_6_2 n_7_1 p
  · exact cell54 h n_4_2 n_6_3 p

private theorem cover13 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (n_7_6 : Neg r 7 6) (o_6 : Outside6 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell59 h n_4_2 n_6_0 n_7_6 p
  · exact cell60 h n_4_2 n_6_1 n_7_6
  · exact cell61 h n_4_2 n_6_2 n_7_6
  · exact cell62 h n_6_3 n_7_6

private theorem cover14 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (o_6 : Outside6 r) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3 | n_7_4 | n_7_5 | n_7_6 | n_7_7
  · exact cell50 h n_4_2 n_5_1 n_7_0
  · exact cover12 h n_1_3 n_3_1 n_4_2 n_7_1 o_6 p
  · exact cell55 h n_1_3 n_4_2 n_7_2 p
  · exact cell56 h n_4_2 n_7_3
  · exact cell57 h n_4_2 n_5_1 n_7_4
  · exact cell58 h n_4_2 n_7_5
  · exact cover13 h n_4_2 n_7_6 o_6 p
  · exact cell49 h n_7_7

private theorem cover15 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_2 : Neg r 5 2) (n_7_1 : Neg r 7 1) (o_6 : Outside6 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell51 h n_1_3 n_4_2 n_6_0 n_7_1 p
  · exact cell64 h n_1_3 n_4_2 n_5_2 n_6_1 n_7_1 p
  · exact cell53 h n_1_3 n_3_1 n_4_2 n_6_2 n_7_1 p
  · exact cell65 h n_5_2 n_6_3 n_7_1

private theorem cover16 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_5_2 : Neg r 5 2) (o_6 : Outside6 r) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3 | n_7_4 | n_7_5 | n_7_6 | n_7_7
  · exact cell63 h n_1_3 n_3_1 n_4_2 n_7_0
  · exact cover15 h n_1_3 n_3_1 n_4_2 n_5_2 n_7_1 o_6 p
  · exact cell55 h n_1_3 n_4_2 n_7_2 p
  · exact cell56 h n_4_2 n_7_3
  · exact cell66 h n_3_1 n_4_2 n_5_2 n_7_4
  · exact cell58 h n_4_2 n_7_5
  · exact cell67 h n_4_2 n_5_2 n_7_6
  · exact cell49 h n_7_7

private theorem cover17 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell37 h n_3_1 n_5_0
  · exact cover14 h n_1_3 n_3_1 n_4_2 n_5_1 o_6 o_7 p
  · exact cover16 h n_1_3 n_3_1 n_4_2 n_5_2 o_6 o_7 p
  · exact cell68 h n_4_2 n_5_3

private theorem cover18 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover10 h n_1_3 n_2_2 n_3_1 n_4_0 o_5 o_6 o_7 o_8 p
  · exact cover11 h n_1_3 n_3_1 n_4_1 o_6 p
  · exact cover17 h n_1_3 n_3_1 n_4_2 o_5 o_6 o_7 p
  · exact cell69 h n_2_2 n_4_3

private theorem cover19 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell70 h n_1_3 n_2_3 n_3_1 n_4_0 p
  · exact cell71 h n_2_3 n_3_1 n_4_1 p
  · exact cell72 h n_2_3 n_4_2
  · exact cell11 h n_3_1 n_4_3 p

private theorem cover20 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell13 h n_2_0 n_3_1
  · exact cover5 h n_1_3 n_2_1 n_3_1 o_4 o_6 p
  · exact cover18 h n_1_3 n_2_2 n_3_1 o_4 o_5 o_6 o_7 o_8 p
  · exact cover19 h n_1_3 n_2_3 n_3_1 o_4 p

private theorem cover21 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell7 h n_1_0 n_3_1 p
  · exact cover2 h n_1_1 n_3_1 o_4 p
  · exact cell12 h n_1_2 n_3_1 p
  · exact cover20 h n_1_3 n_3_1 o_2 o_4 o_5 o_6 o_7 o_8 p

private theorem cover22 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_8_0 : Neg r 8 0) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell76 h n_2_2 n_3_3 n_4_0 n_5_0 n_8_0 p
  · exact cell77 h n_2_2 n_3_3 n_5_1 n_8_0 p
  · exact cell78 h n_3_3 n_5_2 p
  · exact cell79 h n_2_2 n_3_3 n_4_0 n_5_3 n_8_0 p

private theorem cover23 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_8_5 : Neg r 8 5) (o_5 : Outside5 r) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell83 h n_3_3 n_5_0 n_8_5
  · exact cell84 h n_5_1 n_8_5
  · exact cell85 h n_5_2 n_8_5
  · exact cell86 h n_3_3 n_5_3 n_8_5

private theorem cover24 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_6_0 : Neg r 6 0) (o_5 : Outside5 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3 | n_8_4 | n_8_5 | n_8_6 | n_8_7
  · exact cover22 h n_2_2 n_3_3 n_4_0 n_8_0 o_5 p
  · exact cell80 h n_3_3 n_6_0 n_8_1
  · exact cell81 h n_3_3 n_8_2
  · exact cell82 h n_2_2 n_3_3 n_8_3 p
  · exact cell32 h n_8_4
  · exact cover23 h n_3_3 n_8_5 o_5
  · exact cell87 h n_4_0 n_8_6
  · exact cell88 h n_6_0 n_8_7

private theorem cover25 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_6_0 : Neg r 6 0) (o_2 : Outside2 r) (o_5 : Outside5 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell74 h n_2_0 n_3_3 n_4_0 p
  · exact cell75 h n_2_1 n_3_3 n_6_0
  · exact cover24 h n_2_2 n_3_3 n_4_0 n_6_0 o_5 o_8 p
  · exact cell89 h n_2_3 n_4_0 n_6_0 p

private theorem cover26 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_6_3 : Neg r 6 3) (n_8_0 : Neg r 8 0) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell93 h n_2_2 n_3_3 n_4_0 n_5_0 n_6_3 n_8_0 p
  · exact cell94 h n_2_2 n_3_3 n_5_1 n_6_3 n_8_0
  · exact cell95 h n_5_2 n_6_3 n_8_0
  · exact cell96 h n_2_2 n_3_3 n_4_0 n_5_3 n_6_3 n_8_0 p

private theorem cover27 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_6_3 : Neg r 6 3) (o_5 : Outside5 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3 | n_8_4 | n_8_5 | n_8_6 | n_8_7
  · exact cover26 h n_2_2 n_3_3 n_4_0 n_6_3 n_8_0 o_5 p
  · exact cell97 h n_2_2 n_4_0 n_8_1 p
  · exact cell81 h n_3_3 n_8_2
  · exact cell82 h n_2_2 n_3_3 n_8_3 p
  · exact cell32 h n_8_4
  · exact cell98 h n_3_3 n_6_3 n_8_5
  · exact cell34 h n_6_3 n_8_6
  · exact cell35 h n_6_3 n_8_7

private theorem cover28 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_6_3 : Neg r 6 3) (o_2 : Outside2 r) (o_5 : Outside5 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell91 h n_2_0 n_3_3 n_4_0 n_6_3 p
  · exact cell92 h n_2_1 n_3_3 n_4_0 p
  · exact cover27 h n_2_2 n_3_3 n_4_0 n_6_3 o_5 o_8 p
  · exact cell99 h n_2_3 n_3_3 n_4_0 p

private theorem cover29 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (o_2 : Outside2 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cover25 h n_3_3 n_4_0 n_6_0 o_2 o_5 o_8 p
  · exact cell26 h n_4_0 n_6_1
  · exact cell90 h n_3_3 n_6_2
  · exact cover28 h n_3_3 n_4_0 n_6_3 o_2 o_5 o_8 p

private theorem cover30 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (n_7_1 : Neg r 7 1) (o_6 : Outside6 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell103 h n_3_3 n_4_2 n_6_0 n_7_1
  · exact cell104 h n_3_3 n_4_2 n_5_1 n_6_1 n_7_1 p
  · exact cell105 h n_3_3 n_4_2 n_6_2
  · exact cell106 h n_3_3 n_4_2 n_5_1 n_6_3 p

private theorem cover31 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (n_5_1 : Neg r 5 1) (o_6 : Outside6 r) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3 | n_7_4 | n_7_5 | n_7_6 | n_7_7
  · exact cell102 h n_3_3 n_4_2 n_5_1 n_7_0
  · exact cover30 h n_3_3 n_4_2 n_5_1 n_7_1 o_6 p
  · exact cell107 h n_3_3 n_4_2 n_7_2
  · exact cell56 h n_4_2 n_7_3
  · exact cell108 h n_3_3 n_4_2 n_5_1 n_7_4
  · exact cell58 h n_4_2 n_7_5
  · exact cell109 h n_3_3 n_7_6
  · exact cell49 h n_7_7

private theorem cover32 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_2 : Neg r 4 2) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell101 h n_3_3 n_4_2 n_5_0 p
  · exact cover31 h n_3_3 n_4_2 n_5_1 o_6 o_7 p
  · exact cell78 h n_3_3 n_5_2 p
  · exact cell110 h n_3_3 n_4_2 n_5_3

private theorem cover33 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover29 h n_3_3 n_4_0 o_2 o_5 o_6 o_8 p
  · exact cell100 h n_3_3 n_4_1 p
  · exact cover32 h n_3_3 n_4_2 o_5 o_6 o_7 p
  · exact cell111 h n_3_3 n_4_3 p

private theorem cover34 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cover1 h n_3_0 o_2 o_5 p
  · exact cover21 h n_3_1 o_1 o_2 o_4 o_5 o_6 o_7 o_8 p
  · exact cell73 h n_3_2 p
  · exact cover33 h n_3_3 o_2 o_4 o_5 o_6 o_7 o_8 p

private theorem cover35 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 1) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell112 h n_0_0 p
  · exact cell113 h n_0_1 p
  · exact cell114 h n_0_2 p
  · exact cell115 h n_0_3 p

private theorem cover36 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 2) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell116 h n_0_0 p
  · exact cell117 h n_0_1 p
  · exact cell118 h n_0_2 p
  · exact cell119 h n_0_3 p

private theorem cover37 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 3) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell120 h n_0_0 p
  · exact cell121 h n_0_1 p
  · exact cell122 h n_0_2 p
  · exact cell123 h n_0_3 p

private theorem cover38 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 4) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell124 h n_0_0 p
  · exact cell125 h n_0_1 p
  · exact cell126 h n_0_2 p
  · exact cell127 h n_0_3 p

private theorem cover39 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 5) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell128 h n_0_0 p
  · exact cell129 h n_0_1 p
  · exact cell130 h n_0_2 p
  · exact cell131 h n_0_3 p

private theorem cover40 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 6) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell132 h n_0_0 p
  · exact cell133 h n_0_1 p
  · exact cell134 h n_0_2 p
  · exact cell135 h n_0_3 p

private theorem cover41 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 7) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell136 h n_0_0 p
  · exact cell137 h n_0_1 p
  · exact cell138 h n_0_2 p
  · exact cell139 h n_0_3 p

private theorem cover42 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 8) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell140 h n_0_0 p
  · exact cell141 h n_0_1 p
  · exact cell142 h n_0_2 p
  · exact cell143 h n_0_3 p

private theorem included0 {r : Register} (h : Frame r) (yes : contains r 0) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 ∨ contains r 7 ∨ contains r 8 := by
  by_contra miss
  have p := positive r h 0 yes
  exact cover34 h (outside1 h (by tauto)) (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside5 h (by tauto)) (outside6 h (by tauto)) (outside7 h (by tauto)) (outside8 h (by tauto)) p

private theorem included1 {r : Register} (h : Frame r) (yes : contains r 1) : contains r 0 := by
  by_contra miss
  have p := positive r h 1 yes
  exact cover35 h (outside0 h (by tauto)) p

private theorem included2 {r : Register} (h : Frame r) (yes : contains r 2) : contains r 0 := by
  by_contra miss
  have p := positive r h 2 yes
  exact cover36 h (outside0 h (by tauto)) p

private theorem included3 {r : Register} (h : Frame r) (yes : contains r 3) : contains r 0 := by
  by_contra miss
  have p := positive r h 3 yes
  exact cover37 h (outside0 h (by tauto)) p

private theorem included4 {r : Register} (h : Frame r) (yes : contains r 4) : contains r 0 := by
  by_contra miss
  have p := positive r h 4 yes
  exact cover38 h (outside0 h (by tauto)) p

private theorem included5 {r : Register} (h : Frame r) (yes : contains r 5) : contains r 0 := by
  by_contra miss
  have p := positive r h 5 yes
  exact cover39 h (outside0 h (by tauto)) p

private theorem included6 {r : Register} (h : Frame r) (yes : contains r 6) : contains r 0 := by
  by_contra miss
  have p := positive r h 6 yes
  exact cover40 h (outside0 h (by tauto)) p

private theorem included7 {r : Register} (h : Frame r) (yes : contains r 7) : contains r 0 := by
  by_contra miss
  have p := positive r h 7 yes
  exact cover41 h (outside0 h (by tauto)) p

private theorem included8 {r : Register} (h : Frame r) (yes : contains r 8) : contains r 0 := by
  by_contra miss
  have p := positive r h 8 yes
  exact cover42 h (outside0 h (by tauto)) p

/-- Both inclusions, for all admissible denominators and every site of the specified checkerboard. -/
theorem coverage (r : Register) (h : Frame r) : (contains r 0) ↔ contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 ∨ contains r 7 ∨ contains r 8 := by
  constructor
  · exact included0 h
  · rintro (t|t|t|t|t|t|t|t)
    · exact included1 h t
    · exact included2 h t
    · exact included3 h t
    · exact included4 h t
    · exact included5 h t
    · exact included6 h t
    · exact included7 h t
    · exact included8 h t

end FLatticePaper.Tiles.BaseCorrectedThreeOneShortEvenSites
