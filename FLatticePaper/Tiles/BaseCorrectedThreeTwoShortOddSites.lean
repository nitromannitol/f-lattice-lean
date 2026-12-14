import FLatticePaper.Tiles.CorrectedFiniteFaces
import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! Both inclusions of the ordinary corrected diagram for base family 3 and exit 2 on odd sites. -/

namespace FLatticePaper.Tiles.BaseCorrectedThreeTwoShortOddSites

open CorrectedFiniteFaces CorrectedLevelTests Lean

abbrev Register := CorrectedRegisterDiagram.Register

structure Frame (r : Register) : Prop where
  f0 : 0 ≤ (r.d-4)
  f1 : r.d%2=0
  f2 : 0 ≤ (r.n-1)
  f3 : 0 ≤ (-r.n+1)
  f4 : 0 ≤ (-r.d+r.f+1)
  f5 : 0 ≤ (r.d-r.f-1)
  f6 : 0 ≤ (r.g-1)
  f7 : 0 ≤ (-r.g+1)
  f8 : 0 ≤ (-r.M+2*r.T+r.d+1)
  f9 : 0 ≤ (r.M-2*r.T-r.d-1)
  f10 : 0 ≤ (r.M-5*r.d-3)
  f11 : 0 ≤ (-r.M+r.S)
  f12 : r.M%2=1
  site0 : (0 ≤ (-r.M-2*r.T-2*r.S+r.Y) ∨ 0 ≤ (r.M+2*r.T+2*r.S-r.Y-2) ∨ 0 ≤ (-r.M-r.T-r.S-r.X+1) ∨ 0 ≤ (r.T+r.S+r.X-1))
  site1 : (0 ≤ (-r.M-r.T-r.S+r.n+r.X-1) ∨ 0 ≤ (r.M+r.T+r.S-r.n-r.X-1) ∨ 0 ≤ (-r.M+r.d+r.n-r.Y+1) ∨ 0 ≤ (-r.d-r.n+r.Y-1))
  site2 : (0 ≤ (-r.M-r.T-r.S+r.n+r.X-1) ∨ 0 ≤ (r.M+r.T+r.S-r.n-r.X-1) ∨ 0 ≤ (r.d+r.n-r.Y+1) ∨ 0 ≤ (-r.M-r.d-r.n+r.Y-1))
  site3 : (0 ≤ (-r.M-2*r.T-2*r.S+r.Y-1) ∨ 0 ≤ (r.M+2*r.T+2*r.S-r.Y-1) ∨ 0 ≤ (-r.X+1) ∨ 0 ≤ (-r.M+r.X-1))
  site4 : (0 ≤ (r.d-r.n+r.Y-2) ∨ 0 ≤ (-r.d+r.n-r.Y) ∨ 0 ≤ (r.M+r.T+r.S-r.d-r.X) ∨ 0 ≤ (-2*r.M-r.T-r.S+r.d+r.X))
  site5 : (0 ≤ (r.T+r.S+r.d-r.n+r.X-2) ∨ 0 ≤ (-r.T-r.S-r.d+r.n-r.X) ∨ 0 ≤ (2*r.T+2*r.S-2*r.d-r.Y-1) ∨ 0 ≤ (-r.M-2*r.T-2*r.S+2*r.d+r.Y+1))
  site6 : (0 ≤ (r.T+r.S+r.d-r.n+r.X-2) ∨ 0 ≤ (-r.T-r.S-r.d+r.n-r.X) ∨ 0 ≤ (r.M+2*r.T+2*r.S-2*r.d-r.Y-1) ∨ 0 ≤ (-2*r.M-2*r.T-2*r.S+2*r.d+r.Y+1))
  site7 : (0 ≤ (r.d-r.n+r.Y-1) ∨ 0 ≤ (-r.d+r.n-r.Y-1) ∨ 0 ≤ (-r.d-r.X) ∨ 0 ≤ (-r.M+r.d+r.X))

/-- The four levels of each polygon and the explicit boundary conditions on each component of the alternate parent. -/
def test (r : Register) : ℕ → ℕ → Test
  | 0, 0 => .line 4 (.sloped (r.d-r.n+r.Y+1) (r.M+2*r.T+2*r.S) (2*r.T+2*r.S+2*r.d+2*r.X))
  | 0, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.Y-1) (r.M+2*r.T+2*r.S) (-2*r.T-2*r.S-2*r.X+2))
  | 0, 2 => .line 4 (.sloped (r.T+r.S+r.d-r.n+r.X) (r.M+2*r.T+2*r.S) (2*r.d+r.Y+1))
  | 0, 3 => .line 4 (.sloped (r.M+r.T+r.S-r.n-r.X) (r.M+2*r.T+2*r.S) (r.d+r.n-r.Y+1))
  | 1, 0 => .line 4 (.sloped (-r.M+r.d-r.n+r.Y) (r.T+r.S) (-r.M+r.d+r.X))
  | 1, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.Y) (r.T+r.S) (r.M-r.X+1))
  | 1, 2 => .line 4 (.sloped (-r.M+r.d-r.n+r.X) (2*r.T+2*r.S) (-r.M+2*r.d+r.Y))
  | 1, 3 => .line 4 (.sloped (r.M+r.T+r.S-r.n-r.X) (2*r.T+2*r.S) (r.M+r.d+r.n-r.Y+1))
  | 2, 0 => .line 4 (.sloped (r.d-r.n+r.Y+1) (r.T+r.S) (r.T+r.S+r.d+r.X))
  | 2, 1 => .line 4 (.sloped (2*r.T+2*r.S-r.Y-1) (r.T+r.S) (-r.T-r.S-r.X+1))
  | 2, 2 => .line 4 (.sloped (r.T+r.S+r.d-r.n+r.X) (2*r.T+2*r.S) (2*r.d+r.Y+1))
  | 2, 3 => .line 4 (.sloped (-r.n-r.X) (2*r.T+2*r.S) (r.d+r.n-r.Y))
  | 3, 0 => .line 4 (.flat (r.d-r.n+r.Y-1))
  | 3, 1 => .line 4 (.flat (r.M-r.Y+1))
  | 3, 2 => .line 4 (.flat (-r.T+r.d-r.n+r.X))
  | 3, 3 => .line 4 (.flat (r.M+r.T+r.S-r.n-r.X))
  | 4, 0 => .line 4 (.flat (-2*r.T-2*r.S+r.d-r.n+r.Y+1))
  | 4, 1 => .line 4 (.flat (r.M+2*r.T+2*r.S-r.Y-1))
  | 4, 2 => .line 4 (.flat (r.T+r.S+r.d-r.n+r.X-1))
  | 4, 3 => .line 4 (.flat (r.M-r.T-r.n-r.X+1))
  | 5, 0 => .line 4 (.sloped (r.d-r.n+r.Y) (r.T) (r.d+r.X))
  | 5, 1 => .line 4 (.sloped (2*r.T-r.Y) (r.T) (-r.X+1))
  | 5, 2 => .line 4 (.sloped (r.d-r.n+r.X) (2*r.T) (2*r.d+r.Y))
  | 5, 3 => .line 4 (.sloped (r.T-r.n-r.X) (2*r.T) (r.d+r.n-r.Y+1))
  | 6, 0 => .line 4 (.sloped (-r.M-2*r.S+r.d-r.n+r.Y+1) (r.T) (-r.M+r.T+r.d+r.X))
  | 6, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.Y-1) (r.T) (r.M-r.T-r.X+1))
  | 6, 2 => .line 4 (.sloped (-r.M+r.T+r.d-r.n+r.X) (2*r.T) (-r.M-2*r.S+2*r.d+r.Y+1))
  | 6, 3 => .line 4 (.sloped (r.M-r.n-r.X) (2*r.T) (r.M+2*r.S+r.d+r.n-r.Y))
  | 7, 0 => .line 4 (.sloped (-2*r.T+r.d-r.n+r.Y) (r.M-r.T) (-r.d-r.X+1))
  | 7, 1 => .line 4 (.sloped (2*r.T+2*r.S-r.Y) (r.M-r.T) (r.X-1))
  | 7, 2 => .line 4 (.flat (r.d-r.n+r.X-1))
  | 7, 3 => .line 4 (.flat (r.M-r.T-r.n-r.X+1))
  | 7, 4 => .boundary ((0 ≤ (r.T+r.n-r.X) ∨ 0 ≤ (-r.T-r.n+r.X-2) ∨ 0 ≤ (2*r.T-r.d-r.n-r.Y) ∨ 0 ≤ (-2*r.T+r.d+r.n+r.Y-2)))
  | 7, 5 => .boundary ((0 ≤ (2*r.T+r.d+r.n-2*r.X+1) ∨ 0 ≤ (-2*r.T-r.d-r.n+2*r.X-3) ∨ 0 ≤ (2*r.T-r.n-r.Y) ∨ 0 ≤ (-2*r.T+r.n+r.Y-2)))
  | 7, 6 => .boundary ((0 ≤ (2*r.T-r.d-r.n-2*r.X+1) ∨ 0 ≤ (-2*r.T+r.d+r.n+2*r.X-3) ∨ 0 ≤ (2*r.T+2*r.S+r.n-r.Y) ∨ 0 ≤ (-2*r.T-2*r.S-r.n+r.Y-2)))
  | 7, 7 => .boundary ((0 ≤ (r.T-r.n-r.X) ∨ 0 ≤ (-r.T+r.n+r.X-2) ∨ 0 ≤ (2*r.T+2*r.S+r.d+r.n-r.Y) ∨ 0 ≤ (-2*r.T-2*r.S-r.d-r.n+r.Y-2)))
  | 8, 0 => .line 4 (.sloped (-r.M+r.d-r.n+r.Y-1) (r.M-r.T) (r.T-r.d-r.X))
  | 8, 1 => .line 4 (.sloped (r.M+2*r.S-r.Y+1) (r.M-r.T) (-r.T+r.X))
  | 8, 2 => .line 4 (.flat (-r.T+r.d-r.n+r.X))
  | 8, 3 => .line 4 (.flat (r.M-r.n-r.X))
  | 8, 4 => .boundary ((0 ≤ (r.T+r.n-r.X) ∨ 0 ≤ (-r.T-r.n+r.X-2) ∨ 0 ≤ (2*r.T-r.d-r.n-r.Y) ∨ 0 ≤ (-2*r.T+r.d+r.n+r.Y-2)))
  | 8, 5 => .boundary ((0 ≤ (2*r.T+r.d+r.n-2*r.X+1) ∨ 0 ≤ (-2*r.T-r.d-r.n+2*r.X-3) ∨ 0 ≤ (2*r.T-r.n-r.Y) ∨ 0 ≤ (-2*r.T+r.n+r.Y-2)))
  | 8, 6 => .boundary ((0 ≤ (2*r.T-r.d-r.n-2*r.X+1) ∨ 0 ≤ (-2*r.T+r.d+r.n+2*r.X-3) ∨ 0 ≤ (2*r.T+2*r.S+r.n-r.Y) ∨ 0 ≤ (-2*r.T-2*r.S-r.n+r.Y-2)))
  | 8, 7 => .boundary ((0 ≤ (r.T-r.n-r.X) ∨ 0 ≤ (-r.T+r.n+r.X-2) ∨ 0 ≤ (2*r.T+2*r.S+r.d+r.n-r.Y) ∨ 0 ≤ (-2*r.T-2*r.S-r.d-r.n+r.Y-2)))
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
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid1 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 1 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid2 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 2 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid3 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 3 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid4 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 4 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid5 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 5 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid6 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 6 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid7 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 7 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid8 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 8 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_,_,_,_,_,_⟩ := h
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
    1 ≤ r.n := by
  normalize_fact b0.f2

private theorem fact2 {r : Register} (b0 : Frame r) :
    1 ≤ r.d - r.n + r.Y ∨ 1 ≤ -r.d + r.n - r.Y ∨ r.X ≤ -r.d ∨ 0 ≤ -r.M + r.d + r.X := by
  normalize_fact b0.site7

private theorem fact3 {r : Register} (b0 : Neg r 2 0) :
    r.d - r.n + r.Y < 0 ∨ r.T + r.S < r.T + r.S + r.d + r.X := by
  normalize_fact b0 6

private theorem fact4 {r : Register} (b0 : Neg r 3 0) :
    r.d - r.n + r.Y < 1 := by
  normalize_fact b0 0

private theorem fact5 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact6 {r : Register} (b0 : Pos r 0) :
    0 < r.d - r.n + r.Y + 1 ∨ 2 * r.T + 2 * r.S + 2 * r.d + 2 * r.X ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 5

private theorem fact7 {r : Register} (b0 : Pos r 0) :
    0 < r.d - r.n + r.Y ∨ 2 * r.T + 2 * r.S + 2 * r.d + 2 * r.X ≤ r.M + 2 * r.T + 2 * r.S := by
  normalize_fact b0 ⟨0,by decide⟩ 6

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    0 < r.T + r.S + r.d - r.n + r.X ∨ 2 * r.d + r.Y + 1 ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 5

private theorem fact9 {r : Register} (b0 : Frame r) :
    r.d % 2 = 0 := by
  normalize_fact b0.f1

private theorem fact10 {r : Register} (b0 : Frame r) :
    r.n ≤ 1 := by
  normalize_fact b0.f3

private theorem fact11 {r : Register} (b0 : Frame r) :
    0 ≤ -r.d + r.f + 1 := by
  normalize_fact b0.f4

private theorem fact12 {r : Register} (b0 : Frame r) :
    1 ≤ r.d - r.f := by
  normalize_fact b0.f5

private theorem fact13 {r : Register} (b0 : Frame r) :
    1 ≤ r.g := by
  normalize_fact b0.f6

private theorem fact14 {r : Register} (b0 : Frame r) :
    r.g ≤ 1 := by
  normalize_fact b0.f7

private theorem fact15 {r : Register} (b0 : Frame r) :
    0 ≤ -r.M + 2 * r.T + r.d + 1 := by
  normalize_fact b0.f8

private theorem fact16 {r : Register} (b0 : Frame r) :
    1 ≤ r.M - 2 * r.T - r.d := by
  normalize_fact b0.f9

private theorem fact17 {r : Register} (b0 : Frame r) :
    3 ≤ r.M - 5 * r.d := by
  normalize_fact b0.f10

private theorem fact18 {r : Register} (b0 : Frame r) :
    r.M ≤ r.S := by
  normalize_fact b0.f11

private theorem fact19 {r : Register} (b0 : Frame r) :
    r.M % 2 = 1 := by
  normalize_fact b0.f12

private theorem fact20 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T + 2 * r.S ≤ 5 + r.Y := by
  normalize_fact b0 0

private theorem fact21 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.T + r.S + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact22 {r : Register} (b0 : Pos r 0) :
    r.X ≤ r.M + r.T + r.S - r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact23 {r : Register} (b0 : Neg r 2 2) :
    r.T + r.S + r.d - r.n + r.X < 1 ∨ 2 * r.T + 2 * r.S < 2 * r.d + r.Y + 1 := by
  normalize_fact b0 6

private theorem fact24 {r : Register} (b0 : Pos r 0) :
    -1 < r.d - r.n + r.Y + 1 ∨ 2 * r.S + (2 * r.T + 2 * r.S + 2 * r.d + 2 * r.X) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    1 ≤ r.M + 2 * r.T + 2 * r.S - r.Y + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact26 {r : Register} (b0 : Neg r 2 3) :
    -r.n ≤ 4 + r.X := by
  normalize_fact b0 0

private theorem fact27 {r : Register} (b0 : Neg r 2 3) :
    -r.n - r.X < 1 ∨ 2 * r.T + 2 * r.S < r.d + r.n - r.Y := by
  normalize_fact b0 6

private theorem fact28 {r : Register} (b0 : Neg r 1 0) :
    -r.M + r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Neg r 3 1) :
    r.M - r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact30 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : Neg r 4 0) :
    -(2 * r.T) - 2 * r.S + r.d - r.n + r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Frame r) :
    1 ≤ -r.M - 2 * r.T - 2 * r.S + r.Y ∨ 1 ≤ r.M + 2 * r.T + 2 * r.S - r.Y ∨ r.X ≤ 1 ∨ r.M + 1 ≤ r.X := by
  normalize_fact b0.site3

private theorem fact33 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S < r.Y ∨ 0 < r.M - r.X + 1 := by
  normalize_fact b0 5

private theorem fact34 {r : Register} (b0 : Neg r 4 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 1 := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Pos r 0) :
    1 < 4 + (r.M + 2 * r.T + 2 * r.S - r.Y) ∨ -(2 * r.T) - 2 * r.S - 2 * r.X + 2 ≤ -(4 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 1

private theorem fact36 {r : Register} (b0 : Pos r 0) :
    1 < 3 + (r.M + 2 * r.T + 2 * r.S - r.Y) ∨ -(2 * r.T) - 2 * r.S - 2 * r.X + 2 ≤ -(3 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 2

private theorem fact37 {r : Register} (b0 : Pos r 0) :
    1 < 2 + (r.M + 2 * r.T + 2 * r.S - r.Y) ∨ -(2 * r.T) - 2 * r.S - 2 * r.X + 2 ≤ -(2 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact38 {r : Register} (b0 : Pos r 0) :
    r.Y < r.M + 2 * r.T + 2 * r.S ∨ 2 * r.S + (-(2 * r.T) - 2 * r.S - 2 * r.X + 2) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact39 {r : Register} (b0 : Pos r 0) :
    r.X < 1 + (r.M + r.T + r.S - r.n) ∨ 2 * r.S + (r.d + r.n - r.Y + 1) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact40 {r : Register} (b0 : Neg r 4 2) :
    r.T + r.S + r.d - r.n + r.X < 1 := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ r.T + r.S < r.M - r.X + 1 := by
  normalize_fact b0 6

private theorem fact42 {r : Register} (b0 : Neg r 4 3) :
    r.M - r.T - r.n - r.X + 1 < 0 := by
  normalize_fact b0 0

private theorem fact43 {r : Register} (b0 : Neg r 2 0) :
    r.d - r.n + r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Neg r 1 2) :
    -r.M + r.d - r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact45 {r : Register} (b0 : Neg r 1 2) :
    -r.M + r.d - r.n + r.X < 1 ∨ 2 * r.T + 2 * r.S < -r.M + 2 * r.d + r.Y := by
  normalize_fact b0 6

private theorem fact46 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T + 2 * r.S - r.Y < 1 ∨ 0 < -r.T - r.S - r.X + 1 := by
  normalize_fact b0 5

private theorem fact47 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T + 2 * r.S - r.Y - 1 < 1 ∨ r.T + r.S < -r.T - r.S - r.X + 1 := by
  normalize_fact b0 6

private theorem fact48 {r : Register} (b0 : Pos r 0) :
    -4 < r.T + r.S + r.d - r.n + r.X ∨ 2 * r.d + r.Y + 1 ≤ -(4 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨2,by decide⟩ 1

private theorem fact49 {r : Register} (b0 : Pos r 0) :
    -3 < r.T + r.S + r.d - r.n + r.X ∨ 2 * r.d + r.Y + 1 ≤ -(3 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨2,by decide⟩ 2

private theorem fact50 {r : Register} (b0 : Pos r 0) :
    -2 < r.T + r.S + r.d - r.n + r.X ∨ 2 * r.d + r.Y + 1 ≤ -(2 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨2,by decide⟩ 3

private theorem fact51 {r : Register} (b0 : Pos r 0) :
    -1 < r.T + r.S + r.d - r.n + r.X ∨ 2 * r.S + (2 * r.d + r.Y + 1) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact52 {r : Register} (b0 : Neg r 1 2) :
    -r.M + r.d - r.n + r.X < 2 ∨ 2 * (2 * r.T + 2 * r.S) < -r.M + 2 * r.d + r.Y := by
  normalize_fact b0 7

private theorem fact53 {r : Register} (b0 : Neg r 8 0) :
    -r.M + r.d - r.n + r.Y ≤ 5 := by
  normalize_fact b0 0

private theorem fact54 {r : Register} (b0 : Neg r 6 0) :
    -r.M - 2 * r.S + r.d - r.n + r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Neg r 8 1) :
    r.M + 2 * r.S < r.Y ∨ r.M < r.X := by
  normalize_fact b0 6

private theorem fact56 {r : Register} (b0 : Neg r 6 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ 0 < r.M - r.T - r.X + 1 := by
  normalize_fact b0 5

private theorem fact57 {r : Register} (b0 : Neg r 8 1) :
    r.M + 2 * r.S - r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Neg r 6 2) :
    -r.M + r.T + r.d - r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Neg r 6 2) :
    -r.M + r.T + r.d - r.n + r.X < 1 ∨ 2 * r.T < -r.M - 2 * r.S + 2 * r.d + r.Y + 1 := by
  normalize_fact b0 6

private theorem fact60 {r : Register} (b0 : Neg r 6 2) :
    -r.M + r.T + r.d - r.n + r.X < 2 ∨ 2 * (2 * r.T) < -r.M - 2 * r.S + 2 * r.d + r.Y + 1 := by
  normalize_fact b0 7

private theorem fact61 {r : Register} (b0 : Neg r 6 3) :
    r.M ≤ 4 + r.X + r.n := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Neg r 6 3) :
    r.M - r.n - r.X < 1 ∨ 2 * r.T < r.M + 2 * r.S + r.d + r.n - r.Y := by
  normalize_fact b0 6

private theorem fact63 {r : Register} (b0 : Neg r 8 2) :
    -r.T + r.d - r.n + r.X < 0 := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Neg r 8 3) :
    r.M - r.n < r.X := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Neg r 8 4) :
    r.T + r.n < r.X ∧ -r.T - r.n + r.X < 2 ∧ 2 * r.T - r.d - r.n < r.Y ∧ -(2 * r.T) + r.d + r.n + r.Y < 2 := by
  normalize_fact b0 0

private theorem fact66 {r : Register} (b0 : Neg r 8 4) :
    r.T + r.n < r.X ∧ -r.T - r.n + r.X < 2 ∧ 2 * r.T - r.d - r.n < r.Y ∧ -(2 * r.T) + r.d + r.n + r.Y < 2 := by
  normalize_fact b0 3

private theorem fact67 {r : Register} (b0 : Neg r 8 5) :
    2 * r.T + r.d + r.n - 2 * r.X + 1 < 0 ∧ -(2 * r.T) - r.d - r.n + 2 * r.X < 3 ∧ 2 * r.T - r.n < r.Y ∧ -(2 * r.T) + r.n + r.Y < 2 := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Neg r 8 5) :
    2 * r.T + r.d + r.n - 2 * r.X + 1 < 0 ∧ -(2 * r.T) - r.d - r.n + 2 * r.X < 3 ∧ 2 * r.T - r.n < r.Y ∧ -(2 * r.T) + r.n + r.Y < 2 := by
  normalize_fact b0 1

private theorem fact69 {r : Register} (b0 : Neg r 8 6) :
    2 * r.T - r.d - r.n - 2 * r.X + 1 < 0 ∧ -(2 * r.T) + r.d + r.n + 2 * r.X < 3 ∧ 2 * r.T + 2 * r.S + r.n < r.Y ∧ -(2 * r.T) - 2 * r.S - r.n + r.Y < 2 := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Neg r 8 6) :
    2 * r.T - r.d - r.n - 2 * r.X + 1 < 0 ∧ -(2 * r.T) + r.d + r.n + 2 * r.X < 3 ∧ 2 * r.T + 2 * r.S + r.n < r.Y ∧ -(2 * r.T) - 2 * r.S - r.n + r.Y < 2 := by
  normalize_fact b0 1

private theorem fact71 {r : Register} (b0 : Neg r 8 7) :
    r.T - r.n < r.X ∧ -r.T + r.n + r.X < 2 ∧ 2 * r.T + 2 * r.S + r.d + r.n < r.Y ∧ -(2 * r.T) - 2 * r.S - r.d - r.n + r.Y < 2 := by
  normalize_fact b0 1

private theorem fact72 {r : Register} (b0 : Frame r) :
    2 ≤ r.T + r.S + r.d - r.n + r.X ∨ r.X ≤ -r.T - r.S - r.d + r.n ∨ 1 ≤ 2 * r.T + 2 * r.S - 2 * r.d - r.Y ∨ 0 ≤ -r.M - 2 * r.T - 2 * r.S + 2 * r.d + r.Y + 1 := by
  normalize_fact b0.site5

private theorem fact73 {r : Register} (b0 : Neg r 2 2) :
    r.T + r.S + r.d - r.n + r.X < 2 ∨ 2 * (2 * r.T + 2 * r.S) < 2 * r.d + r.Y + 1 := by
  normalize_fact b0 7

private theorem fact74 {r : Register} (b0 : Neg r 2 2) :
    r.T + r.S + r.d - r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : Neg r 7 0) :
    -(2 * r.T) + r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Neg r 7 1) :
    2 * r.T + 2 * r.S ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact77 {r : Register} (b0 : Neg r 2 3) :
    -r.n < r.X ∨ r.Y < r.d + r.n := by
  normalize_fact b0 5

private theorem fact78 {r : Register} (b0 : Neg r 7 2) :
    r.d - r.n + r.X < 1 := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Neg r 7 3) :
    r.M - r.T - r.n - r.X + 1 < 0 := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Neg r 8 0) :
    -r.M + r.d - r.n + r.Y < 1 ∨ r.X < r.T - r.d := by
  normalize_fact b0 5

private theorem fact81 {r : Register} (b0 : Neg r 8 4) :
    r.T + r.n < r.X ∧ -r.T - r.n + r.X < 2 ∧ 2 * r.T - r.d - r.n < r.Y ∧ -(2 * r.T) + r.d + r.n + r.Y < 2 := by
  normalize_fact b0 1

private theorem fact82 {r : Register} (b0 : Neg r 8 6) :
    2 * r.T - r.d - r.n - 2 * r.X + 1 < 0 ∧ -(2 * r.T) + r.d + r.n + 2 * r.X < 3 ∧ 2 * r.T + 2 * r.S + r.n < r.Y ∧ -(2 * r.T) - 2 * r.S - r.n + r.Y < 2 := by
  normalize_fact b0 2

private theorem fact83 {r : Register} (b0 : Neg r 8 7) :
    r.T - r.n < r.X ∧ -r.T + r.n + r.X < 2 ∧ 2 * r.T + 2 * r.S + r.d + r.n < r.Y ∧ -(2 * r.T) - 2 * r.S - r.d - r.n + r.Y < 2 := by
  normalize_fact b0 2

private theorem fact84 {r : Register} (b0 : Neg r 7 4) :
    r.T + r.n < r.X ∧ -r.T - r.n + r.X < 2 ∧ 2 * r.T - r.d - r.n < r.Y ∧ -(2 * r.T) + r.d + r.n + r.Y < 2 := by
  normalize_fact b0 3

private theorem fact85 {r : Register} (b0 : Neg r 7 5) :
    2 * r.T + r.d + r.n - 2 * r.X + 1 < 0 ∧ -(2 * r.T) - r.d - r.n + 2 * r.X < 3 ∧ 2 * r.T - r.n < r.Y ∧ -(2 * r.T) + r.n + r.Y < 2 := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Neg r 7 5) :
    2 * r.T + r.d + r.n - 2 * r.X + 1 < 0 ∧ -(2 * r.T) - r.d - r.n + 2 * r.X < 3 ∧ 2 * r.T - r.n < r.Y ∧ -(2 * r.T) + r.n + r.Y < 2 := by
  normalize_fact b0 1

private theorem fact87 {r : Register} (b0 : Neg r 7 6) :
    2 * r.T - r.d - r.n - 2 * r.X + 1 < 0 ∧ -(2 * r.T) + r.d + r.n + 2 * r.X < 3 ∧ 2 * r.T + 2 * r.S + r.n < r.Y ∧ -(2 * r.T) - 2 * r.S - r.n + r.Y < 2 := by
  normalize_fact b0 2

private theorem fact88 {r : Register} (b0 : Neg r 7 7) :
    r.T - r.n < r.X ∧ -r.T + r.n + r.X < 2 ∧ 2 * r.T + 2 * r.S + r.d + r.n < r.Y ∧ -(2 * r.T) - 2 * r.S - r.d - r.n + r.Y < 2 := by
  normalize_fact b0 2

private theorem fact89 {r : Register} (b0 : Frame r) :
    1 ≤ -r.M - r.T - r.S + r.n + r.X ∨ 1 ≤ r.M + r.T + r.S - r.n - r.X ∨ 0 ≤ r.d + r.n - r.Y + 1 ∨ 1 ≤ -r.M - r.d - r.n + r.Y := by
  normalize_fact b0.site2

private theorem fact90 {r : Register} (b0 : Neg r 1 3) :
    r.M + r.T + r.S - r.n < r.X ∨ 0 < r.M + r.d + r.n - r.Y + 1 := by
  normalize_fact b0 5

private theorem fact91 {r : Register} (b0 : Neg r 1 3) :
    r.M + r.T + r.S - r.n - r.X < 1 ∨ 2 * r.T + 2 * r.S < r.M + r.d + r.n - r.Y + 1 := by
  normalize_fact b0 6

private theorem fact92 {r : Register} (b0 : Neg r 2 0) :
    r.d - r.n + r.Y + 1 < 2 ∨ 2 * (r.T + r.S) < r.T + r.S + r.d + r.X := by
  normalize_fact b0 7

private theorem fact93 {r : Register} (b0 : Neg r 3 2) :
    -r.T + r.d - r.n + r.X < 0 := by
  normalize_fact b0 0

private theorem fact94 {r : Register} (b0 : Pos r 0) :
    -4 < r.d - r.n + r.Y + 1 ∨ 2 * r.T + 2 * r.S + 2 * r.d + 2 * r.X ≤ -(4 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨0,by decide⟩ 1

private theorem fact95 {r : Register} (b0 : Pos r 0) :
    -3 < r.d - r.n + r.Y + 1 ∨ 2 * r.T + 2 * r.S + 2 * r.d + 2 * r.X ≤ -(3 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨0,by decide⟩ 2

private theorem fact96 {r : Register} (b0 : Pos r 0) :
    -2 < r.d - r.n + r.Y + 1 ∨ 2 * r.T + 2 * r.S + 2 * r.d + 2 * r.X ≤ -(2 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact97 {r : Register} (b0 : Neg r 5 0) :
    r.d - r.n + r.Y < 1 ∨ r.T < r.d + r.X := by
  normalize_fact b0 6

private theorem fact98 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact99 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - r.Y < 1 ∨ r.X + r.T < 1 := by
  normalize_fact b0 6

private theorem fact100 {r : Register} (b0 : Neg r 7 0) :
    -(2 * r.T) + r.d - r.n + r.Y < 1 ∨ r.M - r.T < -r.d - r.X + 1 := by
  normalize_fact b0 6

private theorem fact101 {r : Register} (b0 : Neg r 5 2) :
    r.d - r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact102 {r : Register} (b0 : Neg r 5 2) :
    r.d - r.n + r.X < 2 ∨ 2 * (2 * r.T) < 2 * r.d + r.Y := by
  normalize_fact b0 7

private theorem fact103 {r : Register} (b0 : Neg r 5 3) :
    r.T - r.n - r.X < 1 ∨ 2 * r.T < r.d + r.n - r.Y + 1 := by
  normalize_fact b0 6

private theorem fact104 {r : Register} (b0 : Neg r 7 4) :
    r.T + r.n < r.X ∧ -r.T - r.n + r.X < 2 ∧ 2 * r.T - r.d - r.n < r.Y ∧ -(2 * r.T) + r.d + r.n + r.Y < 2 := by
  normalize_fact b0 0

private theorem fact105 {r : Register} (b0 : Neg r 3 3) :
    r.M + r.T + r.S - r.n < r.X := by
  normalize_fact b0 0

private theorem fact106 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact107 {r : Register} (b0 : Pos r 1) :
    -4 ≤ -r.M + r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact108 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 5 + r.Y := by
  normalize_fact b0 0

private theorem fact109 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y - 1 < -1 ∨ -(2 * r.T) < 2 * r.S + (-(2 * r.T) - 2 * r.S - 2 * r.X + 2) + r.M := by
  normalize_fact b0 4

private theorem fact110 {r : Register} (b0 : Pos r 1) :
    r.Y ≤ r.M + 2 * r.T + 2 * r.S + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact111 {r : Register} (b0 : Pos r 1) :
    r.Y < 1 + (r.M + 2 * r.T + 2 * r.S) ∨ r.M - r.X + 1 + r.T ≤ -r.S := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact112 {r : Register} (b0 : Pos r 1) :
    1 < -r.M + r.d - r.n + r.X ∨ -r.M + 2 * r.d + r.Y ≤ 2 * r.T + 2 * r.S := by
  normalize_fact b0 ⟨2,by decide⟩ 6

private theorem fact113 {r : Register} (b0 : Pos r 1) :
    r.X < 1 + (r.M + r.T + r.S - r.n) ∨ r.M + r.d + r.n - r.Y + 1 + 2 * r.T ≤ -(2 * r.S) := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact114 {r : Register} (b0 : Neg r 0 2) :
    r.T + r.S + r.d - r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact115 {r : Register} (b0 : Pos r 1) :
    -4 ≤ -r.M + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact116 {r : Register} (b0 : Pos r 1) :
    r.X ≤ r.M + r.T + r.S - r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact117 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T + r.S - r.n < r.X ∨ 0 < r.d + r.n - r.Y + 1 := by
  normalize_fact b0 5

private theorem fact118 {r : Register} (b0 : Pos r 1) :
    r.Y < 2 + (r.M + 2 * r.T + 2 * r.S) ∨ r.M - r.X + 1 ≤ -(2 * (r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact119 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y < 0 ∨ r.M + 2 * r.T + 2 * r.S < 2 * r.T + 2 * r.S + 2 * r.d + 2 * r.X := by
  normalize_fact b0 6

private theorem fact120 {r : Register} (b0 : Pos r 2) :
    -1 < r.d - r.n + r.Y + 1 ∨ r.T + r.S + r.d + r.X + r.T ≤ -r.S := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact121 {r : Register} (b0 : Pos r 2) :
    0 < r.d - r.n + r.Y + 1 ∨ r.T + r.S + r.d + r.X ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 5

private theorem fact122 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.T + r.S + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact123 {r : Register} (b0 : Pos r 2) :
    0 < r.T + r.S + r.d - r.n + r.X ∨ 2 * r.d + r.Y + 1 ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 5

private theorem fact124 {r : Register} (b0 : Pos r 2) :
    r.X < -r.n ∨ r.d + r.n ≤ r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 5

private theorem fact125 {r : Register} (b0 : Pos r 2) :
    1 ≤ 2 * r.T + 2 * r.S - r.Y + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact126 {r : Register} (b0 : Neg r 0 2) :
    r.T + r.S + r.d - r.n + r.X < 1 ∨ r.M + 2 * r.T + 2 * r.S < 2 * r.d + r.Y + 1 := by
  normalize_fact b0 6

private theorem fact127 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact128 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T + r.S ≤ 4 + r.X + r.n := by
  normalize_fact b0 0

private theorem fact129 {r : Register} (b0 : Pos r 2) :
    r.n + r.X ≤ 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact130 {r : Register} (b0 : Frame r) :
    2 ≤ r.d - r.n + r.Y ∨ r.d + r.Y ≤ r.n ∨ r.X ≤ r.M + r.T + r.S - r.d ∨ 0 ≤ -(2 * r.M) - r.T - r.S + r.d + r.X := by
  normalize_fact b0.site4

private theorem fact131 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y + 1 < 2 ∨ 2 * (r.M + 2 * r.T + 2 * r.S) < 2 * r.T + 2 * r.S + 2 * r.d + 2 * r.X := by
  normalize_fact b0 7

private theorem fact132 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y + 1 < 3 ∨ 3 * (r.M + 2 * r.T + 2 * r.S) < 2 * r.T + 2 * r.S + 2 * r.d + 2 * r.X := by
  normalize_fact b0 8

private theorem fact133 {r : Register} (b0 : Pos r 3) :
    1 ≤ r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact134 {r : Register} (b0 : Pos r 3) :
    0 ≤ -r.T + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact135 {r : Register} (b0 : Pos r 3) :
    r.X ≤ r.M + r.T + r.S - r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact136 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.M - r.Y + 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact137 {r : Register} (b0 : Frame r) :
    1 ≤ -r.M - r.T - r.S + r.n + r.X ∨ 1 ≤ r.M + r.T + r.S - r.n - r.X ∨ 0 ≤ -r.M + r.d + r.n - r.Y + 1 ∨ 1 ≤ -r.d - r.n + r.Y := by
  normalize_fact b0.site1

private theorem fact138 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T + r.S - r.n - r.X < 1 ∨ r.M + 2 * r.T + 2 * r.S < r.d + r.n - r.Y + 1 := by
  normalize_fact b0 6

private theorem fact139 {r : Register} (b0 : Pos r 4) :
    0 ≤ -(2 * r.T) - 2 * r.S + r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact140 {r : Register} (b0 : Pos r 4) :
    1 ≤ r.T + r.S + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact141 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.M - r.T - r.n - r.X + 1 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact142 {r : Register} (b0 : Frame r) :
    0 ≤ -r.M - 2 * r.T - 2 * r.S + r.Y ∨ 2 ≤ r.M + 2 * r.T + 2 * r.S - r.Y ∨ 0 ≤ -r.M - r.T - r.S - r.X + 1 ∨ 1 ≤ r.T + r.S + r.X := by
  normalize_fact b0.site0

private theorem fact143 {r : Register} (b0 : Frame r) :
    2 ≤ r.T + r.S + r.d - r.n + r.X ∨ r.X ≤ -r.T - r.S - r.d + r.n ∨ 1 ≤ r.M + 2 * r.T + 2 * r.S - 2 * r.d - r.Y ∨ 0 ≤ -(2 * r.M) - 2 * r.T - 2 * r.S + 2 * r.d + r.Y + 1 := by
  normalize_fact b0.site6

private theorem fact144 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ 0 < -(2 * r.T) - 2 * r.S - 2 * r.X + 2 := by
  normalize_fact b0 5

private theorem fact145 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y - 1 < 1 ∨ r.M + 2 * r.T + 2 * r.S < -(2 * r.T) - 2 * r.S - 2 * r.X + 2 := by
  normalize_fact b0 6

private theorem fact146 {r : Register} (b0 : Pos r 4) :
    1 ≤ r.M + 2 * r.T + 2 * r.S - r.Y := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact147 {r : Register} (b0 : Neg r 0 2) :
    r.T + r.S + r.d - r.n + r.X < 2 ∨ 2 * (r.M + 2 * r.T + 2 * r.S) < 2 * r.d + r.Y + 1 := by
  normalize_fact b0 7

private theorem fact148 {r : Register} (b0 : Pos r 5) :
    -1 < r.d - r.n + r.Y ∨ r.d + r.X ≤ -r.T := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact149 {r : Register} (b0 : Pos r 5) :
    0 < r.d - r.n + r.Y ∨ r.d + r.X ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 5

private theorem fact150 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact151 {r : Register} (b0 : Pos r 5) :
    0 < r.d - r.n + r.X ∨ 2 * r.d + r.Y ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 5

private theorem fact152 {r : Register} (b0 : Pos r 5) :
    r.X < r.T - r.n ∨ r.d + r.n - r.Y + 1 ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 5

private theorem fact153 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact154 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.T - r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact155 {r : Register} (b0 : Pos r 6) :
    -4 ≤ -r.M - 2 * r.S + r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact156 {r : Register} (b0 : Pos r 6) :
    1 ≤ r.M + 2 * r.T + 2 * r.S - r.Y + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact157 {r : Register} (b0 : Pos r 6) :
    r.Y < r.M + 2 * r.T + 2 * r.S ∨ r.M - r.T - r.X + 1 ≤ -r.T := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact158 {r : Register} (b0 : Pos r 6) :
    -4 ≤ -r.M + r.T + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact159 {r : Register} (b0 : Pos r 6) :
    r.X < 1 + (r.M - r.n) ∨ 2 * r.T + (r.M + 2 * r.S + r.d + r.n) ≤ r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact160 {r : Register} (b0 : Pos r 6) :
    r.X ≤ r.M - r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact161 {r : Register} (b0 : Pos r 7) :
    -4 ≤ -(2 * r.T) + r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact162 {r : Register} (b0 : Pos r 7) :
    r.Y ≤ 2 * r.T + 2 * r.S + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact163 {r : Register} (b0 : Pos r 7) :
    1 ≤ r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact164 {r : Register} (b0 : Pos r 7) :
    0 ≤ r.M - r.T - r.n - r.X + 1 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact165 {r : Register} (b0 : Pos r 8) :
    1 ≤ -r.M + r.d - r.n + r.Y + 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact166 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.M + 2 * r.S - r.Y + 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact167 {r : Register} (b0 : Pos r 8) :
    0 ≤ -r.T + r.d - r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact168 {r : Register} (b0 : Pos r 8) :
    r.X ≤ r.M - r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem cell0 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 n_2_0
  have f4 := fact4 n_3_0; have f5 := fact5 p; have f6 := fact6 p; have f7 := fact7 p
  have f8 := fact8 p; have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell1 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact20 n_2_1; have f5 := fact4 n_3_0; have f6 := fact21 p; have f7 := fact22 p
  have f8 := fact9 h; have f9 := fact1 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact16 h
  have f16 := fact19 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell2 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact16 h
  have f4 := fact17 h; have f5 := fact18 h; have f6 := fact19 h; have f7 := fact23 n_2_2
  have f8 := fact4 n_3_0; have f9 := fact24 p; have f10 := fact25 p; have f11 := fact21 p
  have f12 := fact8 p; have f13 := fact22 p; have f14 := fact9 h; have f15 := fact10 h
  have f16 := fact11 h; have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell3 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact15 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact19 h; have f6 := fact2 h; have f7 := fact26 n_2_3
  have f8 := fact27 n_2_3; have f9 := fact4 n_3_0; have f10 := fact6 p; have f11 := fact7 p
  have f12 := fact25 p; have f13 := fact21 p; have f14 := fact9 h; have f15 := fact1 h
  have f16 := fact11 h; have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h
  have f20 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell4 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_1 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact28 n_1_0; have f3 := fact29 n_3_1
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell5 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_0 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact17 h; have f3 := fact30 n_1_1
  have f4 := fact31 n_4_0; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell6 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact32 h
  have f4 := fact33 n_1_1; have f5 := fact29 n_3_1; have f6 := fact34 n_4_1; have f7 := fact25 p
  have f8 := fact35 p; have f9 := fact36 p; have f10 := fact37 p; have f11 := fact38 p
  have f12 := fact22 p; have f13 := fact39 p; have f14 := fact9 h; have f15 := fact10 h
  have f16 := fact11 h; have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h
  have f20 := fact15 h; have f21 := fact16 h; have f22 := fact18 h; have f23 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell7 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact40 n_4_2; have f3 := fact5 p
  have f4 := fact8 p; have f5 := fact9 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell8 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact10 h; have f3 := fact16 h
  have f4 := fact17 h; have f5 := fact18 h; have f6 := fact32 h; have f7 := fact33 n_1_1
  have f8 := fact41 n_1_1; have f9 := fact29 n_3_1; have f10 := fact42 n_4_3; have f11 := fact35 p
  have f12 := fact36 p; have f13 := fact37 p; have f14 := fact21 p; have f15 := fact22 p
  have f16 := fact39 p; have f17 := fact9 h; have f18 := fact11 h; have f19 := fact12 h
  have f20 := fact13 h; have f21 := fact14 h; have f22 := fact15 h; have f23 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell9 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact17 h; have f3 := fact43 n_2_0
  have f4 := fact29 n_3_1; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell10 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact17 h; have f3 := fact44 n_1_2
  have f4 := fact45 n_1_2; have f5 := fact20 n_2_1; have f6 := fact46 n_2_1; have f7 := fact47 n_2_1
  have f8 := fact29 n_3_1; have f9 := fact31 n_4_0; have f10 := fact25 p; have f11 := fact21 p
  have f12 := fact48 p; have f13 := fact49 p; have f14 := fact50 p; have f15 := fact51 p
  have f16 := fact8 p; have f17 := fact22 p; have f18 := fact9 h; have f19 := fact1 h
  have f20 := fact11 h; have f21 := fact12 h; have f22 := fact13 h; have f23 := fact14 h
  have f24 := fact15 h; have f25 := fact16 h; have f26 := fact18 h; have f27 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell11 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact15 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact32 h; have f6 := fact44 n_1_2; have f7 := fact52 n_1_2
  have f8 := fact29 n_3_1; have f9 := fact34 n_4_1; have f10 := fact25 p; have f11 := fact35 p
  have f12 := fact36 p; have f13 := fact37 p; have f14 := fact38 p; have f15 := fact22 p
  have f16 := fact9 h; have f17 := fact1 h; have f18 := fact11 h; have f19 := fact12 h
  have f20 := fact13 h; have f21 := fact14 h; have f22 := fact16 h; have f23 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell12 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_1 : Neg r 2 1) (n_4_3 : Neg r 4 3) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact44 n_1_2; have f5 := fact20 n_2_1; have f6 := fact42 n_4_3; have f7 := fact53 n_8_0
  have f8 := fact9 h; have f9 := fact1 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h; have f15 := fact16 h
  have f16 := fact19 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell13 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_6_0 : Neg r 6 0) (n_8_1 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact15 h; have f3 := fact17 h
  have f4 := fact45 n_1_2; have f5 := fact54 n_6_0; have f6 := fact55 n_8_1; have f7 := fact9 h
  have f8 := fact1 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact16 h; have f14 := fact18 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell14 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_6_1 : Neg r 6 1) (n_8_1 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact16 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact32 h; have f6 := fact44 n_1_2; have f7 := fact52 n_1_2
  have f8 := fact29 n_3_1; have f9 := fact42 n_4_3; have f10 := fact56 n_6_1
  have f11 := fact57 n_8_1; have f12 := fact25 p; have f13 := fact35 p; have f14 := fact36 p
  have f15 := fact37 p; have f16 := fact22 p; have f17 := fact9 h; have f18 := fact1 h
  have f19 := fact11 h; have f20 := fact12 h; have f21 := fact13 h; have f22 := fact14 h
  have f23 := fact15 h; have f24 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell15 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_6_2 : Neg r 6 2) (n_8_1 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact15 h; have f3 := fact17 h
  have f4 := fact44 n_1_2; have f5 := fact29 n_3_1; have f6 := fact42 n_4_3; have f7 := fact58 n_6_2
  have f8 := fact59 n_6_2; have f9 := fact60 n_6_2; have f10 := fact57 n_8_1; have f11 := fact25 p
  have f12 := fact35 p; have f13 := fact36 p; have f14 := fact37 p; have f15 := fact22 p
  have f16 := fact9 h; have f17 := fact1 h; have f18 := fact11 h; have f19 := fact12 h
  have f20 := fact13 h; have f21 := fact14 h; have f22 := fact16 h; have f23 := fact18 h
  have f24 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell16 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_6_3 : Neg r 6 3) (n_8_1 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact44 n_1_2; have f5 := fact52 n_1_2; have f6 := fact29 n_3_1; have f7 := fact42 n_4_3
  have f8 := fact61 n_6_3; have f9 := fact62 n_6_3; have f10 := fact57 n_8_1
  have f11 := fact55 n_8_1; have f12 := fact35 p; have f13 := fact36 p; have f14 := fact37 p
  have f15 := fact22 p; have f16 := fact9 h; have f17 := fact1 h; have f18 := fact11 h
  have f19 := fact12 h; have f20 := fact13 h; have f21 := fact14 h; have f22 := fact15 h
  have f23 := fact16 h; have f24 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell17 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_2 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact16 h; have f3 := fact42 n_4_3
  have f4 := fact63 n_8_2; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell18 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_3 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact44 n_1_2; have f5 := fact45 n_1_2; have f6 := fact52 n_1_2; have f7 := fact29 n_3_1
  have f8 := fact42 n_4_3; have f9 := fact64 n_8_3; have f10 := fact36 p; have f11 := fact37 p
  have f12 := fact22 p; have f13 := fact9 h; have f14 := fact1 h; have f15 := fact11 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  have f20 := fact16 h; have f21 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell19 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_4 : Neg r 8 4) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact44 n_1_2; have f3 := fact20 n_2_1
  have f4 := fact29 n_3_1; have f5 := fact42 n_4_3; have f6 := fact65 n_8_4; have f7 := fact66 n_8_4
  have f8 := fact9 h; have f9 := fact1 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact17 h; have f18 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell20 {r : Register} (h : Frame r) (n_8_5 : Neg r 8 5) : False := by
  have f0 := fact9 h; have f1 := fact1 h; have f2 := fact10 h; have f3 := fact67 n_8_5
  have f4 := fact68 n_8_5; have f5 := fact0 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell21 {r : Register} (h : Frame r) (n_8_6 : Neg r 8 6) : False := by
  have f0 := fact9 h; have f1 := fact1 h; have f2 := fact10 h; have f3 := fact69 n_8_6
  have f4 := fact70 n_8_6; have f5 := fact0 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell22 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_7 : Neg r 8 7) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact42 n_4_3; have f3 := fact71 n_8_7
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell23 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact10 h; have f3 := fact15 h
  have f4 := fact17 h; have f5 := fact18 h; have f6 := fact72 h; have f7 := fact23 n_2_2
  have f8 := fact73 n_2_2; have f9 := fact31 n_4_0; have f10 := fact5 p; have f11 := fact8 p
  have f12 := fact22 p; have f13 := fact9 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact16 h; have f19 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell24 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact17 h; have f3 := fact44 n_1_2
  have f4 := fact74 n_2_2; have f5 := fact29 n_3_1; have f6 := fact34 n_4_1; have f7 := fact25 p
  have f8 := fact35 p; have f9 := fact36 p; have f10 := fact37 p; have f11 := fact38 p
  have f12 := fact22 p; have f13 := fact9 h; have f14 := fact1 h; have f15 := fact11 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  have f20 := fact16 h; have f21 := fact18 h; have f22 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell25 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_3 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact74 n_2_2; have f5 := fact42 n_4_3; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell26 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_7_0 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact16 h; have f3 := fact29 n_3_1
  have f4 := fact75 n_7_0; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell27 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact31 n_4_0; have f3 := fact76 n_7_1
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell28 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_7_2 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact17 h; have f3 := fact77 n_2_3
  have f4 := fact29 n_3_1; have f5 := fact78 n_7_2; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact18 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell29 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_7_3 : Neg r 7 3) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact16 h; have f3 := fact29 n_3_1
  have f4 := fact79 n_7_3; have f5 := fact80 n_8_0; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell30 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_8_1 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact16 h; have f3 := fact31 n_4_0
  have f4 := fact57 n_8_1; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell31 {r : Register} (h : Frame r) (n_7_3 : Neg r 7 3) (n_8_2 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact16 h; have f3 := fact79 n_7_3
  have f4 := fact63 n_8_2; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell32 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_0 : Neg r 4 0) (n_8_3 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact17 h; have f3 := fact45 n_1_2
  have f4 := fact31 n_4_0; have f5 := fact64 n_8_3; have f6 := fact25 p; have f7 := fact9 h
  have f8 := fact1 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact18 h
  have f16 := fact19 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell33 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_7_3 : Neg r 7 3) (n_8_4 : Neg r 8 4) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact29 n_3_1; have f3 := fact79 n_7_3
  have f4 := fact81 n_8_4; have f5 := fact66 n_8_4; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell34 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_8_6 : Neg r 8 6) : False := by
  have f0 := fact0 h; have f1 := fact31 n_4_0; have f2 := fact82 n_8_6; have f3 := fact9 h
  have f4 := fact1 h; have f5 := fact10 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell35 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_8_7 : Neg r 8 7) : False := by
  have f0 := fact0 h; have f1 := fact31 n_4_0; have f2 := fact83 n_8_7; have f3 := fact9 h
  have f4 := fact1 h; have f5 := fact10 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell36 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_7_4 : Neg r 7 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact16 h; have f3 := fact29 n_3_1
  have f4 := fact84 n_7_4; have f5 := fact9 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell37 {r : Register} (h : Frame r) (n_7_5 : Neg r 7 5) : False := by
  have f0 := fact9 h; have f1 := fact1 h; have f2 := fact10 h; have f3 := fact85 n_7_5
  have f4 := fact86 n_7_5; have f5 := fact0 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell38 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_7_6 : Neg r 7 6) : False := by
  have f0 := fact0 h; have f1 := fact31 n_4_0; have f2 := fact87 n_7_6; have f3 := fact9 h
  have f4 := fact1 h; have f5 := fact10 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell39 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_7_7 : Neg r 7 7) : False := by
  have f0 := fact0 h; have f1 := fact31 n_4_0; have f2 := fact88 n_7_7; have f3 := fact9 h
  have f4 := fact1 h; have f5 := fact10 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell40 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_2 : Neg r 4 2) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact15 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact26 n_2_3; have f6 := fact40 n_4_2; have f7 := fact9 h
  have f8 := fact1 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact16 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell41 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact16 h; have f3 := fact29 n_3_1
  have f4 := fact42 n_4_3; have f5 := fact80 n_8_0; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell42 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_4 : Neg r 8 4) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact29 n_3_1; have f3 := fact42 n_4_3
  have f4 := fact81 n_8_4; have f5 := fact66 n_8_4; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact17 h; have f15 := fact18 h
  have f16 := fact19 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell43 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact10 h; have f3 := fact15 h
  have f4 := fact17 h; have f5 := fact18 h; have f6 := fact89 h; have f7 := fact90 n_1_3
  have f8 := fact91 n_1_3; have f9 := fact29 n_3_1; have f10 := fact25 p; have f11 := fact35 p
  have f12 := fact36 p; have f13 := fact21 p; have f14 := fact22 p; have f15 := fact39 p
  have f16 := fact9 h; have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h
  have f20 := fact14 h; have f21 := fact16 h; have f22 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell44 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact10 h; have f3 := fact16 h
  have f4 := fact17 h; have f5 := fact18 h; have f6 := fact2 h; have f7 := fact3 n_2_0
  have f8 := fact92 n_2_0; have f9 := fact93 n_3_2; have f10 := fact31 n_4_0
  have f11 := fact75 n_7_0; have f12 := fact5 p; have f13 := fact94 p; have f14 := fact95 p
  have f15 := fact96 p; have f16 := fact6 p; have f17 := fact21 p; have f18 := fact8 p
  have f19 := fact22 p; have f20 := fact9 h; have f21 := fact11 h; have f22 := fact12 h
  have f23 := fact13 h; have f24 := fact14 h; have f25 := fact15 h; have f26 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell45 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_7_0 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact20 n_2_1; have f5 := fact75 n_7_0; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell46 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact10 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact23 n_2_2; have f6 := fact31 n_4_0; have f7 := fact75 n_7_0
  have f8 := fact5 p; have f9 := fact8 p; have f10 := fact9 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell47 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_5_0 : Neg r 5 0) (n_7_0 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact16 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact2 h; have f6 := fact26 n_2_3; have f7 := fact27 n_2_3
  have f8 := fact93 n_3_2; have f9 := fact31 n_4_0; have f10 := fact97 n_5_0
  have f11 := fact75 n_7_0; have f12 := fact5 p; have f13 := fact94 p; have f14 := fact95 p
  have f15 := fact96 p; have f16 := fact24 p; have f17 := fact6 p; have f18 := fact21 p
  have f19 := fact9 h; have f20 := fact1 h; have f21 := fact11 h; have f22 := fact12 h
  have f23 := fact13 h; have f24 := fact14 h; have f25 := fact15 h; have f26 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell48 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_5_1 : Neg r 5 1) (n_7_0 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact15 h; have f3 := fact16 h
  have f4 := fact17 h; have f5 := fact26 n_2_3; have f6 := fact77 n_2_3; have f7 := fact93 n_3_2
  have f8 := fact98 n_5_1; have f9 := fact99 n_5_1; have f10 := fact100 n_7_0; have f11 := fact9 h
  have f12 := fact1 h; have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact18 h; have f18 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell49 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_5_2 : Neg r 5 2) (n_7_0 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact15 h; have f3 := fact16 h
  have f4 := fact17 h; have f5 := fact18 h; have f6 := fact26 n_2_3; have f7 := fact27 n_2_3
  have f8 := fact93 n_3_2; have f9 := fact31 n_4_0; have f10 := fact101 n_5_2
  have f11 := fact102 n_5_2; have f12 := fact75 n_7_0; have f13 := fact100 n_7_0
  have f14 := fact5 p; have f15 := fact96 p; have f16 := fact24 p; have f17 := fact6 p
  have f18 := fact21 p; have f19 := fact9 h; have f20 := fact1 h; have f21 := fact11 h
  have f22 := fact12 h; have f23 := fact13 h; have f24 := fact14 h; have f25 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell50 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_5_3 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact15 h; have f3 := fact17 h
  have f4 := fact93 n_3_2; have f5 := fact103 n_5_3; have f6 := fact5 p; have f7 := fact9 h
  have f8 := fact1 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact16 h; have f14 := fact18 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell51 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_7_2 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact10 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 n_2_0; have f6 := fact92 n_2_0; have f7 := fact78 n_7_2
  have f8 := fact5 p; have f9 := fact6 p; have f10 := fact8 p; have f11 := fact9 h
  have f12 := fact11 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact16 h; have f18 := fact18 h; have f19 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell52 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_7_2 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact10 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact20 n_2_1; have f6 := fact46 n_2_1; have f7 := fact47 n_2_1
  have f8 := fact93 n_3_2; have f9 := fact31 n_4_0; have f10 := fact78 n_7_2; have f11 := fact21 p
  have f12 := fact48 p; have f13 := fact49 p; have f14 := fact50 p; have f15 := fact51 p
  have f16 := fact8 p; have f17 := fact9 h; have f18 := fact11 h; have f19 := fact12 h
  have f20 := fact13 h; have f21 := fact14 h; have f22 := fact15 h; have f23 := fact16 h
  have f24 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell53 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact10 h; have f3 := fact15 h
  have f4 := fact17 h; have f5 := fact18 h; have f6 := fact72 h; have f7 := fact23 n_2_2
  have f8 := fact73 n_2_2; have f9 := fact31 n_4_0; have f10 := fact5 p; have f11 := fact25 p
  have f12 := fact8 p; have f13 := fact9 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact16 h; have f19 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell54 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_7_2 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact26 n_2_3; have f5 := fact77 n_2_3; have f6 := fact27 n_2_3; have f7 := fact93 n_3_2
  have f8 := fact78 n_7_2; have f9 := fact6 p; have f10 := fact21 p; have f11 := fact9 h
  have f12 := fact1 h; have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact15 h; have f18 := fact16 h; have f19 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell55 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_3 : Neg r 7 3) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact16 h; have f3 := fact93 n_3_2
  have f4 := fact79 n_7_3; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell56 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_4 : Neg r 7 4) : False := by
  have f0 := fact0 h; have f1 := fact93 n_3_2; have f2 := fact104 n_7_4; have f3 := fact9 h
  have f4 := fact1 h; have f5 := fact10 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact14 h; have f10 := fact15 h; have f11 := fact16 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell57 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact16 h; have f3 := fact93 n_3_2
  have f4 := fact34 n_4_1; have f5 := fact38 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell58 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_3 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact10 h; have f2 := fact16 h; have f3 := fact93 n_3_2
  have f4 := fact42 n_4_3; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact17 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell59 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact105 n_3_3; have f3 := fact25 p
  have f4 := fact39 p; have f5 := fact9 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact17 h; have f14 := fact18 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell60 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact106 n_0_0; have f3 := fact107 p
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell61 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact108 n_0_1
  have f4 := fact109 n_0_1; have f5 := fact110 p; have f6 := fact111 p; have f7 := fact112 p
  have f8 := fact113 p; have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact18 h; have f18 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell62 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact114 n_0_2
  have f4 := fact115 p; have f5 := fact116 p; have f6 := fact9 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact18 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell63 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact117 n_0_3; have f6 := fact107 p; have f7 := fact118 p
  have f8 := fact116 p; have f9 := fact113 p; have f10 := fact9 h; have f11 := fact10 h
  have f12 := fact11 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact16 h; have f17 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell64 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact106 n_0_0; have f6 := fact119 n_0_0; have f7 := fact120 p
  have f8 := fact121 p; have f9 := fact122 p; have f10 := fact123 p; have f11 := fact124 p
  have f12 := fact9 h; have f13 := fact10 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact16 h; have f19 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell65 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact108 n_0_1; have f3 := fact125 p
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell66 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact126 n_0_2
  have f4 := fact127 p; have f5 := fact125 p; have f6 := fact123 p; have f7 := fact9 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact18 h
  have f16 := fact19 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell67 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact128 n_0_3
  have f4 := fact122 p; have f5 := fact129 p; have f6 := fact9 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact18 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell68 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact130 h; have f5 := fact131 n_0_0; have f6 := fact132 n_0_0; have f7 := fact133 p
  have f8 := fact134 p; have f9 := fact135 p; have f10 := fact0 h; have f11 := fact9 h
  have f12 := fact10 h; have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact16 h; have f18 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell69 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact19 h; have f5 := fact108 n_0_1; have f6 := fact133 p; have f7 := fact136 p
  have f8 := fact0 h; have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell70 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact19 h; have f5 := fact114 n_0_2; have f6 := fact133 p; have f7 := fact136 p
  have f8 := fact134 p; have f9 := fact0 h; have f10 := fact9 h; have f11 := fact10 h
  have f12 := fact11 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact16 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell71 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact9 h; have f1 := fact1 h; have f2 := fact10 h; have f3 := fact15 h
  have f4 := fact17 h; have f5 := fact18 h; have f6 := fact137 h; have f7 := fact130 h
  have f8 := fact117 n_0_3; have f9 := fact138 n_0_3; have f10 := fact133 p; have f11 := fact135 p
  have f12 := fact0 h; have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact16 h; have f18 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell72 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact106 n_0_0; have f5 := fact139 p; have f6 := fact140 p; have f7 := fact141 p
  have f8 := fact0 h; have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact16 h
  have f16 := fact19 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell73 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact142 h; have f5 := fact143 h; have f6 := fact144 n_0_1; have f7 := fact145 n_0_1
  have f8 := fact139 p; have f9 := fact146 p; have f10 := fact140 p; have f11 := fact141 p
  have f12 := fact0 h; have f13 := fact9 h; have f14 := fact10 h; have f15 := fact11 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact16 h
  have f20 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell74 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact15 h; have f1 := fact17 h; have f2 := fact18 h; have f3 := fact143 h
  have f4 := fact126 n_0_2; have f5 := fact147 n_0_2; have f6 := fact146 p; have f7 := fact140 p
  have f8 := fact0 h; have f9 := fact9 h; have f10 := fact1 h; have f11 := fact10 h
  have f12 := fact11 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact16 h; have f17 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell75 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact128 n_0_3; have f5 := fact141 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact16 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell76 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact16 h
  have f4 := fact17 h; have f5 := fact18 h; have f6 := fact106 n_0_0; have f7 := fact119 n_0_0
  have f8 := fact131 n_0_0; have f9 := fact148 p; have f10 := fact149 p; have f11 := fact150 p
  have f12 := fact151 p; have f13 := fact152 p; have f14 := fact9 h; have f15 := fact10 h
  have f16 := fact11 h; have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h
  have f20 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell77 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact18 h; have f3 := fact108 n_0_1
  have f4 := fact153 p; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell78 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact114 n_0_2; have f5 := fact150 p; have f6 := fact154 p; have f7 := fact9 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell79 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact18 h; have f3 := fact128 n_0_3
  have f4 := fact154 p; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell80 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact18 h; have f3 := fact106 n_0_0
  have f4 := fact155 p; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell81 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact144 n_0_1; have f5 := fact156 p; have f6 := fact157 p; have f7 := fact158 p
  have f8 := fact159 p; have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  have f16 := fact16 h; have f17 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell82 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact18 h; have f3 := fact114 n_0_2
  have f4 := fact158 p; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact15 h; have f13 := fact16 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell83 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact128 n_0_3; have f5 := fact158 p; have f6 := fact160 p; have f7 := fact9 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h; have f14 := fact16 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell84 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact106 n_0_0
  have f4 := fact161 p; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact16 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell85 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact108 n_0_1; have f3 := fact162 p
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell86 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact1 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact114 n_0_2; have f5 := fact163 p; have f6 := fact164 p; have f7 := fact0 h
  have f8 := fact9 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact16 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell87 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact128 n_0_3; have f5 := fact164 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact16 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell88 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact17 h; have f2 := fact106 n_0_0; have f3 := fact165 p
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact15 h
  have f12 := fact16 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell89 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact108 n_0_1
  have f4 := fact166 p; have f5 := fact9 h; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact14 h
  have f12 := fact16 h; have f13 := fact18 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell90 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact1 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact114 n_0_2; have f5 := fact167 p; have f6 := fact168 p; have f7 := fact0 h
  have f8 := fact9 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact16 h; have f15 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell91 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact15 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact128 n_0_3; have f5 := fact168 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact16 h; have f14 := fact19 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cover0 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (o_2 : Outside2 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell0 h n_2_0 n_3_0 p
  · exact cell1 h n_2_1 n_3_0 p
  · exact cell2 h n_2_2 n_3_0 p
  · exact cell3 h n_2_3 n_3_0 p

private theorem cover1 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell5 h n_1_1 n_4_0
  · exact cell6 h n_1_1 n_3_1 n_4_1 p
  · exact cell7 h n_4_2 p
  · exact cell8 h n_1_1 n_3_1 n_4_3 p

private theorem cover2 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (o_6 : Outside6 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell13 h n_1_2 n_6_0 n_8_1
  · exact cell14 h n_1_2 n_3_1 n_4_3 n_6_1 n_8_1 p
  · exact cell15 h n_1_2 n_3_1 n_4_3 n_6_2 n_8_1 p
  · exact cell16 h n_1_2 n_3_1 n_4_3 n_6_3 n_8_1 p

private theorem cover3 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (o_6 : Outside6 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3 | n_8_4 | n_8_5 | n_8_6 | n_8_7
  · exact cell12 h n_1_2 n_2_1 n_4_3 n_8_0
  · exact cover2 h n_1_2 n_3_1 n_4_3 n_8_1 o_6 p
  · exact cell17 h n_4_3 n_8_2
  · exact cell18 h n_1_2 n_3_1 n_4_3 n_8_3 p
  · exact cell19 h n_1_2 n_2_1 n_3_1 n_4_3 n_8_4
  · exact cell20 h n_8_5
  · exact cell21 h n_8_6
  · exact cell22 h n_4_3 n_8_7

private theorem cover4 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell10 h n_1_2 n_2_1 n_3_1 n_4_0 p
  · exact cell11 h n_1_2 n_3_1 n_4_1 p
  · exact cell7 h n_4_2 p
  · exact cover3 h n_1_2 n_2_1 n_3_1 n_4_3 o_6 o_8 p

private theorem cover5 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell23 h n_2_2 n_4_0 p
  · exact cell24 h n_1_2 n_2_2 n_3_1 n_4_1 p
  · exact cell7 h n_4_2 p
  · exact cell25 h n_2_2 n_4_3

private theorem cover6 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3 | n_8_4 | n_8_5 | n_8_6 | n_8_7
  · exact cell29 h n_3_1 n_7_3 n_8_0
  · exact cell30 h n_4_0 n_8_1
  · exact cell31 h n_7_3 n_8_2
  · exact cell32 h n_1_2 n_4_0 n_8_3 p
  · exact cell33 h n_3_1 n_7_3 n_8_4
  · exact cell20 h n_8_5
  · exact cell34 h n_4_0 n_8_6
  · exact cell35 h n_4_0 n_8_7

private theorem cover7 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3 | n_7_4 | n_7_5 | n_7_6 | n_7_7
  · exact cell26 h n_3_1 n_7_0
  · exact cell27 h n_4_0 n_7_1
  · exact cell28 h n_2_3 n_3_1 n_7_2
  · exact cover6 h n_1_2 n_3_1 n_4_0 n_7_3 o_8 p
  · exact cell36 h n_3_1 n_7_4
  · exact cell37 h n_7_5
  · exact cell38 h n_4_0 n_7_6
  · exact cell39 h n_4_0 n_7_7

private theorem cover8 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (o_6 : Outside6 r) (p : Pos r 0) : False := by
  rcases o_6 with n_6_0 | n_6_1 | n_6_2 | n_6_3
  · exact cell13 h n_1_2 n_6_0 n_8_1
  · exact cell14 h n_1_2 n_3_1 n_4_3 n_6_1 n_8_1 p
  · exact cell15 h n_1_2 n_3_1 n_4_3 n_6_2 n_8_1 p
  · exact cell16 h n_1_2 n_3_1 n_4_3 n_6_3 n_8_1 p

private theorem cover9 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (o_6 : Outside6 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3 | n_8_4 | n_8_5 | n_8_6 | n_8_7
  · exact cell41 h n_3_1 n_4_3 n_8_0
  · exact cover8 h n_1_2 n_3_1 n_4_3 n_8_1 o_6 p
  · exact cell17 h n_4_3 n_8_2
  · exact cell18 h n_1_2 n_3_1 n_4_3 n_8_3 p
  · exact cell42 h n_3_1 n_4_3 n_8_4
  · exact cell20 h n_8_5
  · exact cell21 h n_8_6
  · exact cell22 h n_4_3 n_8_7

private theorem cover10 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover7 h n_1_2 n_2_3 n_3_1 n_4_0 o_7 o_8 p
  · exact cell11 h n_1_2 n_3_1 n_4_1 p
  · exact cell40 h n_2_3 n_4_2
  · exact cover9 h n_1_2 n_3_1 n_4_3 o_6 o_8 p

private theorem cover11 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell9 h n_2_0 n_3_1
  · exact cover4 h n_1_2 n_2_1 n_3_1 o_4 o_6 o_8 p
  · exact cover5 h n_1_2 n_2_2 n_3_1 o_4 p
  · exact cover10 h n_1_2 n_2_3 n_3_1 o_4 o_6 o_7 o_8 p

private theorem cover12 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell4 h n_1_0 n_3_1
  · exact cover1 h n_1_1 n_3_1 o_4 p
  · exact cover11 h n_1_2 n_3_1 o_2 o_4 o_6 o_7 o_8 p
  · exact cell43 h n_1_3 n_3_1 p

private theorem cover13 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_5 with n_5_0 | n_5_1 | n_5_2 | n_5_3
  · exact cell47 h n_2_3 n_3_2 n_4_0 n_5_0 n_7_0 p
  · exact cell48 h n_2_3 n_3_2 n_5_1 n_7_0
  · exact cell49 h n_2_3 n_3_2 n_4_0 n_5_2 n_7_0 p
  · exact cell50 h n_3_2 n_5_3 p

private theorem cover14 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (o_2 : Outside2 r) (o_5 : Outside5 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell44 h n_2_0 n_3_2 n_4_0 n_7_0 p
  · exact cell45 h n_2_1 n_7_0
  · exact cell46 h n_2_2 n_4_0 n_7_0 p
  · exact cover13 h n_2_3 n_3_2 n_4_0 n_7_0 o_5 p

private theorem cover15 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_7_2 : Neg r 7 2) (o_2 : Outside2 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell51 h n_2_0 n_7_2 p
  · exact cell52 h n_2_1 n_3_2 n_4_0 n_7_2 p
  · exact cell53 h n_2_2 n_4_0 p
  · exact cell54 h n_2_3 n_3_2 n_7_2 p

private theorem cover16 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (o_2 : Outside2 r) (o_5 : Outside5 r) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3 | n_7_4 | n_7_5 | n_7_6 | n_7_7
  · exact cover14 h n_3_2 n_4_0 n_7_0 o_2 o_5 p
  · exact cell27 h n_4_0 n_7_1
  · exact cover15 h n_3_2 n_4_0 n_7_2 o_2 p
  · exact cell55 h n_3_2 n_7_3
  · exact cell56 h n_3_2 n_7_4
  · exact cell37 h n_7_5
  · exact cell38 h n_4_0 n_7_6
  · exact cell39 h n_4_0 n_7_7

private theorem cover17 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover16 h n_3_2 n_4_0 o_2 o_5 o_7 p
  · exact cell57 h n_3_2 n_4_1 p
  · exact cell7 h n_4_2 p
  · exact cell58 h n_3_2 n_4_3

private theorem cover18 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_5 : Outside5 r) (o_6 : Outside6 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cover0 h n_3_0 o_2 p
  · exact cover12 h n_3_1 o_1 o_2 o_4 o_6 o_7 o_8 p
  · exact cover17 h n_3_2 o_2 o_4 o_5 o_7 p
  · exact cell59 h n_3_3 p

private theorem cover19 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 1) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell60 h n_0_0 p
  · exact cell61 h n_0_1 p
  · exact cell62 h n_0_2 p
  · exact cell63 h n_0_3 p

private theorem cover20 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 2) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell64 h n_0_0 p
  · exact cell65 h n_0_1 p
  · exact cell66 h n_0_2 p
  · exact cell67 h n_0_3 p

private theorem cover21 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 3) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell68 h n_0_0 p
  · exact cell69 h n_0_1 p
  · exact cell70 h n_0_2 p
  · exact cell71 h n_0_3 p

private theorem cover22 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 4) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell72 h n_0_0 p
  · exact cell73 h n_0_1 p
  · exact cell74 h n_0_2 p
  · exact cell75 h n_0_3 p

private theorem cover23 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 5) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell76 h n_0_0 p
  · exact cell77 h n_0_1 p
  · exact cell78 h n_0_2 p
  · exact cell79 h n_0_3 p

private theorem cover24 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 6) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell80 h n_0_0 p
  · exact cell81 h n_0_1 p
  · exact cell82 h n_0_2 p
  · exact cell83 h n_0_3 p

private theorem cover25 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 7) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell84 h n_0_0 p
  · exact cell85 h n_0_1 p
  · exact cell86 h n_0_2 p
  · exact cell87 h n_0_3 p

private theorem cover26 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 8) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell88 h n_0_0 p
  · exact cell89 h n_0_1 p
  · exact cell90 h n_0_2 p
  · exact cell91 h n_0_3 p

private theorem included0 {r : Register} (h : Frame r) (yes : contains r 0) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 5 ∨ contains r 6 ∨ contains r 7 ∨ contains r 8 := by
  by_contra miss
  have p := positive r h 0 yes
  exact cover18 h (outside1 h (by tauto)) (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside5 h (by tauto)) (outside6 h (by tauto)) (outside7 h (by tauto)) (outside8 h (by tauto)) p

private theorem included1 {r : Register} (h : Frame r) (yes : contains r 1) : contains r 0 := by
  by_contra miss
  have p := positive r h 1 yes
  exact cover19 h (outside0 h (by tauto)) p

private theorem included2 {r : Register} (h : Frame r) (yes : contains r 2) : contains r 0 := by
  by_contra miss
  have p := positive r h 2 yes
  exact cover20 h (outside0 h (by tauto)) p

private theorem included3 {r : Register} (h : Frame r) (yes : contains r 3) : contains r 0 := by
  by_contra miss
  have p := positive r h 3 yes
  exact cover21 h (outside0 h (by tauto)) p

private theorem included4 {r : Register} (h : Frame r) (yes : contains r 4) : contains r 0 := by
  by_contra miss
  have p := positive r h 4 yes
  exact cover22 h (outside0 h (by tauto)) p

private theorem included5 {r : Register} (h : Frame r) (yes : contains r 5) : contains r 0 := by
  by_contra miss
  have p := positive r h 5 yes
  exact cover23 h (outside0 h (by tauto)) p

private theorem included6 {r : Register} (h : Frame r) (yes : contains r 6) : contains r 0 := by
  by_contra miss
  have p := positive r h 6 yes
  exact cover24 h (outside0 h (by tauto)) p

private theorem included7 {r : Register} (h : Frame r) (yes : contains r 7) : contains r 0 := by
  by_contra miss
  have p := positive r h 7 yes
  exact cover25 h (outside0 h (by tauto)) p

private theorem included8 {r : Register} (h : Frame r) (yes : contains r 8) : contains r 0 := by
  by_contra miss
  have p := positive r h 8 yes
  exact cover26 h (outside0 h (by tauto)) p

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

end FLatticePaper.Tiles.BaseCorrectedThreeTwoShortOddSites
