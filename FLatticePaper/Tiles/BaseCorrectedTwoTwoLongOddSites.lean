import FLatticePaper.Tiles.CorrectedBoundaryPoints
import FLatticePaper.Tiles.CorrectedFiniteFaces
import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! Both inclusions of the elongated corrected diagram for base family 2 and exit 2 on odd sites. -/

namespace FLatticePaper.Tiles.BaseCorrectedTwoTwoLongOddSites

open CorrectedFiniteFaces CorrectedLevelTests Lean

abbrev Register := CorrectedRegisterDiagram.Register

structure Frame (r : Register) : Prop where
  f0 : 0 ≤ (r.d-2)
  f1 : 0 ≤ (-r.d+r.n+1)
  f2 : 0 ≤ (r.d-r.n-1)
  f3 : 0 ≤ (r.f-1)
  f4 : 0 ≤ (-r.f+1)
  f5 : 0 ≤ (r.g-1)
  f6 : 0 ≤ (-r.g+1)
  f7 : 0 ≤ (r.T-r.d)
  f8 : 0 ≤ (-r.T+r.d)
  f9 : 0 ≤ (r.M-5*r.d+3)
  f10 : 0 ≤ (-r.M+r.S)
  f11 : r.M%2=1
  site0 : (0 ≤ (-r.M-r.T-r.S+r.d-r.n+r.X-1) ∨ 0 ≤ (r.M+r.T+r.S-r.d+r.n-r.X-1) ∨ 0 ≤ (-2*r.d-r.Y+1) ∨ 0 ≤ (-r.M+2*r.d+r.Y-1))
  site1 : (0 ≤ (r.T+r.S+r.n+r.X-2) ∨ 0 ≤ (-r.T-r.S-r.n-r.X) ∨ 0 ≤ (r.M+2*r.T+2*r.S+r.d+r.n-r.Y-1) ∨ 0 ≤ (-2*r.M-2*r.T-2*r.S-r.d-r.n+r.Y+1))
  site2 : (0 ≤ (-2*r.M-2*r.T-2*r.S+r.Y) ∨ 0 ≤ (2*r.M+2*r.T+2*r.S-r.Y-2) ∨ 0 ≤ (-r.M-r.T-r.S-r.X+1) ∨ 0 ≤ (r.T+r.S+r.X-1))
  site3 : (0 ≤ (-2*r.T+2*r.d+r.Y-1) ∨ 0 ≤ (2*r.T-2*r.d-r.Y-1) ∨ 0 ≤ (r.M+r.S-r.d+r.n-r.X+1) ∨ 0 ≤ (-2*r.M-r.S+r.d-r.n+r.X-1))
  site4 : CorrectedBoundaryPoints.allowed r.d (r.X) (r.Y)
  site5 : CorrectedBoundaryPoints.allowed r.d (-r.M+r.X-1) (-2*r.M-2*r.T-2*r.S+r.Y)
  site6 : CorrectedBoundaryPoints.allowed r.d (r.X-1) (-r.M-2*r.T+r.Y)
  site7 : CorrectedBoundaryPoints.allowed r.d (r.X-1) (-2*r.M-2*r.T-2*r.S+r.Y)
  site8 : CorrectedBoundaryPoints.allowed r.d (-r.M+r.X-1) (-r.M-2*r.T-2*r.S+r.Y)

/-- The four levels of each polygon and the explicit boundary conditions on each component of the alternate parent. -/
def test (r : Register) : ℕ → ℕ → Test
  | 0, 0 => .line 4 (.sloped (r.d-r.n+r.Y) (r.M+r.T+r.S) (r.d+r.X))
  | 0, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.Y) (r.M+r.T+r.S) (-r.X+1))
  | 0, 2 => .line 4 (.sloped (r.n+r.X) (r.M+2*r.T+2*r.S) (-r.d-r.n+r.Y))
  | 0, 3 => .line 4 (.sloped (r.M+r.T+r.S-r.d+r.n-r.X) (r.M+2*r.T+2*r.S) (-2*r.d-r.Y+1))
  | 1, 0 => .line 4 (.sloped (-r.M+r.d-r.n+r.Y) (r.T+r.S) (-r.M+r.d+r.X))
  | 1, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.Y) (r.T+r.S) (r.M-r.X+1))
  | 1, 2 => .line 4 (.sloped (-r.M+r.n+r.X) (2*r.T+2*r.S) (-r.M-r.d-r.n+r.Y))
  | 1, 3 => .line 4 (.sloped (r.M+r.T+r.S-r.d+r.n-r.X) (2*r.T+2*r.S) (r.M-2*r.d-r.Y+1))
  | 2, 0 => .line 4 (.sloped (-r.M+r.d-r.n+r.Y+1) (r.T+r.S) (r.T+r.S+r.d+r.X))
  | 2, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.Y-1) (r.T+r.S) (-r.T-r.S-r.X+1))
  | 2, 2 => .line 4 (.sloped (r.T+r.S+r.n+r.X) (2*r.T+2*r.S) (-r.M-r.d-r.n+r.Y+1))
  | 2, 3 => .line 4 (.sloped (-r.d+r.n-r.X) (2*r.T+2*r.S) (r.M-2*r.d-r.Y))
  | 3, 0 => .line 4 (.flat (r.d-r.n+r.Y-1))
  | 3, 1 => .line 4 (.flat (r.M-r.Y+1))
  | 3, 2 => .line 4 (.flat (-r.T+r.n+r.X))
  | 3, 3 => .line 4 (.flat (r.M+r.T+r.S-r.d+r.n-r.X))
  | 4, 0 => .line 4 (.flat (-r.M-2*r.T-2*r.S+r.d-r.n+r.Y+1))
  | 4, 1 => .line 4 (.flat (2*r.M+2*r.T+2*r.S-r.Y-1))
  | 4, 2 => .line 4 (.flat (r.T+r.S+r.n+r.X-1))
  | 4, 3 => .line 4 (.flat (r.M-r.T-r.d+r.n-r.X+1))
  | 7, 0 => .line 4 (.sloped (-2*r.T+r.d-r.n+r.Y) (r.M-r.T) (-r.d-r.X+1))
  | 7, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.Y) (r.M-r.T) (r.X-1))
  | 7, 2 => .line 4 (.flat (r.n+r.X-1))
  | 7, 3 => .line 4 (.flat (r.M-r.T-r.d+r.n-r.X+1))
  | 8, 0 => .line 4 (.sloped (-r.M+r.d-r.n+r.Y-1) (r.M-r.T) (r.T-r.d-r.X))
  | 8, 1 => .line 4 (.sloped (2*r.M+2*r.S-r.Y+1) (r.M-r.T) (-r.T+r.X))
  | 8, 2 => .line 4 (.flat (-r.T+r.n+r.X))
  | 8, 3 => .line 4 (.flat (r.M-r.d+r.n-r.X))
  | 9, 0 => .line 4 (.sloped (-r.M+r.d-r.n+r.Y+1) (r.M+r.T+r.S) (r.T+r.S+r.d+r.X))
  | 9, 1 => .line 4 (.sloped (2*r.M+2*r.T+2*r.S-r.Y-1) (r.M+r.T+r.S) (-r.T-r.S-r.X+1))
  | 9, 2 => .line 4 (.sloped (r.T+r.S+r.n+r.X) (r.M+2*r.T+2*r.S) (-r.M-r.d-r.n+r.Y+1))
  | 9, 3 => .line 4 (.sloped (r.M-r.d+r.n-r.X) (r.M+2*r.T+2*r.S) (r.M-2*r.d-r.Y))
  | 10, 0 => .boundary (0 ≤ (r.d+r.n+2*r.X-2))
  | 10, 1 => .boundary (0 ≤ (r.d-r.n-2*r.X))
  | 10, 2 => .boundary (0 ≤ (-r.M-2*r.T-r.n+r.Y))
  | 10, 3 => .boundary (0 ≤ (2*r.M+2*r.T+2*r.S+r.n-r.Y-1))
  | 11, 0 => .boundary (0 ≤ (-2*r.M+3*r.d-r.n+2*r.X-2))
  | 11, 1 => .boundary (0 ≤ (2*r.M-r.d+r.n-2*r.X))
  | 11, 2 => .boundary (0 ≤ (-2*r.T+2*r.d-r.n+r.Y))
  | 11, 3 => .boundary (0 ≤ (r.M+2*r.T+2*r.S-2*r.d+r.n-r.Y-1))
  | 12, 0 => .boundary (0 ≤ (r.n+r.X))
  | 12, 1 => .boundary (0 ≤ (-r.n-r.X))
  | 12, 2 => .boundary (0 ≤ (-r.d-r.n+r.Y))
  | 12, 3 => .boundary (0 ≤ (r.d+r.n-r.Y))
  | 13, 0 => .boundary (0 ≤ (r.X))
  | 13, 1 => .boundary (0 ≤ (-r.X))
  | 13, 2 => .boundary (0 ≤ (r.Y))
  | 13, 3 => .boundary (0 ≤ (-r.Y))
  | 14, 0 => .boundary (0 ≤ (-r.d+r.n+r.X))
  | 14, 1 => .boundary (0 ≤ (r.d-r.n-r.X))
  | 14, 2 => .boundary (0 ≤ (-2*r.d+r.Y))
  | 14, 3 => .boundary (0 ≤ (2*r.d-r.Y))
  | 15, 0 => .boundary (0 ≤ (-r.d+r.X))
  | 15, 1 => .boundary (0 ≤ (r.d-r.X))
  | 15, 2 => .boundary (0 ≤ (-r.d+r.n+r.Y))
  | 15, 3 => .boundary (0 ≤ (r.d-r.n-r.Y))
  | 16, 0 => .boundary (0 ≤ (-r.M+2*r.d+r.X-1))
  | 16, 1 => .boundary (0 ≤ (r.M-2*r.d-r.X+1))
  | 16, 2 => .boundary (0 ≤ (-2*r.M-2*r.T-2*r.S+2*r.d-2*r.n+r.Y))
  | 16, 3 => .boundary (0 ≤ (2*r.M+2*r.T+2*r.S-2*r.d+2*r.n-r.Y))
  | 17, 0 => .boundary (0 ≤ (-r.M+2*r.d-r.n+r.X-1))
  | 17, 1 => .boundary (0 ≤ (r.M-2*r.d+r.n-r.X+1))
  | 17, 2 => .boundary (0 ≤ (-2*r.M-2*r.T-2*r.S+3*r.d-r.n+r.Y))
  | 17, 3 => .boundary (0 ≤ (2*r.M+2*r.T+2*r.S-3*r.d+r.n-r.Y))
  | 18, 0 => .boundary (0 ≤ (-r.M+r.d+r.X-1))
  | 18, 1 => .boundary (0 ≤ (r.M-r.d-r.X+1))
  | 18, 2 => .boundary (0 ≤ (-2*r.M-2*r.T-2*r.S+r.d-r.n+r.Y))
  | 18, 3 => .boundary (0 ≤ (2*r.M+2*r.T+2*r.S-r.d+r.n-r.Y))
  | 19, 0 => .boundary (0 ≤ (-r.M+r.d-r.n+r.X-1))
  | 19, 1 => .boundary (0 ≤ (r.M-r.d+r.n-r.X+1))
  | 19, 2 => .boundary (0 ≤ (-2*r.M-2*r.T-2*r.S+2*r.d+r.Y))
  | 19, 3 => .boundary (0 ≤ (2*r.M+2*r.T+2*r.S-2*r.d-r.Y))
  | _, _ => .boundary True

def arity : ℕ → ℕ
  | 0 => 4
  | 1 => 4
  | 2 => 4
  | 3 => 4
  | 4 => 4
  | 7 => 4
  | 8 => 4
  | 9 => 4
  | 10 => 4
  | 11 => 4
  | 12 => 4
  | 13 => 4
  | 14 => 4
  | 15 => 4
  | 16 => 4
  | 17 => 4
  | 18 => 4
  | 19 => 4
  | _ => 0

def contains (r : Register) (i : ℕ) : Prop := ∀ j : Fin (arity i), (test r i j.val).holds

private abbrev Pos (r : Register) (i : ℕ) := ∀ j : Fin (arity i), ∀ k : Fin 10, (test r i j.val).bound true k.val
private abbrev Neg (r : Register) (i j : ℕ) := ∀ k : Fin 10, (test r i j).bound false k.val


local macro "local_close" "[" xs:term,* "]" : tactic => do
  let vs := xs.getElems
  let ns := vs.mapIdx fun i _ => mkIdent (Name.mkSimple s!"bound{i}")
  let hs ← (ns.zip vs).mapM fun (n,v) => `(tactic| have $n := $v)
  `(tactic| ($[$hs:tactic]*; clear * - $ns:ident*; norm_num [test,Test.bound,fact,CorrectedBoundaryPoints.allowed] at $ns:ident*; all_goals omega))

/-- Unfold one test by evaluation and close its validity condition. -/
local macro "valid_case" : tactic =>
  `(tactic| (whnf <;> (try simp only [Line.valid, true_and]) <;> (first | trivial | omega)))

private theorem valid0 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 0 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid1 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 1 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid2 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 2 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid3 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 3 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid4 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 4 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid5 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 5 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid6 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 6 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid7 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 7 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid8 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 8 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid9 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 9 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid10 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 10 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid11 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 11 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid12 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 12 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid13 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 13 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid14 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 14 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid15 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 15 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid16 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 16 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid17 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 17 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid18 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 18 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem valid19 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 19 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_,_,_,_,_,_,_⟩ := h
  fin_cases j <;> valid_case

private theorem ok (r : Register) (h : Frame r) (i : Fin 20) (j : Fin 12) (k : Fin 10) :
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
  · exact valid16 r h j k
  · exact valid17 r h j k
  · exact valid18 r h j k
  · exact valid19 r h j k

private theorem positive (r : Register) (h : Frame r) (i : Fin 20) (hit : contains r i.val) : Pos r i.val := by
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

private abbrev Outside15 (r : Register) := Neg r 15 0 ∨ Neg r 15 1 ∨ Neg r 15 2 ∨ Neg r 15 3
private theorem outside15 {r : Register} (h : Frame r) (miss : ¬contains r 15) : Outside15 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 15 j.val := fun k =>
    Test.bounds _ false _ (ok r h 15 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside15 <;> tauto

private abbrev Outside16 (r : Register) := Neg r 16 0 ∨ Neg r 16 1 ∨ Neg r 16 2 ∨ Neg r 16 3
private theorem outside16 {r : Register} (h : Frame r) (miss : ¬contains r 16) : Outside16 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 16 j.val := fun k =>
    Test.bounds _ false _ (ok r h 16 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside16 <;> tauto

private abbrev Outside17 (r : Register) := Neg r 17 0 ∨ Neg r 17 1 ∨ Neg r 17 2 ∨ Neg r 17 3
private theorem outside17 {r : Register} (h : Frame r) (miss : ¬contains r 17) : Outside17 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 17 j.val := fun k =>
    Test.bounds _ false _ (ok r h 17 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside17 <;> tauto

private abbrev Outside18 (r : Register) := Neg r 18 0 ∨ Neg r 18 1 ∨ Neg r 18 2 ∨ Neg r 18 3
private theorem outside18 {r : Register} (h : Frame r) (miss : ¬contains r 18) : Outside18 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 18 j.val := fun k =>
    Test.bounds _ false _ (ok r h 18 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside18 <;> tauto

private abbrev Outside19 (r : Register) := Neg r 19 0 ∨ Neg r 19 1 ∨ Neg r 19 2 ∨ Neg r 19 3
private theorem outside19 {r : Register} (h : Frame r) (miss : ¬contains r 19) : Outside19 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 19 j.val := fun k =>
    Test.bounds _ false _ (ok r h 19 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside19 <;> tauto

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [test,Test.bound,fact] at x; exact x))

private theorem fact0 {r : Register} (b0 : Frame r) :
    2 ≤ r.d := by
  normalize_fact b0.f0

private theorem fact1 {r : Register} (b0 : Frame r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.f2

private theorem fact2 {r : Register} (b0 : Frame r) :
    r.d ≤ r.T := by
  normalize_fact b0.f7

private theorem fact3 {r : Register} (b0 : Frame r) :
    0 ≤ r.M - 5 * r.d + 3 := by
  normalize_fact b0.f9

private theorem fact4 {r : Register} (b0 : Frame r) :
    r.M ≤ r.S := by
  normalize_fact b0.f10

private theorem fact5 {r : Register} (b0 : Neg r 3 0) :
    r.d - r.n + r.Y < 1 := by
  normalize_fact b0 0

private theorem fact6 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact7 {r : Register} (b0 : Pos r 0) :
    0 < r.d - r.n + r.Y ∨ r.d + r.X ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 5

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    -1 < r.n + r.X ∨ 2 * r.S + (-r.d - r.n + r.Y) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact9 {r : Register} (b0 : Frame r) :
    0 ≤ -r.d + r.n + 1 := by
  normalize_fact b0.f1

private theorem fact10 {r : Register} (b0 : Frame r) :
    1 ≤ r.f := by
  normalize_fact b0.f3

private theorem fact11 {r : Register} (b0 : Frame r) :
    r.f ≤ 1 := by
  normalize_fact b0.f4

private theorem fact12 {r : Register} (b0 : Frame r) :
    1 ≤ r.g := by
  normalize_fact b0.f5

private theorem fact13 {r : Register} (b0 : Frame r) :
    r.g ≤ 1 := by
  normalize_fact b0.f6

private theorem fact14 {r : Register} (b0 : Frame r) :
    r.T ≤ r.d := by
  normalize_fact b0.f8

private theorem fact15 {r : Register} (b0 : Frame r) :
    r.M % 2 = 1 := by
  normalize_fact b0.f11

private theorem fact16 {r : Register} (b0 : Neg r 2 0) :
    -r.M + r.d - r.n + r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact17 {r : Register} (b0 : Neg r 2 0) :
    -r.M + r.d - r.n + r.Y + 1 < 3 ∨ 3 * (r.T + r.S) < r.T + r.S + r.d + r.X := by
  normalize_fact b0 8

private theorem fact18 {r : Register} (b0 : Neg r 3 1) :
    r.M - r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact19 {r : Register} (b0 : Pos r 0) :
    r.Y ≤ r.M + 2 * r.T + 2 * r.S + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact20 {r : Register} (b0 : Pos r 0) :
    0 < r.n + r.X ∨ -r.d - r.n + r.Y ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 5

private theorem fact21 {r : Register} (b0 : Pos r 0) :
    r.X < 4 + (r.M + r.T + r.S - r.d + r.n) ∨ -(2 * r.d) - r.Y + 1 ≤ -(4 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨3,by decide⟩ 1

private theorem fact22 {r : Register} (b0 : Pos r 0) :
    r.X < 3 + (r.M + r.T + r.S - r.d + r.n) ∨ -(2 * r.d) - r.Y + 1 ≤ -(3 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨3,by decide⟩ 2

private theorem fact23 {r : Register} (b0 : Pos r 0) :
    r.X < 2 + (r.M + r.T + r.S - r.d + r.n) ∨ -(2 * r.d) - r.Y + 1 ≤ -(2 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨3,by decide⟩ 3

private theorem fact24 {r : Register} (b0 : Pos r 0) :
    r.X < 1 + (r.M + r.T + r.S - r.d + r.n) ∨ 2 * r.S + (-(2 * r.d) - r.Y + 1) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact25 {r : Register} (b0 : Neg r 3 2) :
    -r.T + r.n + r.X < 0 := by
  normalize_fact b0 0

private theorem fact26 {r : Register} (b0 : Neg r 13 1) :
    0 < r.X := by
  normalize_fact b0 0

private theorem fact27 {r : Register} (b0 : Neg r 7 0) :
    -(2 * r.T) + r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact28 {r : Register} (b0 : Neg r 13 2) :
    r.Y < 0 := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Pos r 0) :
    -4 < r.d - r.n + r.Y ∨ r.d + r.X ≤ -(4 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨0,by decide⟩ 1

private theorem fact30 {r : Register} (b0 : Pos r 0) :
    -3 < r.d - r.n + r.Y ∨ r.d + r.X ≤ -(3 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨0,by decide⟩ 2

private theorem fact31 {r : Register} (b0 : Pos r 0) :
    -2 < r.d - r.n + r.Y ∨ r.d + r.X ≤ -(2 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact32 {r : Register} (b0 : Pos r 0) :
    -1 < r.d - r.n + r.Y ∨ r.S + (r.d + r.X) + r.M ≤ -r.T := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact33 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact34 {r : Register} (b0 : Neg r 7 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Neg r 12 0) :
    r.n + r.X < 0 := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : Neg r 7 2) :
    r.n + r.X < 1 := by
  normalize_fact b0 0

private theorem fact37 {r : Register} (b0 : Neg r 12 1) :
    -r.n < r.X := by
  normalize_fact b0 0

private theorem fact38 {r : Register} (b0 : Neg r 12 3) :
    r.d + r.n < r.Y := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Neg r 7 3) :
    r.M - r.T - r.d + r.n - r.X + 1 < 0 := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Neg r 3 3) :
    r.M + r.T + r.S - r.d + r.n < r.X := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Neg r 2 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 5 + r.Y := by
  normalize_fact b0 0

private theorem fact42 {r : Register} (b0 : Neg r 2 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y - 1 < -2 ∨ -(2 * (r.T + r.S)) < -r.T - r.S - r.X + 1 := by
  normalize_fact b0 3

private theorem fact43 {r : Register} (b0 : Neg r 2 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y - 1 < -1 ∨ -r.S < -r.T - r.S - r.X + 1 + r.T := by
  normalize_fact b0 4

private theorem fact44 {r : Register} (b0 : Neg r 2 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ 0 < -r.T - r.S - r.X + 1 := by
  normalize_fact b0 5

private theorem fact45 {r : Register} (b0 : Pos r 0) :
    r.Y < 2 + (r.M + 2 * r.T + 2 * r.S) ∨ 1 + 2 * (r.M + r.T + r.S) ≤ r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    r.Y < 1 + (r.M + 2 * r.T + 2 * r.S) ∨ r.S + (-r.X + 1) + r.M ≤ -r.T := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact47 {r : Register} (b0 : Pos r 0) :
    r.Y < r.M + 2 * r.T + 2 * r.S ∨ 1 ≤ r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact48 {r : Register} (b0 : Pos r 0) :
    r.X ≤ r.M + r.T + r.S - r.d + r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact49 {r : Register} (b0 : Neg r 2 2) :
    r.T + r.S + r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact50 {r : Register} (b0 : Neg r 1 0) :
    -r.M + r.d - r.n + r.Y < 2 ∨ 2 * (r.T + r.S) < -r.M + r.d + r.X := by
  normalize_fact b0 7

private theorem fact51 {r : Register} (b0 : Neg r 2 3) :
    r.n ≤ r.d + (4 + r.X) := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Neg r 4 0) :
    -r.M - 2 * r.T - 2 * r.S + r.d - r.n + r.Y + 1 < 0 := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : Neg r 1 0) :
    -r.M + r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact54 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ r.T + r.S < r.M - r.X + 1 := by
  normalize_fact b0 6

private theorem fact56 {r : Register} (b0 : Neg r 1 2) :
    -r.M + r.n + r.X < 1 ∨ 2 * r.T + 2 * r.S < -r.M - r.d - r.n + r.Y := by
  normalize_fact b0 6

private theorem fact57 {r : Register} (b0 : Neg r 7 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ r.M - r.T < r.X - 1 := by
  normalize_fact b0 6

private theorem fact58 {r : Register} (b0 : Neg r 1 2) :
    -r.M + r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Neg r 8 0) :
    -r.M + r.d - r.n + r.Y - 1 < -1 ∨ r.T - r.M < r.T - r.d - r.X := by
  normalize_fact b0 4

private theorem fact60 {r : Register} (b0 : Neg r 8 1) :
    2 * r.M + 2 * r.S - r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : Neg r 8 2) :
    -r.T + r.n + r.X < 0 := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Neg r 8 3) :
    r.M - r.d + r.n < r.X := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Neg r 2 3) :
    -r.d + r.n - r.X < -1 ∨ -(2 * r.S) < r.M - 2 * r.d - r.Y + 2 * r.T := by
  normalize_fact b0 4

private theorem fact64 {r : Register} (b0 : Pos r 0) :
    -4 < r.n + r.X ∨ -r.d - r.n + r.Y ≤ -(4 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨2,by decide⟩ 1

private theorem fact65 {r : Register} (b0 : Pos r 0) :
    -3 < r.n + r.X ∨ -r.d - r.n + r.Y ≤ -(3 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨2,by decide⟩ 2

private theorem fact66 {r : Register} (b0 : Pos r 0) :
    -2 < r.n + r.X ∨ -r.d - r.n + r.Y ≤ -(2 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨2,by decide⟩ 3

private theorem fact67 {r : Register} (b0 : Neg r 1 3) :
    r.M + r.T + r.S - r.d + r.n ≤ 4 + r.X := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Neg r 1 3) :
    r.M + r.T + r.S - r.d + r.n - r.X < -1 ∨ -(2 * r.S) < r.M - 2 * r.d - r.Y + 1 + 2 * r.T := by
  normalize_fact b0 4

private theorem fact69 {r : Register} (b0 : Neg r 1 3) :
    r.M + r.T + r.S - r.d + r.n < r.X ∨ 0 < r.M - 2 * r.d - r.Y + 1 := by
  normalize_fact b0 5

private theorem fact70 {r : Register} (b0 : Neg r 4 1) :
    2 * r.M + 2 * r.T + 2 * r.S - r.Y < 1 := by
  normalize_fact b0 0

private theorem fact71 {r : Register} (b0 : Neg r 4 2) :
    r.T + r.S + r.n + r.X < 1 := by
  normalize_fact b0 0

private theorem fact72 {r : Register} (b0 : Neg r 4 3) :
    r.M - r.T - r.d + r.n - r.X + 1 < 0 := by
  normalize_fact b0 0

private theorem fact73 {r : Register} (b0 : Neg r 1 0) :
    -r.M + r.d - r.n + r.Y < 1 ∨ r.T + r.S < -r.M + r.d + r.X := by
  normalize_fact b0 6

private theorem fact74 {r : Register} (b0 : Neg r 8 0) :
    -r.M + r.d - r.n + r.Y ≤ 5 := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S < r.Y ∨ 0 < r.M - r.X + 1 := by
  normalize_fact b0 5

private theorem fact76 {r : Register} (b0 : Neg r 8 1) :
    2 * r.M + 2 * r.S < r.Y ∨ r.M < r.X := by
  normalize_fact b0 6

private theorem fact77 {r : Register} (b0 : Pos r 0) :
    r.Y < 4 + (r.M + 2 * r.T + 2 * r.S) ∨ 1 + 4 * (r.M + r.T + r.S) ≤ r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 1

private theorem fact78 {r : Register} (b0 : Pos r 0) :
    r.Y < 3 + (r.M + 2 * r.T + 2 * r.S) ∨ 1 + 3 * (r.M + r.T + r.S) ≤ r.X := by
  normalize_fact b0 ⟨1,by decide⟩ 2

private theorem fact79 {r : Register} (b0 : Neg r 1 0) :
    -r.M + r.d - r.n + r.Y < -1 ∨ -r.S < -r.M + r.d + r.X + r.T := by
  normalize_fact b0 4

private theorem fact80 {r : Register} (b0 : Neg r 1 0) :
    -r.M + r.d - r.n + r.Y < 0 ∨ 0 < -r.M + r.d + r.X := by
  normalize_fact b0 5

private theorem fact81 {r : Register} (b0 : Pos r 9) :
    -1 < -r.M + r.d - r.n + r.Y + 1 ∨ r.S + (r.T + r.S + r.d + r.X) + r.M ≤ -r.T := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact82 {r : Register} (b0 : Pos r 9) :
    0 < -r.M + r.d - r.n + r.Y + 1 ∨ r.T + r.S + r.d + r.X ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 5

private theorem fact83 {r : Register} (b0 : Pos r 9) :
    0 < -r.M + r.d - r.n + r.Y ∨ r.T + r.S + r.d + r.X ≤ r.M + r.T + r.S := by
  normalize_fact b0 ⟨0,by decide⟩ 6

private theorem fact84 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.T + r.S + r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact85 {r : Register} (b0 : Pos r 9) :
    -1 < r.T + r.S + r.n + r.X ∨ 2 * r.S + (-r.M - r.d - r.n + r.Y + 1) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact86 {r : Register} (b0 : Pos r 9) :
    r.X < 1 + (r.M - r.d + r.n) ∨ 2 * r.S + (r.M - 2 * r.d - r.Y) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact87 {r : Register} (b0 : Neg r 1 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y < 2 ∨ 2 * (r.T + r.S) < r.M - r.X + 1 := by
  normalize_fact b0 7

private theorem fact88 {r : Register} (b0 : Pos r 9) :
    0 < r.T + r.S + r.n + r.X ∨ -r.M - r.d - r.n + r.Y + 1 ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 5

private theorem fact89 {r : Register} (b0 : Pos r 9) :
    1 < 2 + (2 * r.M + 2 * r.T + 2 * r.S - r.Y) ∨ -r.T - r.S - r.X + 1 ≤ -(2 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact90 {r : Register} (b0 : Pos r 9) :
    r.Y < 2 * r.M + 2 * r.T + 2 * r.S ∨ r.S + (-r.T - r.S - r.X + 1) + r.M ≤ -r.T := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact91 {r : Register} (b0 : Pos r 9) :
    r.X ≤ r.M - r.d + r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact92 {r : Register} (b0 : Pos r 9) :
    r.X < 2 + (r.M - r.d + r.n) ∨ 2 * (r.M + 2 * r.T + 2 * r.S) + (r.M - 2 * r.d) ≤ r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 3

private theorem fact93 {r : Register} (b0 : Neg r 18 0) :
    -r.M + r.d + r.X < 1 := by
  normalize_fact b0 0

private theorem fact94 {r : Register} (b0 : Neg r 18 3) :
    2 * r.M + 2 * r.T + 2 * r.S - r.d + r.n < r.Y := by
  normalize_fact b0 0

private theorem fact95 {r : Register} (b0 : Pos r 9) :
    1 ≤ 2 * r.M + 2 * r.T + 2 * r.S - r.Y + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact96 {r : Register} (b0 : Pos r 9) :
    1 < 4 + (2 * r.M + 2 * r.T + 2 * r.S - r.Y) ∨ -r.T - r.S - r.X + 1 ≤ -(4 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 1

private theorem fact97 {r : Register} (b0 : Pos r 9) :
    1 < 3 + (2 * r.M + 2 * r.T + 2 * r.S - r.Y) ∨ -r.T - r.S - r.X + 1 ≤ -(3 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 2

private theorem fact98 {r : Register} (b0 : Neg r 19 0) :
    -r.M + r.d - r.n + r.X < 1 := by
  normalize_fact b0 0

private theorem fact99 {r : Register} (b0 : Neg r 19 1) :
    r.M - r.d + r.n - r.X + 1 < 0 := by
  normalize_fact b0 0

private theorem fact100 {r : Register} (b0 : Neg r 19 2) :
    -(2 * r.M) - 2 * r.T - 2 * r.S + 2 * r.d + r.Y < 0 := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Pos r 9) :
    -4 ≤ -r.M + r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact102 {r : Register} (b0 : Neg r 2 0) :
    -r.M + r.d - r.n + r.Y + 1 < 2 ∨ 2 * (r.T + r.S) < r.T + r.S + r.d + r.X := by
  normalize_fact b0 7

private theorem fact103 {r : Register} (b0 : Neg r 2 1) :
    r.M + 2 * r.T + 2 * r.S - r.Y - 1 < 1 ∨ r.T + r.S < -r.T - r.S - r.X + 1 := by
  normalize_fact b0 6

private theorem fact104 {r : Register} (b0 : Pos r 9) :
    r.X < 4 + (r.M - r.d + r.n) ∨ 4 * (r.M + 2 * r.T + 2 * r.S) + (r.M - 2 * r.d) ≤ r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 1

private theorem fact105 {r : Register} (b0 : Pos r 9) :
    r.X < 3 + (r.M - r.d + r.n) ∨ 3 * (r.M + 2 * r.T + 2 * r.S) + (r.M - 2 * r.d) ≤ r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 2

private theorem fact106 {r : Register} (b0 : Neg r 2 2) :
    r.T + r.S + r.n + r.X < 0 ∨ 0 < -r.M - r.d - r.n + r.Y + 1 := by
  normalize_fact b0 5

private theorem fact107 {r : Register} (b0 : Neg r 2 2) :
    r.T + r.S + r.n + r.X < 1 ∨ 2 * r.T + 2 * r.S < -r.M - r.d - r.n + r.Y + 1 := by
  normalize_fact b0 6

private theorem fact108 {r : Register} (b0 : Pos r 9) :
    -4 < r.T + r.S + r.n + r.X ∨ -r.M - r.d - r.n + r.Y + 1 ≤ -(4 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨2,by decide⟩ 1

private theorem fact109 {r : Register} (b0 : Pos r 9) :
    -3 < r.T + r.S + r.n + r.X ∨ -r.M - r.d - r.n + r.Y + 1 ≤ -(3 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨2,by decide⟩ 2

private theorem fact110 {r : Register} (b0 : Pos r 9) :
    -2 < r.T + r.S + r.n + r.X ∨ -r.M - r.d - r.n + r.Y + 1 ≤ -(2 * (r.M + 2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨2,by decide⟩ 3

private theorem fact111 {r : Register} (b0 : Neg r 2 3) :
    r.n < r.d + r.X ∨ r.Y < r.M - 2 * r.d := by
  normalize_fact b0 5

private theorem fact112 {r : Register} (b0 : Neg r 1 2) :
    -r.M + r.n + r.X < 0 ∨ 0 < -r.M - r.d - r.n + r.Y := by
  normalize_fact b0 5

private theorem fact113 {r : Register} (b0 : Neg r 2 0) :
    -r.M + r.d - r.n + r.Y < 0 ∨ r.T + r.S < r.T + r.S + r.d + r.X := by
  normalize_fact b0 6

private theorem fact114 {r : Register} (b0 : Neg r 7 0) :
    -(2 * r.T) + r.d - r.n + r.Y < 0 ∨ 0 < -r.d - r.X + 1 := by
  normalize_fact b0 5

private theorem fact115 {r : Register} (b0 : Pos r 9) :
    -4 < -r.M + r.d - r.n + r.Y + 1 ∨ r.T + r.S + r.d + r.X ≤ -(4 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨0,by decide⟩ 1

private theorem fact116 {r : Register} (b0 : Pos r 9) :
    -3 < -r.M + r.d - r.n + r.Y + 1 ∨ r.T + r.S + r.d + r.X ≤ -(3 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨0,by decide⟩ 2

private theorem fact117 {r : Register} (b0 : Pos r 9) :
    -2 < -r.M + r.d - r.n + r.Y + 1 ∨ r.T + r.S + r.d + r.X ≤ -(2 * (r.M + r.T + r.S)) := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact118 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y ≤ 4 := by
  normalize_fact b0 0

private theorem fact119 {r : Register} (b0 : Pos r 1) :
    -3 < -r.M + r.d - r.n + r.Y ∨ -r.M + r.d + r.X ≤ -(3 * (r.T + r.S)) := by
  normalize_fact b0 ⟨0,by decide⟩ 2

private theorem fact120 {r : Register} (b0 : Pos r 1) :
    -4 ≤ -r.M + r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact121 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact122 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T + 2 * r.S < r.Y ∨ r.X < 1 := by
  normalize_fact b0 5

private theorem fact123 {r : Register} (b0 : Pos r 1) :
    r.Y < 2 + (r.M + 2 * r.T + 2 * r.S) ∨ r.M - r.X + 1 ≤ -(2 * (r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact124 {r : Register} (b0 : Pos r 1) :
    r.Y < 1 + (r.M + 2 * r.T + 2 * r.S) ∨ r.M - r.X + 1 + r.T ≤ -r.S := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact125 {r : Register} (b0 : Pos r 1) :
    0 < -r.M + r.n + r.X ∨ -r.M - r.d - r.n + r.Y ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 5

private theorem fact126 {r : Register} (b0 : Pos r 1) :
    r.X ≤ r.M + r.T + r.S - r.d + r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact127 {r : Register} (b0 : Pos r 1) :
    r.X < 3 + (r.M + r.T + r.S - r.d + r.n) ∨ r.M - 2 * r.d - r.Y + 1 ≤ -(3 * (2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨3,by decide⟩ 2

private theorem fact128 {r : Register} (b0 : Pos r 1) :
    r.X < 2 + (r.M + r.T + r.S - r.d + r.n) ∨ r.M - 2 * r.d - r.Y + 1 ≤ -(2 * (2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨3,by decide⟩ 3

private theorem fact129 {r : Register} (b0 : Neg r 0 2) :
    r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact130 {r : Register} (b0 : Pos r 1) :
    -4 ≤ -r.M + r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact131 {r : Register} (b0 : Pos r 1) :
    -3 < -r.M + r.n + r.X ∨ -r.M - r.d - r.n + r.Y ≤ -(3 * (2 * r.T + 2 * r.S)) := by
  normalize_fact b0 ⟨2,by decide⟩ 2

private theorem fact132 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T + r.S - r.d + r.n - r.X < -1 ∨ -(2 * r.T) < 2 * r.S + (-(2 * r.d) - r.Y + 1) + r.M := by
  normalize_fact b0 4

private theorem fact133 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T + r.S - r.d + r.n < r.X ∨ 0 < -(2 * r.d) - r.Y + 1 := by
  normalize_fact b0 5

private theorem fact134 {r : Register} (b0 : Pos r 1) :
    r.X < 1 + (r.M + r.T + r.S - r.d + r.n) ∨ r.M - 2 * r.d - r.Y + 1 + 2 * r.T ≤ -(2 * r.S) := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact135 {r : Register} (b0 : Neg r 9 0) :
    -r.M + r.d - r.n + r.Y + 1 ≤ 4 := by
  normalize_fact b0 0

private theorem fact136 {r : Register} (b0 : Neg r 9 0) :
    -r.M + r.d - r.n + r.Y < 0 ∨ r.M + r.T + r.S < r.T + r.S + r.d + r.X := by
  normalize_fact b0 6

private theorem fact137 {r : Register} (b0 : Pos r 2) :
    -1 < -r.M + r.d - r.n + r.Y + 1 ∨ r.T + r.S + r.d + r.X + r.T ≤ -r.S := by
  normalize_fact b0 ⟨0,by decide⟩ 4

private theorem fact138 {r : Register} (b0 : Pos r 2) :
    0 < -r.M + r.d - r.n + r.Y + 1 ∨ r.T + r.S + r.d + r.X ≤ 0 := by
  normalize_fact b0 ⟨0,by decide⟩ 5

private theorem fact139 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.T + r.S + r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact140 {r : Register} (b0 : Pos r 2) :
    -1 < r.T + r.S + r.n + r.X ∨ -r.M - r.d - r.n + r.Y + 1 + 2 * r.T ≤ -(2 * r.S) := by
  normalize_fact b0 ⟨2,by decide⟩ 4

private theorem fact141 {r : Register} (b0 : Pos r 2) :
    r.X < 1 + (-r.d + r.n) ∨ r.M - 2 * r.d - r.Y + 2 * r.T ≤ -(2 * r.S) := by
  normalize_fact b0 ⟨3,by decide⟩ 4

private theorem fact142 {r : Register} (b0 : Neg r 9 1) :
    2 * r.M + 2 * r.T + 2 * r.S ≤ 5 + r.Y := by
  normalize_fact b0 0

private theorem fact143 {r : Register} (b0 : Pos r 2) :
    1 < 3 + (r.M + 2 * r.T + 2 * r.S - r.Y) ∨ -r.T - r.S - r.X + 1 ≤ -(3 * (r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 2

private theorem fact144 {r : Register} (b0 : Pos r 2) :
    r.X ≤ -r.d + r.n + 4 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact145 {r : Register} (b0 : Neg r 9 2) :
    r.T + r.S + r.n + r.X < 0 ∨ 0 < -r.M - r.d - r.n + r.Y + 1 := by
  normalize_fact b0 5

private theorem fact146 {r : Register} (b0 : Neg r 9 2) :
    r.T + r.S + r.n + r.X < 1 ∨ r.M + 2 * r.T + 2 * r.S < -r.M - r.d - r.n + r.Y + 1 := by
  normalize_fact b0 6

private theorem fact147 {r : Register} (b0 : Pos r 2) :
    -4 ≤ -r.M + r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact148 {r : Register} (b0 : Pos r 2) :
    1 ≤ r.M + 2 * r.T + 2 * r.S - r.Y + 4 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact149 {r : Register} (b0 : Pos r 2) :
    0 < r.T + r.S + r.n + r.X ∨ -r.M - r.d - r.n + r.Y + 1 ≤ 0 := by
  normalize_fact b0 ⟨2,by decide⟩ 5

private theorem fact150 {r : Register} (b0 : Neg r 9 3) :
    r.M - r.d + r.n ≤ 4 + r.X := by
  normalize_fact b0 0

private theorem fact151 {r : Register} (b0 : Pos r 2) :
    1 < 2 + (r.M + 2 * r.T + 2 * r.S - r.Y) ∨ -r.T - r.S - r.X + 1 ≤ -(2 * (r.T + r.S)) := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact152 {r : Register} (b0 : Pos r 2) :
    r.X < 3 + (-r.d + r.n) ∨ 3 * (2 * r.T + 2 * r.S) + (r.M - 2 * r.d) ≤ r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 2

private theorem fact153 {r : Register} (b0 : Frame r) :
    1 ≤ -r.M - r.T - r.S + r.d - r.n + r.X ∨ 1 ≤ r.M + r.T + r.S - r.d + r.n - r.X ∨ 0 ≤ -(2 * r.d) - r.Y + 1 ∨ 1 ≤ -r.M + 2 * r.d + r.Y := by
  normalize_fact b0.site0

private theorem fact154 {r : Register} (b0 : Frame r) :
    1 ≤ -(2 * r.T) + 2 * r.d + r.Y ∨ 1 ≤ 2 * r.T - 2 * r.d - r.Y ∨ 0 ≤ r.M + r.S - r.d + r.n - r.X + 1 ∨ 1 ≤ -(2 * r.M) - r.S + r.d - r.n + r.X := by
  normalize_fact b0.site3

private theorem fact155 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y < 1 ∨ r.M + r.T + r.S < r.d + r.X := by
  normalize_fact b0 6

private theorem fact156 {r : Register} (b0 : Neg r 0 0) :
    r.d - r.n + r.Y < 2 ∨ 2 * (r.M + r.T + r.S) < r.d + r.X := by
  normalize_fact b0 7

private theorem fact157 {r : Register} (b0 : Pos r 3) :
    1 ≤ r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact158 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.M - r.Y + 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact159 {r : Register} (b0 : Pos r 3) :
    r.X ≤ r.M + r.T + r.S - r.d + r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact160 {r : Register} (b0 : Pos r 3) :
    0 ≤ -r.T + r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact161 {r : Register} (b0 : Neg r 0 2) :
    r.n + r.X < 0 ∨ 0 < -r.d - r.n + r.Y := by
  normalize_fact b0 5

private theorem fact162 {r : Register} (b0 : Neg r 0 2) :
    r.n + r.X < 1 ∨ r.M + 2 * r.T + 2 * r.S < -r.d - r.n + r.Y := by
  normalize_fact b0 6

private theorem fact163 {r : Register} (b0 : Pos r 4) :
    0 ≤ -r.M - 2 * r.T - 2 * r.S + r.d - r.n + r.Y + 1 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact164 {r : Register} (b0 : Pos r 4) :
    1 ≤ 2 * r.M + 2 * r.T + 2 * r.S - r.Y := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact165 {r : Register} (b0 : Pos r 4) :
    1 ≤ r.T + r.S + r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact166 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.M - r.T - r.d + r.n - r.X + 1 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact167 {r : Register} (b0 : Frame r) :
    2 ≤ r.T + r.S + r.n + r.X ∨ r.X ≤ -r.T - r.S - r.n ∨ 1 ≤ r.M + 2 * r.T + 2 * r.S + r.d + r.n - r.Y ∨ 0 ≤ -(2 * r.M) - 2 * r.T - 2 * r.S - r.d - r.n + r.Y + 1 := by
  normalize_fact b0.site1

private theorem fact168 {r : Register} (b0 : Frame r) :
    0 ≤ -(2 * r.M) - 2 * r.T - 2 * r.S + r.Y ∨ 2 ≤ 2 * r.M + 2 * r.T + 2 * r.S - r.Y ∨ 0 ≤ -r.M - r.T - r.S - r.X + 1 ∨ 1 ≤ r.T + r.S + r.X := by
  normalize_fact b0.site2

private theorem fact169 {r : Register} (b0 : Neg r 9 1) :
    2 * r.M + 2 * r.T + 2 * r.S - r.Y < 1 ∨ 0 < -r.T - r.S - r.X + 1 := by
  normalize_fact b0 5

private theorem fact170 {r : Register} (b0 : Neg r 9 1) :
    2 * r.M + 2 * r.T + 2 * r.S - r.Y - 1 < 1 ∨ r.M + r.T + r.S < -r.T - r.S - r.X + 1 := by
  normalize_fact b0 6

private theorem fact171 {r : Register} (b0 : Neg r 9 3) :
    r.M - r.d + r.n - r.X < -1 ∨ -(2 * r.T) < 2 * r.S + (r.M - 2 * r.d - r.Y) + r.M := by
  normalize_fact b0 4

private theorem fact172 {r : Register} (b0 : Neg r 9 3) :
    r.M - r.d + r.n < r.X ∨ r.Y < r.M - 2 * r.d := by
  normalize_fact b0 5

private theorem fact173 {r : Register} (b0 : Pos r 7) :
    -4 ≤ -(2 * r.T) + r.d - r.n + r.Y := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact174 {r : Register} (b0 : Pos r 7) :
    -4 < -(2 * r.T) + r.d - r.n + r.Y ∨ -r.d - r.X + 1 ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 ⟨0,by decide⟩ 1

private theorem fact175 {r : Register} (b0 : Pos r 7) :
    -3 < -(2 * r.T) + r.d - r.n + r.Y ∨ -r.d - r.X + 1 ≤ -(3 * (r.M - r.T)) := by
  normalize_fact b0 ⟨0,by decide⟩ 2

private theorem fact176 {r : Register} (b0 : Pos r 7) :
    -2 < -(2 * r.T) + r.d - r.n + r.Y ∨ -r.d - r.X + 1 ≤ -(2 * (r.M - r.T)) := by
  normalize_fact b0 ⟨0,by decide⟩ 3

private theorem fact177 {r : Register} (b0 : Pos r 7) :
    1 ≤ r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact178 {r : Register} (b0 : Pos r 7) :
    0 ≤ r.M - r.T - r.d + r.n - r.X + 1 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact179 {r : Register} (b0 : Pos r 7) :
    r.Y < 2 + (r.M + 2 * r.T + 2 * r.S) ∨ 2 * (r.M - r.T) + r.X ≤ 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact180 {r : Register} (b0 : Neg r 9 2) :
    r.T + r.S + r.n + r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact181 {r : Register} (b0 : Pos r 7) :
    r.Y < r.M + 2 * r.T + 2 * r.S ∨ r.X ≤ 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 5

private theorem fact182 {r : Register} (b0 : Pos r 7) :
    r.Y < 1 + (r.M + 2 * r.T + 2 * r.S) ∨ r.X ≤ r.T - r.M + 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact183 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T + r.S - r.d + r.n ≤ 4 + r.X := by
  normalize_fact b0 0

private theorem fact184 {r : Register} (b0 : Pos r 8) :
    1 < 4 + (-r.M + r.d - r.n + r.Y) ∨ 4 * (r.M - r.T) + (r.T - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 1

private theorem fact185 {r : Register} (b0 : Pos r 8) :
    0 ≤ -r.T + r.n + r.X := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact186 {r : Register} (b0 : Pos r 8) :
    r.X ≤ r.M - r.d + r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact187 {r : Register} (b0 : Pos r 8) :
    -4 ≤ 2 * r.M + 2 * r.S - r.Y + 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact188 {r : Register} (b0 : Pos r 8) :
    -4 < 2 * r.M + 2 * r.S - r.Y + 1 ∨ r.X + 4 * (r.M - r.T) ≤ r.T := by
  normalize_fact b0 ⟨1,by decide⟩ 1

private theorem fact189 {r : Register} (b0 : Pos r 8) :
    -3 < 2 * r.M + 2 * r.S - r.Y + 1 ∨ r.X + 3 * (r.M - r.T) ≤ r.T := by
  normalize_fact b0 ⟨1,by decide⟩ 2

private theorem fact190 {r : Register} (b0 : Pos r 8) :
    -2 < 2 * r.M + 2 * r.S - r.Y + 1 ∨ r.X + 2 * (r.M - r.T) ≤ r.T := by
  normalize_fact b0 ⟨1,by decide⟩ 3

private theorem fact191 {r : Register} (b0 : Pos r 8) :
    -1 < 2 * r.M + 2 * r.S - r.Y + 1 ∨ r.X ≤ r.T + (r.T - r.M) := by
  normalize_fact b0 ⟨1,by decide⟩ 4

private theorem fact192 {r : Register} (b0 : Pos r 8) :
    1 ≤ -r.M + r.d - r.n + r.Y + 4 := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact193 {r : Register} (b0 : Neg r 0 2) :
    r.n + r.X < 2 ∨ 2 * (r.M + 2 * r.T + 2 * r.S) < -r.d - r.n + r.Y := by
  normalize_fact b0 7

private theorem fact194 {r : Register} (b0 : Pos r 8) :
    1 < 3 + (-r.M + r.d - r.n + r.Y) ∨ 3 * (r.M - r.T) + (r.T - r.d) ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 2

private theorem fact195 {r : Register} (b0 : Pos r 10) :
    0 ≤ -r.M - 2 * r.T - r.n + r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact196 {r : Register} (b0 : Pos r 10) :
    2 ≤ r.d + r.n + 2 * r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact197 {r : Register} (b0 : Pos r 10) :
    2 * r.X ≤ r.d - r.n := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact198 {r : Register} (b0 : Pos r 11) :
    2 ≤ -(2 * r.M) + 3 * r.d - r.n + 2 * r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact199 {r : Register} (b0 : Pos r 11) :
    2 * r.X ≤ 2 * r.M - r.d + r.n := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact200 {r : Register} (b0 : Pos r 11) :
    0 ≤ -(2 * r.T) + 2 * r.d - r.n + r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact201 {r : Register} (b0 : Pos r 11) :
    1 ≤ r.M + 2 * r.T + 2 * r.S - 2 * r.d + r.n - r.Y := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact202 {r : Register} (b0 : Pos r 12) :
    r.X ≤ -r.n := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact203 {r : Register} (b0 : Pos r 12) :
    0 ≤ -r.d - r.n + r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact204 {r : Register} (b0 : Pos r 12) :
    r.Y ≤ r.d + r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact205 {r : Register} (b0 : Pos r 12) :
    0 ≤ r.n + r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact206 {r : Register} (b0 : Pos r 13) :
    r.X ≤ 0 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact207 {r : Register} (b0 : Pos r 13) :
    0 ≤ r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact208 {r : Register} (b0 : Pos r 13) :
    r.Y ≤ 0 := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact209 {r : Register} (b0 : Pos r 13) :
    0 ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact210 {r : Register} (b0 : Pos r 14) :
    2 * r.d ≤ r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact211 {r : Register} (b0 : Pos r 14) :
    r.Y ≤ 2 * r.d := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact212 {r : Register} (b0 : Pos r 14) :
    0 ≤ -r.d + r.n + r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact213 {r : Register} (b0 : Pos r 14) :
    r.X ≤ r.d - r.n := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact214 {r : Register} (b0 : Pos r 15) :
    r.X ≤ r.d := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact215 {r : Register} (b0 : Pos r 15) :
    0 ≤ -r.d + r.n + r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact216 {r : Register} (b0 : Pos r 15) :
    r.Y ≤ r.d - r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact217 {r : Register} (b0 : Pos r 15) :
    r.d ≤ r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact218 {r : Register} (b0 : Pos r 16) :
    0 ≤ -(2 * r.M) - 2 * r.T - 2 * r.S + 2 * r.d - 2 * r.n + r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact219 {r : Register} (b0 : Pos r 16) :
    1 ≤ -r.M + 2 * r.d + r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact220 {r : Register} (b0 : Pos r 16) :
    r.Y ≤ 2 * r.M + 2 * r.T + 2 * r.S - 2 * r.d + 2 * r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact221 {r : Register} (b0 : Pos r 16) :
    0 ≤ r.M - 2 * r.d - r.X + 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact222 {r : Register} (b0 : Pos r 17) :
    0 ≤ -(2 * r.M) - 2 * r.T - 2 * r.S + 3 * r.d - r.n + r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact223 {r : Register} (b0 : Pos r 17) :
    1 ≤ -r.M + 2 * r.d - r.n + r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact224 {r : Register} (b0 : Pos r 17) :
    r.Y ≤ 2 * r.M + 2 * r.T + 2 * r.S - 3 * r.d + r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact225 {r : Register} (b0 : Pos r 17) :
    0 ≤ r.M - 2 * r.d + r.n - r.X + 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact226 {r : Register} (b0 : Pos r 18) :
    0 ≤ -(2 * r.M) - 2 * r.T - 2 * r.S + r.d - r.n + r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact227 {r : Register} (b0 : Pos r 18) :
    1 ≤ -r.M + r.d + r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact228 {r : Register} (b0 : Pos r 18) :
    r.Y ≤ 2 * r.M + 2 * r.T + 2 * r.S - r.d + r.n := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact229 {r : Register} (b0 : Pos r 18) :
    0 ≤ r.M - r.d - r.X + 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem fact230 {r : Register} (b0 : Pos r 19) :
    0 ≤ -(2 * r.M) - 2 * r.T - 2 * r.S + 2 * r.d + r.Y := by
  normalize_fact b0 ⟨2,by decide⟩ 0

private theorem fact231 {r : Register} (b0 : Pos r 19) :
    1 ≤ -r.M + r.d - r.n + r.X := by
  normalize_fact b0 ⟨0,by decide⟩ 0

private theorem fact232 {r : Register} (b0 : Pos r 19) :
    r.Y ≤ 2 * r.M + 2 * r.T + 2 * r.S - 2 * r.d := by
  normalize_fact b0 ⟨3,by decide⟩ 0

private theorem fact233 {r : Register} (b0 : Pos r 19) :
    0 ≤ r.M - r.d + r.n - r.X + 1 := by
  normalize_fact b0 ⟨1,by decide⟩ 0

private theorem cell0 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n_3_0; have f6 := fact6 p; have f7 := fact7 p; have f8 := fact8 p
  have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h; have f12 := fact12 h
  have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell1 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact15 h; have f6 := fact16 n_2_0; have f7 := fact17 n_2_0; have f8 := fact18 n_3_1
  have f9 := fact19 p; have f10 := fact20 p; have f11 := fact21 p; have f12 := fact22 p
  have f13 := fact23 p; have f14 := fact24 p; have f15 := fact9 h; have f16 := fact10 h
  have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h; have f20 := fact14 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell2 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_0 : Neg r 7 0) (n_13_0 : Neg r 13 0) (p : Pos r 0) : False := by
  local_close [h.f0, h.f1, h.f2, h.f7, h.f8, h.f9, h.f10, h.site4, n_3_2 0, n_7_0 0, n_7_0 5, n_13_0 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 1, p ⟨0,by decide⟩ 4, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 2, p ⟨2,by decide⟩ 4, h.f3, h.f4, h.f5, h.f6, h.f11]

private theorem cell3 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_13_1 : Neg r 13 1) : False := by
  have f0 := fact9 h; have f1 := fact14 h; have f2 := fact25 n_3_2; have f3 := fact26 n_13_1
  have f4 := fact0 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact3 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell4 {r : Register} (h : Frame r) (n_7_0 : Neg r 7 0) (n_13_2 : Neg r 13 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact27 n_7_0; have f6 := fact28 n_13_2; have f7 := fact6 p; have f8 := fact29 p
  have f9 := fact30 p; have f10 := fact31 p; have f11 := fact32 p; have f12 := fact7 p
  have f13 := fact33 p; have f14 := fact8 p; have f15 := fact1 h; have f16 := fact10 h
  have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h; have f20 := fact14 h
  have f21 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell5 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_0 : Neg r 7 0) (n_13_3 : Neg r 13 3) (p : Pos r 0) : False := by
  local_close [h.f0, h.f1, h.f2, h.f8, h.f9, h.f10, h.site4, n_3_2 0, n_7_0 0, n_7_0 5, n_13_3 0, p ⟨0,by decide⟩ 0, p ⟨2,by decide⟩ 2, p ⟨2,by decide⟩ 4, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell6 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_7_1 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact16 n_2_0; have f5 := fact25 n_3_2; have f6 := fact34 n_7_1; have f7 := fact33 p
  have f8 := fact9 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact2 h; have f14 := fact14 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell7 {r : Register} (h : Frame r) (n_12_0 : Neg r 12 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact35 n_12_0; have f5 := fact6 p; have f6 := fact8 p; have f7 := fact9 h
  have f8 := fact1 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell8 {r : Register} (h : Frame r) (n_7_2 : Neg r 7 2) (n_12_1 : Neg r 12 1) : False := by
  have f0 := fact36 n_7_2; have f1 := fact37 n_12_1; have f2 := fact0 h; have f3 := fact9 h
  have f4 := fact1 h; have f5 := fact10 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact2 h; have f10 := fact14 h; have f11 := fact3 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell9 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_2 : Neg r 7 2) (n_12_2 : Neg r 12 2) (p : Pos r 0) : False := by
  local_close [h.f0, h.f1, h.f2, h.f7, h.f9, h.f10, h.site4, n_3_2 0, n_7_2 0, n_12_2 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 1, p ⟨0,by decide⟩ 4, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 4, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell10 {r : Register} (h : Frame r) (n_7_2 : Neg r 7 2) (n_12_3 : Neg r 12 3) (p : Pos r 0) : False := by
  have f0 := fact36 n_7_2; have f1 := fact38 n_12_3; have f2 := fact20 p; have f3 := fact0 h
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell11 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_3 : Neg r 7 3) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact25 n_3_2; have f5 := fact39 n_7_3; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact2 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell12 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact16 n_2_0; have f6 := fact40 n_3_3; have f7 := fact24 p; have f8 := fact9 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell13 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact15 h; have f6 := fact41 n_2_1; have f7 := fact42 n_2_1; have f8 := fact43 n_2_1
  have f9 := fact44 n_2_1; have f10 := fact45 p; have f11 := fact46 p; have f12 := fact47 p
  have f13 := fact20 p; have f14 := fact48 p; have f15 := fact21 p; have f16 := fact22 p
  have f17 := fact23 p; have f18 := fact9 h; have f19 := fact10 h; have f20 := fact11 h
  have f21 := fact12 h; have f22 := fact13 h; have f23 := fact14 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell14 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact49 n_2_2; have f5 := fact33 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell15 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_1 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact50 n_1_0; have f6 := fact18 n_3_1; have f7 := fact48 p; have f8 := fact9 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell16 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (n_13_0 : Neg r 13 0) (p : Pos r 0) : False := by
  local_close [h.f0, h.f1, h.f7, h.f8, h.f9, h.f10, h.f11, h.site4, n_2_3 0, n_2_3 6, n_4_0 0, n_7_0 5, n_13_0 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 3, p ⟨0,by decide⟩ 4, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 4, h.f2, h.f3, h.f4, h.f5, h.f6]

private theorem cell17 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_13_2 : Neg r 13 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact51 n_2_3; have f6 := fact52 n_4_0; have f7 := fact28 n_13_2; have f8 := fact6 p
  have f9 := fact31 p; have f10 := fact32 p; have f11 := fact7 p; have f12 := fact33 p
  have f13 := fact8 p; have f14 := fact1 h; have f15 := fact10 h; have f16 := fact11 h
  have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h; have f20 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell18 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (n_13_3 : Neg r 13 3) (p : Pos r 0) : False := by
  local_close [h.f0, h.f1, h.f7, h.f8, h.f9, h.f10, h.site4, n_2_3 0, n_2_3 6, n_3_2 0, n_4_0 0, n_7_0 0, n_7_0 5, n_13_3 0, p ⟨0,by decide⟩ 0, p ⟨2,by decide⟩ 4, h.f2, h.f3, h.f4, h.f5, h.f6, h.f11]

private theorem cell19 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_7_1 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact53 n_1_0
  have f4 := fact51 n_2_3; have f5 := fact25 n_3_2; have f6 := fact34 n_7_1; have f7 := fact33 p
  have f8 := fact9 h; have f9 := fact1 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact2 h; have f15 := fact14 h
  have f16 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell20 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_7_2 : Neg r 7 2) (n_12_2 : Neg r 12 2) (p : Pos r 0) : False := by
  local_close [h.f0, h.f1, h.f7, h.f9, h.f10, h.f11, h.site4, n_2_3 0, n_2_3 6, n_4_0 0, n_7_2 0, n_12_2 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 1, p ⟨0,by decide⟩ 3, p ⟨0,by decide⟩ 4, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 1, p ⟨2,by decide⟩ 4, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8]

private theorem cell21 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact53 n_1_0; have f5 := fact40 n_3_3; have f6 := fact52 n_4_0; have f7 := fact24 p
  have f8 := fact0 h; have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell22 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact54 n_1_1; have f6 := fact55 n_1_1; have f7 := fact52 n_4_0; have f8 := fact20 p
  have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h; have f12 := fact12 h
  have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell23 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_7_0 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact18 n_3_1; have f5 := fact27 n_7_0; have f6 := fact9 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact2 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell24 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_0 : Neg r 4 0) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact1 h; have f3 := fact14 h
  have f4 := fact56 n_1_2; have f5 := fact52 n_4_0; have f6 := fact57 n_7_1; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact2 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell25 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_7_2 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact51 n_2_3; have f3 := fact18 n_3_1
  have f4 := fact36 n_7_2; have f5 := fact20 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact2 h; have f13 := fact14 h; have f14 := fact4 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell26 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_7_3 : Neg r 7 3) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact9 h; have f1 := fact14 h; have f2 := fact58 n_1_2; have f3 := fact18 n_3_1
  have f4 := fact39 n_7_3; have f5 := fact59 n_8_0; have f6 := fact0 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact4 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell27 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (n_8_1 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact3 h; have f3 := fact58 n_1_2
  have f4 := fact52 n_4_0; have f5 := fact39 n_7_3; have f6 := fact60 n_8_1; have f7 := fact9 h
  have f8 := fact1 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact2 h; have f14 := fact4 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell28 {r : Register} (h : Frame r) (n_7_3 : Neg r 7 3) (n_8_2 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact39 n_7_3; have f5 := fact61 n_8_2; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact2 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell29 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_0 : Neg r 4 0) (n_8_3 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact56 n_1_2; have f3 := fact52 n_4_0
  have f4 := fact62 n_8_3; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell30 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_7_1 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact51 n_2_3; have f6 := fact63 n_2_3; have f7 := fact25 n_3_2
  have f8 := fact52 n_4_0; have f9 := fact34 n_7_1; have f10 := fact64 p; have f11 := fact65 p
  have f12 := fact66 p; have f13 := fact8 p; have f14 := fact20 p; have f15 := fact1 h
  have f16 := fact10 h; have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h
  have f20 := fact2 h; have f21 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell31 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_3 : Neg r 3 3) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact58 n_1_2; have f6 := fact40 n_3_3; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell32 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_0 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact67 n_1_3; have f5 := fact5 n_3_0; have f6 := fact7 p; have f7 := fact33 p
  have f8 := fact9 h; have f9 := fact1 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell33 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact15 h
  have f4 := fact68 n_1_3; have f5 := fact69 n_1_3; have f6 := fact51 n_2_3; have f7 := fact18 n_3_1
  have f8 := fact52 n_4_0; have f9 := fact33 p; have f10 := fact48 p; have f11 := fact21 p
  have f12 := fact22 p; have f13 := fact23 p; have f14 := fact24 p; have f15 := fact9 h
  have f16 := fact10 h; have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h
  have f20 := fact2 h; have f21 := fact14 h; have f22 := fact4 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell34 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_2 : Neg r 3 2) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact67 n_1_3; have f5 := fact25 n_3_2; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact2 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell35 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_3 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact68 n_1_3; have f5 := fact40 n_3_3; have f6 := fact19 p; have f7 := fact23 p
  have f8 := fact24 p; have f9 := fact9 h; have f10 := fact1 h; have f11 := fact10 h
  have f12 := fact11 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell36 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact70 n_4_1; have f3 := fact19 p
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell37 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact71 n_4_2; have f5 := fact33 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell38 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact3 h; have f3 := fact5 n_3_0
  have f4 := fact72 n_4_3; have f5 := fact7 p; have f6 := fact33 p; have f7 := fact9 h
  have f8 := fact1 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact2 h; have f14 := fact4 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell39 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact53 n_1_0; have f5 := fact73 n_1_0; have f6 := fact50 n_1_0; have f7 := fact18 n_3_1
  have f8 := fact72 n_4_3; have f9 := fact19 p; have f10 := fact22 p; have f11 := fact23 p
  have f12 := fact24 p; have f13 := fact9 h; have f14 := fact10 h; have f15 := fact11 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact2 h; have f19 := fact14 h
  have f20 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell40 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact54 n_1_1; have f6 := fact74 n_8_0; have f7 := fact9 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell41 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_1 : Neg r 3 1) (n_8_1 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact75 n_1_1; have f5 := fact18 n_3_1; have f6 := fact76 n_8_1; have f7 := fact6 p
  have f8 := fact19 p; have f9 := fact77 p; have f10 := fact78 p; have f11 := fact45 p
  have f12 := fact46 p; have f13 := fact48 p; have f14 := fact23 p; have f15 := fact9 h
  have f16 := fact10 h; have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h
  have f20 := fact2 h; have f21 := fact4 h; have f22 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell42 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_2 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact72 n_4_3; have f5 := fact61 n_8_2; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact2 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell43 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_1 : Neg r 3 1) (n_8_3 : Neg r 8 3) (p : Pos r 0) : False := by
  local_close [h.f0, h.f1, h.f2, h.f9, h.site8, n_1_1 5, n_1_1 6, n_3_1 0, n_8_3 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 3, p ⟨1,by decide⟩ 4, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 1, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 3, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f10, h.f11]

private theorem cell44 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_0 : Neg r 8 0) : False := by
  have f0 := fact9 h; have f1 := fact14 h; have f2 := fact58 n_1_2; have f3 := fact18 n_3_1
  have f4 := fact72 n_4_3; have f5 := fact59 n_8_0; have f6 := fact0 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact2 h; have f13 := fact3 h; have f14 := fact4 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell45 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_8_1 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact58 n_1_2; have f6 := fact56 n_1_2; have f7 := fact18 n_3_1
  have f8 := fact60 n_8_1; have f9 := fact76 n_8_1; have f10 := fact19 p; have f11 := fact77 p
  have f12 := fact78 p; have f13 := fact45 p; have f14 := fact46 p; have f15 := fact48 p
  have f16 := fact1 h; have f17 := fact10 h; have f18 := fact11 h; have f19 := fact12 h
  have f20 := fact13 h; have f21 := fact2 h; have f22 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell46 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_8_3 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact58 n_1_2; have f6 := fact56 n_1_2; have f7 := fact62 n_8_3; have f8 := fact46 p
  have f9 := fact48 p; have f10 := fact1 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h; have f16 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell47 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact68 n_1_3; have f3 := fact69 n_1_3
  have f4 := fact18 n_3_1; have f5 := fact6 p; have f6 := fact19 p; have f7 := fact77 p
  have f8 := fact48 p; have f9 := fact23 p; have f10 := fact24 p; have f11 := fact9 h
  have f12 := fact1 h; have f13 := fact10 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact2 h; have f18 := fact14 h; have f19 := fact4 h
  have f20 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell48 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_3 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact25 n_3_2; have f5 := fact72 n_4_3; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact2 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell49 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_3 : Neg r 3 3) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact53 n_1_0; have f6 := fact40 n_3_3; have f7 := fact72 n_4_3; have f8 := fact19 p
  have f9 := fact23 p; have f10 := fact24 p; have f11 := fact9 h; have f12 := fact10 h
  have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h; have f16 := fact14 h
  have f17 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell50 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_3 : Neg r 3 3) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact1 h; have f3 := fact14 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact75 n_1_1; have f7 := fact40 n_3_3
  have f8 := fact72 n_4_3; have f9 := fact19 p; have f10 := fact46 p; have f11 := fact48 p
  have f12 := fact23 p; have f13 := fact10 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact2 h; have f18 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell51 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_3 : Neg r 3 3) (n_4_3 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact58 n_1_2; have f5 := fact40 n_3_3; have f6 := fact72 n_4_3; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact2 h; have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell52 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact53 n_1_0; have f6 := fact79 n_1_0; have f7 := fact80 n_1_0; have f8 := fact73 n_1_0
  have f9 := fact81 p; have f10 := fact82 p; have f11 := fact83 p; have f12 := fact84 p
  have f13 := fact85 p; have f14 := fact86 p; have f15 := fact9 h; have f16 := fact10 h
  have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h; have f20 := fact14 h
  have f21 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell53 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact54 n_1_1; have f6 := fact87 n_1_1; have f7 := fact52 n_4_0; have f8 := fact88 p
  have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h; have f12 := fact12 h
  have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell54 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact70 n_4_1; have f6 := fact89 p; have f7 := fact90 p; have f8 := fact91 p
  have f9 := fact92 p; have f10 := fact9 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h; have f16 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell55 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact54 n_1_1; have f6 := fact71 n_4_2; have f7 := fact88 p; have f8 := fact9 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell56 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (n_8_0 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact54 n_1_1; have f5 := fact72 n_4_3; have f6 := fact74 n_8_0; have f7 := fact91 p
  have f8 := fact9 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact2 h; have f14 := fact14 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell57 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_18_0 : Neg r 18 0) : False := by
  have f0 := fact9 h; have f1 := fact14 h; have f2 := fact72 n_4_3; have f3 := fact93 n_18_0
  have f4 := fact0 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact3 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell58 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (n_18_1 : Neg r 18 1) (p : Pos r 9) : False := by
  local_close [h.f0, h.f2, h.f8, h.f9, h.f10, h.site5, n_4_3 0, n_8_1 0, n_8_1 6, n_18_1 0, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 3, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell59 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (n_18_2 : Neg r 18 2) (p : Pos r 9) : False := by
  local_close [h.f0, h.f2, h.f8, h.f9, h.f10, h.site5, n_4_3 0, n_8_1 0, n_8_1 6, n_18_2 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 1, p ⟨3,by decide⟩ 3, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell60 {r : Register} (h : Frame r) (n_8_1 : Neg r 8 1) (n_18_3 : Neg r 18 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact60 n_8_1; have f5 := fact94 n_18_3; have f6 := fact95 p; have f7 := fact96 p
  have f8 := fact97 p; have f9 := fact89 p; have f10 := fact90 p; have f11 := fact91 p
  have f12 := fact92 p; have f13 := fact1 h; have f14 := fact10 h; have f15 := fact11 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact2 h; have f19 := fact14 h
  have f20 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell61 {r : Register} (h : Frame r) (n_8_3 : Neg r 8 3) (n_19_0 : Neg r 19 0) : False := by
  have f0 := fact62 n_8_3; have f1 := fact98 n_19_0; have f2 := fact0 h; have f3 := fact9 h
  have f4 := fact1 h; have f5 := fact10 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact2 h; have f10 := fact14 h; have f11 := fact3 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell62 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_19_1 : Neg r 19 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact72 n_4_3
  have f4 := fact99 n_19_1; have f5 := fact95 p; have f6 := fact91 p; have f7 := fact92 p
  have f8 := fact9 h; have f9 := fact1 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact2 h; have f15 := fact14 h
  have f16 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell63 {r : Register} (h : Frame r) (n_8_3 : Neg r 8 3) (n_19_2 : Neg r 19 2) (p : Pos r 9) : False := by
  have f0 := fact62 n_8_3; have f1 := fact100 n_19_2; have f2 := fact86 p; have f3 := fact0 h
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell64 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_3 : Neg r 8 3) (n_19_3 : Neg r 19 3) (p : Pos r 9) : False := by
  local_close [h.f0, h.f1, h.f2, h.f9, h.f10, h.site5, n_4_3 0, n_8_3 0, n_19_3 0, p ⟨1,by decide⟩ 2, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 1, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 3, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell65 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact5 n_3_0; have f3 := fact101 p
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell66 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact15 h; have f6 := fact16 n_2_0; have f7 := fact102 n_2_0; have f8 := fact18 n_3_1
  have f9 := fact95 p; have f10 := fact85 p; have f11 := fact92 p; have f12 := fact86 p
  have f13 := fact9 h; have f14 := fact10 h; have f15 := fact11 h; have f16 := fact12 h
  have f17 := fact13 h; have f18 := fact14 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell67 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact103 n_2_1; have f6 := fact52 n_4_0; have f7 := fact84 p; have f8 := fact9 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell68 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact58 n_1_2; have f6 := fact18 n_3_1; have f7 := fact70 n_4_1; have f8 := fact95 p
  have f9 := fact96 p; have f10 := fact97 p; have f11 := fact89 p; have f12 := fact90 p
  have f13 := fact91 p; have f14 := fact92 p; have f15 := fact9 h; have f16 := fact10 h
  have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h; have f20 := fact14 h
  have f21 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell69 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact41 n_2_1; have f5 := fact18 n_3_1; have f6 := fact71 n_4_2; have f7 := fact88 p
  have f8 := fact0 h; have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell70 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_1 : Neg r 2 1) (n_4_3 : Neg r 4 3) (n_8_0 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact58 n_1_2
  have f4 := fact41 n_2_1; have f5 := fact72 n_4_3; have f6 := fact74 n_8_0; have f7 := fact91 p
  have f8 := fact9 h; have f9 := fact1 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact2 h; have f15 := fact14 h
  have f16 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell71 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_8_1 : Neg r 8 1) (n_18_1 : Neg r 18 1) (p : Pos r 9) : False := by
  local_close [h.f0, h.f1, h.f7, h.f8, h.f9, h.f10, h.site5, n_1_2 0, n_1_2 7, n_3_1 0, n_8_1 0, n_8_1 6, n_18_1 0, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 3, h.f2, h.f3, h.f4, h.f5, h.f6, h.f11]

private theorem cell72 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (n_18_2 : Neg r 18 2) (p : Pos r 9) : False := by
  local_close [h.f0, h.f8, h.f9, h.f10, h.site5, n_1_2 0, n_1_2 7, n_2_1 0, n_3_1 0, n_4_3 0, n_8_1 6, n_18_2 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 3, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell73 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_18_3 : Neg r 18 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact58 n_1_2; have f6 := fact18 n_3_1; have f7 := fact94 n_18_3; have f8 := fact95 p
  have f9 := fact89 p; have f10 := fact90 p; have f11 := fact91 p; have f12 := fact92 p
  have f13 := fact1 h; have f14 := fact10 h; have f15 := fact11 h; have f16 := fact12 h
  have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell74 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_19_1 : Neg r 19 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact58 n_1_2
  have f4 := fact18 n_3_1; have f5 := fact72 n_4_3; have f6 := fact99 n_19_1; have f7 := fact95 p
  have f8 := fact89 p; have f9 := fact91 p; have f10 := fact104 p; have f11 := fact105 p
  have f12 := fact92 p; have f13 := fact9 h; have f14 := fact1 h; have f15 := fact10 h
  have f16 := fact11 h; have f17 := fact12 h; have f18 := fact13 h; have f19 := fact2 h
  have f20 := fact14 h; have f21 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell75 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_3 : Neg r 8 3) (n_19_3 : Neg r 19 3) (p : Pos r 9) : False := by
  local_close [h.f0, h.f1, h.f7, h.f9, h.f10, h.site5, n_1_2 0, n_1_2 7, n_3_1 0, n_4_3 0, n_8_3 0, n_19_3 0, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 1, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 3, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell76 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact58 n_1_2
  have f4 := fact106 n_2_2; have f5 := fact107 n_2_2; have f6 := fact18 n_3_1
  have f7 := fact52 n_4_0; have f8 := fact95 p; have f9 := fact108 p; have f10 := fact109 p
  have f11 := fact110 p; have f12 := fact85 p; have f13 := fact88 p; have f14 := fact91 p
  have f15 := fact9 h; have f16 := fact10 h; have f17 := fact11 h; have f18 := fact12 h
  have f19 := fact13 h; have f20 := fact2 h; have f21 := fact14 h; have f22 := fact4 h
  have f23 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell77 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact49 n_2_2; have f3 := fact18 n_3_1
  have f4 := fact70 n_4_1; have f5 := fact95 p; have f6 := fact96 p; have f7 := fact97 p
  have f8 := fact89 p; have f9 := fact90 p; have f10 := fact91 p; have f11 := fact9 h
  have f12 := fact1 h; have f13 := fact10 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact2 h; have f18 := fact14 h; have f19 := fact4 h
  have f20 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell78 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact106 n_2_2; have f5 := fact71 n_4_2; have f6 := fact101 p; have f7 := fact85 p
  have f8 := fact88 p; have f9 := fact9 h; have f10 := fact1 h; have f11 := fact10 h
  have f12 := fact11 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell79 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_3 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact49 n_2_2; have f5 := fact72 n_4_3; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact2 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell80 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_7_2 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact111 n_2_3; have f3 := fact18 n_3_1
  have f4 := fact36 n_7_2; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell81 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (n_8_0 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact1 h; have f3 := fact14 h
  have f4 := fact3 h; have f5 := fact15 h; have f6 := fact58 n_1_2; have f7 := fact112 n_1_2
  have f8 := fact51 n_2_3; have f9 := fact18 n_3_1; have f10 := fact52 n_4_0
  have f11 := fact39 n_7_3; have f12 := fact59 n_8_0; have f13 := fact105 p; have f14 := fact92 p
  have f15 := fact86 p; have f16 := fact10 h; have f17 := fact11 h; have f18 := fact12 h
  have f19 := fact13 h; have f20 := fact2 h; have f21 := fact4 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell82 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (n_8_3 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact15 h; have f5 := fact58 n_1_2; have f6 := fact51 n_2_3; have f7 := fact18 n_3_1
  have f8 := fact52 n_4_0; have f9 := fact39 n_7_3; have f10 := fact62 n_8_3; have f11 := fact105 p
  have f12 := fact92 p; have f13 := fact86 p; have f14 := fact9 h; have f15 := fact10 h
  have f16 := fact11 h; have f17 := fact12 h; have f18 := fact13 h; have f19 := fact2 h
  have f20 := fact4 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell83 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_2 : Neg r 4 2) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact51 n_2_3; have f6 := fact71 n_4_2; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell84 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_0 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact15 h; have f6 := fact58 n_1_2; have f7 := fact112 n_1_2
  have f8 := fact18 n_3_1; have f9 := fact72 n_4_3; have f10 := fact74 n_8_0
  have f11 := fact59 n_8_0; have f12 := fact104 p; have f13 := fact105 p; have f14 := fact92 p
  have f15 := fact86 p; have f16 := fact1 h; have f17 := fact10 h; have f18 := fact11 h
  have f19 := fact12 h; have f20 := fact13 h; have f21 := fact2 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell85 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (n_18_2 : Neg r 18 2) (p : Pos r 9) : False := by
  local_close [h.f8, h.f9, h.f10, h.site5, n_1_2 0, n_1_2 7, n_2_3 0, n_3_1 0, n_4_3 0, n_8_1 0, n_8_1 6, n_18_2 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 3, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell86 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact14 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact113 n_2_0; have f7 := fact52 n_4_0
  have f8 := fact114 n_7_0; have f9 := fact101 p; have f10 := fact115 p; have f11 := fact116 p
  have f12 := fact117 p; have f13 := fact81 p; have f14 := fact82 p; have f15 := fact95 p
  have f16 := fact84 p; have f17 := fact85 p; have f18 := fact9 h; have f19 := fact10 h
  have f20 := fact11 h; have f21 := fact12 h; have f22 := fact13 h; have f23 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell87 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact16 n_2_0; have f6 := fact34 n_7_1; have f7 := fact9 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell88 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_7_2 : Neg r 7 2) (p : Pos r 9) : False := by
  local_close [h.f0, h.f1, h.f2, h.f7, h.f8, h.f9, h.f10, h.site6, n_2_0 0, n_2_0 6, n_2_0 7, n_3_2 0, n_4_0 0, n_7_2 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 3, p ⟨0,by decide⟩ 4, p ⟨0,by decide⟩ 5, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 4, h.f3, h.f4, h.f5, h.f6, h.f11]

private theorem cell89 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact41 n_2_1; have f5 := fact44 n_2_1; have f6 := fact103 n_2_1
  have f7 := fact25 n_3_2; have f8 := fact52 n_4_0; have f9 := fact101 p; have f10 := fact110 p
  have f11 := fact85 p; have f12 := fact88 p; have f13 := fact9 h; have f14 := fact10 h
  have f15 := fact11 h; have f16 := fact12 h; have f17 := fact13 h; have f18 := fact2 h
  have f19 := fact14 h; have f20 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell90 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact106 n_2_2; have f5 := fact107 n_2_2; have f6 := fact52 n_4_0; have f7 := fact101 p
  have f8 := fact85 p; have f9 := fact88 p; have f10 := fact9 h; have f11 := fact1 h
  have f12 := fact10 h; have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell91 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact51 n_2_3; have f6 := fact111 n_2_3; have f7 := fact52 n_4_0
  have f8 := fact27 n_7_0; have f9 := fact114 n_7_0; have f10 := fact101 p; have f11 := fact115 p
  have f12 := fact116 p; have f13 := fact117 p; have f14 := fact81 p; have f15 := fact82 p
  have f16 := fact84 p; have f17 := fact1 h; have f18 := fact10 h; have f19 := fact11 h
  have f20 := fact12 h; have f21 := fact13 h; have f22 := fact2 h; have f23 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell92 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_7_1 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact14 h; have f3 := fact63 n_2_3
  have f4 := fact25 n_3_2; have f5 := fact34 n_7_1; have f6 := fact1 h; have f7 := fact10 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact13 h; have f11 := fact2 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell93 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_7_2 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact51 n_2_3; have f6 := fact111 n_2_3; have f7 := fact36 n_7_2; have f8 := fact82 p
  have f9 := fact84 p; have f10 := fact1 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h; have f16 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell94 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact3 h; have f3 := fact25 n_3_2
  have f4 := fact70 n_4_1; have f5 := fact90 p; have f6 := fact91 p; have f7 := fact9 h
  have f8 := fact1 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact2 h; have f14 := fact4 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell95 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact14 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact113 n_2_0
  have f8 := fact25 n_3_2; have f9 := fact71 n_4_2; have f10 := fact101 p; have f11 := fact82 p
  have f12 := fact85 p; have f13 := fact10 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell96 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_2 : Neg r 3 2) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact41 n_2_1; have f6 := fact25 n_3_2; have f7 := fact71 n_4_2; have f8 := fact101 p
  have f9 := fact85 p; have f10 := fact88 p; have f11 := fact9 h; have f12 := fact10 h
  have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h; have f16 := fact14 h
  have f17 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell97 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact40 n_3_3; have f5 := fact91 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell98 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact67 n_1_3; have f5 := fact91 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell99 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact118 n_0_0; have f6 := fact119 p; have f7 := fact120 p; have f8 := fact9 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell100 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact121 n_0_1; have f6 := fact122 n_0_1; have f7 := fact123 p; have f8 := fact124 p
  have f9 := fact125 p; have f10 := fact126 p; have f11 := fact127 p; have f12 := fact128 p
  have f13 := fact9 h; have f14 := fact10 h; have f15 := fact11 h; have f16 := fact12 h
  have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell101 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact129 n_0_2; have f5 := fact130 p; have f6 := fact131 p; have f7 := fact9 h
  have f8 := fact1 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell102 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact4 h; have f6 := fact132 n_0_3; have f7 := fact133 n_0_3; have f8 := fact130 p
  have f9 := fact123 p; have f10 := fact126 p; have f11 := fact128 p; have f12 := fact134 p
  have f13 := fact10 h; have f14 := fact11 h; have f15 := fact12 h; have f16 := fact13 h
  have f17 := fact14 h; have f18 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell103 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact135 n_9_0; have f6 := fact136 n_9_0; have f7 := fact137 p; have f8 := fact138 p
  have f9 := fact139 p; have f10 := fact140 p; have f11 := fact141 p; have f12 := fact9 h
  have f13 := fact10 h; have f14 := fact11 h; have f15 := fact12 h; have f16 := fact13 h
  have f17 := fact14 h; have f18 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell104 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact142 n_9_1; have f6 := fact143 p; have f7 := fact144 p; have f8 := fact9 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell105 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact145 n_9_2; have f6 := fact146 n_9_2; have f7 := fact147 p; have f8 := fact148 p
  have f9 := fact140 p; have f10 := fact149 p; have f11 := fact1 h; have f12 := fact10 h
  have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h; have f16 := fact14 h
  have f17 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell106 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact150 n_9_3; have f6 := fact151 p; have f7 := fact144 p; have f8 := fact152 p
  have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h; have f12 := fact12 h
  have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell107 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact9 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact14 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact153 h; have f7 := fact154 h
  have f8 := fact155 n_0_0; have f9 := fact156 n_0_0; have f10 := fact157 p; have f11 := fact158 p
  have f12 := fact159 p; have f13 := fact0 h; have f14 := fact10 h; have f15 := fact11 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell108 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact15 h
  have f4 := fact121 n_0_1; have f5 := fact157 p; have f6 := fact158 p; have f7 := fact160 p
  have f8 := fact159 p; have f9 := fact9 h; have f10 := fact1 h; have f11 := fact10 h
  have f12 := fact11 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact3 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell109 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact161 n_0_2
  have f4 := fact162 n_0_2; have f5 := fact158 p; have f6 := fact160 p; have f7 := fact159 p
  have f8 := fact9 h; have f9 := fact1 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact3 h
  have f16 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell110 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact133 n_0_3; have f3 := fact157 p
  have f4 := fact159 p; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell111 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact15 h
  have f4 := fact135 n_9_0; have f5 := fact163 p; have f6 := fact164 p; have f7 := fact165 p
  have f8 := fact166 p; have f9 := fact9 h; have f10 := fact1 h; have f11 := fact10 h
  have f12 := fact11 h; have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact3 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell112 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact167 h; have f5 := fact168 h; have f6 := fact169 n_9_1; have f7 := fact170 n_9_1
  have f8 := fact163 p; have f9 := fact164 p; have f10 := fact165 p; have f11 := fact0 h
  have f12 := fact9 h; have f13 := fact10 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell113 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact146 n_9_2; have f3 := fact164 p
  have f4 := fact165 p; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell114 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact171 n_9_3
  have f4 := fact172 n_9_3; have f5 := fact163 p; have f6 := fact165 p; have f7 := fact166 p
  have f8 := fact9 h; have f9 := fact1 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact3 h
  have f16 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell115 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact118 n_0_0; have f6 := fact155 n_0_0; have f7 := fact173 p; have f8 := fact174 p
  have f9 := fact175 p; have f10 := fact176 p; have f11 := fact177 p; have f12 := fact178 p
  have f13 := fact9 h; have f14 := fact10 h; have f15 := fact11 h; have f16 := fact12 h
  have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell116 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (n_9_0 : Neg r 9 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact121 n_0_1; have f5 := fact135 n_9_0; have f6 := fact177 p; have f7 := fact178 p
  have f8 := fact9 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact3 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell117 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact142 n_9_1; have f5 := fact179 p; have f6 := fact177 p; have f7 := fact178 p
  have f8 := fact9 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact2 h; have f14 := fact4 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell118 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact180 n_9_2; have f5 := fact177 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell119 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (n_9_3 : Neg r 9 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact122 n_0_1; have f5 := fact150 n_9_3; have f6 := fact181 p; have f7 := fact177 p
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact2 h; have f13 := fact14 h; have f14 := fact4 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell120 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact1 h; have f3 := fact14 h
  have f4 := fact3 h; have f5 := fact162 n_0_2; have f6 := fact182 p; have f7 := fact177 p
  have f8 := fact178 p; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact2 h; have f14 := fact4 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell121 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact183 n_0_3; have f5 := fact178 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell122 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact14 h; have f3 := fact3 h
  have f4 := fact118 n_0_0; have f5 := fact184 p; have f6 := fact185 p; have f7 := fact186 p
  have f8 := fact9 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact2 h; have f14 := fact4 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell123 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (n_9_0 : Neg r 9 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact121 n_0_1; have f5 := fact135 n_9_0; have f6 := fact185 p; have f7 := fact186 p
  have f8 := fact9 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact14 h; have f14 := fact3 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell124 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact142 n_9_1; have f6 := fact169 n_9_1; have f7 := fact187 p; have f8 := fact188 p
  have f9 := fact189 p; have f10 := fact190 p; have f11 := fact191 p; have f12 := fact185 p
  have f13 := fact186 p; have f14 := fact9 h; have f15 := fact10 h; have f16 := fact11 h
  have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h; have f20 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell125 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact180 n_9_2; have f5 := fact185 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell126 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact172 n_9_3; have f3 := fact192 p
  have f4 := fact186 p; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell127 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact129 n_0_2; have f6 := fact193 n_0_2; have f7 := fact194 p; have f8 := fact187 p
  have f9 := fact185 p; have f10 := fact186 p; have f11 := fact9 h; have f12 := fact10 h
  have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h; have f16 := fact14 h
  have f17 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell128 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact183 n_0_3; have f5 := fact186 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell129 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 10) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact135 n_9_0; have f3 := fact195 p
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact14 h; have f11 := fact3 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell130 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 10) : False := by
  local_close [h.f1, h.f2, h.f7, h.f10, h.site7, n_9_1 5, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f0, h.f3, h.f4, h.f5, h.f6, h.f8, h.f9, h.f11]

private theorem cell131 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 10) : False := by
  have f0 := fact9 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact15 h; have f5 := fact180 n_9_2; have f6 := fact196 p; have f7 := fact197 p
  have f8 := fact0 h; have f9 := fact1 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell132 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 10) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact3 h; have f3 := fact150 n_9_3
  have f4 := fact197 p; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell133 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 11) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact155 n_0_0
  have f4 := fact198 p; have f5 := fact199 p; have f6 := fact200 p; have f7 := fact201 p
  have f8 := fact0 h; have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h
  have f12 := fact12 h; have f13 := fact13 h; have f14 := fact14 h; have f15 := fact3 h
  have f16 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell134 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 11) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact121 n_0_1; have f3 := fact122 n_0_1
  have f4 := fact198 p; have f5 := fact199 p; have f6 := fact201 p; have f7 := fact0 h
  have f8 := fact9 h; have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact13 h; have f13 := fact2 h; have f14 := fact14 h; have f15 := fact4 h
  have f16 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell135 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 11) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact3 h; have f3 := fact129 n_0_2
  have f4 := fact198 p; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell136 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 11) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact183 n_0_3; have f6 := fact199 p; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell137 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 12) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact155 n_0_0; have f6 := fact202 p; have f7 := fact203 p; have f8 := fact1 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell138 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 12) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact121 n_0_1; have f6 := fact204 p; have f7 := fact9 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell139 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 12) : False := by
  have f0 := fact161 n_0_2; have f1 := fact205 p; have f2 := fact204 p; have f3 := fact0 h
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell140 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 12) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact183 n_0_3; have f6 := fact202 p; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell141 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 13) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact155 n_0_0; have f6 := fact206 p; have f7 := fact207 p; have f8 := fact9 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell142 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 13) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact121 n_0_1; have f5 := fact208 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell143 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 13) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact161 n_0_2; have f3 := fact209 p
  have f4 := fact208 p; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell144 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 13) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact183 n_0_3; have f6 := fact206 p; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell145 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 14) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact118 n_0_0; have f3 := fact210 p
  have f4 := fact9 h; have f5 := fact10 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact13 h; have f9 := fact2 h; have f10 := fact14 h; have f11 := fact3 h
  have f12 := fact4 h; have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell146 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 14) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact121 n_0_1; have f5 := fact211 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell147 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 14) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact162 n_0_2; have f6 := fact212 p; have f7 := fact211 p; have f8 := fact1 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell148 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 14) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact183 n_0_3; have f6 := fact213 p; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell149 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 15) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact155 n_0_0; have f6 := fact214 p; have f7 := fact215 p; have f8 := fact9 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell150 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 15) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact121 n_0_1; have f6 := fact216 p; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell151 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 15) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact161 n_0_2; have f3 := fact217 p
  have f4 := fact216 p; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell152 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 15) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact183 n_0_3; have f6 := fact214 p; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell153 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 16) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact135 n_9_0; have f6 := fact218 p; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell154 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 16) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact169 n_9_1; have f6 := fact219 p; have f7 := fact220 p; have f8 := fact9 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell155 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 16) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact180 n_9_2; have f6 := fact219 p; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell156 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 16) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact171 n_9_3; have f3 := fact221 p
  have f4 := fact218 p; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell157 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 17) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact135 n_9_0; have f5 := fact222 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell158 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 17) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact142 n_9_1; have f6 := fact169 n_9_1; have f7 := fact223 p; have f8 := fact224 p
  have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h; have f12 := fact12 h
  have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell159 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 17) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact180 n_9_2; have f6 := fact223 p; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell160 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 17) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact172 n_9_3; have f6 := fact225 p; have f7 := fact222 p; have f8 := fact1 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell161 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 18) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact135 n_9_0; have f5 := fact226 p; have f6 := fact9 h; have f7 := fact1 h
  have f8 := fact10 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h
  have f12 := fact14 h; have f13 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell162 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 18) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact169 n_9_1; have f6 := fact227 p; have f7 := fact228 p; have f8 := fact9 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell163 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 18) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact180 n_9_2; have f6 := fact227 p; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell164 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 18) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact171 n_9_3; have f3 := fact229 p
  have f4 := fact226 p; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell165 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 19) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact135 n_9_0; have f6 := fact230 p; have f7 := fact9 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell166 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 19) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact169 n_9_1; have f6 := fact231 p; have f7 := fact232 p; have f8 := fact1 h
  have f9 := fact10 h; have f10 := fact11 h; have f11 := fact12 h; have f12 := fact13 h
  have f13 := fact14 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell167 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 19) : False := by
  have f0 := fact0 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact180 n_9_2; have f6 := fact231 p; have f7 := fact1 h; have f8 := fact10 h
  have f9 := fact11 h; have f10 := fact12 h; have f11 := fact13 h; have f12 := fact14 h
  have f13 := fact15 h; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell168 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 19) : False := by
  have f0 := fact171 n_9_3; have f1 := fact233 p; have f2 := fact230 p; have f3 := fact0 h
  have f4 := fact9 h; have f5 := fact1 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact13 h; have f10 := fact2 h; have f11 := fact14 h
  have f12 := fact3 h; have f13 := fact4 h; have f14 := fact15 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cover0 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_0 : Neg r 7 0) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_13 with n_13_0 | n_13_1 | n_13_2 | n_13_3
  · exact cell2 h n_3_2 n_7_0 n_13_0 p
  · exact cell3 h n_3_2 n_13_1
  · exact cell4 h n_7_0 n_13_2 p
  · exact cell5 h n_3_2 n_7_0 n_13_3 p

private theorem cover1 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_2 : Neg r 7 2) (o_12 : Outside12 r) (p : Pos r 0) : False := by
  rcases o_12 with n_12_0 | n_12_1 | n_12_2 | n_12_3
  · exact cell7 h n_12_0 p
  · exact cell8 h n_7_2 n_12_1
  · exact cell9 h n_3_2 n_7_2 n_12_2 p
  · exact cell10 h n_7_2 n_12_3 p

private theorem cover2 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (o_7 : Outside7 r) (o_12 : Outside12 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cover0 h n_3_2 n_7_0 o_13 p
  · exact cell6 h n_2_0 n_3_2 n_7_1 p
  · exact cover1 h n_3_2 n_7_2 o_12 p
  · exact cell11 h n_3_2 n_7_3

private theorem cover3 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (o_3 : Outside3 r) (o_7 : Outside7 r) (o_12 : Outside12 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell0 h n_3_0 p
  · exact cell1 h n_2_0 n_3_1 p
  · exact cover2 h n_2_0 n_3_2 o_7 o_12 o_13 p
  · exact cell12 h n_2_0 n_3_3 p

private theorem cover4 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_13 with n_13_0 | n_13_1 | n_13_2 | n_13_3
  · exact cell16 h n_2_3 n_4_0 n_7_0 n_13_0 p
  · exact cell3 h n_3_2 n_13_1
  · exact cell17 h n_2_3 n_4_0 n_13_2 p
  · exact cell18 h n_2_3 n_3_2 n_4_0 n_7_0 n_13_3 p

private theorem cover5 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_7_2 : Neg r 7 2) (o_12 : Outside12 r) (p : Pos r 0) : False := by
  rcases o_12 with n_12_0 | n_12_1 | n_12_2 | n_12_3
  · exact cell7 h n_12_0 p
  · exact cell8 h n_7_2 n_12_1
  · exact cell20 h n_2_3 n_4_0 n_7_2 n_12_2 p
  · exact cell10 h n_7_2 n_12_3 p

private theorem cover6 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (o_7 : Outside7 r) (o_12 : Outside12 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cover4 h n_2_3 n_3_2 n_4_0 n_7_0 o_13 p
  · exact cell19 h n_1_0 n_2_3 n_3_2 n_7_1 p
  · exact cover5 h n_2_3 n_4_0 n_7_2 o_12 p
  · exact cell11 h n_3_2 n_7_3

private theorem cover7 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (o_3 : Outside3 r) (o_7 : Outside7 r) (o_12 : Outside12 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell0 h n_3_0 p
  · exact cell15 h n_1_0 n_3_1 p
  · exact cover6 h n_1_0 n_2_3 n_3_2 n_4_0 o_7 o_12 o_13 p
  · exact cell21 h n_1_0 n_3_3 n_4_0 p

private theorem cover8 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (o_8 : Outside8 r) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell26 h n_1_2 n_3_1 n_7_3 n_8_0
  · exact cell27 h n_1_2 n_4_0 n_7_3 n_8_1
  · exact cell28 h n_7_3 n_8_2
  · exact cell29 h n_1_2 n_4_0 n_8_3

private theorem cover9 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cell23 h n_3_1 n_7_0
  · exact cell24 h n_1_2 n_4_0 n_7_1
  · exact cell25 h n_2_3 n_3_1 n_7_2 p
  · exact cover8 h n_1_2 n_3_1 n_4_0 n_7_3 o_8

private theorem cover10 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_13 with n_13_0 | n_13_1 | n_13_2 | n_13_3
  · exact cell16 h n_2_3 n_4_0 n_7_0 n_13_0 p
  · exact cell3 h n_3_2 n_13_1
  · exact cell17 h n_2_3 n_4_0 n_13_2 p
  · exact cell18 h n_2_3 n_3_2 n_4_0 n_7_0 n_13_3 p

private theorem cover11 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_7_2 : Neg r 7 2) (o_12 : Outside12 r) (p : Pos r 0) : False := by
  rcases o_12 with n_12_0 | n_12_1 | n_12_2 | n_12_3
  · exact cell7 h n_12_0 p
  · exact cell8 h n_7_2 n_12_1
  · exact cell20 h n_2_3 n_4_0 n_7_2 n_12_2 p
  · exact cell10 h n_7_2 n_12_3 p

private theorem cover12 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (o_7 : Outside7 r) (o_12 : Outside12 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cover10 h n_2_3 n_3_2 n_4_0 n_7_0 o_13 p
  · exact cell30 h n_2_3 n_3_2 n_4_0 n_7_1 p
  · exact cover11 h n_2_3 n_4_0 n_7_2 o_12 p
  · exact cell11 h n_3_2 n_7_3

private theorem cover13 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (o_3 : Outside3 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_12 : Outside12 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell0 h n_3_0 p
  · exact cover9 h n_1_2 n_2_3 n_3_1 n_4_0 o_7 o_8 p
  · exact cover12 h n_2_3 n_3_2 n_4_0 o_7 o_12 o_13 p
  · exact cell31 h n_1_2 n_3_3

private theorem cover14 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (o_3 : Outside3 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell32 h n_1_3 n_3_0 p
  · exact cell33 h n_1_3 n_2_3 n_3_1 n_4_0 p
  · exact cell34 h n_1_3 n_3_2
  · exact cell35 h n_1_3 n_3_3 p

private theorem cover15 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_12 : Outside12 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cover7 h n_1_0 n_2_3 n_4_0 o_3 o_7 o_12 o_13 p
  · exact cell22 h n_1_1 n_4_0 p
  · exact cover13 h n_1_2 n_2_3 n_4_0 o_3 o_7 o_8 o_12 o_13 p
  · exact cover14 h n_1_3 n_2_3 n_4_0 o_3 p

private theorem cover16 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell40 h n_1_1 n_8_0
  · exact cell41 h n_1_1 n_3_1 n_8_1 p
  · exact cell42 h n_4_3 n_8_2
  · exact cell43 h n_1_1 n_3_1 n_8_3 p

private theorem cover17 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell44 h n_1_2 n_3_1 n_4_3 n_8_0
  · exact cell45 h n_1_2 n_3_1 n_8_1 p
  · exact cell42 h n_4_3 n_8_2
  · exact cell46 h n_1_2 n_8_3 p

private theorem cover18 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (o_1 : Outside1 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell39 h n_1_0 n_3_1 n_4_3 p
  · exact cover16 h n_1_1 n_3_1 n_4_3 o_8 p
  · exact cover17 h n_1_2 n_3_1 n_4_3 o_8 p
  · exact cell47 h n_1_3 n_3_1 p

private theorem cover19 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_3 : Neg r 4 3) (o_1 : Outside1 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell49 h n_1_0 n_3_3 n_4_3 p
  · exact cell50 h n_1_1 n_3_3 n_4_3 p
  · exact cell51 h n_1_2 n_3_3 n_4_3
  · exact cell35 h n_1_3 n_3_3 p

private theorem cover20 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_8 : Outside8 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell38 h n_3_0 n_4_3 p
  · exact cover18 h n_3_1 n_4_3 o_1 o_8 p
  · exact cell48 h n_3_2 n_4_3
  · exact cover19 h n_3_3 n_4_3 o_1 p

private theorem cover21 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_12 : Outside12 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover15 h n_2_3 n_4_0 o_1 o_3 o_7 o_8 o_12 o_13 p
  · exact cell36 h n_4_1 p
  · exact cell37 h n_4_2 p
  · exact cover20 h n_4_3 o_1 o_3 o_8 p

private theorem cover22 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_12 : Outside12 r) (o_13 : Outside13 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cover3 h n_2_0 o_3 o_7 o_12 o_13 p
  · exact cell13 h n_2_1 p
  · exact cell14 h n_2_2 p
  · exact cover21 h n_2_3 o_1 o_3 o_4 o_7 o_8 o_12 o_13 p

private theorem cover23 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (o_18 : Outside18 r) (p : Pos r 9) : False := by
  rcases o_18 with n_18_0 | n_18_1 | n_18_2 | n_18_3
  · exact cell57 h n_4_3 n_18_0
  · exact cell58 h n_4_3 n_8_1 n_18_1 p
  · exact cell59 h n_4_3 n_8_1 n_18_2 p
  · exact cell60 h n_8_1 n_18_3 p

private theorem cover24 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_3 : Neg r 8 3) (o_19 : Outside19 r) (p : Pos r 9) : False := by
  rcases o_19 with n_19_0 | n_19_1 | n_19_2 | n_19_3
  · exact cell61 h n_8_3 n_19_0
  · exact cell62 h n_4_3 n_19_1 p
  · exact cell63 h n_8_3 n_19_2 p
  · exact cell64 h n_4_3 n_8_3 n_19_3 p

private theorem cover25 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (o_8 : Outside8 r) (o_18 : Outside18 r) (o_19 : Outside19 r) (p : Pos r 9) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell56 h n_1_1 n_4_3 n_8_0 p
  · exact cover23 h n_4_3 n_8_1 o_18 p
  · exact cell42 h n_4_3 n_8_2
  · exact cover24 h n_4_3 n_8_3 o_19 p

private theorem cover26 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (o_4 : Outside4 r) (o_8 : Outside8 r) (o_18 : Outside18 r) (o_19 : Outside19 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell53 h n_1_1 n_4_0 p
  · exact cell54 h n_4_1 p
  · exact cell55 h n_1_1 n_4_2 p
  · exact cover25 h n_1_1 n_4_3 o_8 o_18 o_19 p

private theorem cover27 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (o_18 : Outside18 r) (p : Pos r 9) : False := by
  rcases o_18 with n_18_0 | n_18_1 | n_18_2 | n_18_3
  · exact cell57 h n_4_3 n_18_0
  · exact cell71 h n_1_2 n_3_1 n_8_1 n_18_1 p
  · exact cell72 h n_1_2 n_2_1 n_3_1 n_4_3 n_8_1 n_18_2 p
  · exact cell73 h n_1_2 n_3_1 n_18_3 p

private theorem cover28 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_3 : Neg r 8 3) (o_19 : Outside19 r) (p : Pos r 9) : False := by
  rcases o_19 with n_19_0 | n_19_1 | n_19_2 | n_19_3
  · exact cell61 h n_8_3 n_19_0
  · exact cell74 h n_1_2 n_3_1 n_4_3 n_19_1 p
  · exact cell63 h n_8_3 n_19_2 p
  · exact cell75 h n_1_2 n_3_1 n_4_3 n_8_3 n_19_3 p

private theorem cover29 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (o_8 : Outside8 r) (o_18 : Outside18 r) (o_19 : Outside19 r) (p : Pos r 9) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell70 h n_1_2 n_2_1 n_4_3 n_8_0 p
  · exact cover27 h n_1_2 n_2_1 n_3_1 n_4_3 n_8_1 o_18 p
  · exact cell42 h n_4_3 n_8_2
  · exact cover28 h n_1_2 n_3_1 n_4_3 n_8_3 o_19 p

private theorem cover30 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (o_8 : Outside8 r) (o_18 : Outside18 r) (o_19 : Outside19 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell67 h n_2_1 n_4_0 p
  · exact cell68 h n_1_2 n_3_1 n_4_1 p
  · exact cell69 h n_2_1 n_3_1 n_4_2 p
  · exact cover29 h n_1_2 n_2_1 n_3_1 n_4_3 o_8 o_18 o_19 p

private theorem cover31 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell76 h n_1_2 n_2_2 n_3_1 n_4_0 p
  · exact cell77 h n_2_2 n_3_1 n_4_1 p
  · exact cell78 h n_2_2 n_4_2 p
  · exact cell79 h n_2_2 n_4_3

private theorem cover32 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell81 h n_1_2 n_2_3 n_3_1 n_4_0 n_7_3 n_8_0 p
  · exact cell27 h n_1_2 n_4_0 n_7_3 n_8_1
  · exact cell28 h n_7_3 n_8_2
  · exact cell82 h n_1_2 n_2_3 n_3_1 n_4_0 n_7_3 n_8_3 p

private theorem cover33 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (o_7 : Outside7 r) (o_8 : Outside8 r) (p : Pos r 9) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cell23 h n_3_1 n_7_0
  · exact cell24 h n_1_2 n_4_0 n_7_1
  · exact cell80 h n_2_3 n_3_1 n_7_2
  · exact cover32 h n_1_2 n_2_3 n_3_1 n_4_0 n_7_3 o_8 p

private theorem cover34 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (o_18 : Outside18 r) (p : Pos r 9) : False := by
  rcases o_18 with n_18_0 | n_18_1 | n_18_2 | n_18_3
  · exact cell57 h n_4_3 n_18_0
  · exact cell71 h n_1_2 n_3_1 n_8_1 n_18_1 p
  · exact cell85 h n_1_2 n_2_3 n_3_1 n_4_3 n_8_1 n_18_2 p
  · exact cell73 h n_1_2 n_3_1 n_18_3 p

private theorem cover35 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_3 : Neg r 8 3) (o_19 : Outside19 r) (p : Pos r 9) : False := by
  rcases o_19 with n_19_0 | n_19_1 | n_19_2 | n_19_3
  · exact cell61 h n_8_3 n_19_0
  · exact cell74 h n_1_2 n_3_1 n_4_3 n_19_1 p
  · exact cell63 h n_8_3 n_19_2 p
  · exact cell75 h n_1_2 n_3_1 n_4_3 n_8_3 n_19_3 p

private theorem cover36 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (o_8 : Outside8 r) (o_18 : Outside18 r) (o_19 : Outside19 r) (p : Pos r 9) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell84 h n_1_2 n_3_1 n_4_3 n_8_0 p
  · exact cover34 h n_1_2 n_2_3 n_3_1 n_4_3 n_8_1 o_18 p
  · exact cell42 h n_4_3 n_8_2
  · exact cover35 h n_1_2 n_3_1 n_4_3 n_8_3 o_19 p

private theorem cover37 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (o_4 : Outside4 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_18 : Outside18 r) (o_19 : Outside19 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover33 h n_1_2 n_2_3 n_3_1 n_4_0 o_7 o_8 p
  · exact cell68 h n_1_2 n_3_1 n_4_1 p
  · exact cell83 h n_2_3 n_4_2
  · exact cover36 h n_1_2 n_2_3 n_3_1 n_4_3 o_8 o_18 o_19 p

private theorem cover38 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_18 : Outside18 r) (o_19 : Outside19 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell66 h n_2_0 n_3_1 p
  · exact cover30 h n_1_2 n_2_1 n_3_1 o_4 o_8 o_18 o_19 p
  · exact cover31 h n_1_2 n_2_2 n_3_1 o_4 p
  · exact cover37 h n_1_2 n_2_3 n_3_1 o_4 o_7 o_8 o_18 o_19 p

private theorem cover39 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (o_7 : Outside7 r) (p : Pos r 9) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cell86 h n_2_0 n_4_0 n_7_0 p
  · exact cell87 h n_2_0 n_7_1
  · exact cell88 h n_2_0 n_3_2 n_4_0 n_7_2 p
  · exact cell11 h n_3_2 n_7_3

private theorem cover40 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (o_7 : Outside7 r) (p : Pos r 9) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cell91 h n_2_3 n_4_0 n_7_0 p
  · exact cell92 h n_2_3 n_3_2 n_7_1
  · exact cell93 h n_2_3 n_7_2 p
  · exact cell11 h n_3_2 n_7_3

private theorem cover41 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (o_2 : Outside2 r) (o_7 : Outside7 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cover39 h n_2_0 n_3_2 n_4_0 o_7 p
  · exact cell89 h n_2_1 n_3_2 n_4_0 p
  · exact cell90 h n_2_2 n_4_0 p
  · exact cover40 h n_2_3 n_3_2 n_4_0 o_7 p

private theorem cover42 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_2 : Neg r 4 2) (o_2 : Outside2 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell95 h n_2_0 n_3_2 n_4_2 p
  · exact cell96 h n_2_1 n_3_2 n_4_2 p
  · exact cell78 h n_2_2 n_4_2 p
  · exact cell83 h n_2_3 n_4_2

private theorem cover43 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_7 : Outside7 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover41 h n_3_2 n_4_0 o_2 o_7 p
  · exact cell94 h n_3_2 n_4_1 p
  · exact cover42 h n_3_2 n_4_2 o_2 p
  · exact cell48 h n_3_2 n_4_3

private theorem cover44 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_18 : Outside18 r) (o_19 : Outside19 r) (p : Pos r 9) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell65 h n_3_0 p
  · exact cover38 h n_1_2 n_3_1 o_2 o_4 o_7 o_8 o_18 o_19 p
  · exact cover43 h n_3_2 o_2 o_4 o_7 p
  · exact cell97 h n_3_3 p

private theorem cover45 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_18 : Outside18 r) (o_19 : Outside19 r) (p : Pos r 9) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell52 h n_1_0 p
  · exact cover26 h n_1_1 o_4 o_8 o_18 o_19 p
  · exact cover44 h n_1_2 o_2 o_3 o_4 o_7 o_8 o_18 o_19 p
  · exact cell98 h n_1_3 p

private theorem cover46 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 1) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell99 h n_0_0 p
  · exact cell100 h n_0_1 p
  · exact cell101 h n_0_2 p
  · exact cell102 h n_0_3 p

private theorem cover47 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 2) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell103 h n_9_0 p
  · exact cell104 h n_9_1 p
  · exact cell105 h n_9_2 p
  · exact cell106 h n_9_3 p

private theorem cover48 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 3) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell107 h n_0_0 p
  · exact cell108 h n_0_1 p
  · exact cell109 h n_0_2 p
  · exact cell110 h n_0_3 p

private theorem cover49 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 4) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell111 h n_9_0 p
  · exact cell112 h n_9_1 p
  · exact cell113 h n_9_2 p
  · exact cell114 h n_9_3 p

private theorem cover50 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (o_9 : Outside9 r) (p : Pos r 7) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell116 h n_0_1 n_9_0 p
  · exact cell117 h n_9_1 p
  · exact cell118 h n_9_2 p
  · exact cell119 h n_0_1 n_9_3 p

private theorem cover51 {r : Register} (h : Frame r) (o_0 : Outside0 r) (o_9 : Outside9 r) (p : Pos r 7) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell115 h n_0_0 p
  · exact cover50 h n_0_1 o_9 p
  · exact cell120 h n_0_2 p
  · exact cell121 h n_0_3 p

private theorem cover52 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (o_9 : Outside9 r) (p : Pos r 8) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell123 h n_0_1 n_9_0 p
  · exact cell124 h n_9_1 p
  · exact cell125 h n_9_2 p
  · exact cell126 h n_9_3 p

private theorem cover53 {r : Register} (h : Frame r) (o_0 : Outside0 r) (o_9 : Outside9 r) (p : Pos r 8) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell122 h n_0_0 p
  · exact cover52 h n_0_1 o_9 p
  · exact cell127 h n_0_2 p
  · exact cell128 h n_0_3 p

private theorem cover54 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 10) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell129 h n_9_0 p
  · exact cell130 h n_9_1 p
  · exact cell131 h n_9_2 p
  · exact cell132 h n_9_3 p

private theorem cover55 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 11) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell133 h n_0_0 p
  · exact cell134 h n_0_1 p
  · exact cell135 h n_0_2 p
  · exact cell136 h n_0_3 p

private theorem cover56 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 12) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell137 h n_0_0 p
  · exact cell138 h n_0_1 p
  · exact cell139 h n_0_2 p
  · exact cell140 h n_0_3 p

private theorem cover57 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 13) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell141 h n_0_0 p
  · exact cell142 h n_0_1 p
  · exact cell143 h n_0_2 p
  · exact cell144 h n_0_3 p

private theorem cover58 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 14) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell145 h n_0_0 p
  · exact cell146 h n_0_1 p
  · exact cell147 h n_0_2 p
  · exact cell148 h n_0_3 p

private theorem cover59 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 15) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell149 h n_0_0 p
  · exact cell150 h n_0_1 p
  · exact cell151 h n_0_2 p
  · exact cell152 h n_0_3 p

private theorem cover60 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 16) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell153 h n_9_0 p
  · exact cell154 h n_9_1 p
  · exact cell155 h n_9_2 p
  · exact cell156 h n_9_3 p

private theorem cover61 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 17) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell157 h n_9_0 p
  · exact cell158 h n_9_1 p
  · exact cell159 h n_9_2 p
  · exact cell160 h n_9_3 p

private theorem cover62 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 18) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell161 h n_9_0 p
  · exact cell162 h n_9_1 p
  · exact cell163 h n_9_2 p
  · exact cell164 h n_9_3 p

private theorem cover63 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 19) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell165 h n_9_0 p
  · exact cell166 h n_9_1 p
  · exact cell167 h n_9_2 p
  · exact cell168 h n_9_3 p

private theorem included0 {r : Register} (h : Frame r) (yes : contains r 0) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 7 ∨ contains r 8 ∨ contains r 10 ∨ contains r 11 ∨ contains r 12 ∨ contains r 13 ∨ contains r 14 ∨ contains r 15 ∨ contains r 16 ∨ contains r 17 ∨ contains r 18 ∨ contains r 19 := by
  by_contra miss
  have p := positive r h 0 yes
  exact cover22 h (outside1 h (by tauto)) (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside7 h (by tauto)) (outside8 h (by tauto)) (outside12 h (by tauto)) (outside13 h (by tauto)) p

private theorem included9 {r : Register} (h : Frame r) (yes : contains r 9) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 7 ∨ contains r 8 ∨ contains r 10 ∨ contains r 11 ∨ contains r 12 ∨ contains r 13 ∨ contains r 14 ∨ contains r 15 ∨ contains r 16 ∨ contains r 17 ∨ contains r 18 ∨ contains r 19 := by
  by_contra miss
  have p := positive r h 9 yes
  exact cover45 h (outside1 h (by tauto)) (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside7 h (by tauto)) (outside8 h (by tauto)) (outside18 h (by tauto)) (outside19 h (by tauto)) p

private theorem included1 {r : Register} (h : Frame r) (yes : contains r 1) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 1 yes
  exact cover46 h (outside0 h (by tauto)) p

private theorem included2 {r : Register} (h : Frame r) (yes : contains r 2) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 2 yes
  exact cover47 h (outside9 h (by tauto)) p

private theorem included3 {r : Register} (h : Frame r) (yes : contains r 3) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 3 yes
  exact cover48 h (outside0 h (by tauto)) p

private theorem included4 {r : Register} (h : Frame r) (yes : contains r 4) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 4 yes
  exact cover49 h (outside9 h (by tauto)) p

private theorem included7 {r : Register} (h : Frame r) (yes : contains r 7) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 7 yes
  exact cover51 h (outside0 h (by tauto)) (outside9 h (by tauto)) p

private theorem included8 {r : Register} (h : Frame r) (yes : contains r 8) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 8 yes
  exact cover53 h (outside0 h (by tauto)) (outside9 h (by tauto)) p

private theorem included10 {r : Register} (h : Frame r) (yes : contains r 10) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 10 yes
  exact cover54 h (outside9 h (by tauto)) p

private theorem included11 {r : Register} (h : Frame r) (yes : contains r 11) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 11 yes
  exact cover55 h (outside0 h (by tauto)) p

private theorem included12 {r : Register} (h : Frame r) (yes : contains r 12) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 12 yes
  exact cover56 h (outside0 h (by tauto)) p

private theorem included13 {r : Register} (h : Frame r) (yes : contains r 13) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 13 yes
  exact cover57 h (outside0 h (by tauto)) p

private theorem included14 {r : Register} (h : Frame r) (yes : contains r 14) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 14 yes
  exact cover58 h (outside0 h (by tauto)) p

private theorem included15 {r : Register} (h : Frame r) (yes : contains r 15) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 15 yes
  exact cover59 h (outside0 h (by tauto)) p

private theorem included16 {r : Register} (h : Frame r) (yes : contains r 16) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 16 yes
  exact cover60 h (outside9 h (by tauto)) p

private theorem included17 {r : Register} (h : Frame r) (yes : contains r 17) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 17 yes
  exact cover61 h (outside9 h (by tauto)) p

private theorem included18 {r : Register} (h : Frame r) (yes : contains r 18) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 18 yes
  exact cover62 h (outside9 h (by tauto)) p

private theorem included19 {r : Register} (h : Frame r) (yes : contains r 19) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 19 yes
  exact cover63 h (outside9 h (by tauto)) p

/-- Both inclusions, for all admissible denominators and every site of the specified checkerboard. -/
theorem coverage (r : Register) (h : Frame r) : (contains r 0 ∨ contains r 9) ↔ contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 7 ∨ contains r 8 ∨ contains r 10 ∨ contains r 11 ∨ contains r 12 ∨ contains r 13 ∨ contains r 14 ∨ contains r 15 ∨ contains r 16 ∨ contains r 17 ∨ contains r 18 ∨ contains r 19 := by
  constructor
  · exact fun t => t.elim (included0 h) (included9 h)
  · rintro (t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t)
    · exact included1 h t
    · exact included2 h t
    · exact included3 h t
    · exact included4 h t
    · exact included7 h t
    · exact included8 h t
    · exact included10 h t
    · exact included11 h t
    · exact included12 h t
    · exact included13 h t
    · exact included14 h t
    · exact included15 h t
    · exact included16 h t
    · exact included17 h t
    · exact included18 h t
    · exact included19 h t

end FLatticePaper.Tiles.BaseCorrectedTwoTwoLongOddSites
