import FLatticePaper.Tiles.CorrectedBoundaryPoints
import FLatticePaper.Tiles.CorrectedFiniteFaces
import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! Both inclusions of the elongated corrected diagram for base family 2 and exit 2 on even sites. -/

namespace FLatticePaper.Tiles.BaseCorrectedTwoTwoLongEvenSites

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
  site0 : CorrectedBoundaryPoints.allowed r.d (r.X) (r.Y)
  site1 : CorrectedBoundaryPoints.allowed r.d (-r.M+r.X-1) (-2*r.M-2*r.T-2*r.S+r.Y)
  site2 : CorrectedBoundaryPoints.allowed r.d (r.X-1) (-2*r.M-2*r.T-2*r.S+r.Y)

/-- The four levels of each polygon and the explicit boundary conditions on each component of the alternate parent. -/
def test (r : Register) : ℕ → ℕ → Test
  | 0, 0 => .line 4 (.sloped (2*r.n+r.Y) (r.M+r.T+r.S) (-r.d-r.n+r.X))
  | 0, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.d+r.n-r.Y) (r.M+r.T+r.S) (-r.d-r.X+1))
  | 0, 2 => .line 4 (.sloped (r.X) (r.M+2*r.T+2*r.S) (r.Y))
  | 0, 3 => .line 4 (.sloped (r.M+r.T+r.S+r.n-r.X) (r.M+2*r.T+2*r.S) (-r.d-r.n-r.Y+1))
  | 1, 0 => .line 4 (.sloped (-r.M+2*r.n+r.Y) (r.T+r.S) (-r.M-r.d-r.n+r.X))
  | 1, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.d+r.n-r.Y) (r.T+r.S) (r.M-r.d-r.X+1))
  | 1, 2 => .line 4 (.sloped (-r.M+r.X) (2*r.T+2*r.S) (-r.M+r.Y))
  | 1, 3 => .line 4 (.sloped (r.M+r.T+r.S+r.n-r.X) (2*r.T+2*r.S) (r.M-r.d-r.n-r.Y+1))
  | 2, 0 => .line 4 (.sloped (-r.M+2*r.n+r.Y+1) (r.T+r.S) (r.T+r.S-r.d-r.n+r.X))
  | 2, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.d+r.n-r.Y-1) (r.T+r.S) (-r.T-r.S-r.d-r.X+1))
  | 2, 2 => .line 4 (.sloped (r.T+r.S+r.X) (2*r.T+2*r.S) (-r.M+r.Y+1))
  | 2, 3 => .line 4 (.sloped (r.n-r.X) (2*r.T+2*r.S) (r.M-r.d-r.n-r.Y))
  | 3, 0 => .line 4 (.flat (2*r.n+r.Y-1))
  | 3, 1 => .line 4 (.flat (r.M-r.d+r.n-r.Y+1))
  | 3, 2 => .line 4 (.flat (-r.T+r.X))
  | 3, 3 => .line 4 (.flat (r.M+r.T+r.S+r.n-r.X))
  | 4, 0 => .line 4 (.flat (-r.M-2*r.T-2*r.S+2*r.n+r.Y+1))
  | 4, 1 => .line 4 (.flat (2*r.M+2*r.T+2*r.S-r.d+r.n-r.Y-1))
  | 4, 2 => .line 4 (.flat (r.T+r.S+r.X-1))
  | 4, 3 => .line 4 (.flat (r.M-r.T+r.n-r.X+1))
  | 7, 0 => .line 4 (.sloped (-2*r.T+2*r.n+r.Y) (r.M-r.T) (r.d+r.n-r.X+1))
  | 7, 1 => .line 4 (.sloped (r.M+2*r.T+2*r.S-r.d+r.n-r.Y) (r.M-r.T) (r.d+r.X-1))
  | 7, 2 => .line 4 (.flat (r.X-1))
  | 7, 3 => .line 4 (.flat (r.M-r.T+r.n-r.X+1))
  | 8, 0 => .line 4 (.sloped (-r.M+2*r.n+r.Y-1) (r.M-r.T) (r.T+r.d+r.n-r.X))
  | 8, 1 => .line 4 (.sloped (2*r.M+2*r.S-r.d+r.n-r.Y+1) (r.M-r.T) (-r.T+r.d+r.X))
  | 8, 2 => .line 4 (.flat (-r.T+r.X))
  | 8, 3 => .line 4 (.flat (r.M+r.n-r.X))
  | 9, 0 => .line 4 (.sloped (-r.M+2*r.n+r.Y+1) (r.M+r.T+r.S) (r.T+r.S-r.d-r.n+r.X))
  | 9, 1 => .line 4 (.sloped (2*r.M+2*r.T+2*r.S-r.d+r.n-r.Y-1) (r.M+r.T+r.S) (-r.T-r.S-r.d-r.X+1))
  | 9, 2 => .line 4 (.sloped (r.T+r.S+r.X) (r.M+2*r.T+2*r.S) (-r.M+r.Y+1))
  | 9, 3 => .line 4 (.sloped (r.M+r.n-r.X) (r.M+2*r.T+2*r.S) (r.M-r.d-r.n-r.Y))
  | 10, 0 => .boundary (0 ≤ (r.X-1))
  | 10, 1 => .boundary (0 ≤ (r.d-r.X))
  | 10, 2 => .boundary (0 ≤ (-r.M-2*r.T+r.Y))
  | 10, 3 => .boundary (0 ≤ (2*r.M+2*r.T+2*r.S-r.Y-1))
  | 11, 0 => .boundary (0 ≤ (-r.M+r.d-r.n+r.X-1))
  | 11, 1 => .boundary (0 ≤ (r.M+r.n-r.X))
  | 11, 2 => .boundary (0 ≤ (-2*r.T+2*r.d+r.Y))
  | 11, 3 => .boundary (0 ≤ (r.M+2*r.T+2*r.S-2*r.d-r.Y-1))
  | 12, 0 => .boundary (0 ≤ (r.X))
  | 12, 1 => .boundary (0 ≤ (-r.X))
  | 12, 2 => .boundary (0 ≤ (r.Y))
  | 12, 3 => .boundary (0 ≤ (-r.Y))
  | 13, 0 => .boundary (0 ≤ (-r.d+r.n+r.X))
  | 13, 1 => .boundary (0 ≤ (r.d-r.n-r.X))
  | 13, 2 => .boundary (0 ≤ (-2*r.d+r.Y))
  | 13, 3 => .boundary (0 ≤ (2*r.d-r.Y))
  | 14, 0 => .boundary (0 ≤ (-r.d+r.X))
  | 14, 1 => .boundary (0 ≤ (r.d-r.X))
  | 14, 2 => .boundary (0 ≤ (-r.d+r.n+r.Y))
  | 14, 3 => .boundary (0 ≤ (r.d-r.n-r.Y))
  | 15, 0 => .boundary (0 ≤ (-r.d-r.n+r.X))
  | 15, 1 => .boundary (0 ≤ (r.d+r.n-r.X))
  | 15, 2 => .boundary (0 ≤ (2*r.n+r.Y))
  | 15, 3 => .boundary (0 ≤ (-2*r.n-r.Y))
  | 16, 0 => .boundary (0 ≤ (-2*r.d+r.X))
  | 16, 1 => .boundary (0 ≤ (2*r.d-r.X))
  | 16, 2 => .boundary (0 ≤ (-2*r.d+2*r.n+r.Y))
  | 16, 3 => .boundary (0 ≤ (2*r.d-2*r.n-r.Y))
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
  | 20, 0 => .boundary (0 ≤ (-r.M+r.d-2*r.n+r.X-1))
  | 20, 1 => .boundary (0 ≤ (r.M-r.d+2*r.n-r.X+1))
  | 20, 2 => .boundary (0 ≤ (-2*r.M-2*r.T-2*r.S+3*r.d+r.n+r.Y))
  | 20, 3 => .boundary (0 ≤ (2*r.M+2*r.T+2*r.S-3*r.d-r.n-r.Y))
  | 21, 0 => .boundary (0 ≤ (-r.M-r.n+r.X-1))
  | 21, 1 => .boundary (0 ≤ (r.M+r.n-r.X+1))
  | 21, 2 => .boundary (0 ≤ (-2*r.M-2*r.T-2*r.S+r.d+r.n+r.Y))
  | 21, 3 => .boundary (0 ≤ (2*r.M+2*r.T+2*r.S-r.d-r.n-r.Y))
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
  | 20 => 4
  | 21 => 4
  | _ => 0

def contains (r : Register) (i : ℕ) : Prop := ∀ j : Fin (arity i), (test r i j.val).holds

private abbrev Pos (r : Register) (i : ℕ) := ∀ j : Fin (arity i), ∀ k : Fin 10, (test r i j.val).bound true k.val
private abbrev Neg (r : Register) (i j : ℕ) := ∀ k : Fin 10, (test r i j).bound false k.val

local macro "lin_close" "[" xs:term,* "]" : tactic => do
  let vs := xs.getElems
  let ns := vs.mapIdx fun i _ => mkIdent (Name.mkSimple s!"bound{i}")
  let hs ← (ns.zip vs).mapM fun (n,v) => `(tactic| have $n := $v)
  `(tactic| ($[$hs:tactic]*; clear * - $ns:ident*; norm_num [test,Test.bound,fact] at $ns:ident*; all_goals omega))

local macro "local_close" "[" xs:term,* "]" : tactic => do
  let vs := xs.getElems
  let ns := vs.mapIdx fun i _ => mkIdent (Name.mkSimple s!"bound{i}")
  let hs ← (ns.zip vs).mapM fun (n,v) => `(tactic| have $n := $v)
  `(tactic| ($[$hs:tactic]*; clear * - $ns:ident*; norm_num [test,Test.bound,fact,CorrectedBoundaryPoints.allowed] at $ns:ident*; all_goals omega))

private theorem valid0 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 0 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid] <;> omega

private theorem valid1 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 1 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid] <;> omega

private theorem valid2 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 2 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid] <;> omega

private theorem valid3 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 3 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid] <;> omega

private theorem valid4 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 4 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid] <;> omega

private theorem valid5 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 5 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid6 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 6 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid7 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 7 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid] <;> omega

private theorem valid8 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 8 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid] <;> omega

private theorem valid9 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 9 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid] <;> omega

private theorem valid10 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 10 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid11 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 11 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid12 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 12 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid13 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 13 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid14 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 14 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid15 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 15 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid16 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 16 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid17 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 17 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid18 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 18 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid19 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 19 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid20 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 20 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem valid21 (r : Register) (h : Frame r) (j : Fin 12) (k : Fin 10) :
    (test r 21 j.val).valid k.val := by
  have bound := k.isLt
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_,_,_⟩ := h
  fin_cases j <;> norm_num [test,Test.valid,Line.valid]

private theorem ok (r : Register) (h : Frame r) (i : Fin 22) (j : Fin 12) (k : Fin 10) :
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
  · exact valid20 r h j k
  · exact valid21 r h j k

private theorem positive (r : Register) (h : Frame r) (i : Fin 22) (hit : contains r i.val) : Pos r i.val := by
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

private abbrev Outside20 (r : Register) := Neg r 20 0 ∨ Neg r 20 1 ∨ Neg r 20 2 ∨ Neg r 20 3
private theorem outside20 {r : Register} (h : Frame r) (miss : ¬contains r 20) : Outside20 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 20 j.val := fun k =>
    Test.bounds _ false _ (ok r h 20 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside20 <;> tauto

private abbrev Outside21 (r : Register) := Neg r 21 0 ∨ Neg r 21 1 ∨ Neg r 21 2 ∨ Neg r 21 3
private theorem outside21 {r : Register} (h : Frame r) (miss : ¬contains r 21) : Outside21 r := by
  unfold contains at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  have N : Neg r 21 j.val := fun k =>
    Test.bounds _ false _ (ok r h 21 ⟨j.val,by have hh := j.isLt; change j.val < 4 at hh; omega⟩ k) hj
  change Fin 4 at j
  fin_cases j <;> unfold Outside21 <;> tauto

private theorem cell0 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_15_0 : Neg r 15 0) (p : Pos r 0) : False := by
  local_close [h.f0, h.f1, h.f2, h.f7, h.f9, h.f10, h.site0, n_3_0 0, n_15_0 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 4, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 4, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell1 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_15_1 : Neg r 15 1) (p : Pos r 0) : False := by
  lin_close [n_3_0 0, n_15_1 0, p ⟨0,by decide⟩ 5, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell2 {r : Register} (h : Frame r) (n_15_2 : Neg r 15 2) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_15_2 0, p ⟨0,by decide⟩ 4, p ⟨2,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell3 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_15_3 : Neg r 15 3) : False := by
  lin_close [n_3_0 0, n_15_3 0, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell4 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_2_0 0, n_2_0 8, n_3_1 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 4, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell5 {r : Register} (h : Frame r) (n_12_0 : Neg r 12 0) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_12_0 0, p ⟨0,by decide⟩ 0, p ⟨2,by decide⟩ 4, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell6 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_7_0 : Neg r 7 0) (n_12_1 : Neg r 12 1) (p : Pos r 0) : False := by
  local_close [h.f0, h.f1, h.f2, h.f8, h.f9, h.f10, h.site0, n_2_0 6, n_3_2 0, n_7_0 0, n_7_0 6, n_12_1 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 4, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell7 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_0 : Neg r 7 0) (n_12_2 : Neg r 12 2) (p : Pos r 0) : False := by
  local_close [h.f0, h.f2, h.f7, h.f8, h.f9, h.f10, h.f11, h.site0, n_3_2 0, n_7_0 0, n_12_2 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 1, p ⟨0,by decide⟩ 2, p ⟨0,by decide⟩ 3, p ⟨0,by decide⟩ 4, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 4, h.f1, h.f3, h.f4, h.f5, h.f6]

private theorem cell8 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_7_0 : Neg r 7 0) (n_12_3 : Neg r 12 3) (p : Pos r 0) : False := by
  local_close [h.f0, h.f1, h.f2, h.f8, h.f9, h.site0, n_2_0 6, n_3_2 0, n_7_0 0, n_7_0 6, n_12_3 0, p ⟨0,by decide⟩ 0, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 5, h.f3, h.f4, h.f5, h.f6, h.f7, h.f10, h.f11]

private theorem cell9 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_7_1 : Neg r 7 1) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f9, h.f10, n_2_0 0, n_3_2 0, n_7_1 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell10 {r : Register} (h : Frame r) (n_7_2 : Neg r 7 2) (n_12_1 : Neg r 12 1) : False := by
  lin_close [n_7_2 0, n_12_1 0, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell11 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_2 : Neg r 7 2) (n_12_2 : Neg r 12 2) (p : Pos r 0) : False := by
  local_close [h.f0, h.f2, h.f7, h.f8, h.f9, h.f10, h.f11, h.site0, n_3_2 0, n_7_2 0, n_12_2 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 2, p ⟨0,by decide⟩ 3, p ⟨0,by decide⟩ 4, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 4, h.f1, h.f3, h.f4, h.f5, h.f6]

private theorem cell12 {r : Register} (h : Frame r) (n_7_2 : Neg r 7 2) (n_12_3 : Neg r 12 3) (p : Pos r 0) : False := by
  lin_close [n_7_2 0, n_12_3 0, p ⟨2,by decide⟩ 5, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell13 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_3 : Neg r 7 3) : False := by
  lin_close [h.f0, h.f1, h.f8, h.f9, n_3_2 0, n_7_3 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f10, h.f11]

private theorem cell14 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_3 : Neg r 3 3) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_2_0 0, n_3_3 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 4, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell15 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_2_1 0, n_2_1 3, n_2_1 4, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 3, p ⟨1,by decide⟩ 4, p ⟨2,by decide⟩ 5, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 3, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell16 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_2_2 0, p ⟨2,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell17 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_10_0 : Neg r 10 0) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f2, h.f7, h.f9, h.f10, n_2_3 6, n_10_0 0, p ⟨0,by decide⟩ 0, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell18 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_4_0 : Neg r 4 0) (n_10_1 : Neg r 10 1) (n_15_0 : Neg r 15 0) (p : Pos r 0) : False := by
  local_close [h.f2, h.f9, h.site0, n_3_0 0, n_4_0 0, n_10_1 0, n_15_0 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 1, p ⟨0,by decide⟩ 2, p ⟨0,by decide⟩ 3, p ⟨0,by decide⟩ 4, h.f0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f10, h.f11]

private theorem cell19 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_10_1 : Neg r 10 1) (n_15_2 : Neg r 15 2) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f2, h.f9, n_2_3 0, n_4_0 0, n_10_1 0, n_15_2 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 1, p ⟨0,by decide⟩ 2, p ⟨0,by decide⟩ 3, p ⟨0,by decide⟩ 4, p ⟨3,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f10, h.f11]

private theorem cell20 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_1_0 0, n_1_0 6, n_3_1 0, n_4_0 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 4, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell21 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_0 : Neg r 4 0) (n_10_1 : Neg r 10 1) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f10, n_1_1 6, n_4_0 0, n_10_1 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f9, h.f11]

private theorem cell22 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_7_0 : Neg r 7 0) : False := by
  lin_close [h.f0, h.f1, h.f8, h.f9, n_3_1 0, n_7_0 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f10, h.f11]

private theorem cell23 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_0 : Neg r 4 0) (n_7_1 : Neg r 7 1) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f8, h.f9, n_1_2 6, n_4_0 0, n_7_1 6, n_7_1 7, p ⟨1,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f10, h.f11]

private theorem cell24 {r : Register} (h : Frame r) (n_7_2 : Neg r 7 2) (n_10_1 : Neg r 10 1) : False := by
  lin_close [h.f0, n_7_2 0, n_10_1 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell25 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f8, n_1_2 6, n_4_0 0, n_7_3 0, p ⟨1,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f9, h.f10, h.f11]

private theorem cell26 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, n_1_3 5, n_3_1 0, n_4_0 0, p ⟨3,by decide⟩ 4, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell27 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_10_1 : Neg r 10 1) : False := by
  lin_close [h.f8, n_3_2 0, n_10_1 0, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f9, h.f10, h.f11]

private theorem cell28 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (p : Pos r 0) : False := by
  lin_close [h.f1, n_3_3 0, n_4_0 0, p ⟨3,by decide⟩ 4, h.f0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell29 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_0 : Neg r 3 0) (n_4_0 : Neg r 4 0) (n_10_2 : Neg r 10 2) (n_15_0 : Neg r 15 0) (p : Pos r 0) : False := by
  local_close [h.f0, h.f1, h.f2, h.f7, h.f8, h.f9, h.f10, h.f11, h.site0, n_2_3 0, n_2_3 6, n_3_0 0, n_4_0 0, n_10_2 0, n_15_0 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 1, p ⟨0,by decide⟩ 2, p ⟨0,by decide⟩ 3, p ⟨0,by decide⟩ 4, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 4, h.f3, h.f4, h.f5, h.f6]

private theorem cell30 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_10_2 : Neg r 10 2) (n_15_2 : Neg r 15 2) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f8, h.f9, h.f10, h.f11, n_2_3 0, n_4_0 0, n_10_2 0, n_15_2 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 1, p ⟨0,by decide⟩ 2, p ⟨0,by decide⟩ 3, p ⟨0,by decide⟩ 4, p ⟨2,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6]

private theorem cell31 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (n_10_2 : Neg r 10 2) (p : Pos r 0) : False := by
  local_close [h.f0, h.f1, h.f2, h.f7, h.f8, h.f9, h.f10, h.f11, h.site0, n_2_3 0, n_2_3 6, n_3_2 0, n_4_0 0, n_7_0 0, n_7_0 6, n_10_2 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 1, p ⟨0,by decide⟩ 2, p ⟨0,by decide⟩ 3, p ⟨0,by decide⟩ 4, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 4, h.f3, h.f4, h.f5, h.f6]

private theorem cell32 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (n_4_0 : Neg r 4 0) (n_10_2 : Neg r 10 2) (p : Pos r 0) : False := by
  lin_close [h.f9, h.f10, n_3_3 0, n_4_0 0, n_10_2 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 4, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell33 {r : Register} (h : Frame r) (n_7_1 : Neg r 7 1) (n_10_2 : Neg r 10 2) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f8, h.f9, h.f10, n_7_1 0, n_10_2 0, p ⟨0,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell34 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_7_2 : Neg r 7 2) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f2, h.f7, h.f9, h.f10, n_2_3 6, n_7_2 0, p ⟨0,by decide⟩ 0, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell35 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_0 : Neg r 3 0) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (n_10_2 : Neg r 10 2) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f2, h.f8, h.f9, n_2_3 0, n_3_0 0, n_4_0 0, n_7_3 0, n_10_2 0, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 1, p ⟨0,by decide⟩ 2, p ⟨0,by decide⟩ 3, p ⟨0,by decide⟩ 4, p ⟨0,by decide⟩ 5, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f10, h.f11]

private theorem cell36 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_10_2 : Neg r 10 2) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f9, h.f10, n_1_0 6, n_3_1 0, n_4_0 0, n_10_2 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 4, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell37 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_3_1 : Neg r 3 1) (n_10_2 : Neg r 10 2) : False := by
  lin_close [h.f1, h.f8, h.f9, h.f10, h.f11, n_1_1 0, n_3_1 0, n_10_2 0, h.f0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7]

private theorem cell38 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (n_10_2 : Neg r 10 2) (p : Pos r 0) : False := by
  lin_close [h.f1, h.f8, h.f9, h.f10, n_1_2 6, n_4_0 0, n_7_3 0, n_10_2 0, p ⟨0,by decide⟩ 0, h.f0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell39 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_10_2 : Neg r 10 2) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f9, h.f10, n_1_3 5, n_3_1 0, n_4_0 0, n_10_2 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 4, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell40 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_10_3 : Neg r 10 3) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f9, n_4_0 0, n_10_3 0, p ⟨1,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f10, h.f11]

private theorem cell41 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f9, n_4_1 0, p ⟨1,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f10, h.f11]

private theorem cell42 {r : Register} (h : Frame r) (n_4_2 : Neg r 4 2) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_4_2 0, p ⟨2,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell43 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f8, h.f9, n_3_0 0, n_4_3 0, p ⟨0,by decide⟩ 5, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f10, h.f11]

private theorem cell44 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f9, h.f10, n_1_0 0, n_1_0 6, n_3_1 0, n_4_3 0, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 3, p ⟨3,by decide⟩ 4, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell45 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_3 : Neg r 4 3) : False := by
  lin_close [h.f0, h.f1, h.f8, h.f9, n_3_2 0, n_4_3 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f10, h.f11]

private theorem cell46 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_3_3 : Neg r 3 3) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f9, h.f10, n_1_0 0, n_3_3 0, n_4_3 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 3, p ⟨3,by decide⟩ 4, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell47 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f2, h.f8, h.f9, h.f10, n_1_1 4, n_1_1 5, n_4_3 0, p ⟨1,by decide⟩ 3, p ⟨1,by decide⟩ 4, p ⟨3,by decide⟩ 0, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell48 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f2, h.f7, h.f8, h.f9, h.f10, n_1_2 0, n_1_2 6, n_4_3 0, p ⟨1,by decide⟩ 4, h.f3, h.f4, h.f5, h.f6, h.f11]

private theorem cell49 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_0 : Neg r 3 0) (n_4_3 : Neg r 4 3) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f9, h.f10, n_1_3 0, n_3_0 0, n_4_3 0, p ⟨0,by decide⟩ 5, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell50 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_1 : Neg r 3 1) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f1, h.f2, h.f9, n_1_3 4, n_1_3 5, n_3_1 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 2, p ⟨1,by decide⟩ 3, p ⟨2,by decide⟩ 0, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 3, p ⟨3,by decide⟩ 4, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f10, h.f11]

private theorem cell51 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_2 : Neg r 3 2) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f8, h.f9, h.f10, n_1_3 0, n_3_2 0, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell52 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_3_3 : Neg r 3 3) (p : Pos r 0) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_1_3 4, n_3_3 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 3, p ⟨3,by decide⟩ 4, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell53 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_1_0 0, n_1_0 4, n_1_0 5, p ⟨0,by decide⟩ 4, p ⟨0,by decide⟩ 5, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 4, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 3, p ⟨3,by decide⟩ 4, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell54 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_1_1 0, n_1_1 7, n_4_0 0, p ⟨0,by decide⟩ 0, p ⟨2,by decide⟩ 5, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell55 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_18_0 : Neg r 18 0) (p : Pos r 9) : False := by
  lin_close [n_4_1 0, n_18_0 0, p ⟨1,by decide⟩ 4, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell56 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_18_1 : Neg r 18 1) (p : Pos r 9) : False := by
  local_close [h.f0, h.f2, h.f7, h.f9, h.f10, h.site1, n_4_1 0, n_18_1 0, p ⟨1,by decide⟩ 2, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 1, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 3, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell57 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (n_18_2 : Neg r 18 2) : False := by
  lin_close [n_4_1 0, n_18_2 0, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell58 {r : Register} (h : Frame r) (n_18_3 : Neg r 18 3) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_18_3 0, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell59 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_1_1 0, n_4_2 0, p ⟨0,by decide⟩ 0, p ⟨2,by decide⟩ 5, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell60 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (n_8_0 : Neg r 8 0) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f1, h.f9, h.f10, n_1_1 0, n_4_3 0, n_8_0 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell61 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (n_21_0 : Neg r 21 0) (p : Pos r 9) : False := by
  local_close [h.f0, h.f1, h.f2, h.f8, h.f9, h.f10, h.site1, n_1_1 5, n_4_3 0, n_8_1 0, n_8_1 7, n_21_0 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 3, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell62 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (n_21_1 : Neg r 21 1) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f2, h.f9, h.f10, h.f11, n_4_3 0, n_8_1 0, n_21_1 0, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 3, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8]

private theorem cell63 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (n_21_2 : Neg r 21 2) (p : Pos r 9) : False := by
  local_close [h.f0, h.f1, h.f8, h.f9, h.f10, h.site1, n_1_1 5, n_4_3 0, n_8_1 7, n_21_2 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 1, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 4, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell64 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (n_21_3 : Neg r 21 3) (p : Pos r 9) : False := by
  local_close [h.f0, h.f2, h.f7, h.f8, h.f9, h.f10, h.f11, h.site1, n_4_3 0, n_8_1 0, n_21_3 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 2, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 1, p ⟨3,by decide⟩ 3, h.f1, h.f3, h.f4, h.f5, h.f6]

private theorem cell65 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_2 : Neg r 8 2) : False := by
  lin_close [h.f0, h.f1, h.f8, h.f9, n_4_3 0, n_8_2 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f10, h.f11]

private theorem cell66 {r : Register} (h : Frame r) (n_8_3 : Neg r 8 3) (n_21_0 : Neg r 21 0) : False := by
  lin_close [n_8_3 0, n_21_0 0, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell67 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_21_1 : Neg r 21 1) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f2, h.f9, h.f10, h.f11, n_4_3 0, n_21_1 0, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 3, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8]

private theorem cell68 {r : Register} (h : Frame r) (n_8_3 : Neg r 8 3) (n_21_2 : Neg r 21 2) (p : Pos r 9) : False := by
  lin_close [n_8_3 0, n_21_2 0, p ⟨3,by decide⟩ 4, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell69 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_3 : Neg r 8 3) (n_21_3 : Neg r 21 3) (p : Pos r 9) : False := by
  local_close [h.f0, h.f2, h.f7, h.f8, h.f9, h.f10, h.f11, h.site1, n_4_3 0, n_8_3 0, n_21_3 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 2, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 1, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 3, h.f1, h.f3, h.f4, h.f5, h.f6]

private theorem cell70 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f9, n_3_0 0, p ⟨0,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f10, h.f11]

private theorem cell71 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_11_0 : Neg r 11 0) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f10, n_2_0 7, n_3_1 0, n_11_0 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f9, h.f11]

private theorem cell72 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, h.f11, n_2_1 0, n_2_1 5, n_3_1 0, n_4_0 0, p ⟨0,by decide⟩ 0, p ⟨2,by decide⟩ 5, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8]

private theorem cell73 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f1, n_2_2 6, n_3_1 0, n_4_0 0, p ⟨2,by decide⟩ 5, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell74 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_7_1 : Neg r 7 1) (n_11_0 : Neg r 11 0) : False := by
  lin_close [h.f0, h.f1, h.f8, h.f9, n_4_0 0, n_7_1 0, n_7_1 6, n_7_1 7, n_11_0 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f10, h.f11]

private theorem cell75 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_7_2 : Neg r 7 2) : False := by
  lin_close [h.f0, h.f1, n_2_3 5, n_3_1 0, n_7_2 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell76 {r : Register} (h : Frame r) (n_7_3 : Neg r 7 3) (n_11_0 : Neg r 11 0) : False := by
  lin_close [h.f8, n_7_3 0, n_11_0 0, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f9, h.f10, h.f11]

private theorem cell77 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (n_11_0 : Neg r 11 0) (n_18_1 : Neg r 18 1) (p : Pos r 9) : False := by
  local_close [h.f2, h.f9, h.site1, n_1_2 0, n_3_1 0, n_4_1 0, n_11_0 0, n_18_1 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 2, p ⟨1,by decide⟩ 3, h.f0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f10, h.f11]

private theorem cell78 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_18_3 : Neg r 18 3) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_1_2 0, n_18_3 0, p ⟨1,by decide⟩ 3, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell79 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  lin_close [h.f1, n_3_1 0, n_4_2 0, p ⟨2,by decide⟩ 5, h.f0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell80 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_11_0 : Neg r 11 0) : False := by
  lin_close [h.f8, n_4_3 0, n_11_0 0, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f9, h.f10, h.f11]

private theorem cell81 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_11_1 : Neg r 11 1) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f1, h.f2, h.f7, h.f9, h.f10, n_1_2 0, n_1_2 7, n_3_1 0, n_11_1 0, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 4, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell82 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_11_2 : Neg r 11 2) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f8, h.f9, n_3_1 0, n_11_2 0, p ⟨0,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f10, h.f11]

private theorem cell83 {r : Register} (h : Frame r) (n_8_0 : Neg r 8 0) (n_11_3 : Neg r 11 3) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_8_0 0, n_11_3 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell84 {r : Register} (h : Frame r) (n_4_0 : Neg r 4 0) (n_8_1 : Neg r 8 1) : False := by
  lin_close [h.f0, h.f1, h.f8, h.f9, n_4_0 0, n_8_1 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f10, h.f11]

private theorem cell85 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (n_8_1 : Neg r 8 1) (n_11_3 : Neg r 11 3) (n_18_1 : Neg r 18 1) (p : Pos r 9) : False := by
  local_close [h.f0, h.f2, h.f9, h.f10, h.site1, n_1_2 0, n_1_2 7, n_3_1 0, n_4_1 0, n_8_1 0, n_11_3 0, n_18_1 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 2, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 3, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell86 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_8_1 : Neg r 8 1) (n_18_3 : Neg r 18 3) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f9, h.f10, n_1_2 0, n_3_1 0, n_8_1 0, n_18_3 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 2, p ⟨1,by decide⟩ 3, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell87 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_8_1 : Neg r 8 1) (n_11_3 : Neg r 11 3) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f2, h.f9, h.f10, n_1_2 0, n_3_1 0, n_4_2 0, n_8_1 0, n_11_3 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 2, p ⟨1,by decide⟩ 3, p ⟨1,by decide⟩ 4, p ⟨2,by decide⟩ 5, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell88 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (n_11_3 : Neg r 11 3) (p : Pos r 9) : False := by
  local_close [h.f0, h.f1, h.f2, h.f8, h.f9, h.f10, h.f11, h.site1, n_1_2 0, n_1_2 7, n_3_1 0, n_4_3 0, n_8_1 0, n_8_1 7, n_11_3 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 2, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 2, p ⟨3,by decide⟩ 3, h.f3, h.f4, h.f5, h.f6, h.f7]

private theorem cell89 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_11_3 : Neg r 11 3) : False := by
  lin_close [h.f0, h.f1, n_2_0 0, n_3_1 0, n_4_0 0, n_11_3 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell90 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_8_2 : Neg r 8 2) (n_11_3 : Neg r 11 3) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f1, h.f9, h.f10, n_2_1 5, n_3_1 0, n_4_0 0, n_8_2 0, n_11_3 0, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 4, p ⟨2,by decide⟩ 5, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell91 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_8_2 : Neg r 8 2) (n_11_3 : Neg r 11 3) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f1, h.f9, h.f10, n_2_2 6, n_3_1 0, n_4_0 0, n_8_2 0, n_11_3 0, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 4, p ⟨2,by decide⟩ 5, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell92 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_8_2 : Neg r 8 2) : False := by
  lin_close [h.f0, h.f1, h.f8, n_2_3 5, n_3_1 0, n_8_2 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f9, h.f10, h.f11]

private theorem cell93 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (n_8_2 : Neg r 8 2) (n_11_3 : Neg r 11 3) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f2, h.f8, h.f9, h.f10, n_1_2 0, n_3_1 0, n_4_1 0, n_8_2 0, n_11_3 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 2, p ⟨1,by decide⟩ 3, p ⟨1,by decide⟩ 4, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell94 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_2 : Neg r 4 2) (n_8_2 : Neg r 8 2) (n_11_3 : Neg r 11 3) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_1_2 0, n_3_1 0, n_4_2 0, n_8_2 0, n_11_3 0, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, p ⟨1,by decide⟩ 1, p ⟨1,by decide⟩ 2, p ⟨1,by decide⟩ 3, p ⟨1,by decide⟩ 4, p ⟨2,by decide⟩ 4, p ⟨2,by decide⟩ 5, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell95 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_8_3 : Neg r 8 3) (n_11_3 : Neg r 11 3) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f1, h.f2, h.f7, h.f9, h.f10, n_1_2 0, n_1_2 7, n_8_3 0, n_11_3 0, p ⟨1,by decide⟩ 3, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell96 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f1, h.f2, h.f8, h.f9, h.f10, n_2_0 5, n_2_0 6, n_3_2 0, p ⟨0,by decide⟩ 4, p ⟨0,by decide⟩ 5, p ⟨2,by decide⟩ 0, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell97 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_2_1 0, n_2_1 5, n_4_0 0, p ⟨0,by decide⟩ 0, p ⟨2,by decide⟩ 5, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell98 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f8, h.f9, n_3_2 0, n_4_1 0, p ⟨1,by decide⟩ 4, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f10, h.f11]

private theorem cell99 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_2_1 0, n_4_2 0, p ⟨0,by decide⟩ 0, p ⟨2,by decide⟩ 5, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell100 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_0 : Neg r 4 0) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f1, h.f2, h.f7, h.f9, h.f10, n_2_2 5, n_2_2 6, n_4_0 0, p ⟨0,by decide⟩ 0, p ⟨2,by decide⟩ 4, p ⟨2,by decide⟩ 5, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell101 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_2 : Neg r 3 2) (n_4_1 : Neg r 4 1) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f9, h.f10, n_2_2 0, n_3_2 0, n_4_1 0, p ⟨1,by decide⟩ 4, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f11]

private theorem cell102 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_2 : Neg r 4 2) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_2_2 5, n_4_2 0, p ⟨0,by decide⟩ 0, p ⟨2,by decide⟩ 4, p ⟨2,by decide⟩ 5, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell103 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_4_3 : Neg r 4 3) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f8, h.f9, h.f10, n_2_2 0, n_4_3 0, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f11]

private theorem cell104 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_2 : Neg r 3 2) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f1, h.f2, h.f7, h.f8, h.f9, h.f10, n_2_3 0, n_2_3 5, n_3_2 0, p ⟨0,by decide⟩ 5, h.f3, h.f4, h.f5, h.f6, h.f11]

private theorem cell105 {r : Register} (h : Frame r) (n_3_3 : Neg r 3 3) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_3_3 0, p ⟨3,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell106 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (p : Pos r 9) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_1_3 0, p ⟨3,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell107 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 1) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_0_0 0, p ⟨0,by decide⟩ 2, p ⟨2,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell108 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 1) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_0_1 0, n_0_1 4, n_0_1 5, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 3, p ⟨1,by decide⟩ 4, p ⟨2,by decide⟩ 5, p ⟨3,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell109 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 1) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_0_2 0, p ⟨0,by decide⟩ 0, p ⟨2,by decide⟩ 2, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell110 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 1) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_0_3 0, n_0_3 4, n_0_3 5, p ⟨0,by decide⟩ 0, p ⟨0,by decide⟩ 5, p ⟨1,by decide⟩ 1, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 3, p ⟨3,by decide⟩ 4, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell111 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 2) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_9_0 0, n_9_0 5, n_9_0 6, p ⟨0,by decide⟩ 4, p ⟨0,by decide⟩ 5, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, p ⟨2,by decide⟩ 4, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 1, p ⟨3,by decide⟩ 4, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell112 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 2) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_9_1 0, p ⟨1,by decide⟩ 2, p ⟨3,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell113 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 2) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_9_2 5, n_9_2 6, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 4, p ⟨2,by decide⟩ 5, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell114 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 2) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_9_3 0, p ⟨0,by decide⟩ 6, p ⟨1,by decide⟩ 3, p ⟨3,by decide⟩ 0, p ⟨3,by decide⟩ 2, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell115 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 3) : False := by
  lin_close [h.f0, n_0_0 6, p ⟨0,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell116 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 3) : False := by
  lin_close [h.f2, h.f7, h.f9, h.f10, n_0_1 0, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, h.f0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell117 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 3) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f10, n_0_2 5, n_0_2 6, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f9, h.f11]

private theorem cell118 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 3) : False := by
  lin_close [h.f2, n_0_3 5, p ⟨0,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell119 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 4) : False := by
  lin_close [h.f2, h.f7, h.f9, h.f10, n_9_0 0, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, h.f0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell120 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 4) : False := by
  lin_close [h.f0, n_9_1 5, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell121 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 4) : False := by
  lin_close [h.f2, n_9_2 6, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, h.f0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell122 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 4) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f10, n_9_3 4, n_9_3 5, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f9, h.f11]

private theorem cell123 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 7) : False := by
  lin_close [h.f0, h.f7, h.f10, n_0_0 0, n_0_0 6, p ⟨0,by decide⟩ 4, p ⟨0,by decide⟩ 5, p ⟨3,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f9, h.f11]

private theorem cell124 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 7) : False := by
  lin_close [h.f0, n_0_1 5, p ⟨1,by decide⟩ 5, p ⟨2,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell125 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 7) : False := by
  lin_close [h.f0, h.f2, n_0_2 6, p ⟨1,by decide⟩ 5, p ⟨2,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell126 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 7) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_0_3 0, p ⟨3,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell127 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 8) : False := by
  lin_close [h.f0, n_9_0 6, p ⟨0,by decide⟩ 4, p ⟨3,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell128 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 8) : False := by
  lin_close [h.f0, h.f7, h.f10, n_9_1 4, n_9_1 5, p ⟨1,by decide⟩ 5, p ⟨2,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f9, h.f11]

private theorem cell129 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 8) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_9_2 0, p ⟨2,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell130 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 8) : False := by
  lin_close [h.f0, h.f2, n_9_3 5, p ⟨0,by decide⟩ 4, p ⟨3,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell131 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 10) : False := by
  lin_close [h.f0, h.f1, h.f7, n_9_0 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f9, h.f10, h.f11]

private theorem cell132 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 10) : False := by
  local_close [h.f0, h.f1, h.f7, h.f10, h.site2, n_9_1 5, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f9, h.f11]

private theorem cell133 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 10) : False := by
  lin_close [h.f7, h.f9, h.f10, h.f11, n_9_2 0, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8]

private theorem cell134 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 10) : False := by
  lin_close [h.f0, h.f1, h.f9, n_9_3 0, p ⟨1,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f10, h.f11]

private theorem cell135 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 11) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f10, n_0_0 6, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f9, h.f11]

private theorem cell136 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 11) : False := by
  lin_close [h.f1, h.f9, n_0_1 5, p ⟨0,by decide⟩ 0, p ⟨1,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f10, h.f11]

private theorem cell137 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 11) : False := by
  lin_close [h.f0, h.f1, h.f9, n_0_2 0, p ⟨0,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f10, h.f11]

private theorem cell138 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 11) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_0_3 0, p ⟨1,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell139 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 12) : False := by
  lin_close [h.f0, h.f1, n_0_0 5, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell140 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 12) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_0_1 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell141 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 12) : False := by
  lin_close [n_0_2 5, p ⟨0,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell142 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 12) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_0_3 0, p ⟨1,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell143 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 13) : False := by
  lin_close [h.f0, h.f1, n_0_0 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell144 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 13) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_0_1 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell145 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 13) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_0_2 6, p ⟨0,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell146 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 13) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_0_3 0, p ⟨1,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell147 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 14) : False := by
  lin_close [h.f0, h.f1, n_0_0 5, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell148 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 14) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_0_1 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell149 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 14) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_0_2 6, p ⟨0,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell150 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 14) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_0_3 0, p ⟨1,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell151 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 15) : False := by
  lin_close [n_0_0 5, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell152 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 15) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_0_1 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell153 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 15) : False := by
  lin_close [h.f0, h.f1, n_0_2 5, p ⟨0,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell154 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 15) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_0_3 0, p ⟨1,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell155 {r : Register} (h : Frame r) (n_0_0 : Neg r 0 0) (p : Pos r 16) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_0_0 6, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell156 {r : Register} (h : Frame r) (n_0_1 : Neg r 0 1) (p : Pos r 16) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_0_1 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell157 {r : Register} (h : Frame r) (n_0_2 : Neg r 0 2) (p : Pos r 16) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_0_2 6, p ⟨0,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell158 {r : Register} (h : Frame r) (n_0_3 : Neg r 0 3) (p : Pos r 16) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_0_3 0, p ⟨1,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell159 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 17) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_9_0 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell160 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 17) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_9_1 5, p ⟨0,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell161 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 17) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_9_2 0, p ⟨0,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell162 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 17) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_9_3 5, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell163 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 18) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_9_0 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell164 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 18) : False := by
  lin_close [n_9_1 4, p ⟨0,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell165 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 18) : False := by
  lin_close [h.f0, h.f7, h.f9, h.f10, n_9_2 0, p ⟨0,by decide⟩ 0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell166 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 18) : False := by
  lin_close [h.f0, h.f1, n_9_3 4, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell167 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 19) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_9_0 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell168 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 19) : False := by
  lin_close [h.f0, h.f1, n_9_1 4, p ⟨0,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell169 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 19) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_9_2 0, p ⟨0,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell170 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 19) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_9_3 5, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell171 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 20) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_9_0 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell172 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 20) : False := by
  lin_close [h.f0, h.f1, n_9_1 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell173 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 20) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_9_2 0, p ⟨0,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell174 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 20) : False := by
  lin_close [h.f0, h.f2, h.f7, h.f9, h.f10, n_9_3 5, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, h.f1, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell175 {r : Register} (h : Frame r) (n_9_0 : Neg r 9 0) (p : Pos r 21) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_9_0 0, p ⟨2,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell176 {r : Register} (h : Frame r) (n_9_1 : Neg r 9 1) (p : Pos r 21) : False := by
  lin_close [h.f0, h.f1, n_9_1 4, p ⟨0,by decide⟩ 0, p ⟨3,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cell177 {r : Register} (h : Frame r) (n_9_2 : Neg r 9 2) (p : Pos r 21) : False := by
  lin_close [h.f0, h.f1, h.f7, h.f9, h.f10, n_9_2 0, p ⟨0,by decide⟩ 0, h.f2, h.f3, h.f4, h.f5, h.f6, h.f8, h.f11]

private theorem cell178 {r : Register} (h : Frame r) (n_9_3 : Neg r 9 3) (p : Pos r 21) : False := by
  lin_close [n_9_3 4, p ⟨1,by decide⟩ 0, p ⟨2,by decide⟩ 0, h.f0, h.f1, h.f2, h.f3, h.f4, h.f5, h.f6, h.f7, h.f8, h.f9, h.f10, h.f11]

private theorem cover0 {r : Register} (h : Frame r) (n_3_0 : Neg r 3 0) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_15 with n_15_0 | n_15_1 | n_15_2 | n_15_3
  · exact cell0 h n_3_0 n_15_0 p
  · exact cell1 h n_3_0 n_15_1 p
  · exact cell2 h n_15_2 p
  · exact cell3 h n_3_0 n_15_3

private theorem cover1 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (n_7_0 : Neg r 7 0) (o_12 : Outside12 r) (p : Pos r 0) : False := by
  rcases o_12 with n_12_0 | n_12_1 | n_12_2 | n_12_3
  · exact cell5 h n_12_0 p
  · exact cell6 h n_2_0 n_3_2 n_7_0 n_12_1 p
  · exact cell7 h n_3_2 n_7_0 n_12_2 p
  · exact cell8 h n_2_0 n_3_2 n_7_0 n_12_3 p

private theorem cover2 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (n_7_2 : Neg r 7 2) (o_12 : Outside12 r) (p : Pos r 0) : False := by
  rcases o_12 with n_12_0 | n_12_1 | n_12_2 | n_12_3
  · exact cell5 h n_12_0 p
  · exact cell10 h n_7_2 n_12_1
  · exact cell11 h n_3_2 n_7_2 n_12_2 p
  · exact cell12 h n_7_2 n_12_3 p

private theorem cover3 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (n_3_2 : Neg r 3 2) (o_7 : Outside7 r) (o_12 : Outside12 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cover1 h n_2_0 n_3_2 n_7_0 o_12 p
  · exact cell9 h n_2_0 n_3_2 n_7_1 p
  · exact cover2 h n_3_2 n_7_2 o_12 p
  · exact cell13 h n_3_2 n_7_3

private theorem cover4 {r : Register} (h : Frame r) (n_2_0 : Neg r 2 0) (o_3 : Outside3 r) (o_7 : Outside7 r) (o_12 : Outside12 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cover0 h n_3_0 o_15 p
  · exact cell4 h n_2_0 n_3_1 p
  · exact cover3 h n_2_0 n_3_2 o_7 o_12 p
  · exact cell14 h n_2_0 n_3_3 p

private theorem cover5 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_0 : Neg r 3 0) (n_4_0 : Neg r 4 0) (n_10_1 : Neg r 10 1) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_15 with n_15_0 | n_15_1 | n_15_2 | n_15_3
  · exact cell18 h n_3_0 n_4_0 n_10_1 n_15_0 p
  · exact cell1 h n_3_0 n_15_1 p
  · exact cell19 h n_2_3 n_4_0 n_10_1 n_15_2 p
  · exact cell3 h n_3_0 n_15_3

private theorem cover6 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_10_1 : Neg r 10 1) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cell22 h n_3_1 n_7_0
  · exact cell23 h n_1_2 n_4_0 n_7_1 p
  · exact cell24 h n_7_2 n_10_1
  · exact cell25 h n_1_2 n_4_0 n_7_3 p

private theorem cover7 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_10_1 : Neg r 10 1) (o_1 : Outside1 r) (o_7 : Outside7 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell20 h n_1_0 n_3_1 n_4_0 p
  · exact cell21 h n_1_1 n_4_0 n_10_1
  · exact cover6 h n_1_2 n_3_1 n_4_0 n_10_1 o_7 p
  · exact cell26 h n_1_3 n_3_1 n_4_0 p

private theorem cover8 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_10_1 : Neg r 10 1) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_7 : Outside7 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cover5 h n_2_3 n_3_0 n_4_0 n_10_1 o_15 p
  · exact cover7 h n_3_1 n_4_0 n_10_1 o_1 o_7 p
  · exact cell27 h n_3_2 n_10_1
  · exact cell28 h n_3_3 n_4_0 p

private theorem cover9 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_0 : Neg r 3 0) (n_4_0 : Neg r 4 0) (n_10_2 : Neg r 10 2) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_15 with n_15_0 | n_15_1 | n_15_2 | n_15_3
  · exact cell29 h n_2_3 n_3_0 n_4_0 n_10_2 n_15_0 p
  · exact cell1 h n_3_0 n_15_1 p
  · exact cell30 h n_2_3 n_4_0 n_10_2 n_15_2 p
  · exact cell3 h n_3_0 n_15_3

private theorem cover10 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_7_0 : Neg r 7 0) (n_10_2 : Neg r 10 2) (o_3 : Outside3 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cover9 h n_2_3 n_3_0 n_4_0 n_10_2 o_15 p
  · exact cell22 h n_3_1 n_7_0
  · exact cell31 h n_2_3 n_3_2 n_4_0 n_7_0 n_10_2 p
  · exact cell32 h n_3_3 n_4_0 n_10_2 p

private theorem cover11 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (n_10_2 : Neg r 10 2) (o_1 : Outside1 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell36 h n_1_0 n_3_1 n_4_0 n_10_2 p
  · exact cell37 h n_1_1 n_3_1 n_10_2
  · exact cell38 h n_1_2 n_4_0 n_7_3 n_10_2 p
  · exact cell39 h n_1_3 n_3_1 n_4_0 n_10_2 p

private theorem cover12 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_7_3 : Neg r 7 3) (n_10_2 : Neg r 10 2) (o_1 : Outside1 r) (o_3 : Outside3 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell35 h n_2_3 n_3_0 n_4_0 n_7_3 n_10_2 p
  · exact cover11 h n_3_1 n_4_0 n_7_3 n_10_2 o_1 p
  · exact cell13 h n_3_2 n_7_3
  · exact cell32 h n_3_3 n_4_0 n_10_2 p

private theorem cover13 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (n_10_2 : Neg r 10 2) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_7 : Outside7 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cover10 h n_2_3 n_4_0 n_7_0 n_10_2 o_3 o_15 p
  · exact cell33 h n_7_1 n_10_2 p
  · exact cell34 h n_2_3 n_7_2 p
  · exact cover12 h n_2_3 n_4_0 n_7_3 n_10_2 o_1 o_3 p

private theorem cover14 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_4_0 : Neg r 4 0) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_7 : Outside7 r) (o_10 : Outside10 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_10 with n_10_0 | n_10_1 | n_10_2 | n_10_3
  · exact cell17 h n_2_3 n_10_0 p
  · exact cover8 h n_2_3 n_4_0 n_10_1 o_1 o_3 o_7 o_15 p
  · exact cover13 h n_2_3 n_4_0 n_10_2 o_1 o_3 o_7 o_15 p
  · exact cell40 h n_4_0 n_10_3 p

private theorem cover15 {r : Register} (h : Frame r) (n_1_0 : Neg r 1 0) (n_4_3 : Neg r 4 3) (o_3 : Outside3 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell43 h n_3_0 n_4_3 p
  · exact cell44 h n_1_0 n_3_1 n_4_3 p
  · exact cell45 h n_3_2 n_4_3
  · exact cell46 h n_1_0 n_3_3 n_4_3 p

private theorem cover16 {r : Register} (h : Frame r) (n_1_3 : Neg r 1 3) (n_4_3 : Neg r 4 3) (o_3 : Outside3 r) (p : Pos r 0) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell49 h n_1_3 n_3_0 n_4_3 p
  · exact cell50 h n_1_3 n_3_1 p
  · exact cell51 h n_1_3 n_3_2 p
  · exact cell52 h n_1_3 n_3_3 p

private theorem cover17 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (o_1 : Outside1 r) (o_3 : Outside3 r) (p : Pos r 0) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cover15 h n_1_0 n_4_3 o_3 p
  · exact cell47 h n_1_1 n_4_3 p
  · exact cell48 h n_1_2 n_4_3 p
  · exact cover16 h n_1_3 n_4_3 o_3 p

private theorem cover18 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (o_1 : Outside1 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_7 : Outside7 r) (o_10 : Outside10 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover14 h n_2_3 n_4_0 o_1 o_3 o_7 o_10 o_15 p
  · exact cell41 h n_4_1 p
  · exact cell42 h n_4_2 p
  · exact cover17 h n_4_3 o_1 o_3 p

private theorem cover19 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_7 : Outside7 r) (o_10 : Outside10 r) (o_12 : Outside12 r) (o_15 : Outside15 r) (p : Pos r 0) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cover4 h n_2_0 o_3 o_7 o_12 o_15 p
  · exact cell15 h n_2_1 p
  · exact cell16 h n_2_2 p
  · exact cover18 h n_2_3 o_1 o_3 o_4 o_7 o_10 o_15 p

private theorem cover20 {r : Register} (h : Frame r) (n_4_1 : Neg r 4 1) (o_18 : Outside18 r) (p : Pos r 9) : False := by
  rcases o_18 with n_18_0 | n_18_1 | n_18_2 | n_18_3
  · exact cell55 h n_4_1 n_18_0 p
  · exact cell56 h n_4_1 n_18_1 p
  · exact cell57 h n_4_1 n_18_2
  · exact cell58 h n_18_3 p

private theorem cover21 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (n_8_1 : Neg r 8 1) (o_21 : Outside21 r) (p : Pos r 9) : False := by
  rcases o_21 with n_21_0 | n_21_1 | n_21_2 | n_21_3
  · exact cell61 h n_1_1 n_4_3 n_8_1 n_21_0 p
  · exact cell62 h n_4_3 n_8_1 n_21_1 p
  · exact cell63 h n_1_1 n_4_3 n_8_1 n_21_2 p
  · exact cell64 h n_4_3 n_8_1 n_21_3 p

private theorem cover22 {r : Register} (h : Frame r) (n_4_3 : Neg r 4 3) (n_8_3 : Neg r 8 3) (o_21 : Outside21 r) (p : Pos r 9) : False := by
  rcases o_21 with n_21_0 | n_21_1 | n_21_2 | n_21_3
  · exact cell66 h n_8_3 n_21_0
  · exact cell67 h n_4_3 n_21_1 p
  · exact cell68 h n_8_3 n_21_2 p
  · exact cell69 h n_4_3 n_8_3 n_21_3 p

private theorem cover23 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (n_4_3 : Neg r 4 3) (o_8 : Outside8 r) (o_21 : Outside21 r) (p : Pos r 9) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell60 h n_1_1 n_4_3 n_8_0 p
  · exact cover21 h n_1_1 n_4_3 n_8_1 o_21 p
  · exact cell65 h n_4_3 n_8_2
  · exact cover22 h n_4_3 n_8_3 o_21 p

private theorem cover24 {r : Register} (h : Frame r) (n_1_1 : Neg r 1 1) (o_4 : Outside4 r) (o_8 : Outside8 r) (o_18 : Outside18 r) (o_21 : Outside21 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell54 h n_1_1 n_4_0 p
  · exact cover20 h n_4_1 o_18 p
  · exact cell59 h n_1_1 n_4_2 p
  · exact cover23 h n_1_1 n_4_3 o_8 o_21 p

private theorem cover25 {r : Register} (h : Frame r) (n_2_3 : Neg r 2 3) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_11_0 : Neg r 11 0) (o_7 : Outside7 r) : False := by
  rcases o_7 with n_7_0 | n_7_1 | n_7_2 | n_7_3
  · exact cell22 h n_3_1 n_7_0
  · exact cell74 h n_4_0 n_7_1 n_11_0
  · exact cell75 h n_2_3 n_3_1 n_7_2
  · exact cell76 h n_7_3 n_11_0

private theorem cover26 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_11_0 : Neg r 11 0) (o_2 : Outside2 r) (o_7 : Outside7 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell71 h n_2_0 n_3_1 n_11_0
  · exact cell72 h n_2_1 n_3_1 n_4_0 p
  · exact cell73 h n_2_2 n_3_1 n_4_0 p
  · exact cover25 h n_2_3 n_3_1 n_4_0 n_11_0 o_7

private theorem cover27 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (n_11_0 : Neg r 11 0) (o_18 : Outside18 r) (p : Pos r 9) : False := by
  rcases o_18 with n_18_0 | n_18_1 | n_18_2 | n_18_3
  · exact cell55 h n_4_1 n_18_0 p
  · exact cell77 h n_1_2 n_3_1 n_4_1 n_11_0 n_18_1 p
  · exact cell57 h n_4_1 n_18_2
  · exact cell78 h n_1_2 n_18_3 p

private theorem cover28 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_11_0 : Neg r 11 0) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_7 : Outside7 r) (o_18 : Outside18 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover26 h n_3_1 n_4_0 n_11_0 o_2 o_7 p
  · exact cover27 h n_1_2 n_3_1 n_4_1 n_11_0 o_18 p
  · exact cell79 h n_3_1 n_4_2 p
  · exact cell80 h n_4_3 n_11_0

private theorem cover29 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_4_1 : Neg r 4 1) (n_8_1 : Neg r 8 1) (n_11_3 : Neg r 11 3) (o_18 : Outside18 r) (p : Pos r 9) : False := by
  rcases o_18 with n_18_0 | n_18_1 | n_18_2 | n_18_3
  · exact cell55 h n_4_1 n_18_0 p
  · exact cell85 h n_1_2 n_3_1 n_4_1 n_8_1 n_11_3 n_18_1 p
  · exact cell57 h n_4_1 n_18_2
  · exact cell86 h n_1_2 n_3_1 n_8_1 n_18_3 p

private theorem cover30 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_8_1 : Neg r 8 1) (n_11_3 : Neg r 11 3) (o_4 : Outside4 r) (o_18 : Outside18 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell84 h n_4_0 n_8_1
  · exact cover29 h n_1_2 n_3_1 n_4_1 n_8_1 n_11_3 o_18 p
  · exact cell87 h n_1_2 n_3_1 n_4_2 n_8_1 n_11_3 p
  · exact cell88 h n_1_2 n_3_1 n_4_3 n_8_1 n_11_3 p

private theorem cover31 {r : Register} (h : Frame r) (n_3_1 : Neg r 3 1) (n_4_0 : Neg r 4 0) (n_8_2 : Neg r 8 2) (n_11_3 : Neg r 11 3) (o_2 : Outside2 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell89 h n_2_0 n_3_1 n_4_0 n_11_3
  · exact cell90 h n_2_1 n_3_1 n_4_0 n_8_2 n_11_3 p
  · exact cell91 h n_2_2 n_3_1 n_4_0 n_8_2 n_11_3 p
  · exact cell92 h n_2_3 n_3_1 n_8_2

private theorem cover32 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_8_2 : Neg r 8 2) (n_11_3 : Neg r 11 3) (o_2 : Outside2 r) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cover31 h n_3_1 n_4_0 n_8_2 n_11_3 o_2 p
  · exact cell93 h n_1_2 n_3_1 n_4_1 n_8_2 n_11_3 p
  · exact cell94 h n_1_2 n_3_1 n_4_2 n_8_2 n_11_3 p
  · exact cell65 h n_4_3 n_8_2

private theorem cover33 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (n_11_3 : Neg r 11 3) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_8 : Outside8 r) (o_18 : Outside18 r) (p : Pos r 9) : False := by
  rcases o_8 with n_8_0 | n_8_1 | n_8_2 | n_8_3
  · exact cell83 h n_8_0 n_11_3
  · exact cover30 h n_1_2 n_3_1 n_8_1 n_11_3 o_4 o_18 p
  · exact cover32 h n_1_2 n_3_1 n_8_2 n_11_3 o_2 o_4 p
  · exact cell95 h n_1_2 n_8_3 n_11_3 p

private theorem cover34 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (n_3_1 : Neg r 3 1) (o_2 : Outside2 r) (o_4 : Outside4 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_11 : Outside11 r) (o_18 : Outside18 r) (p : Pos r 9) : False := by
  rcases o_11 with n_11_0 | n_11_1 | n_11_2 | n_11_3
  · exact cover28 h n_1_2 n_3_1 n_11_0 o_2 o_4 o_7 o_18 p
  · exact cell81 h n_1_2 n_3_1 n_11_1 p
  · exact cell82 h n_3_1 n_11_2 p
  · exact cover33 h n_1_2 n_3_1 n_11_3 o_2 o_4 o_8 o_18 p

private theorem cover35 {r : Register} (h : Frame r) (n_2_1 : Neg r 2 1) (n_3_2 : Neg r 3 2) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell97 h n_2_1 n_4_0 p
  · exact cell98 h n_3_2 n_4_1 p
  · exact cell99 h n_2_1 n_4_2 p
  · exact cell45 h n_3_2 n_4_3

private theorem cover36 {r : Register} (h : Frame r) (n_2_2 : Neg r 2 2) (n_3_2 : Neg r 3 2) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_4 with n_4_0 | n_4_1 | n_4_2 | n_4_3
  · exact cell100 h n_2_2 n_4_0 p
  · exact cell101 h n_2_2 n_3_2 n_4_1 p
  · exact cell102 h n_2_2 n_4_2 p
  · exact cell103 h n_2_2 n_4_3 p

private theorem cover37 {r : Register} (h : Frame r) (n_3_2 : Neg r 3 2) (o_2 : Outside2 r) (o_4 : Outside4 r) (p : Pos r 9) : False := by
  rcases o_2 with n_2_0 | n_2_1 | n_2_2 | n_2_3
  · exact cell96 h n_2_0 n_3_2 p
  · exact cover35 h n_2_1 n_3_2 o_4 p
  · exact cover36 h n_2_2 n_3_2 o_4 p
  · exact cell104 h n_2_3 n_3_2 p

private theorem cover38 {r : Register} (h : Frame r) (n_1_2 : Neg r 1 2) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_11 : Outside11 r) (o_18 : Outside18 r) (p : Pos r 9) : False := by
  rcases o_3 with n_3_0 | n_3_1 | n_3_2 | n_3_3
  · exact cell70 h n_3_0 p
  · exact cover34 h n_1_2 n_3_1 o_2 o_4 o_7 o_8 o_11 o_18 p
  · exact cover37 h n_3_2 o_2 o_4 p
  · exact cell105 h n_3_3 p

private theorem cover39 {r : Register} (h : Frame r) (o_1 : Outside1 r) (o_2 : Outside2 r) (o_3 : Outside3 r) (o_4 : Outside4 r) (o_7 : Outside7 r) (o_8 : Outside8 r) (o_11 : Outside11 r) (o_18 : Outside18 r) (o_21 : Outside21 r) (p : Pos r 9) : False := by
  rcases o_1 with n_1_0 | n_1_1 | n_1_2 | n_1_3
  · exact cell53 h n_1_0 p
  · exact cover24 h n_1_1 o_4 o_8 o_18 o_21 p
  · exact cover38 h n_1_2 o_2 o_3 o_4 o_7 o_8 o_11 o_18 p
  · exact cell106 h n_1_3 p

private theorem cover40 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 1) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell107 h n_0_0 p
  · exact cell108 h n_0_1 p
  · exact cell109 h n_0_2 p
  · exact cell110 h n_0_3 p

private theorem cover41 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 2) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell111 h n_9_0 p
  · exact cell112 h n_9_1 p
  · exact cell113 h n_9_2 p
  · exact cell114 h n_9_3 p

private theorem cover42 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 3) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell115 h n_0_0 p
  · exact cell116 h n_0_1 p
  · exact cell117 h n_0_2 p
  · exact cell118 h n_0_3 p

private theorem cover43 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 4) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell119 h n_9_0 p
  · exact cell120 h n_9_1 p
  · exact cell121 h n_9_2 p
  · exact cell122 h n_9_3 p

private theorem cover44 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 7) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell123 h n_0_0 p
  · exact cell124 h n_0_1 p
  · exact cell125 h n_0_2 p
  · exact cell126 h n_0_3 p

private theorem cover45 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 8) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell127 h n_9_0 p
  · exact cell128 h n_9_1 p
  · exact cell129 h n_9_2 p
  · exact cell130 h n_9_3 p

private theorem cover46 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 10) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell131 h n_9_0 p
  · exact cell132 h n_9_1 p
  · exact cell133 h n_9_2 p
  · exact cell134 h n_9_3 p

private theorem cover47 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 11) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell135 h n_0_0 p
  · exact cell136 h n_0_1 p
  · exact cell137 h n_0_2 p
  · exact cell138 h n_0_3 p

private theorem cover48 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 12) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell139 h n_0_0 p
  · exact cell140 h n_0_1 p
  · exact cell141 h n_0_2 p
  · exact cell142 h n_0_3 p

private theorem cover49 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 13) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell143 h n_0_0 p
  · exact cell144 h n_0_1 p
  · exact cell145 h n_0_2 p
  · exact cell146 h n_0_3 p

private theorem cover50 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 14) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell147 h n_0_0 p
  · exact cell148 h n_0_1 p
  · exact cell149 h n_0_2 p
  · exact cell150 h n_0_3 p

private theorem cover51 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 15) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell151 h n_0_0 p
  · exact cell152 h n_0_1 p
  · exact cell153 h n_0_2 p
  · exact cell154 h n_0_3 p

private theorem cover52 {r : Register} (h : Frame r) (o_0 : Outside0 r) (p : Pos r 16) : False := by
  rcases o_0 with n_0_0 | n_0_1 | n_0_2 | n_0_3
  · exact cell155 h n_0_0 p
  · exact cell156 h n_0_1 p
  · exact cell157 h n_0_2 p
  · exact cell158 h n_0_3 p

private theorem cover53 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 17) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell159 h n_9_0 p
  · exact cell160 h n_9_1 p
  · exact cell161 h n_9_2 p
  · exact cell162 h n_9_3 p

private theorem cover54 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 18) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell163 h n_9_0 p
  · exact cell164 h n_9_1 p
  · exact cell165 h n_9_2 p
  · exact cell166 h n_9_3 p

private theorem cover55 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 19) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell167 h n_9_0 p
  · exact cell168 h n_9_1 p
  · exact cell169 h n_9_2 p
  · exact cell170 h n_9_3 p

private theorem cover56 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 20) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell171 h n_9_0 p
  · exact cell172 h n_9_1 p
  · exact cell173 h n_9_2 p
  · exact cell174 h n_9_3 p

private theorem cover57 {r : Register} (h : Frame r) (o_9 : Outside9 r) (p : Pos r 21) : False := by
  rcases o_9 with n_9_0 | n_9_1 | n_9_2 | n_9_3
  · exact cell175 h n_9_0 p
  · exact cell176 h n_9_1 p
  · exact cell177 h n_9_2 p
  · exact cell178 h n_9_3 p

private theorem included0 {r : Register} (h : Frame r) (yes : contains r 0) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 7 ∨ contains r 8 ∨ contains r 10 ∨ contains r 11 ∨ contains r 12 ∨ contains r 13 ∨ contains r 14 ∨ contains r 15 ∨ contains r 16 ∨ contains r 17 ∨ contains r 18 ∨ contains r 19 ∨ contains r 20 ∨ contains r 21 := by
  by_contra miss
  have p := positive r h 0 yes
  exact cover19 h (outside1 h (by tauto)) (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside7 h (by tauto)) (outside10 h (by tauto)) (outside12 h (by tauto)) (outside15 h (by tauto)) p

private theorem included9 {r : Register} (h : Frame r) (yes : contains r 9) : contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 7 ∨ contains r 8 ∨ contains r 10 ∨ contains r 11 ∨ contains r 12 ∨ contains r 13 ∨ contains r 14 ∨ contains r 15 ∨ contains r 16 ∨ contains r 17 ∨ contains r 18 ∨ contains r 19 ∨ contains r 20 ∨ contains r 21 := by
  by_contra miss
  have p := positive r h 9 yes
  exact cover39 h (outside1 h (by tauto)) (outside2 h (by tauto)) (outside3 h (by tauto)) (outside4 h (by tauto)) (outside7 h (by tauto)) (outside8 h (by tauto)) (outside11 h (by tauto)) (outside18 h (by tauto)) (outside21 h (by tauto)) p

private theorem included1 {r : Register} (h : Frame r) (yes : contains r 1) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 1 yes
  exact cover40 h (outside0 h (by tauto)) p

private theorem included2 {r : Register} (h : Frame r) (yes : contains r 2) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 2 yes
  exact cover41 h (outside9 h (by tauto)) p

private theorem included3 {r : Register} (h : Frame r) (yes : contains r 3) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 3 yes
  exact cover42 h (outside0 h (by tauto)) p

private theorem included4 {r : Register} (h : Frame r) (yes : contains r 4) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 4 yes
  exact cover43 h (outside9 h (by tauto)) p

private theorem included7 {r : Register} (h : Frame r) (yes : contains r 7) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 7 yes
  exact cover44 h (outside0 h (by tauto)) p

private theorem included8 {r : Register} (h : Frame r) (yes : contains r 8) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 8 yes
  exact cover45 h (outside9 h (by tauto)) p

private theorem included10 {r : Register} (h : Frame r) (yes : contains r 10) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 10 yes
  exact cover46 h (outside9 h (by tauto)) p

private theorem included11 {r : Register} (h : Frame r) (yes : contains r 11) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 11 yes
  exact cover47 h (outside0 h (by tauto)) p

private theorem included12 {r : Register} (h : Frame r) (yes : contains r 12) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 12 yes
  exact cover48 h (outside0 h (by tauto)) p

private theorem included13 {r : Register} (h : Frame r) (yes : contains r 13) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 13 yes
  exact cover49 h (outside0 h (by tauto)) p

private theorem included14 {r : Register} (h : Frame r) (yes : contains r 14) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 14 yes
  exact cover50 h (outside0 h (by tauto)) p

private theorem included15 {r : Register} (h : Frame r) (yes : contains r 15) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 15 yes
  exact cover51 h (outside0 h (by tauto)) p

private theorem included16 {r : Register} (h : Frame r) (yes : contains r 16) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 16 yes
  exact cover52 h (outside0 h (by tauto)) p

private theorem included17 {r : Register} (h : Frame r) (yes : contains r 17) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 17 yes
  exact cover53 h (outside9 h (by tauto)) p

private theorem included18 {r : Register} (h : Frame r) (yes : contains r 18) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 18 yes
  exact cover54 h (outside9 h (by tauto)) p

private theorem included19 {r : Register} (h : Frame r) (yes : contains r 19) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 19 yes
  exact cover55 h (outside9 h (by tauto)) p

private theorem included20 {r : Register} (h : Frame r) (yes : contains r 20) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 20 yes
  exact cover56 h (outside9 h (by tauto)) p

private theorem included21 {r : Register} (h : Frame r) (yes : contains r 21) : contains r 0 ∨ contains r 9 := by
  by_contra miss
  have p := positive r h 21 yes
  exact cover57 h (outside9 h (by tauto)) p

/-- Both inclusions, for all admissible denominators and every site of the specified checkerboard. -/
theorem coverage (r : Register) (h : Frame r) : (contains r 0 ∨ contains r 9) ↔ contains r 1 ∨ contains r 2 ∨ contains r 3 ∨ contains r 4 ∨ contains r 7 ∨ contains r 8 ∨ contains r 10 ∨ contains r 11 ∨ contains r 12 ∨ contains r 13 ∨ contains r 14 ∨ contains r 15 ∨ contains r 16 ∨ contains r 17 ∨ contains r 18 ∨ contains r 19 ∨ contains r 20 ∨ contains r 21 := by
  constructor
  · exact fun t => t.elim (included0 h) (included9 h)
  · rintro (t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t)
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
    · exact included20 h t
    · exact included21 h t

end FLatticePaper.Tiles.BaseCorrectedTwoTwoLongEvenSites
