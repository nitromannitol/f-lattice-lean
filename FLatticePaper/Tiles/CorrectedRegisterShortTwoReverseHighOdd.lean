import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The ordinary corrected diagram, with prefix letter 2, previous sign 1,
sector 2, and odd physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterShortTwoReverseHighOdd

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r false 1 false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r true 2 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r true 2 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r false 2
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 9, (Piece r i.val).lattice r 1 true 2

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 9) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,corrected,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact1 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact2 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact3 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact4 {r : Register} (b0 : Hyp r) :
    0 < r.Y + (r.d - r.n) ∨ r.Y + (r.d - r.n) < 0 ∨ r.X + r.d ≤ 0 ∨ r.M ≤ r.X + r.d := by
  normalize_fact gap b0 5 0 0 0 0

private theorem fact5 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 6

private theorem fact6 {r : Register} (b0 : Neg r 3 0) :
    r.Y - 1 + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact7 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    1 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 0 6

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X - (-r.T + -r.S) + r.n := by
  normalize_fact b0 2 0

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    -1 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ r.M + (r.S + r.T) + (r.S + r.T) + 4 := by
  normalize_fact b0 3 0

private theorem fact14 {r : Register} (b0 : Hyp r) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact15 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact16 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact17 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y - 1 := by
  normalize_fact b0 0

private theorem fact18 {r : Register} (b0 : Hyp r) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact19 {r : Register} (b0 : Hyp r) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact20 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact21 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 7

private theorem fact22 {r : Register} (b0 : Neg r 3 2) :
    r.X - r.T + r.n < 0 := by
  normalize_fact b0 0

private theorem fact23 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -(3 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 0 2

private theorem fact24 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 0 4

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    -4 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact26 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X - r.T + (r.d + -r.n) - r.M := by
  normalize_fact b0 0

private theorem fact27 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 1 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ 2 - (r.Y + 1 + 2 * r.d) + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact28 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact30 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ -r.T < r.X - r.M + r.d + r.S := by
  normalize_fact b0 4

private theorem fact31 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) + r.n < 0 ∨ 0 < r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact33 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) + r.n < 1 ∨ 2 * (r.S + r.T) < r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact34 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -(4 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 0 1

private theorem fact35 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -(2 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 0 3

private theorem fact36 {r : Register} (b0 : Pos r 0) :
    0 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact37 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact38 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.T + -r.S) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact40 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨ r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 0 0

private theorem fact41 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact42 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * r.T < r.X + r.d := by
  normalize_fact b0 7

private theorem fact43 {r : Register} (b0 : Neg r 7 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Hyp r) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact45 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact46 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T < r.Y ∨ r.X < 1 := by
  normalize_fact b0 5

private theorem fact47 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - r.Y < 1 ∨ r.T < 1 - r.X := by
  normalize_fact b0 6

private theorem fact48 {r : Register} (b0 : Neg r 7 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.d < 1 - r.X := by
  normalize_fact b0 5

private theorem fact49 {r : Register} (b0 : Hyp r) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact50 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact51 {r : Register} (b0 : Neg r 5 2) :
    r.X + r.n < 1 ∨ 2 * r.T < r.Y + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact52 {r : Register} (b0 : Neg r 5 3) :
    r.T < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact53 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - 2 * r.T) := by
  normalize_fact b0 0

private theorem fact54 {r : Register} (b0 : Neg r 7 2) :
    r.X - 1 + r.n < 0 := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Neg r 7 3) :
    r.M - r.T < r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 0

private theorem fact56 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M) := by
  normalize_fact b0 0

private theorem fact57 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact59 {r : Register} (b0 : Hyp r) :
    2 * (r.S + r.T) < r.Y - r.M ∨ r.Y - r.M < 2 * (r.S + r.T) ∨ r.X ≤ 1 ∨ 1 ≤ r.X - r.M := by
  normalize_fact gap b0 1 1 0 (-1) 0

private theorem fact60 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) < r.Y - r.M ∨ r.X - r.M < 1 := by
  normalize_fact b0 5

private theorem fact61 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 3 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -(3 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 2

private theorem fact63 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 2 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -(2 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 3

private theorem fact64 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 1 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 1 4

private theorem fact65 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 4 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ 4 * (r.M + 2 * (r.S + r.T)) + 2 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact66 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 3 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ 3 * (r.M + 2 * (r.S + r.T)) + 2 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact67 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 2 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ 2 * (r.M + 2 * (r.S + r.T)) + 2 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact68 {r : Register} (b0 : Neg r 4 2) :
    r.X - (1 - r.T - r.S) + r.n < 0 := by
  normalize_fact b0 0

private theorem fact69 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M) < 1 ∨ r.S + r.T < 1 - (r.X - r.M) := by
  normalize_fact b0 6

private theorem fact70 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (1 - r.T - r.S) + (r.d + -r.n) - r.M := by
  normalize_fact b0 0

private theorem fact71 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact72 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact73 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact74 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y + 1) < 1 ∨ r.S + r.T < 1 - (r.X - (-r.T + -r.S)) := by
  normalize_fact b0 6

private theorem fact75 {r : Register} (b0 : Pos r 0) :
    -3 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact76 {r : Register} (b0 : Pos r 0) :
    -2 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact77 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + r.n < 1 ∨ 2 * (r.S + r.T) < r.Y - r.M + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact78 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 4 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -(4 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 1

private theorem fact79 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact80 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < r.M + 2 * (r.S + r.T) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact81 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact82 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact83 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S - (r.Y - (r.M + 1)) < 1 ∨ r.M < r.X := by
  normalize_fact b0 6

private theorem fact84 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) ∨ r.Y - (2 * (r.S + r.T) - 1) < r.M ∨ r.X ≤ 1 - r.T ∨ r.S + r.M ≤ r.X - (1 - r.T - r.S) := by
  normalize_fact gap b0 4 1 0 0 1

private theorem fact85 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) ∨ r.X - (r.M + 1 - r.T - 1) < 1 := by
  normalize_fact b0 5

private theorem fact86 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T)) < 1 ∨ r.T < 1 - (r.X - (r.M + 1 - r.T - 1)) := by
  normalize_fact b0 6

private theorem fact87 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact88 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact89 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 1 ∨ 2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact90 {r : Register} (b0 : Neg r 6 3) :
    r.T < r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact91 {r : Register} (b0 : Neg r 8 2) :
    r.X - r.T + r.n < 0 := by
  normalize_fact b0 0

private theorem fact92 {r : Register} (b0 : Neg r 8 3) :
    r.M - r.T < r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 0

private theorem fact93 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact94 {r : Register} (b0 : Hyp r) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact95 {r : Register} (b0 : Neg r 5 2) :
    r.X + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact96 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact97 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X - r.M + (r.d + -r.n)) < -1 ∨ r.Y - r.M + 2 * r.d < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact99 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact100 {r : Register} (b0 : Pos r 0) :
    2 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 0 7

private theorem fact101 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact102 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact103 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact104 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 1) < -1 ∨ -r.T + -r.S + (-r.T + -r.S + -r.M) < 2 * (1 - (r.X - (-r.T + -r.S))) := by
  normalize_fact b0 4

private theorem fact105 {r : Register} (b0 : Pos r 1) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact106 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - r.M := by
  normalize_fact b0 1 3

private theorem fact107 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - r.M) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact108 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact109 {r : Register} (b0 : Pos r 1) :
    -3 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact110 {r : Register} (b0 : Pos r 1) :
    -2 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact111 {r : Register} (b0 : Pos r 1) :
    -1 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact112 {r : Register} (b0 : Pos r 1) :
    0 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact113 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact114 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + (r.d + -r.n) < 4 + (r.S + r.T) ∨ 4 * (2 * (r.S + r.T)) + 1 ≤ r.Y - r.M + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact115 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + (r.d + -r.n) < 3 + (r.S + r.T) ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y - r.M + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact116 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + (r.d + -r.n) < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - r.M + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact117 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact118 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) ≤ 4 + (r.X - (-r.T + -r.S) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact119 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) - (r.X - (-r.T + -r.S) + (r.d + -r.n)) < -1 ∨ -(2 * (r.S + r.T)) < 2 - (r.Y + 1 + 2 * r.d) + r.M := by
  normalize_fact b0 4

private theorem fact120 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d < 2 := by
  normalize_fact b0 5

private theorem fact121 {r : Register} (b0 : Pos r 1) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact122 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + (r.d + -r.n) < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - r.M + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact123 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < 2 * (r.X - (-r.T + -r.S) + r.d) := by
  normalize_fact b0 6

private theorem fact124 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact125 {r : Register} (b0 : Pos r 2) :
    0 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact126 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact127 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.X - (-r.T + -r.S) + r.n := by
  normalize_fact b0 2 0

private theorem fact128 {r : Register} (b0 : Pos r 2) :
    -1 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact129 {r : Register} (b0 : Pos r 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact130 {r : Register} (b0 : Pos r 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact131 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) + r.n < 0 ∨ 0 < r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact132 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) + r.n < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact133 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact134 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 < 2 * (r.S + r.T) ∨ 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 5

private theorem fact135 {r : Register} (b0 : Pos r 2) :
    0 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact136 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S + r.M ∨ r.S + 2 * r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 1 1

private theorem fact137 {r : Register} (b0 : Hyp r) :
    r.S < r.X - r.T + (r.d + -r.n) - r.M ∨ r.X - r.T + (r.d + -r.n) - r.M < r.S ∨ r.Y - 1 + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - 1 + 2 * r.d := by
  normalize_fact gap b0 3 3 0 0 0

private theorem fact138 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 2 ∨ r.M + (r.S + r.T) + (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 7

private theorem fact139 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 3 ∨ 3 * (r.M + (r.S + r.T) + (r.S + r.T)) < 2 * (r.X - (-r.T + -r.S) + r.d) := by
  normalize_fact b0 8

private theorem fact140 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact141 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact142 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact143 {r : Register} (b0 : Pos r 3) :
    r.X - r.T + (r.d + -r.n) ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact144 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact145 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.X - (1 - r.T - r.S) + r.n := by
  normalize_fact b0 2 0

private theorem fact146 {r : Register} (b0 : Pos r 4) :
    r.X - (1 - r.T - r.S) + (r.d + -r.n) ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact147 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) ∨ r.Y - (2 * (r.S + r.T) - 1) < r.M ∨ r.M + r.X ≤ 1 - r.T - r.S ∨ 1 ≤ r.X + r.S + r.T := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact148 {r : Register} (b0 : Hyp r) :
    0 < r.X - (1 - r.T - r.S) + r.n ∨ r.X - (1 - r.T - r.S) + r.n < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + (-r.d - r.n) := by
  normalize_fact gap b0 4 2 0 0 0

private theorem fact149 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact150 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 1) < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < 2 * (1 - (r.X - (-r.T + -r.S))) := by
  normalize_fact b0 6

private theorem fact151 {r : Register} (b0 : Pos r 4) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact152 {r : Register} (b0 : Pos r 5) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact153 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact154 {r : Register} (b0 : Pos r 5) :
    -1 < r.X + r.n ∨ r.Y + (-r.d - r.n) ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact155 {r : Register} (b0 : Pos r 5) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact156 {r : Register} (b0 : Pos r 5) :
    r.X + (r.d + -r.n) < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact157 {r : Register} (b0 : Pos r 5) :
    r.X + (r.d + -r.n) < 3 + r.T ∨ 3 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact158 {r : Register} (b0 : Pos r 5) :
    r.X + (r.d + -r.n) < 2 + r.T ∨ 2 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact159 {r : Register} (b0 : Pos r 5) :
    r.X + (r.d + -r.n) < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact160 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact161 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact162 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 3

private theorem fact163 {r : Register} (b0 : Pos r 6) :
    0 < r.X - (r.M + 1 - r.T - 1) + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact164 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact165 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + r.n := by
  normalize_fact b0 2 0

private theorem fact166 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact167 {r : Register} (b0 : Pos r 7) :
    r.Y ≤ 2 * r.S + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact168 {r : Register} (b0 : Pos r 7) :
    0 ≤ r.X - 1 + r.n := by
  normalize_fact b0 2 0

private theorem fact169 {r : Register} (b0 : Pos r 7) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact170 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact171 {r : Register} (b0 : Pos r 8) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact172 {r : Register} (b0 : Pos r 8) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact173 {r : Register} (b0 : Pos r 8) :
    r.Y ≤ 2 * r.S + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem cell0 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n20; have f6 := fact6 n30; have f7 := fact7 p; have f8 := fact8 p
  have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p; have f12 := fact12 p
  have f13 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact14 h; have f1 := fact15 h; have f2 := fact16 n10; have f3 := fact17 n31
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact4 h; have f9 := fact16 n10; have f10 := fact5 n20; have f11 := fact21 n20
  have f12 := fact22 n32; have f13 := fact23 p; have f14 := fact24 p; have f15 := fact8 p
  have f16 := fact11 p; have f17 := fact25 p; have f18 := fact12 p; have f19 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact16 n10
  have f4 := fact26 n33; have f5 := fact10 p; have f6 := fact11 p; have f7 := fact13 p
  have f8 := fact27 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact2 h; have f6 := fact16 n10; have f7 := fact28 n21
  have f8 := fact11 p; have f9 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact15 h; have f5 := fact19 h; have f6 := fact20 h; have f7 := fact29 h
  have f8 := fact2 h; have f9 := fact16 n10; have f10 := fact30 n10; have f11 := fact31 n22
  have f12 := fact32 n22; have f13 := fact33 n22; have f14 := fact7 p; have f15 := fact34 p
  have f16 := fact23 p; have f17 := fact35 p; have f18 := fact24 p; have f19 := fact11 p
  have f20 := fact12 p; have f21 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact37 h; have f5 := fact29 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact4 h; have f9 := fact38 n23; have f10 := fact39 n23; have f11 := fact6 n30
  have f12 := fact8 p; have f13 := fact9 p; have f14 := fact11 p; have f15 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n50 : Neg r 5 0) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact37 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact20 h
  have f8 := fact2 h; have f9 := fact3 h; have f10 := fact40 h; have f11 := fact4 h
  have f12 := fact38 n23; have f13 := fact39 n23; have f14 := fact22 n32; have f15 := fact41 n50
  have f16 := fact42 n50; have f17 := fact43 n70; have f18 := fact24 p; have f19 := fact8 p
  have f20 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact14 h; have f3 := fact18 h
  have f4 := fact37 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact39 n23
  have f8 := fact22 n32; have f9 := fact45 n51; have f10 := fact46 n51; have f11 := fact47 n51
  have f12 := fact48 n70; have f13 := fact7 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n52 : Neg r 5 2) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact49 h; have f3 := fact37 h
  have f4 := fact15 h; have f5 := fact19 h; have f6 := fact50 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact38 n23; have f10 := fact39 n23; have f11 := fact22 n32
  have f12 := fact51 n52; have f13 := fact43 n70; have f14 := fact48 n70; have f15 := fact24 p
  have f16 := fact8 p; have f17 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact37 h; have f3 := fact19 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact38 n23; have f7 := fact22 n32
  have f8 := fact52 n53; have f9 := fact43 n70; have f10 := fact24 p; have f11 := fact8 p
  have f12 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact2 h; have f6 := fact16 n10; have f7 := fact38 n23
  have f8 := fact53 n71; have f9 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact37 h; have f5 := fact19 h; have f6 := fact29 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact16 n10; have f10 := fact38 n23; have f11 := fact39 n23
  have f12 := fact22 n32; have f13 := fact54 n72; have f14 := fact24 p; have f15 := fact8 p
  have f16 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact22 n32; have f6 := fact55 n73; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact56 n11; have f7 := fact57 n40
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact15 h; have f5 := fact19 h; have f6 := fact20 h; have f7 := fact29 h
  have f8 := fact2 h; have f9 := fact58 h; have f10 := fact59 h; have f11 := fact60 n11
  have f12 := fact61 n41; have f13 := fact62 p; have f14 := fact63 p; have f15 := fact64 p
  have f16 := fact13 p; have f17 := fact65 p; have f18 := fact66 p; have f19 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact56 n11
  have f4 := fact68 n42; have f5 := fact7 p; have f6 := fact11 p; have f7 := fact36 p
  have f8 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact14 h; have f3 := fact18 h
  have f4 := fact15 h; have f5 := fact19 h; have f6 := fact20 h; have f7 := fact2 h
  have f8 := fact59 h; have f9 := fact60 n11; have f10 := fact69 n11; have f11 := fact70 n43
  have f12 := fact62 p; have f13 := fact63 p; have f14 := fact11 p; have f15 := fact13 p
  have f16 := fact65 p; have f17 := fact66 p; have f18 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact2 h; have f6 := fact71 n12; have f7 := fact28 n21
  have f8 := fact6 n30; have f9 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact49 h; have f2 := fact15 h; have f3 := fact50 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact32 n22; have f7 := fact6 n30
  have f8 := fact7 p; have f9 := fact10 p; have f10 := fact11 p; have f11 := fact12 p
  have f12 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact37 h; have f5 := fact29 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact4 h; have f9 := fact71 n12; have f10 := fact38 n23; have f11 := fact39 n23
  have f12 := fact6 n30; have f13 := fact8 p; have f14 := fact9 p; have f15 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact72 n20; have f7 := fact17 n31
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact15 h; have f5 := fact19 h; have f6 := fact20 h; have f7 := fact71 n12
  have f8 := fact28 n21; have f9 := fact73 n21; have f10 := fact74 n21; have f11 := fact17 n31
  have f12 := fact57 n40; have f13 := fact75 p; have f14 := fact76 p; have f15 := fact12 p
  have f16 := fact36 p; have f17 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact37 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact20 h
  have f8 := fact3 h; have f9 := fact59 h; have f10 := fact71 n12; have f11 := fact77 n12
  have f12 := fact17 n31; have f13 := fact61 n41; have f14 := fact10 p; have f15 := fact78 p
  have f16 := fact62 p; have f17 := fact63 p; have f18 := fact64 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact37 h; have f2 := fact79 h; have f3 := fact20 h
  have f4 := fact58 h; have f5 := fact28 n21; have f6 := fact17 n31; have f7 := fact68 n42
  have f8 := fact7 p; have f9 := fact80 p; have f10 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact2 h; have f6 := fact71 n12; have f7 := fact28 n21
  have f8 := fact81 n80; have f9 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n60 : Neg r 6 0) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact37 h; have f3 := fact15 h
  have f4 := fact77 n12; have f5 := fact82 n60; have f6 := fact83 n81; have f7 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n61 : Neg r 6 1) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact14 h; have f3 := fact18 h
  have f4 := fact1 h; have f5 := fact37 h; have f6 := fact15 h; have f7 := fact79 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact2 h; have f11 := fact3 h
  have f12 := fact58 h; have f13 := fact59 h; have f14 := fact84 h; have f15 := fact71 n12
  have f16 := fact77 n12; have f17 := fact28 n21; have f18 := fact17 n31; have f19 := fact70 n43
  have f20 := fact85 n61; have f21 := fact86 n61; have f22 := fact87 n81; have f23 := fact10 p
  have f24 := fact78 p; have f25 := fact62 p; have f26 := fact63 p; have f27 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact37 h; have f3 := fact19 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact17 n31; have f7 := fact70 n43
  have f8 := fact88 n62; have f9 := fact89 n62; have f10 := fact87 n81; have f11 := fact10 p
  have f12 := fact78 p; have f13 := fact62 p; have f14 := fact63 p; have f15 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n63 : Neg r 6 3) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact49 h; have f3 := fact37 h
  have f4 := fact15 h; have f5 := fact19 h; have f6 := fact50 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact71 n12; have f10 := fact77 n12; have f11 := fact17 n31
  have f12 := fact90 n63; have f13 := fact87 n81; have f14 := fact83 n81; have f15 := fact10 p
  have f16 := fact78 p; have f17 := fact62 p; have f18 := fact63 p; have f19 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact70 n43; have f6 := fact91 n82; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n43 : Neg r 4 3) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact18 h; have f1 := fact37 h; have f2 := fact19 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact71 n12; have f6 := fact77 n12; have f7 := fact70 n43
  have f8 := fact92 n83; have f9 := fact63 p; have f10 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact37 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact20 h
  have f8 := fact33 n22; have f9 := fact17 n31; have f10 := fact57 n40; have f11 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact37 h
  have f4 := fact15 h; have f5 := fact19 h; have f6 := fact20 h; have f7 := fact3 h
  have f8 := fact71 n12; have f9 := fact31 n22; have f10 := fact17 n31; have f11 := fact61 n41
  have f12 := fact10 p; have f13 := fact78 p; have f14 := fact62 p; have f15 := fact63 p
  have f16 := fact64 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact17 n31; have f7 := fact68 n42
  have f8 := fact36 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact31 n22; have f6 := fact70 n43; have f7 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact17 n31; have f6 := fact43 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact14 h; have f1 := fact15 h; have f2 := fact57 n40; have f3 := fact53 n71
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact37 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact20 h
  have f8 := fact3 h; have f9 := fact59 h; have f10 := fact71 n12; have f11 := fact77 n12
  have f12 := fact17 n31; have f13 := fact61 n41; have f14 := fact10 p; have f15 := fact78 p
  have f16 := fact62 p; have f17 := fact63 p; have f18 := fact64 p; have f19 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n42 : Neg r 4 2) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact2 h; have f6 := fact71 n12; have f7 := fact38 n23
  have f8 := fact68 n42; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact29 h
  have f4 := fact2 h; have f5 := fact71 n12; have f6 := fact38 n23; have f7 := fact17 n31
  have f8 := fact53 n71; have f9 := fact81 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact14 h; have f3 := fact18 h
  have f4 := fact1 h; have f5 := fact37 h; have f6 := fact15 h; have f7 := fact79 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact2 h; have f11 := fact3 h
  have f12 := fact59 h; have f13 := fact84 h; have f14 := fact71 n12; have f15 := fact77 n12
  have f16 := fact17 n31; have f17 := fact70 n43; have f18 := fact85 n61; have f19 := fact86 n61
  have f20 := fact53 n71; have f21 := fact87 n81; have f22 := fact10 p; have f23 := fact78 p
  have f24 := fact62 p; have f25 := fact63 p; have f26 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n72 : Neg r 7 2) : False := by
  have f0 := fact18 h; have f1 := fact37 h; have f2 := fact19 h; have f3 := fact3 h
  have f4 := fact38 n23; have f5 := fact39 n23; have f6 := fact17 n31; have f7 := fact54 n72
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact17 n31; have f7 := fact55 n73
  have f8 := fact93 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n61 : Neg r 6 1) (n73 : Neg r 7 3) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact14 h; have f3 := fact18 h
  have f4 := fact1 h; have f5 := fact37 h; have f6 := fact15 h; have f7 := fact79 h
  have f8 := fact19 h; have f9 := fact20 h; have f10 := fact2 h; have f11 := fact3 h
  have f12 := fact59 h; have f13 := fact84 h; have f14 := fact71 n12; have f15 := fact77 n12
  have f16 := fact38 n23; have f17 := fact17 n31; have f18 := fact85 n61; have f19 := fact86 n61
  have f20 := fact55 n73; have f21 := fact87 n81; have f22 := fact10 p; have f23 := fact78 p
  have f24 := fact62 p; have f25 := fact63 p; have f26 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n62 : Neg r 6 2) (n73 : Neg r 7 3) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact37 h; have f3 := fact19 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact17 n31; have f7 := fact88 n62
  have f8 := fact89 n62; have f9 := fact55 n73; have f10 := fact87 n81; have f11 := fact10 p
  have f12 := fact78 p; have f13 := fact62 p; have f14 := fact63 p; have f15 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n73 : Neg r 7 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact55 n73; have f6 := fact91 n82; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n73 : Neg r 7 3) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact18 h; have f1 := fact37 h; have f2 := fact19 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact71 n12; have f6 := fact77 n12; have f7 := fact55 n73
  have f8 := fact92 n83; have f9 := fact63 p; have f10 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact15 h; have f5 := fact19 h; have f6 := fact20 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact58 h; have f10 := fact4 h; have f11 := fact71 n12
  have f12 := fact5 n20; have f13 := fact21 n20; have f14 := fact22 n32; have f15 := fact57 n40
  have f16 := fact7 p; have f17 := fact23 p; have f18 := fact35 p; have f19 := fact24 p
  have f20 := fact8 p; have f21 := fact11 p; have f22 := fact76 p; have f23 := fact12 p
  have f24 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact29 h; have f5 := fact2 h; have f6 := fact71 n12; have f7 := fact28 n21
  have f8 := fact73 n21; have f9 := fact74 n21; have f10 := fact57 n40; have f11 := fact10 p
  have f12 := fact36 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact49 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact20 h
  have f8 := fact50 h; have f9 := fact3 h; have f10 := fact58 h; have f11 := fact32 n22
  have f12 := fact33 n22; have f13 := fact22 n32; have f14 := fact57 n40; have f15 := fact7 p
  have f16 := fact23 p; have f17 := fact35 p; have f18 := fact24 p; have f19 := fact11 p
  have f20 := fact76 p; have f21 := fact12 p; have f22 := fact36 p; have f23 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact37 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact20 h
  have f8 := fact2 h; have f9 := fact3 h; have f10 := fact40 h; have f11 := fact4 h
  have f12 := fact71 n12; have f13 := fact38 n23; have f14 := fact39 n23; have f15 := fact22 n32
  have f16 := fact57 n40; have f17 := fact41 n50; have f18 := fact42 n50; have f19 := fact43 n70
  have f20 := fact7 p; have f21 := fact34 p; have f22 := fact23 p; have f23 := fact35 p
  have f24 := fact24 p; have f25 := fact8 p; have f26 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact14 h; have f3 := fact18 h
  have f4 := fact37 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact38 n23
  have f8 := fact39 n23; have f9 := fact22 n32; have f10 := fact45 n51; have f11 := fact46 n51
  have f12 := fact47 n51; have f13 := fact48 n70
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact94 h; have f3 := fact37 h
  have f4 := fact19 h; have f5 := fact50 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact38 n23; have f9 := fact39 n23; have f10 := fact57 n40; have f11 := fact95 n52
  have f12 := fact51 n52; have f13 := fact43 n70; have f14 := fact48 n70; have f15 := fact7 p
  have f16 := fact34 p; have f17 := fact23 p; have f18 := fact35 p; have f19 := fact24 p
  have f20 := fact8 p; have f21 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact37 h; have f3 := fact19 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact38 n23; have f7 := fact22 n32
  have f8 := fact57 n40; have f9 := fact52 n53; have f10 := fact43 n70; have f11 := fact7 p
  have f12 := fact34 p; have f13 := fact23 p; have f14 := fact35 p; have f15 := fact24 p
  have f16 := fact8 p; have f17 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact96 h; have f3 := fact18 h
  have f4 := fact37 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact20 h
  have f8 := fact3 h; have f9 := fact38 n23; have f10 := fact39 n23; have f11 := fact22 n32
  have f12 := fact57 n40; have f13 := fact54 n72; have f14 := fact34 p; have f15 := fact23 p
  have f16 := fact35 p; have f17 := fact24 p; have f18 := fact8 p; have f19 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact22 n32; have f6 := fact61 n41; have f7 := fact64 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact96 h; have f3 := fact18 h
  have f4 := fact1 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact20 h
  have f8 := fact2 h; have f9 := fact5 n20; have f10 := fact22 n32; have f11 := fact68 n42
  have f12 := fact7 p; have f13 := fact8 p; have f14 := fact11 p; have f15 := fact12 p
  have f16 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact28 n21
  have f4 := fact22 n32; have f5 := fact68 n42; have f6 := fact7 p; have f7 := fact11 p
  have f8 := fact36 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact2 h; have f6 := fact32 n22; have f7 := fact68 n42
  have f8 := fact7 p; have f9 := fact12 p; have f10 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact22 n32; have f6 := fact70 n43; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact2 h; have f6 := fact71 n12; have f7 := fact26 n33
  have f8 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact29 h; have f6 := fact2 h; have f7 := fact97 n13
  have f8 := fact6 n30; have f9 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact37 h; have f5 := fact15 h; have f6 := fact79 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact58 h; have f10 := fact98 n13; have f11 := fact99 n13
  have f12 := fact17 n31; have f13 := fact10 p; have f14 := fact78 p; have f15 := fact62 p
  have f16 := fact11 p; have f17 := fact13 p; have f18 := fact66 p; have f19 := fact67 p
  have f20 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact97 n13; have f6 := fact22 n32; have f7 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact37 h
  have f4 := fact79 h; have f5 := fact19 h; have f6 := fact20 h; have f7 := fact2 h
  have f8 := fact58 h; have f9 := fact98 n13; have f10 := fact26 n33; have f11 := fact100 p
  have f12 := fact62 p; have f13 := fact11 p; have f14 := fact13 p; have f15 := fact66 p
  have f16 := fact67 p; have f17 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact101 n00; have f7 := fact102 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact15 h; have f5 := fact19 h; have f6 := fact20 h; have f7 := fact29 h
  have f8 := fact2 h; have f9 := fact3 h; have f10 := fact103 n01; have f11 := fact104 n01
  have f12 := fact102 p; have f13 := fact105 p; have f14 := fact106 p; have f15 := fact107 p
  have f16 := fact108 p; have f17 := fact109 p; have f18 := fact110 p; have f19 := fact111 p
  have f20 := fact112 p; have f21 := fact113 p; have f22 := fact114 p; have f23 := fact115 p
  have f24 := fact116 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact117 n02; have f7 := fact108 p
  have f8 := fact113 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact37 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact20 h
  have f8 := fact29 h; have f9 := fact2 h; have f10 := fact3 h; have f11 := fact58 h
  have f12 := fact118 n03; have f13 := fact119 n03; have f14 := fact120 n03; have f15 := fact121 p
  have f16 := fact106 p; have f17 := fact108 p; have f18 := fact113 p; have f19 := fact116 p
  have f20 := fact122 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact1 h
  have f4 := fact15 h; have f5 := fact19 h; have f6 := fact20 h; have f7 := fact29 h
  have f8 := fact2 h; have f9 := fact3 h; have f10 := fact101 n00; have f11 := fact123 n00
  have f12 := fact124 p; have f13 := fact125 p; have f14 := fact126 p; have f15 := fact127 p
  have f16 := fact128 p; have f17 := fact129 p; have f18 := fact130 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 2) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact103 n01; have f7 := fact126 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact96 h; have f3 := fact18 h
  have f4 := fact1 h; have f5 := fact37 h; have f6 := fact15 h; have f7 := fact19 h
  have f8 := fact20 h; have f9 := fact2 h; have f10 := fact3 h; have f11 := fact117 n02
  have f12 := fact131 n02; have f13 := fact132 n02; have f14 := fact133 p; have f15 := fact134 p
  have f16 := fact127 p; have f17 := fact128 p; have f18 := fact135 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 2) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact118 n03; have f7 := fact127 p
  have f8 := fact129 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact14 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact2 h; have f5 := fact136 h; have f6 := fact137 h; have f7 := fact138 n00
  have f8 := fact139 n00; have f9 := fact140 p; have f10 := fact141 p; have f11 := fact142 p
  have f12 := fact143 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact19 h
  have f4 := fact2 h; have f5 := fact103 n01; have f6 := fact141 p; have f7 := fact142 p
  have f8 := fact143 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact19 h
  have f4 := fact2 h; have f5 := fact117 n02; have f6 := fact142 p; have f7 := fact143 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact18 h; have f1 := fact49 h; have f2 := fact15 h; have f3 := fact19 h
  have f4 := fact120 n03; have f5 := fact140 p; have f6 := fact143 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact19 h
  have f4 := fact2 h; have f5 := fact101 n00; have f6 := fact144 p; have f7 := fact145 p
  have f8 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 4) : False := by
  have f0 := fact14 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact2 h; have f5 := fact147 h; have f6 := fact148 h; have f7 := fact149 n01
  have f8 := fact150 n01; have f9 := fact144 p; have f10 := fact151 p; have f11 := fact145 p
  have f12 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact18 h; have f1 := fact49 h; have f2 := fact15 h; have f3 := fact19 h
  have f4 := fact132 n02; have f5 := fact151 p; have f6 := fact145 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact19 h
  have f4 := fact2 h; have f5 := fact118 n03; have f6 := fact145 p; have f7 := fact146 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact101 n00; have f7 := fact123 n00
  have f8 := fact152 p; have f9 := fact153 p; have f10 := fact154 p; have f11 := fact155 p
  have f12 := fact156 p; have f13 := fact157 p; have f14 := fact158 p; have f15 := fact159 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact103 n01; have f3 := fact160 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact19 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact117 n02; have f7 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact118 n03; have f3 := fact155 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 6) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact101 n00; have f3 := fact161 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 6) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact103 n01; have f7 := fact104 n01
  have f8 := fact162 p; have f9 := fact163 p; have f10 := fact164 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 6) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact117 n02; have f3 := fact165 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact19 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact118 n03; have f7 := fact164 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact18 h; have f1 := fact1 h; have f2 := fact49 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact101 n00; have f6 := fact166 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact103 n01; have f6 := fact167 p; have f7 := fact168 p
  have f8 := fact169 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact18 h; have f1 := fact1 h; have f2 := fact49 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact117 n02; have f6 := fact166 p; have f7 := fact167 p
  have f8 := fact168 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact18 h; have f1 := fact1 h; have f2 := fact49 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact118 n03; have f6 := fact166 p; have f7 := fact167 p
  have f8 := fact169 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact101 n00; have f6 := fact170 p; have f7 := fact171 p
  have f8 := fact172 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 8) : False := by
  have f0 := fact18 h; have f1 := fact1 h; have f2 := fact49 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact103 n01; have f6 := fact173 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact18 h; have f1 := fact1 h; have f2 := fact49 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact117 n02; have f6 := fact170 p; have f7 := fact173 p
  have f8 := fact171 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact18 h; have f1 := fact1 h; have f2 := fact49 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact118 n03; have f6 := fact170 p; have f7 := fact173 p
  have f8 := fact172 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n20 : Neg r 2 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell0 h n20 n30 p
  · exact cell1 h n10 n31
  · exact cell2 h n10 n20 n32 p
  · exact cell3 h n10 n33 p

private theorem cover1 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n70 : Neg r 7 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell7 h n23 n32 n50 n70 p
  · exact cell8 h n23 n32 n51 n70 p
  · exact cell9 h n23 n32 n52 n70 p
  · exact cell10 h n23 n32 n53 n70 p

private theorem cover2 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover1 h n23 n32 n70 o5 p
  · exact cell11 h n10 n23 n71 p
  · exact cell12 h n10 n23 n32 n72 p
  · exact cell13 h n32 n73

private theorem cover3 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell6 h n23 n30 p
  · exact cell1 h n10 n31
  · exact cover2 h n10 n23 n32 o5 o7 p
  · exact cell3 h n10 n33 p

private theorem cover4 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (o2 : Outside r 2) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover0 h n10 n20 o3 p
  · exact cell4 h n10 n21 p
  · exact cell5 h n10 n22 p
  · exact cover3 h n10 n23 o3 o5 o7 p

private theorem cover5 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell14 h n11 n40
  · exact cell15 h n11 n41 p
  · exact cell16 h n11 n42 p
  · exact cell17 h n11 n43 p

private theorem cover6 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell0 h n20 n30 p
  · exact cell18 h n12 n21 n30 p
  · exact cell19 h n22 n30 p
  · exact cell20 h n12 n23 n30 p

private theorem cover7 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell26 h n12 n60 n81 p
  · exact cell27 h n12 n21 n31 n43 n61 n81 p
  · exact cell28 h n31 n43 n62 n81 p
  · exact cell29 h n12 n31 n63 n81 p

private theorem cover8 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell25 h n12 n21 n80 p
  · exact cover7 h n12 n21 n31 n43 n81 o6 p
  · exact cell30 h n43 n82
  · exact cell31 h n12 n43 n83 p

private theorem cover9 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell22 h n12 n21 n31 n40 p
  · exact cell23 h n12 n31 n41 p
  · exact cell24 h n21 n31 n42 p
  · exact cover8 h n12 n21 n31 n43 o6 o8 p

private theorem cover10 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell32 h n22 n31 n40 p
  · exact cell33 h n12 n22 n31 n41 p
  · exact cell34 h n31 n42 p
  · exact cell35 h n22 n43 p

private theorem cover11 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n71 : Neg r 7 1) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell26 h n12 n60 n81 p
  · exact cell41 h n12 n31 n43 n61 n71 n81 p
  · exact cell28 h n31 n43 n62 n81 p
  · exact cell29 h n12 n31 n63 n81 p

private theorem cover12 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n71 : Neg r 7 1) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell40 h n12 n23 n31 n71 n80
  · exact cover11 h n12 n31 n43 n71 n81 o6 p
  · exact cell30 h n43 n82
  · exact cell31 h n12 n43 n83 p

private theorem cover13 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell37 h n40 n71
  · exact cell38 h n12 n31 n41 p
  · exact cell39 h n12 n23 n42
  · exact cover12 h n12 n23 n31 n43 n71 o6 o8 p

private theorem cover14 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell26 h n12 n60 n81 p
  · exact cell44 h n12 n23 n31 n61 n73 n81 p
  · exact cell45 h n31 n62 n73 n81 p
  · exact cell29 h n12 n31 n63 n81 p

private theorem cover15 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell43 h n31 n73 n80
  · exact cover14 h n12 n23 n31 n73 n81 o6 p
  · exact cell46 h n73 n82
  · exact cell47 h n12 n73 n83 p

private theorem cover16 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell36 h n31 n70
  · exact cover13 h n12 n23 n31 n71 o4 o6 o8 p
  · exact cell42 h n23 n31 n72
  · exact cover15 h n12 n23 n31 n73 o6 o8 p

private theorem cover17 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell21 h n20 n31
  · exact cover9 h n12 n21 n31 o4 o6 o8 p
  · exact cover10 h n12 n22 n31 o4 p
  · exact cover16 h n12 n23 n31 o4 o6 o7 o8 p

private theorem cover18 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell51 h n12 n23 n32 n40 n50 n70 p
  · exact cell52 h n23 n32 n51 n70
  · exact cell53 h n23 n40 n52 n70 p
  · exact cell54 h n23 n32 n40 n53 n70 p

private theorem cover19 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover18 h n12 n23 n32 n40 n70 o5 p
  · exact cell37 h n40 n71
  · exact cell55 h n23 n32 n40 n72 p
  · exact cell13 h n32 n73

private theorem cover20 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (o2 : Outside r 2) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell48 h n12 n20 n32 n40 p
  · exact cell49 h n12 n21 n40 p
  · exact cell50 h n22 n32 n40 p
  · exact cover19 h n12 n23 n32 n40 o5 o7 p

private theorem cover21 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell57 h n20 n32 n42 p
  · exact cell58 h n21 n32 n42 p
  · exact cell59 h n22 n42 p
  · exact cell39 h n12 n23 n42

private theorem cover22 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover20 h n12 n32 n40 o2 o5 o7 p
  · exact cell56 h n32 n41 p
  · exact cover21 h n12 n32 n42 o2 p
  · exact cell60 h n32 n43

private theorem cover23 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover6 h n12 n30 o2 p
  · exact cover17 h n12 n31 o2 o4 o6 o7 o8 p
  · exact cover22 h n12 n32 o2 o4 o5 o7 p
  · exact cell61 h n12 n33 p

private theorem cover24 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell62 h n13 n30 p
  · exact cell63 h n13 n31 p
  · exact cell64 h n13 n32 p
  · exact cell65 h n13 n33 p

private theorem cover25 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover4 h n10 o2 o3 o5 o7 p
  · exact cover5 h n11 o4 p
  · exact cover23 h n12 o2 o3 o4 o5 o6 o7 o8 p
  · exact cover24 h n13 o3 p

private theorem cover26 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell66 h n00 p
  · exact cell67 h n01 p
  · exact cell68 h n02 p
  · exact cell69 h n03 p

private theorem cover27 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 2) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell70 h n00 p
  · exact cell71 h n01 p
  · exact cell72 h n02 p
  · exact cell73 h n03 p

private theorem cover28 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell74 h n00 p
  · exact cell75 h n01 p
  · exact cell76 h n02 p
  · exact cell77 h n03 p

private theorem cover29 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 4) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell78 h n00 p
  · exact cell79 h n01 p
  · exact cell80 h n02 p
  · exact cell81 h n03 p

private theorem cover30 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell82 h n00 p
  · exact cell83 h n01 p
  · exact cell84 h n02 p
  · exact cell85 h n03 p

private theorem cover31 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 6) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell86 h n00 p
  · exact cell87 h n01 p
  · exact cell88 h n02 p
  · exact cell89 h n03 p

private theorem cover32 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell90 h n00 p
  · exact cell91 h n01 p
  · exact cell92 h n02 p
  · exact cell93 h n03 p

private theorem cover33 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell94 h n00 p
  · exact cell95 h n01 p
  · exact cell96 h n02 p
  · exact cell97 h n03 p

private theorem valid {r : Register} (h : Regular r false 2) (i : Fin 9) (j : Fin 4) :
    ((Piece r i.val).line r true 2 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,corrected,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r true 2) :
    (Piece r 1).contains r true 2 ∨ (Piece r 2).contains r true 2 ∨ (Piece r 3).contains r true 2 ∨ (Piece r 4).contains r true 2 ∨ (Piece r 5).contains r true 2 ∨ (Piece r 6).contains r true 2 ∨ (Piece r 7).contains r true 2 ∨ (Piece r 8).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r true 2 (valid h.regular 0) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover25 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r true 2 (valid h.regular 1) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover26 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r true 2 (valid h.regular 2) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 0 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r true 2 (valid h.regular 3) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover28 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r true 2 (valid h.regular 4) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover29 h (outside 0 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r true 2 (valid h.regular 5) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover30 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r true 2 (valid h.regular 6) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover31 h (outside 0 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r true 2 (valid h.regular 7) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover32 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r true 2 (valid h.regular 8) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover33 h (outside 0 (by tauto)) p

/-- At an admissible register the target and the union of the eight pieces contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 2) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 9, (corrected r false 1 false i.val).lattice r 1 true 2) :
    ((corrected r false 1 false 0).contains r true 2) ↔ ∃ i : Fin 8, (corrected r false 1 false (i.val+1)).contains r true 2 := by
  let h : Hyp r := ⟨regular,multiple,lattice⟩
  constructor
  · intro p
    have hit := inclusion0 h p
    rcases hit with h | h | h | h | h | h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
    · exact ⟨6,h⟩
    · exact ⟨7,h⟩
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact inclusion1 h hi
    · exact inclusion2 h hi
    · exact inclusion3 h hi
    · exact inclusion4 h hi
    · exact inclusion5 h hi
    · exact inclusion6 h hi
    · exact inclusion7 h hi
    · exact inclusion8 h hi

end FLatticePaper.Tiles.CorrectedRegisterShortTwoReverseHighOdd
