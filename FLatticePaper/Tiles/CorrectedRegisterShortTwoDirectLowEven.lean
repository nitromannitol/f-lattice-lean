import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The ordinary corrected diagram, with prefix letter 2, previous sign -1,
sector 0, and even physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterShortTwoDirectLowEven

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r false (-1) false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r false 0 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r false 0 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r false 0
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 9, (Piece r i.val).lattice r (-1) false 0

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 9) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,corrected,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Hyp r) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact2 {r : Register} (b0 : Hyp r) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact3 {r : Register} (b0 : Hyp r) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact4 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact5 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact6 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact7 {r : Register} (b0 : Hyp r) :
    0 < r.Y + 1 + (r.d - r.n) ∨ r.Y + 1 + (r.d - r.n) < 0 ∨ r.X - (r.M + r.T) + r.d ≤ -r.M ∨ 0 ≤ r.X - (r.M + r.T) + r.d := by
  normalize_fact gap b0 2 0 0 (-1) 0

private theorem fact8 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) < r.M + r.T - r.X := by
  normalize_fact b0 4

private theorem fact9 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 0 ∨ r.d < r.M + r.T - r.X := by
  normalize_fact b0 5

private theorem fact10 {r : Register} (b0 : Neg r 3 0) :
    r.Y + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + (r.d - r.n) ∨ 3 * (r.M + (r.S + r.T) + (r.S + r.T)) ≤ 2 * (r.X + r.S + r.d) := by
  normalize_fact b0 0 2

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + (r.d - r.n) ∨ r.M + (r.S + r.T) + (r.S + r.T) ≤ r.X + r.S + r.d := by
  normalize_fact b0 0 3

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + (r.d - r.n) ∨ -(2 * (r.X + r.S + r.d)) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 0 4

private theorem fact14 {r : Register} (b0 : Pos r 0) :
    r.X + r.S ≤ r.M + (r.S + r.T) + (r.S + r.T) + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact15 {r : Register} (b0 : Hyp r) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact16 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact17 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1 + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact18 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact19 {r : Register} (b0 : Neg r 2 2) :
    r.X ≤ 4 + (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact20 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d < r.M - r.X + r.T := by
  normalize_fact b0 4

private theorem fact21 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact22 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact23 {r : Register} (b0 : Neg r 5 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M < 1 ∨ 2 * r.T < -r.Y := by
  normalize_fact b0 6

private theorem fact25 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact26 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) < 1 ∨ 2 * (r.S + r.T) + r.Y < -1 := by
  normalize_fact b0 6

private theorem fact27 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + -r.n) < 1 ∨ 2 * r.T < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact28 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact29 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact30 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact31 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (r.M + r.T) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 1 + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact32 {r : Register} (b0 : Pos r 0) :
    r.X + r.S < r.M + (r.S + r.T) + (r.S + r.T) + r.n ∨ r.Y + (r.d + r.n) + 2 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact33 {r : Register} (b0 : Hyp r) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact34 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ r.d + r.X < -r.S := by
  normalize_fact b0 5

private theorem fact36 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y + 2 * r.n := by
  normalize_fact b0 0

private theorem fact37 {r : Register} (b0 : Pos r 0) :
    -2 < r.X + r.S ∨ 2 * (r.M + 2 * (r.S + r.T)) ≤ r.Y := by
  normalize_fact b0 2 3

private theorem fact38 {r : Register} (b0 : Pos r 0) :
    -1 < r.X + r.S ∨ r.M + 2 * (r.S + r.T) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact39 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Hyp r) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact gap b0 6 1 0 0 0

private theorem fact42 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) < r.Y - r.M + 2 * r.n ∨ 0 < r.X + r.S + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact43 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M + 2 * r.n) < 1 ∨ r.S + r.T < r.X + r.S + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact44 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n := by
  normalize_fact b0 0

private theorem fact45 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 4 + (r.M + 2 * (r.S + r.T)) ∨ 4 * (r.M + (r.S + r.T) + (r.S + r.T)) ≤ 2 * (-1 + (r.n + r.d + (-r.S + -r.X))) := by
  normalize_fact b0 1 1

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 3 + (r.M + 2 * (r.S + r.T)) ∨ 3 * (r.M + (r.S + r.T) + (r.S + r.T)) ≤ 2 * (-1 + (r.n + r.d + (-r.S + -r.X))) := by
  normalize_fact b0 1 2

private theorem fact47 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 2 + (r.M + 2 * (r.S + r.T)) ∨ 1 + (r.M + (r.S + r.T) + (r.S + r.T)) ≤ r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 1 3

private theorem fact48 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 1 + (r.M + 2 * (r.S + r.T)) ∨ -(2 * (-1 + (r.n + r.d + (-r.S + -r.X)))) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 1 4

private theorem fact49 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < r.M + 2 * (r.S + r.T) ∨ 1 ≤ r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 1 5

private theorem fact50 {r : Register} (b0 : Pos r 0) :
    1 < r.M + 2 * (r.S + r.T) - (r.Y + 2 * r.n) ∨ -(2 * (-1 + (r.n + r.d + (-r.S + -r.X)))) ≤ r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 1 6

private theorem fact51 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact52 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M + 2 * r.n) < 2 ∨ 2 * (r.S + r.T) < r.X + r.S + (-r.d + -r.n) + 1 := by
  normalize_fact b0 7

private theorem fact53 {r : Register} (b0 : Neg r 4 2) :
    r.X < r.M + -1 + (r.T + r.T) - r.M := by
  normalize_fact b0 0

private theorem fact54 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Hyp r) :
    0 < r.X + r.S ∨ r.X + r.S < 0 ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 3 2 0 0 0

private theorem fact56 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S < 0 ∨ r.Y < r.M := by
  normalize_fact b0 5

private theorem fact57 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S < 1 ∨ 2 * (r.S + r.T) < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact58 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y + 1 + 2 * r.n) < 1 ∨ r.S + r.T < r.X - (r.M + r.T) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact60 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T ≤ 4 + (r.X + r.S + -r.n) := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n ∨ 0 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact63 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact64 {r : Register} (b0 : Neg r 6 2) :
    r.X < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M ∨ r.Y < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T := by
  normalize_fact b0 5

private theorem fact65 {r : Register} (b0 : Neg r 6 3) :
    r.T ≤ 4 + (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) := by
  normalize_fact b0 0

private theorem fact66 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact67 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact69 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 0 ∨ r.d < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X := by
  normalize_fact b0 5

private theorem fact70 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - (-2 + r.M + 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact71 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S - (r.Y - (-2 + r.M + 1) + 2 * r.n) < 1 ∨ r.M - r.T < r.n + r.d + (r.T - r.X) := by
  normalize_fact b0 6

private theorem fact72 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n) < 1 ∨ r.T < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact73 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) < 1 ∨ 2 * r.T < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y := by
  normalize_fact b0 6

private theorem fact74 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact75 {r : Register} (b0 : Neg r 8 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Neg r 8 3) :
    r.M - r.T + r.n < r.X - r.T := by
  normalize_fact b0 0

private theorem fact77 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact78 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - (-2 + 2 * r.T) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (-2 + 2 * r.T) + 2 * r.n) < 1 ∨ r.M - r.T < r.n + r.d + (r.T + r.T + -1 - r.X) := by
  normalize_fact b0 6

private theorem fact81 {r : Register} (b0 : Neg r 7 2) :
    r.X + 1 < r.T + r.T := by
  normalize_fact b0 0

private theorem fact82 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) < 1 ∨ r.M - r.T < r.X - r.T + r.d := by
  normalize_fact b0 6

private theorem fact83 {r : Register} (b0 : Neg r 2 2) :
    r.X < r.M + r.T ∨ r.Y < -1 := by
  normalize_fact b0 5

private theorem fact84 {r : Register} (b0 : Neg r 7 3) :
    r.M - r.T + r.n < r.X - (r.T + r.T + -1) := by
  normalize_fact b0 0

private theorem fact85 {r : Register} (b0 : Hyp r) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M < r.S ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 4 3 0 0 0

private theorem fact86 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (r.M + r.T) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + 1 + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact87 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact88 {r : Register} (b0 : Neg r 3 2) :
    r.X + r.S < 0 := by
  normalize_fact b0 0

private theorem fact89 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 1 ∨ r.d + (r.S + r.T) < r.M + r.T - r.X := by
  normalize_fact b0 6

private theorem fact90 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X + r.S + -r.n - r.M := by
  normalize_fact b0 0

private theorem fact91 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + (r.d - r.n) ∨ 4 * (r.M + (r.S + r.T) + (r.S + r.T)) ≤ 2 * (r.X + r.S + r.d) := by
  normalize_fact b0 0 1

private theorem fact92 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.X := by
  normalize_fact b0 5

private theorem fact93 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y + 2 * r.n) < 1 ∨ r.T < r.X - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact94 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 ∨ 2 * (r.M - r.T) < r.X - (r.T + r.T + -1) + r.d := by
  normalize_fact b0 7

private theorem fact95 {r : Register} (b0 : Neg r 5 2) :
    r.X < r.M ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact96 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact97 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ 0 < r.n + r.d + (r.T + r.T + -1 - r.X) := by
  normalize_fact b0 5

private theorem fact98 {r : Register} (b0 : Pos r 0) :
    r.X + r.S < 2 + (r.M + (r.S + r.T) + (r.S + r.T)) + r.n ∨ r.Y + (r.d + r.n) + 2 ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact99 {r : Register} (b0 : Pos r 0) :
    r.X + r.S < 1 + (r.M + (r.S + r.T) + (r.S + r.T)) + r.n ∨ r.Y + (r.d + r.n) + 2 + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact100 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact102 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact103 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) < r.Y + 2 * r.n ∨ 2 * (-1 + (r.n + r.d + (-r.S + -r.X))) < 0 := by
  normalize_fact b0 5

private theorem fact104 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 2 * r.n) < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < -(2 * (-1 + (r.n + r.d + (-r.S + -r.X)))) := by
  normalize_fact b0 6

private theorem fact105 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M + 2 * r.n < 1 + 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact106 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M + 2 * r.n < 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact107 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact108 {r : Register} (b0 : Pos r 1) :
    1 < r.S + r.T - (r.X + r.S + -r.n) ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 3 6

private theorem fact109 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S ≤ 4 := by
  normalize_fact b0 0

private theorem fact110 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S < 0 ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact111 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact112 {r : Register} (b0 : Pos r 1) :
    -1 < r.X + r.S ∨ 2 * (r.S + r.T) + r.M ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact113 {r : Register} (b0 : Pos r 1) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact114 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) ≤ 4 + (r.X + r.S + -r.n) := by
  normalize_fact b0 0

private theorem fact115 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < -2 ∨ r.X + r.S + r.d < r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 3

private theorem fact116 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < -1 ∨ -r.T + -r.S + (-r.T + -r.S + -r.M) < -(2 * (r.X + r.S + r.d)) := by
  normalize_fact b0 4

private theorem fact117 {r : Register} (b0 : Pos r 2) :
    -2 < r.Y + 1 + (r.d - r.n) ∨ r.M + r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact118 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y + 1 + (r.d - r.n) ∨ -r.d + (r.M + r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact119 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact120 {r : Register} (b0 : Pos r 2) :
    r.M + r.T < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) ≤ r.Y + 1 := by
  normalize_fact b0 2 2

private theorem fact121 {r : Register} (b0 : Pos r 2) :
    r.M + r.T < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) ≤ r.Y + 1 := by
  normalize_fact b0 2 3

private theorem fact122 {r : Register} (b0 : Pos r 2) :
    r.M + r.T < 1 + r.X ∨ 2 * (r.S + r.T) ≤ r.Y + 1 := by
  normalize_fact b0 2 4

private theorem fact123 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M + r.T) := by
  normalize_fact b0 3 0

private theorem fact124 {r : Register} (b0 : Pos r 2) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact125 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) - (r.X + r.S + -r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact126 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 + 2 * r.n < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact127 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) < r.S + r.T + r.n ∨ r.Y + 1 + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact128 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 0 ∨ 2 * (r.X + r.S + r.d) < 0 := by
  normalize_fact b0 5

private theorem fact129 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact130 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact131 {r : Register} (b0 : Pos r 3) :
    r.Y + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact132 {r : Register} (b0 : Pos r 3) :
    r.X + r.S ≤ r.S + r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact133 {r : Register} (b0 : Hyp r) :
    0 < r.X + r.S ∨ r.X + r.S < 0 ∨ r.Y ≤ -r.M ∨ 0 ≤ r.Y := by
  normalize_fact gap b0 3 2 0 (-1) 0

private theorem fact134 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S < 1 ∨ r.M + 2 * (r.S + r.T) < -r.Y := by
  normalize_fact b0 6

private theorem fact135 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact136 {r : Register} (b0 : Pos r 4) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact137 {r : Register} (b0 : Pos r 4) :
    r.X ≤ r.S + r.M + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact138 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 2 * r.n) < 2 ∨ 2 * (r.M + (r.S + r.T) + (r.S + r.T)) < -(2 * (-1 + (r.n + r.d + (-r.S + -r.X)))) := by
  normalize_fact b0 7

private theorem fact139 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact140 {r : Register} (b0 : Hyp r) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M < r.S ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ r.M ∨ 2 * r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 4 3 0 1 0

private theorem fact141 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) - (r.X + r.S + -r.n) < 2 ∨ 2 * (r.M + 2 * (r.S + r.T)) < r.Y + (r.d + r.n) + 2 := by
  normalize_fact b0 7

private theorem fact142 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact143 {r : Register} (b0 : Pos r 5) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact144 {r : Register} (b0 : Pos r 5) :
    r.M < r.X ∨ 0 ≤ r.Y := by
  normalize_fact b0 2 5

private theorem fact145 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact146 {r : Register} (b0 : Pos r 5) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact147 {r : Register} (b0 : Pos r 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact148 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact149 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact150 {r : Register} (b0 : Pos r 6) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact151 {r : Register} (b0 : Pos r 6) :
    1 < r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact152 {r : Register} (b0 : Pos r 6) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact153 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact154 {r : Register} (b0 : Pos r 7) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact155 {r : Register} (b0 : Pos r 7) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact156 {r : Register} (b0 : Pos r 7) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact157 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact158 {r : Register} (b0 : Pos r 8) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact159 {r : Register} (b0 : Pos r 8) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact160 {r : Register} (b0 : Pos r 8) :
    r.Y - (-2 + r.M + 1) + 2 * r.n ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem cell0 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 n20
  have f9 := fact9 n20; have f10 := fact10 n30; have f11 := fact11 p; have f12 := fact12 p
  have f13 := fact13 p; have f14 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact15 h; have f1 := fact1 h; have f2 := fact16 h; have f3 := fact4 h
  have f4 := fact6 h; have f5 := fact17 n21; have f6 := fact10 n30; have f7 := fact18 p
  have f8 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact19 n22
  have f9 := fact10 n30; have f10 := fact20 n50; have f11 := fact12 p; have f12 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact10 n30; have f6 := fact21 n51; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact22 h; have f7 := fact7 h; have f8 := fact10 n30
  have f9 := fact23 n52; have f10 := fact24 n52; have f11 := fact12 p; have f12 := fact13 p
  have f13 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact19 n22; have f9 := fact26 n22; have f10 := fact10 n30; have f11 := fact27 n53
  have f12 := fact12 p; have f13 := fact28 p; have f14 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact25 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact29 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact30 h; have f11 := fact31 n23
  have f12 := fact10 n30; have f13 := fact11 p; have f14 := fact28 p; have f15 := fact18 p
  have f16 := fact14 p; have f17 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact33 h
  have f4 := fact16 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact34 n10; have f10 := fact35 n10; have f11 := fact36 n31
  have f12 := fact28 p; have f13 := fact37 p; have f14 := fact38 p; have f15 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact22 h; have f3 := fact39 n11
  have f4 := fact40 n40; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact41 h; have f7 := fact42 n11; have f8 := fact43 n11
  have f9 := fact36 n31; have f10 := fact44 n41; have f11 := fact28 p; have f12 := fact45 p
  have f13 := fact46 p; have f14 := fact47 p; have f15 := fact48 p; have f16 := fact49 p
  have f17 := fact50 p; have f18 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact51 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact25 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact41 h; have f11 := fact42 n11
  have f12 := fact43 n11; have f13 := fact52 n11; have f14 := fact36 n31; have f15 := fact53 n42
  have f16 := fact47 p; have f17 := fact48 p; have f18 := fact49 p; have f19 := fact18 p
  have f20 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact51 h; have f1 := fact22 h; have f2 := fact36 n31; have f3 := fact54 n43
  have f4 := fact32 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact55 h; have f9 := fact56 n12; have f10 := fact57 n12; have f11 := fact36 n31
  have f12 := fact28 p; have f13 := fact45 p; have f14 := fact46 p; have f15 := fact47 p
  have f16 := fact48 p; have f17 := fact18 p; have f18 := fact38 p; have f19 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact22 h; have f3 := fact58 n20
  have f4 := fact36 n31; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact51 h; have f1 := fact0 h; have f2 := fact33 h; have f3 := fact16 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact22 h; have f7 := fact59 n21
  have f8 := fact36 n31; have f9 := fact40 n40; have f10 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact44 n41; have f6 := fact60 n60; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact29 h; have f5 := fact6 h; have f6 := fact41 h; have f7 := fact61 n13
  have f8 := fact44 n41; have f9 := fact62 n61; have f10 := fact49 p; have f11 := fact50 p
  have f12 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact29 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact61 n13; have f10 := fact63 n13; have f11 := fact17 n21
  have f12 := fact36 n31; have f13 := fact44 n41; have f14 := fact64 n62; have f15 := fact49 p
  have f16 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact22 h; have f6 := fact41 h; have f7 := fact17 n21; have f8 := fact36 n31
  have f9 := fact44 n41; have f10 := fact65 n63; have f11 := fact66 n63; have f12 := fact28 p
  have f13 := fact45 p; have f14 := fact46 p; have f15 := fact47 p; have f16 := fact48 p
  have f17 := fact49 p; have f18 := fact50 p; have f19 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact15 h; have f1 := fact16 h; have f2 := fact4 h; have f3 := fact6 h
  have f4 := fact61 n13; have f5 := fact17 n21; have f6 := fact36 n31; have f7 := fact53 n42
  have f8 := fact67 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact51 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact25 h; have f5 := fact16 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact68 n13; have f9 := fact53 n42; have f10 := fact60 n60; have f11 := fact69 n60
  have f12 := fact70 n81; have f13 := fact71 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact51 h; have f1 := fact15 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact25 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact22 h; have f10 := fact41 h; have f11 := fact61 n13
  have f12 := fact53 n42; have f13 := fact62 n61; have f14 := fact72 n61; have f15 := fact49 p
  have f16 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact22 h; have f9 := fact61 n13; have f10 := fact63 n13; have f11 := fact17 n21
  have f12 := fact36 n31; have f13 := fact53 n42; have f14 := fact73 n62; have f15 := fact70 n81
  have f16 := fact71 n81; have f17 := fact49 p; have f18 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact17 n21; have f7 := fact36 n31
  have f8 := fact53 n42; have f9 := fact65 n63; have f10 := fact74 n63; have f11 := fact66 n63
  have f12 := fact28 p; have f13 := fact45 p; have f14 := fact46 p; have f15 := fact47 p
  have f16 := fact48 p; have f17 := fact49 p; have f18 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n21 : Neg r 2 1) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact4 h; have f5 := fact29 h; have f6 := fact6 h; have f7 := fact61 n13
  have f8 := fact68 n13; have f9 := fact63 n13; have f10 := fact17 n21; have f11 := fact75 n82
  have f12 := fact49 p; have f13 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact53 n42; have f6 := fact76 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact5 h; have f2 := fact54 n43; have f3 := fact77 p
  have f4 := fact32 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact36 n31; have f6 := fact78 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n40 : Neg r 4 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact16 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact68 n13; have f7 := fact40 n40
  have f8 := fact79 n71; have f9 := fact80 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact6 h; have f2 := fact22 h; have f3 := fact41 h
  have f4 := fact61 n13; have f5 := fact44 n41; have f6 := fact62 n61; have f7 := fact49 p
  have f8 := fact50 p; have f9 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact22 h
  have f8 := fact61 n13; have f9 := fact63 n13; have f10 := fact36 n31; have f11 := fact44 n41
  have f12 := fact64 n62; have f13 := fact79 n71; have f14 := fact49 p; have f15 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact22 h; have f6 := fact41 h; have f7 := fact19 n22; have f8 := fact36 n31
  have f9 := fact44 n41; have f10 := fact65 n63; have f11 := fact66 n63; have f12 := fact79 n71
  have f13 := fact28 p; have f14 := fact45 p; have f15 := fact46 p; have f16 := fact47 p
  have f17 := fact48 p; have f18 := fact49 p; have f19 := fact50 p; have f20 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact15 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact29 h
  have f4 := fact6 h; have f5 := fact61 n13; have f6 := fact19 n22; have f7 := fact36 n31
  have f8 := fact79 n71; have f9 := fact67 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact33 h
  have f4 := fact16 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact68 n13; have f9 := fact53 n42; have f10 := fact60 n60; have f11 := fact69 n60
  have f12 := fact70 n81; have f13 := fact71 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact33 h; have f2 := fact2 h; have f3 := fact16 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact22 h; have f7 := fact41 h
  have f8 := fact61 n13; have f9 := fact19 n22; have f10 := fact53 n42; have f11 := fact62 n61
  have f12 := fact72 n61; have f13 := fact49 p; have f14 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact22 h; have f9 := fact61 n13; have f10 := fact63 n13; have f11 := fact36 n31
  have f12 := fact53 n42; have f13 := fact73 n62; have f14 := fact79 n71; have f15 := fact70 n81
  have f16 := fact71 n81; have f17 := fact49 p; have f18 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact36 n31; have f7 := fact53 n42
  have f8 := fact65 n63; have f9 := fact74 n63; have f10 := fact66 n63; have f11 := fact28 p
  have f12 := fact45 p; have f13 := fact49 p; have f14 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact25 h; have f2 := fact6 h; have f3 := fact22 h
  have f4 := fact61 n13; have f5 := fact63 n13; have f6 := fact36 n31; have f7 := fact79 n71
  have f8 := fact75 n82; have f9 := fact49 p; have f10 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n43 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact61 n13; have f7 := fact19 n22; have f8 := fact54 n43
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact16 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact36 n31; have f6 := fact81 n72; have f7 := fact67 n80
  have f8 := fact82 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n60 : Neg r 6 0) (n72 : Neg r 7 2) (n81 : Neg r 8 1) : False := by
  have f0 := fact51 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact25 h; have f5 := fact16 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact68 n13; have f9 := fact60 n60; have f10 := fact69 n60; have f11 := fact81 n72
  have f12 := fact70 n81; have f13 := fact71 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n61 : Neg r 6 1) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact51 h; have f1 := fact1 h; have f2 := fact33 h; have f3 := fact2 h
  have f4 := fact25 h; have f5 := fact16 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact22 h; have f9 := fact41 h; have f10 := fact61 n13; have f11 := fact19 n22
  have f12 := fact62 n61; have f13 := fact72 n61; have f14 := fact81 n72; have f15 := fact49 p
  have f16 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n62 : Neg r 6 2) (n72 : Neg r 7 2) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact22 h; have f9 := fact61 n13; have f10 := fact63 n13; have f11 := fact19 n22
  have f12 := fact36 n31; have f13 := fact73 n62; have f14 := fact81 n72; have f15 := fact70 n81
  have f16 := fact71 n81; have f17 := fact49 p; have f18 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n63 : Neg r 6 3) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact19 n22; have f7 := fact36 n31
  have f8 := fact65 n63; have f9 := fact74 n63; have f10 := fact66 n63; have f11 := fact81 n72
  have f12 := fact28 p; have f13 := fact45 p; have f14 := fact48 p; have f15 := fact49 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact4 h; have f5 := fact29 h; have f6 := fact6 h; have f7 := fact61 n13
  have f8 := fact63 n13; have f9 := fact19 n22; have f10 := fact36 n31; have f11 := fact75 n82
  have f12 := fact49 p; have f13 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact81 n72; have f6 := fact76 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n73 : Neg r 7 3) : False := by
  have f0 := fact25 h; have f1 := fact22 h; have f2 := fact19 n22; have f3 := fact83 n22
  have f4 := fact36 n31; have f5 := fact84 n73; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact51 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact22 h; have f6 := fact85 h; have f7 := fact31 n23
  have f8 := fact86 n23; have f9 := fact36 n31; have f10 := fact40 n40; have f11 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact30 h; have f7 := fact61 n13; have f8 := fact87 n23
  have f9 := fact36 n31; have f10 := fact44 n41; have f11 := fact77 p; have f12 := fact28 p
  have f13 := fact45 p; have f14 := fact46 p; have f15 := fact47 p; have f16 := fact48 p
  have f17 := fact49 p; have f18 := fact50 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n42 : Neg r 4 2) : False := by
  have f0 := fact25 h; have f1 := fact6 h; have f2 := fact22 h; have f3 := fact87 n23
  have f4 := fact53 n42; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact4 h; have f5 := fact29 h; have f6 := fact6 h; have f7 := fact88 n32
  have f8 := fact48 p; have f9 := fact18 p; have f10 := fact38 p; have f11 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact51 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact25 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact7 h; have f11 := fact8 n20
  have f12 := fact9 n20; have f13 := fact89 n20; have f14 := fact90 n33; have f15 := fact40 n40
  have f16 := fact78 n70; have f17 := fact91 p; have f18 := fact11 p; have f19 := fact12 p
  have f20 := fact18 p; have f21 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact15 h; have f1 := fact16 h; have f2 := fact4 h; have f3 := fact6 h
  have f4 := fact17 n21; have f5 := fact90 n33; have f6 := fact40 n40; have f7 := fact78 n70
  have f8 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact51 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact25 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact29 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact30 h; have f11 := fact7 h
  have f12 := fact19 n22; have f13 := fact90 n33; have f14 := fact20 n50; have f15 := fact92 n50
  have f16 := fact12 p; have f17 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n51 : Neg r 5 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact51 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact25 h; have f5 := fact16 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact19 n22; have f9 := fact83 n22; have f10 := fact21 n51; have f11 := fact93 n51
  have f12 := fact78 n70; have f13 := fact94 n70
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact90 n33; have f7 := fact40 n40
  have f8 := fact23 n52; have f9 := fact95 n52; have f10 := fact24 n52; have f11 := fact77 p
  have f12 := fact91 p; have f13 := fact11 p; have f14 := fact12 p; have f15 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact29 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact30 h
  have f9 := fact19 n22; have f10 := fact26 n22; have f11 := fact90 n33; have f12 := fact40 n40
  have f13 := fact96 n53; have f14 := fact94 n70; have f15 := fact12 p; have f16 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact31 n23; have f9 := fact90 n33; have f10 := fact40 n40; have f11 := fact78 n70
  have f12 := fact91 p; have f13 := fact11 p; have f14 := fact14 p; have f15 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact16 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact90 n33; have f6 := fact40 n40; have f7 := fact79 n71
  have f8 := fact97 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact90 n33; have f6 := fact81 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact51 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact25 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact8 n20; have f9 := fact9 n20; have f10 := fact84 n73; have f11 := fact11 p
  have f12 := fact12 p; have f13 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact51 h; have f1 := fact0 h; have f2 := fact33 h; have f3 := fact16 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact22 h
  have f8 := fact17 n21; have f9 := fact59 n21; have f10 := fact90 n33; have f11 := fact40 n40
  have f12 := fact84 n73; have f13 := fact77 p; have f14 := fact98 p; have f15 := fact99 p
  have f16 := fact32 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact4 h; have f5 := fact29 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact30 h; have f9 := fact19 n22; have f10 := fact83 n22; have f11 := fact26 n22
  have f12 := fact90 n33; have f13 := fact84 n73; have f14 := fact12 p; have f15 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact85 h; have f9 := fact31 n23; have f10 := fact86 n23; have f11 := fact90 n33
  have f12 := fact40 n40; have f13 := fact84 n73; have f14 := fact11 p; have f15 := fact28 p
  have f16 := fact14 p; have f17 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact90 n33; have f6 := fact44 n41; have f7 := fact50 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact90 n33; have f6 := fact53 n42; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact54 n43; have f8 := fact11 p
  have f9 := fact14 p; have f10 := fact32 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact100 n00; have f7 := fact101 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact51 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact25 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact22 h; have f11 := fact102 n01
  have f12 := fact103 n01; have f13 := fact104 n01; have f14 := fact105 p; have f15 := fact106 p
  have f16 := fact107 p; have f17 := fact108 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact29 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact109 n02; have f10 := fact110 n02; have f11 := fact111 p
  have f12 := fact105 p; have f13 := fact107 p; have f14 := fact112 p; have f15 := fact113 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact114 n03; have f7 := fact107 p; have f8 := fact113 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 2) : False := by
  have f0 := fact51 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact25 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact29 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact22 h; have f11 := fact100 n00
  have f12 := fact115 n00; have f13 := fact116 n00; have f14 := fact117 p; have f15 := fact118 p
  have f16 := fact119 p; have f17 := fact120 p; have f18 := fact121 p; have f19 := fact122 p
  have f20 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact102 n01; have f7 := fact119 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact109 n02; have f7 := fact124 p; have f8 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 2) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact25 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact29 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact114 n03; have f11 := fact125 n03
  have f12 := fact117 p; have f13 := fact126 p; have f14 := fact124 p; have f15 := fact123 p
  have f16 := fact127 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact25 h; have f2 := fact3 h; have f3 := fact128 n00
  have f4 := fact129 p; have f5 := fact130 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact25 h; have f3 := fact3 h
  have f4 := fact6 h; have f5 := fact102 n01; have f6 := fact131 p; have f7 := fact130 p
  have f8 := fact132 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact133 h; have f6 := fact110 n02; have f7 := fact134 n02; have f8 := fact129 p
  have f9 := fact131 p; have f10 := fact130 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact25 h; have f3 := fact3 h
  have f4 := fact6 h; have f5 := fact114 n03; have f6 := fact130 p; have f7 := fact132 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact25 h; have f3 := fact3 h
  have f4 := fact6 h; have f5 := fact100 n00; have f6 := fact135 p; have f7 := fact136 p
  have f8 := fact137 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact25 h; have f2 := fact3 h; have f3 := fact138 n01
  have f4 := fact139 p; have f5 := fact137 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact25 h; have f3 := fact3 h
  have f4 := fact6 h; have f5 := fact109 n02; have f6 := fact136 p; have f7 := fact137 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact140 h; have f6 := fact125 n03; have f7 := fact141 n03; have f8 := fact135 p
  have f9 := fact139 p; have f10 := fact137 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact142 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact100 n00; have f9 := fact116 n00; have f10 := fact143 p; have f11 := fact144 p
  have f12 := fact145 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact6 h; have f1 := fact22 h; have f2 := fact102 n01; have f3 := fact146 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact6 h; have f1 := fact22 h; have f2 := fact109 n02; have f3 := fact147 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact25 h; have f3 := fact3 h
  have f4 := fact6 h; have f5 := fact22 h; have f6 := fact114 n03; have f7 := fact145 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 6) : False := by
  have f0 := fact6 h; have f1 := fact22 h; have f2 := fact100 n00; have f3 := fact148 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 6) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact16 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact102 n01; have f9 := fact104 n01; have f10 := fact149 p; have f11 := fact150 p
  have f12 := fact151 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact25 h; have f3 := fact3 h
  have f4 := fact6 h; have f5 := fact22 h; have f6 := fact109 n02; have f7 := fact150 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 6) : False := by
  have f0 := fact6 h; have f1 := fact22 h; have f2 := fact114 n03; have f3 := fact152 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact100 n00; have f6 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact1 h; have f1 := fact33 h; have f2 := fact3 h; have f3 := fact5 h
  have f4 := fact102 n01; have f5 := fact154 p; have f6 := fact155 p; have f7 := fact156 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact109 n02; have f6 := fact153 p; have f7 := fact154 p; have f8 := fact155 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact114 n03; have f6 := fact153 p; have f7 := fact154 p; have f8 := fact156 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact1 h; have f1 := fact33 h; have f2 := fact3 h; have f3 := fact5 h
  have f4 := fact100 n00; have f5 := fact157 p; have f6 := fact158 p; have f7 := fact159 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact102 n01; have f6 := fact160 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact109 n02; have f6 := fact157 p; have f7 := fact160 p; have f8 := fact158 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact114 n03; have f6 := fact157 p; have f7 := fact160 p; have f8 := fact159 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell2 h n22 n30 n50 p
  · exact cell3 h n30 n51
  · exact cell4 h n30 n52 p
  · exact cell5 h n22 n30 n53 p

private theorem cover1 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (o2 : Outside r 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell0 h n20 n30 p
  · exact cell1 h n21 n30 p
  · exact cover0 h n22 n30 o5 p
  · exact cell6 h n23 n30 p

private theorem cover2 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell8 h n11 n40
  · exact cell9 h n11 n31 n41 p
  · exact cell10 h n11 n31 n42 p
  · exact cell11 h n31 n43 p

private theorem cover3 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell15 h n41 n60
  · exact cell16 h n13 n41 n61 p
  · exact cell17 h n13 n21 n31 n41 n62 p
  · exact cell18 h n21 n31 n41 n63 p

private theorem cover4 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell20 h n13 n42 n60 n81
  · exact cell21 h n13 n42 n61 p
  · exact cell22 h n13 n21 n31 n42 n62 n81 p
  · exact cell23 h n21 n31 n42 n63 p

private theorem cover5 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell19 h n13 n21 n31 n42 n80
  · exact cover4 h n13 n21 n31 n42 n81 o6 p
  · exact cell24 h n13 n21 n82 p
  · exact cell25 h n42 n83

private theorem cover6 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell14 h n21 n31 n40 p
  · exact cover3 h n13 n21 n31 n41 o6 p
  · exact cover5 h n13 n21 n31 n42 o6 o8 p
  · exact cell26 h n43 p

private theorem cover7 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n71 : Neg r 7 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell15 h n41 n60
  · exact cell29 h n13 n41 n61 p
  · exact cell30 h n13 n31 n41 n62 n71 p
  · exact cell31 h n22 n31 n41 n63 n71 p

private theorem cover8 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n71 : Neg r 7 1) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell33 h n13 n42 n60 n81
  · exact cell34 h n13 n22 n42 n61 p
  · exact cell35 h n13 n31 n42 n62 n71 n81 p
  · exact cell36 h n31 n42 n63 p

private theorem cover9 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n71 : Neg r 7 1) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell32 h n13 n22 n31 n71 n80
  · exact cover8 h n13 n22 n31 n42 n71 n81 o6 p
  · exact cell37 h n13 n31 n71 n82 p
  · exact cell25 h n42 n83

private theorem cover10 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell28 h n13 n40 n71
  · exact cover7 h n13 n22 n31 n41 n71 o6 p
  · exact cover9 h n13 n22 n31 n42 n71 o6 o8 p
  · exact cell38 h n13 n22 n43

private theorem cover11 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell40 h n13 n60 n72 n81
  · exact cell41 h n13 n22 n61 n72 p
  · exact cell42 h n13 n22 n31 n62 n72 n81 p
  · exact cell43 h n22 n31 n63 n72 p

private theorem cover12 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell39 h n31 n72 n80
  · exact cover11 h n13 n22 n31 n72 n81 o6 p
  · exact cell44 h n13 n22 n31 n82 p
  · exact cell45 h n72 n83

private theorem cover13 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell27 h n31 n70
  · exact cover10 h n13 n22 n31 n71 o4 o6 o8 p
  · exact cover12 h n13 n22 n31 n72 o6 o8 p
  · exact cell46 h n22 n31 n73

private theorem cover14 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell47 h n23 n31 n40 p
  · exact cell48 h n13 n23 n31 n41 p
  · exact cell49 h n23 n42
  · exact cell26 h n43 p

private theorem cover15 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell13 h n20 n31
  · exact cover6 h n13 n21 n31 o4 o6 o8 p
  · exact cover13 h n13 n22 n31 o4 o6 o7 o8 p
  · exact cover14 h n13 n23 n31 o4 p

private theorem cover16 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (o1 : Outside r 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell7 h n10 n31 p
  · exact cover2 h n11 n31 o4 p
  · exact cell12 h n12 n31 p
  · exact cover15 h n13 n31 o2 o4 o6 o7 o8 p

private theorem cover17 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell53 h n22 n33 n50 p
  · exact cell54 h n22 n51 n70
  · exact cell55 h n33 n40 n52 p
  · exact cell56 h n22 n33 n40 n53 n70 p

private theorem cover18 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (o2 : Outside r 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell51 h n20 n33 n40 n70 p
  · exact cell52 h n21 n33 n40 n70 p
  · exact cover17 h n22 n33 n40 n70 o5 p
  · exact cell57 h n23 n33 n40 n70 p

private theorem cover19 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell60 h n20 n73 p
  · exact cell61 h n21 n33 n40 n73 p
  · exact cell62 h n22 n33 n73 p
  · exact cell63 h n23 n33 n40 n73 p

private theorem cover20 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o2 : Outside r 2) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover18 h n33 n40 n70 o2 o5 p
  · exact cell58 h n33 n40 n71
  · exact cell59 h n33 n72
  · exact cover19 h n33 n40 n73 o2 p

private theorem cover21 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover20 h n33 n40 o2 o5 o7 p
  · exact cell64 h n33 n41 p
  · exact cell65 h n33 n42
  · exact cell66 h n43 p

private theorem cover22 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover1 h n30 o2 o5 p
  · exact cover16 h n31 o1 o2 o4 o6 o7 o8 p
  · exact cell50 h n32 p
  · exact cover21 h n33 o2 o4 o5 o7 p

private theorem cover23 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell67 h n00 p
  · exact cell68 h n01 p
  · exact cell69 h n02 p
  · exact cell70 h n03 p

private theorem cover24 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 2) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell71 h n00 p
  · exact cell72 h n01 p
  · exact cell73 h n02 p
  · exact cell74 h n03 p

private theorem cover25 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell75 h n00 p
  · exact cell76 h n01 p
  · exact cell77 h n02 p
  · exact cell78 h n03 p

private theorem cover26 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 4) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell79 h n00 p
  · exact cell80 h n01 p
  · exact cell81 h n02 p
  · exact cell82 h n03 p

private theorem cover27 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell83 h n00 p
  · exact cell84 h n01 p
  · exact cell85 h n02 p
  · exact cell86 h n03 p

private theorem cover28 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 6) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell87 h n00 p
  · exact cell88 h n01 p
  · exact cell89 h n02 p
  · exact cell90 h n03 p

private theorem cover29 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell91 h n00 p
  · exact cell92 h n01 p
  · exact cell93 h n02 p
  · exact cell94 h n03 p

private theorem cover30 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell95 h n00 p
  · exact cell96 h n01 p
  · exact cell97 h n02 p
  · exact cell98 h n03 p

private theorem valid {r : Register} (h : Regular r false 0) (i : Fin 9) (j : Fin 4) :
    ((Piece r i.val).line r false 0 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,corrected,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r false 0) :
    (Piece r 1).contains r false 0 ∨ (Piece r 2).contains r false 0 ∨ (Piece r 3).contains r false 0 ∨ (Piece r 4).contains r false 0 ∨ (Piece r 5).contains r false 0 ∨ (Piece r 6).contains r false 0 ∨ (Piece r 7).contains r false 0 ∨ (Piece r 8).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r false 0 (valid h.regular 0) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover22 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r false 0 (valid h.regular 1) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover23 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r false 0 (valid h.regular 2) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover24 h (outside 0 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r false 0 (valid h.regular 3) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover25 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r false 0 (valid h.regular 4) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover26 h (outside 0 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r false 0 (valid h.regular 5) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r false 0 (valid h.regular 6) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover28 h (outside 0 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r false 0 (valid h.regular 7) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover29 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r false 0 (valid h.regular 8) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover30 h (outside 0 (by tauto)) p

/-- At an admissible register the target and the union of the eight pieces contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 0) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 9, (corrected r false (-1) false i.val).lattice r (-1) false 0) :
    ((corrected r false (-1) false 0).contains r false 0) ↔ ∃ i : Fin 8, (corrected r false (-1) false (i.val+1)).contains r false 0 := by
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

end FLatticePaper.Tiles.CorrectedRegisterShortTwoDirectLowEven
