import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The ordinary corrected diagram, with prefix letter 1, previous sign 1,
sector 0, and even physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterShortOneReverseLowEven

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r true 1 false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r false 0 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r false 0 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r true 0
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 9, (Piece r i.val).lattice r (-1) false 0

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 9) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,corrected,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Hyp r) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact2 {r : Register} (b0 : Hyp r) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact3 {r : Register} (b0 : Hyp r) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact4 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact5 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.g - 2 * r.n := by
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
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact16 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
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
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact23 {r : Register} (b0 : Neg r 5 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact25 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) < 1 ∨ 2 * (r.S + r.T) + r.Y < -1 := by
  normalize_fact b0 6

private theorem fact26 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + -r.n) < 1 ∨ 2 * r.T < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact27 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact28 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact29 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact30 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (r.M + r.T) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 1 + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact31 {r : Register} (b0 : Pos r 0) :
    r.X + r.S < r.M + (r.S + r.T) + (r.S + r.T) + r.n ∨ r.Y + (r.d + r.n) + 2 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact32 {r : Register} (b0 : Hyp r) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact33 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact34 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ r.d + r.X < -r.S := by
  normalize_fact b0 5

private theorem fact35 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y + 2 * r.n := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : Pos r 0) :
    -1 < r.X + r.S ∨ r.M + 2 * (r.S + r.T) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact37 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact38 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Hyp r) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact gap b0 6 1 0 0 0

private theorem fact41 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) < r.Y - r.M + 2 * r.n ∨ 0 < r.X + r.S + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact42 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M + 2 * r.n) < 1 ∨ r.S + r.T < r.X + r.S + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact43 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 4 + (r.M + 2 * (r.S + r.T)) ∨ 4 * (r.M + (r.S + r.T) + (r.S + r.T)) ≤ 2 * (-1 + (r.n + r.d + (-r.S + -r.X))) := by
  normalize_fact b0 1 1

private theorem fact45 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 3 + (r.M + 2 * (r.S + r.T)) ∨ 3 * (r.M + (r.S + r.T) + (r.S + r.T)) ≤ 2 * (-1 + (r.n + r.d + (-r.S + -r.X))) := by
  normalize_fact b0 1 2

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 2 + (r.M + 2 * (r.S + r.T)) ∨ 1 + (r.M + (r.S + r.T) + (r.S + r.T)) ≤ r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 1 3

private theorem fact47 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 1 + (r.M + 2 * (r.S + r.T)) ∨ -(2 * (-1 + (r.n + r.d + (-r.S + -r.X)))) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 1 4

private theorem fact48 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < r.M + 2 * (r.S + r.T) ∨ 1 ≤ r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 1 5

private theorem fact49 {r : Register} (b0 : Pos r 0) :
    1 < r.M + 2 * (r.S + r.T) - (r.Y + 2 * r.n) ∨ -(2 * (-1 + (r.n + r.d + (-r.S + -r.X)))) ≤ r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 1 6

private theorem fact50 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact51 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M + 2 * r.n) < 2 ∨ 2 * (r.S + r.T) < r.X + r.S + (-r.d + -r.n) + 1 := by
  normalize_fact b0 7

private theorem fact52 {r : Register} (b0 : Neg r 4 2) :
    r.X < r.M + -1 + (r.T + r.T) - r.M := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M := by
  normalize_fact b0 0

private theorem fact54 {r : Register} (b0 : Hyp r) :
    0 < r.X + r.S ∨ r.X + r.S < 0 ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 3 2 0 0 0

private theorem fact55 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S < 0 ∨ r.Y < r.M := by
  normalize_fact b0 5

private theorem fact56 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S < 1 ∨ 2 * (r.S + r.T) < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact57 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T ≤ 4 + (r.X + r.S + -r.n) := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M + -1) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact60 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact61 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact62 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < -3 ∨ r.d < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + 3 * r.T := by
  normalize_fact b0 2

private theorem fact64 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < -2 ∨ r.d < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + 2 * r.T := by
  normalize_fact b0 3

private theorem fact65 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 0 ∨ r.d < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X := by
  normalize_fact b0 5

private theorem fact66 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - (r.M + -1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact67 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M + -1) + 2 * r.n) < 2 ∨ 2 * r.T < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 7

private theorem fact68 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M + -1) + 2 * r.n) < 3 ∨ 3 * r.T < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 8

private theorem fact69 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n ∨ 0 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact71 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n) < 1 ∨ r.T < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact72 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact73 {r : Register} (b0 : Neg r 6 2) :
    r.X ≤ 4 + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 0

private theorem fact74 {r : Register} (b0 : Neg r 6 2) :
    r.X < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M ∨ r.Y < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T := by
  normalize_fact b0 5

private theorem fact75 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) < 1 ∨ 2 * r.T < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y := by
  normalize_fact b0 6

private theorem fact76 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S < r.Y - (r.M + -1) + 2 * r.n ∨ 0 < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact77 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact78 {r : Register} (b0 : Neg r 6 3) :
    r.T ≤ 4 + (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y + 1 + 2 * r.n) < 1 ∨ r.S + r.T < r.X - (r.M + r.T) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact80 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact81 {r : Register} (b0 : Neg r 2 2) :
    r.X < r.M + r.T ∨ r.Y < -1 := by
  normalize_fact b0 5

private theorem fact82 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact83 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact84 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S - (r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n) < 1 ∨ r.T < r.X - (r.T + -1 + (r.M - r.T)) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact85 {r : Register} (b0 : Neg r 8 2) :
    r.X < r.T + -1 + (r.M - r.T) := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Neg r 8 3) :
    r.T + r.n < r.X - (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 0

private theorem fact87 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact88 {r : Register} (b0 : Hyp r) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M < r.S ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 4 3 0 0 0

private theorem fact89 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (r.M + r.T) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + 1 + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact90 {r : Register} (b0 : Pos r 0) :
    r.X + r.S < 1 + (r.M + (r.S + r.T) + (r.S + r.T)) + r.n ∨ r.Y + (r.d + r.n) + 2 + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact91 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact92 {r : Register} (b0 : Neg r 7 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact93 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact94 {r : Register} (b0 : Neg r 7 3) :
    r.T + r.n < r.X - r.T := by
  normalize_fact b0 0

private theorem fact95 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y + 2 * r.n) < 1 ∨ r.T < r.X - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact96 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) < 0 ∨ r.d < r.T + -1 + (r.M - r.T) - r.X := by
  normalize_fact b0 5

private theorem fact97 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X - r.M + -r.n) := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact99 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) < -1 ∨ r.d < r.T + -1 + (r.M - r.T) - r.X + r.T := by
  normalize_fact b0 4

private theorem fact100 {r : Register} (b0 : Neg r 3 2) :
    r.X + r.S < 0 := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 1 ∨ r.d + (r.S + r.T) < r.M + r.T - r.X := by
  normalize_fact b0 6

private theorem fact102 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X + r.S + -r.n - r.M := by
  normalize_fact b0 0

private theorem fact103 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + (r.d - r.n) ∨ 4 * (r.M + (r.S + r.T) + (r.S + r.T)) ≤ 2 * (r.X + r.S + r.d) := by
  normalize_fact b0 0 1

private theorem fact104 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.X := by
  normalize_fact b0 5

private theorem fact105 {r : Register} (b0 : Neg r 5 2) :
    r.X < r.M ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact106 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M < 1 ∨ 2 * r.T < -r.Y := by
  normalize_fact b0 6

private theorem fact107 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < -1 ∨ r.d < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + r.T := by
  normalize_fact b0 4

private theorem fact108 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) < -1 ∨ -(2 * r.T) < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 := by
  normalize_fact b0 4

private theorem fact109 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M + -1) + 2 * r.n) < 1 ∨ r.T < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact110 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact111 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact112 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact113 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) < r.Y + 2 * r.n ∨ 2 * (-1 + (r.n + r.d + (-r.S + -r.X))) < 0 := by
  normalize_fact b0 5

private theorem fact114 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 2 * r.n) < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < -(2 * (-1 + (r.n + r.d + (-r.S + -r.X)))) := by
  normalize_fact b0 6

private theorem fact115 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M + 2 * r.n < 1 + 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact116 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M + 2 * r.n < 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact117 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact118 {r : Register} (b0 : Pos r 1) :
    1 < r.S + r.T - (r.X + r.S + -r.n) ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 3 6

private theorem fact119 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S ≤ 4 := by
  normalize_fact b0 0

private theorem fact120 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S < 0 ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact121 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact122 {r : Register} (b0 : Pos r 1) :
    -1 < r.X + r.S ∨ 2 * (r.S + r.T) + r.M ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact123 {r : Register} (b0 : Pos r 1) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact124 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) ≤ 4 + (r.X + r.S + -r.n) := by
  normalize_fact b0 0

private theorem fact125 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < -2 ∨ r.X + r.S + r.d < r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 3

private theorem fact126 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < -1 ∨ -r.T + -r.S + (-r.T + -r.S + -r.M) < -(2 * (r.X + r.S + r.d)) := by
  normalize_fact b0 4

private theorem fact127 {r : Register} (b0 : Pos r 2) :
    -2 < r.Y + 1 + (r.d - r.n) ∨ r.M + r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact128 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y + 1 + (r.d - r.n) ∨ -r.d + (r.M + r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact129 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact130 {r : Register} (b0 : Pos r 2) :
    r.M + r.T < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) ≤ r.Y + 1 := by
  normalize_fact b0 2 2

private theorem fact131 {r : Register} (b0 : Pos r 2) :
    r.M + r.T < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) ≤ r.Y + 1 := by
  normalize_fact b0 2 3

private theorem fact132 {r : Register} (b0 : Pos r 2) :
    r.M + r.T < 1 + r.X ∨ 2 * (r.S + r.T) ≤ r.Y + 1 := by
  normalize_fact b0 2 4

private theorem fact133 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M + r.T) := by
  normalize_fact b0 3 0

private theorem fact134 {r : Register} (b0 : Pos r 2) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact135 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) - (r.X + r.S + -r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact136 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 + 2 * r.n < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact137 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) < r.S + r.T + r.n ∨ r.Y + 1 + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact138 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 0 ∨ 2 * (r.X + r.S + r.d) < 0 := by
  normalize_fact b0 5

private theorem fact139 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact140 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact141 {r : Register} (b0 : Pos r 3) :
    r.Y + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact142 {r : Register} (b0 : Hyp r) :
    0 < r.X + r.S ∨ r.X + r.S < 0 ∨ r.Y ≤ -r.M ∨ 0 ≤ r.Y := by
  normalize_fact gap b0 3 2 0 (-1) 0

private theorem fact143 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S < 1 ∨ r.M + 2 * (r.S + r.T) < -r.Y := by
  normalize_fact b0 6

private theorem fact144 {r : Register} (b0 : Pos r 3) :
    r.X + r.S ≤ r.S + r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact145 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact146 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact147 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 2 * r.n) < 2 ∨ 2 * (r.M + (r.S + r.T) + (r.S + r.T)) < -(2 * (-1 + (r.n + r.d + (-r.S + -r.X)))) := by
  normalize_fact b0 7

private theorem fact148 {r : Register} (b0 : Pos r 4) :
    r.X ≤ r.S + r.M + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact149 {r : Register} (b0 : Pos r 4) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact150 {r : Register} (b0 : Hyp r) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M < r.S ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ r.M ∨ 2 * r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 4 3 0 1 0

private theorem fact151 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) - (r.X + r.S + -r.n) < 2 ∨ 2 * (r.M + 2 * (r.S + r.T)) < r.Y + (r.d + r.n) + 2 := by
  normalize_fact b0 7

private theorem fact152 {r : Register} (b0 : Pos r 5) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact153 {r : Register} (b0 : Pos r 5) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact154 {r : Register} (b0 : Pos r 5) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact155 {r : Register} (b0 : Pos r 5) :
    r.M < r.X ∨ 0 ≤ r.Y := by
  normalize_fact b0 2 5

private theorem fact156 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact157 {r : Register} (b0 : Pos r 5) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact158 {r : Register} (b0 : Pos r 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact159 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact160 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact161 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact162 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact163 {r : Register} (b0 : Pos r 6) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact164 {r : Register} (b0 : Pos r 6) :
    r.M + -1 + (r.T + r.T) - r.T + 1 - r.M < 1 + r.X ∨ r.M + 2 * (r.S + r.T) + -2 + 1 ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact165 {r : Register} (b0 : Pos r 6) :
    1 < r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact166 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact167 {r : Register} (b0 : Pos r 6) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact168 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact169 {r : Register} (b0 : Pos r 7) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact170 {r : Register} (b0 : Pos r 7) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact171 {r : Register} (b0 : Pos r 7) :
    r.Y - (r.M + -1) + 2 * r.n ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact172 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact173 {r : Register} (b0 : Pos r 8) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact174 {r : Register} (b0 : Pos r 8) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact175 {r : Register} (b0 : Pos r 8) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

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
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact10 n30; have f7 := fact21 n51
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact22 h; have f6 := fact10 n30; have f7 := fact23 n52; have f8 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact25 n22; have f9 := fact10 n30; have f10 := fact26 n53; have f11 := fact27 p
  have f12 := fact28 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact29 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact30 n23; have f11 := fact10 n30
  have f12 := fact11 p; have f13 := fact18 p; have f14 := fact14 p; have f15 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact32 h
  have f4 := fact16 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact33 n10; have f10 := fact34 n10; have f11 := fact35 n31
  have f12 := fact36 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact37 h; have f3 := fact38 n11
  have f4 := fact39 n40; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact40 h; have f7 := fact41 n11; have f8 := fact42 n11
  have f9 := fact35 n31; have f10 := fact43 n41; have f11 := fact28 p; have f12 := fact44 p
  have f13 := fact45 p; have f14 := fact46 p; have f15 := fact47 p; have f16 := fact48 p
  have f17 := fact49 p; have f18 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact40 h; have f10 := fact41 n11; have f11 := fact42 n11
  have f12 := fact51 n11; have f13 := fact35 n31; have f14 := fact52 n42; have f15 := fact28 p
  have f16 := fact44 p; have f17 := fact45 p; have f18 := fact46 p; have f19 := fact47 p
  have f20 := fact48 p; have f21 := fact49 p; have f22 := fact18 p; have f23 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact37 h; have f2 := fact35 n31; have f3 := fact53 n43
  have f4 := fact31 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact54 h; have f9 := fact55 n12; have f10 := fact56 n12; have f11 := fact35 n31
  have f12 := fact27 p; have f13 := fact28 p; have f14 := fact44 p; have f15 := fact45 p
  have f16 := fact46 p; have f17 := fact47 p; have f18 := fact18 p; have f19 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact32 h; have f2 := fact16 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact57 n13; have f6 := fact35 n31; have f7 := fact58 n70
  have f8 := fact59 n70; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact32 h
  have f4 := fact16 h; have f5 := fact60 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact61 n13; have f10 := fact62 n60; have f11 := fact63 n60
  have f12 := fact64 n60; have f13 := fact65 n60; have f14 := fact66 n71; have f15 := fact67 n71
  have f16 := fact68 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n61 : Neg r 6 1) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact39 n40; have f6 := fact69 n61; have f7 := fact66 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact29 h; have f5 := fact6 h; have f6 := fact40 h; have f7 := fact57 n13
  have f8 := fact43 n41; have f9 := fact70 n61; have f10 := fact48 p; have f11 := fact49 p
  have f12 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact29 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact40 h; have f11 := fact57 n13
  have f12 := fact52 n42; have f13 := fact70 n61; have f14 := fact71 n61; have f15 := fact48 p
  have f16 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact5 h; have f2 := fact53 n43; have f3 := fact27 p
  have f4 := fact31 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact32 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact16 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact29 h; have f9 := fact5 h; have f10 := fact6 h; have f11 := fact57 n13
  have f12 := fact72 n13; have f13 := fact35 n31; have f14 := fact73 n62; have f15 := fact74 n62
  have f16 := fact75 n62; have f17 := fact66 n71; have f18 := fact76 n71; have f19 := fact48 p
  have f20 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact15 h; have f1 := fact1 h; have f2 := fact16 h; have f3 := fact77 n20
  have f4 := fact35 n31; have f5 := fact39 n40; have f6 := fact78 n63; have f7 := fact66 n71
  have f8 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact32 h; have f2 := fact16 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact17 n21; have f6 := fact79 n21; have f7 := fact39 n40
  have f8 := fact27 p; have f9 := fact31 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact29 h
  have f4 := fact6 h; have f5 := fact57 n13; have f6 := fact19 n22; have f7 := fact66 n71
  have f8 := fact80 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (n81 : Neg r 8 1) : False := by
  have f0 := fact50 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact16 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact19 n22
  have f8 := fact81 n22; have f9 := fact35 n31; have f10 := fact39 n40; have f11 := fact82 n63
  have f12 := fact66 n71; have f13 := fact83 n81; have f14 := fact84 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (n82 : Neg r 8 2) : False := by
  have f0 := fact15 h; have f1 := fact16 h; have f2 := fact4 h; have f3 := fact39 n40
  have f4 := fact78 n63; have f5 := fact66 n71; have f6 := fact85 n82
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n83 : Neg r 8 3) : False := by
  have f0 := fact24 h; have f1 := fact37 h; have f2 := fact19 n22; have f3 := fact81 n22
  have f4 := fact35 n31; have f5 := fact86 n83; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact87 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact32 h; have f5 := fact16 h; have f6 := fact3 h; have f7 := fact5 h
  have f8 := fact37 h; have f9 := fact88 h; have f10 := fact30 n23; have f11 := fact89 n23
  have f12 := fact35 n31; have f13 := fact39 n40; have f14 := fact78 n63; have f15 := fact66 n71
  have f16 := fact27 p; have f17 := fact28 p; have f18 := fact90 p; have f19 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact43 n41; have f6 := fact78 n63; have f7 := fact49 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact52 n42
  have f8 := fact78 n63; have f9 := fact82 n63; have f10 := fact91 n63; have f11 := fact49 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 h
  have f4 := fact4 h; have f5 := fact29 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact57 n13; have f9 := fact61 n13; have f10 := fact72 n13; have f11 := fact92 n72
  have f12 := fact48 p; have f13 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact77 n20; have f7 := fact35 n31
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact32 h; have f3 := fact16 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact37 h; have f7 := fact79 n21
  have f8 := fact35 n31; have f9 := fact39 n40; have f10 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n50 : Neg r 5 0) (n73 : Neg r 7 3) (n80 : Neg r 8 0) : False := by
  have f0 := fact15 h; have f1 := fact1 h; have f2 := fact16 h; have f3 := fact19 n22
  have f4 := fact35 n31; have f5 := fact93 n50; have f6 := fact94 n73; have f7 := fact80 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n73 : Neg r 7 3) (n80 : Neg r 8 0) : False := by
  have f0 := fact50 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact24 h; have f5 := fact16 h; have f6 := fact3 h; have f7 := fact81 n22
  have f8 := fact35 n31; have f9 := fact21 n51; have f10 := fact95 n51; have f11 := fact94 n73
  have f12 := fact80 n80; have f13 := fact96 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n52 : Neg r 5 2) (n73 : Neg r 7 3) (n80 : Neg r 8 0) : False := by
  have f0 := fact15 h; have f1 := fact60 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact35 n31; have f6 := fact23 n52; have f7 := fact94 n73
  have f8 := fact80 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n53 : Neg r 5 3) (n73 : Neg r 7 3) (n80 : Neg r 8 0) : False := by
  have f0 := fact50 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact24 h; have f5 := fact16 h; have f6 := fact3 h; have f7 := fact19 n22
  have f8 := fact81 n22; have f9 := fact35 n31; have f10 := fact97 n53; have f11 := fact26 n53
  have f12 := fact98 n53; have f13 := fact94 n73; have f14 := fact80 n80; have f15 := fact99 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (n81 : Neg r 8 1) : False := by
  have f0 := fact50 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact16 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact19 n22; have f7 := fact81 n22
  have f8 := fact35 n31; have f9 := fact39 n40; have f10 := fact94 n73; have f11 := fact83 n81
  have f12 := fact84 n81; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n73 : Neg r 7 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact94 n73; have f6 := fact85 n82; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact37 h; have f6 := fact88 h; have f7 := fact30 n23
  have f8 := fact89 n23; have f9 := fact35 n31; have f10 := fact39 n40; have f11 := fact94 n73
  have f12 := fact31 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact43 n41; have f6 := fact94 n73; have f7 := fact49 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact24 h; have f1 := fact52 n42; have f2 := fact94 n73; clear * - f0 f1 f2
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 h
  have f4 := fact4 h; have f5 := fact29 h; have f6 := fact6 h; have f7 := fact100 n32
  have f8 := fact47 p; have f9 := fact18 p; have f10 := fact36 p; have f11 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact7 h; have f10 := fact8 n20; have f11 := fact9 n20
  have f12 := fact101 n20; have f13 := fact102 n33; have f14 := fact62 n60; have f15 := fact27 p
  have f16 := fact103 p; have f17 := fact11 p; have f18 := fact12 p; have f19 := fact13 p
  have f20 := fact18 p; have f21 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n40 : Neg r 4 0) (n60 : Neg r 6 0) : False := by
  have f0 := fact15 h; have f1 := fact16 h; have f2 := fact4 h; have f3 := fact17 n21
  have f4 := fact39 n40; have f5 := fact62 n60; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact29 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact7 h; have f11 := fact19 n22
  have f12 := fact102 n33; have f13 := fact20 n50; have f14 := fact104 n50; have f15 := fact12 p
  have f16 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n51 : Neg r 5 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact50 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact24 h; have f5 := fact16 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact81 n22; have f9 := fact102 n33; have f10 := fact21 n51; have f11 := fact95 n51
  have f12 := fact80 n80; have f13 := fact96 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact22 h
  have f8 := fact102 n33; have f9 := fact23 n52; have f10 := fact105 n52; have f11 := fact106 n52
  have f12 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact4 h; have f6 := fact29 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact19 n22; have f10 := fact25 n22; have f11 := fact102 n33
  have f12 := fact39 n40; have f13 := fact97 n53; have f14 := fact98 n53; have f15 := fact62 n60
  have f16 := fact99 n80; have f17 := fact12 p; have f18 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact15 h; have f1 := fact16 h; have f2 := fact4 h; have f3 := fact39 n40
  have f4 := fact62 n60; have f5 := fact83 n81; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact24 h; have f1 := fact102 n33; have f2 := fact85 n82; clear * - f0 f1 f2
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n60 : Neg r 6 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact29 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact19 n22; have f10 := fact81 n22; have f11 := fact25 n22
  have f12 := fact107 n60; have f13 := fact86 n83; have f14 := fact12 p; have f15 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact30 n23
  have f8 := fact39 n40; have f9 := fact62 n60; have f10 := fact27 p; have f11 := fact103 p
  have f12 := fact11 p; have f13 := fact14 p; have f14 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n61 : Neg r 6 1) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact37 h; have f3 := fact39 n40
  have f4 := fact69 n61; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n62 : Neg r 6 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact102 n33; have f6 := fact73 n62; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact32 h
  have f4 := fact2 h; have f5 := fact24 h; have f6 := fact16 h; have f7 := fact3 h
  have f8 := fact4 h; have f9 := fact5 h; have f10 := fact6 h; have f11 := fact7 h
  have f12 := fact77 n20; have f13 := fact8 n20; have f14 := fact9 n20; have f15 := fact101 n20
  have f16 := fact102 n33; have f17 := fact39 n40; have f18 := fact78 n63; have f19 := fact108 n63
  have f20 := fact27 p; have f21 := fact103 p; have f22 := fact11 p; have f23 := fact12 p
  have f24 := fact14 p; have f25 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact32 h; have f3 := fact16 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact37 h
  have f8 := fact17 n21; have f9 := fact79 n21; have f10 := fact102 n33; have f11 := fact39 n40
  have f12 := fact27 p; have f13 := fact90 p; have f14 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (n63 : Neg r 6 3) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact4 h; have f6 := fact29 h; have f7 := fact6 h
  have f8 := fact7 h; have f9 := fact19 n22; have f10 := fact102 n33; have f11 := fact93 n50
  have f12 := fact20 n50; have f13 := fact104 n50; have f14 := fact78 n63; have f15 := fact108 n63
  have f16 := fact80 n80; have f17 := fact12 p; have f18 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact23 n52; have f6 := fact78 n63; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (n63 : Neg r 6 3) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact4 h; have f6 := fact29 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact19 n22; have f10 := fact25 n22; have f11 := fact102 n33
  have f12 := fact39 n40; have f13 := fact97 n53; have f14 := fact98 n53; have f15 := fact78 n63
  have f16 := fact99 n80; have f17 := fact12 p; have f18 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact3 h; have f3 := fact6 h
  have f4 := fact37 h; have f5 := fact19 n22; have f6 := fact81 n22; have f7 := fact102 n33
  have f8 := fact39 n40; have f9 := fact83 n81; have f10 := fact84 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n63 : Neg r 6 3) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 h
  have f4 := fact4 h; have f5 := fact29 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact19 n22; have f9 := fact81 n22; have f10 := fact25 n22; have f11 := fact78 n63
  have f12 := fact86 n83; have f13 := fact12 p; have f14 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact88 h; have f9 := fact30 n23; have f10 := fact89 n23; have f11 := fact102 n33
  have f12 := fact39 n40; have f13 := fact27 p; have f14 := fact103 p; have f15 := fact11 p
  have f16 := fact28 p; have f17 := fact14 p; have f18 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact29 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact37 h
  have f9 := fact40 h; have f10 := fact102 n33; have f11 := fact43 n41; have f12 := fact48 p
  have f13 := fact49 p; have f14 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact3 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact7 h; have f9 := fact102 n33; have f10 := fact52 n42; have f11 := fact104 n50
  have f12 := fact27 p; have f13 := fact103 p; have f14 := fact11 p; have f15 := fact12 p
  have f16 := fact28 p; have f17 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact15 h; have f1 := fact16 h; have f2 := fact4 h; have f3 := fact102 n33
  have f4 := fact52 n42; have f5 := fact21 n51; have f6 := fact58 n70
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact16 h; have f5 := fact3 h; have f6 := fact102 n33; have f7 := fact52 n42
  have f8 := fact62 n60; have f9 := fact65 n60; have f10 := fact66 n71; have f11 := fact109 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact3 h; have f6 := fact5 h; have f7 := fact40 h
  have f8 := fact102 n33; have f9 := fact52 n42; have f10 := fact21 n51; have f11 := fact71 n61
  have f12 := fact27 p; have f13 := fact28 p; have f14 := fact44 p; have f15 := fact45 p
  have f16 := fact46 p; have f17 := fact47 p; have f18 := fact48 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact102 n33
  have f8 := fact52 n42; have f9 := fact78 n63; have f10 := fact82 n63; have f11 := fact91 n63
  have f12 := fact49 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact102 n33; have f6 := fact92 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact102 n33; have f7 := fact106 n52; have f8 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n53 : Neg r 5 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact52 n42; have f6 := fact97 n53; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact53 n43; have f8 := fact11 p
  have f9 := fact14 p; have f10 := fact31 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact110 n00; have f7 := fact111 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact50 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact24 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact37 h; have f11 := fact112 n01
  have f12 := fact113 n01; have f13 := fact114 n01; have f14 := fact115 p; have f15 := fact116 p
  have f16 := fact117 p; have f17 := fact118 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact24 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact29 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact119 n02; have f10 := fact120 n02; have f11 := fact121 p
  have f12 := fact115 p; have f13 := fact117 p; have f14 := fact122 p; have f15 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact124 n03; have f7 := fact117 p; have f8 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 2) : False := by
  have f0 := fact50 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact29 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact37 h; have f11 := fact110 n00
  have f12 := fact125 n00; have f13 := fact126 n00; have f14 := fact127 p; have f15 := fact128 p
  have f16 := fact129 p; have f17 := fact130 p; have f18 := fact131 p; have f19 := fact132 p
  have f20 := fact133 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact112 n01; have f7 := fact129 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact119 n02; have f7 := fact134 p; have f8 := fact133 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 2) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact24 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact29 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact124 n03; have f11 := fact135 n03
  have f12 := fact127 p; have f13 := fact136 p; have f14 := fact134 p; have f15 := fact133 p
  have f16 := fact137 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact32 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact138 n00
  have f4 := fact139 p; have f5 := fact140 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact2 h; have f1 := fact4 h; have f2 := fact5 h; have f3 := fact6 h
  have f4 := fact112 n01; have f5 := fact139 p; have f6 := fact141 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact142 h; have f5 := fact120 n02; have f6 := fact143 n02; have f7 := fact139 p
  have f8 := fact140 p; have f9 := fact144 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact124 n03; have f6 := fact140 p; have f7 := fact144 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact2 h; have f1 := fact4 h; have f2 := fact5 h; have f3 := fact6 h
  have f4 := fact110 n00; have f5 := fact145 p; have f6 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 4) : False := by
  have f0 := fact32 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact147 n01
  have f4 := fact146 p; have f5 := fact148 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact119 n02; have f6 := fact149 p; have f7 := fact148 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact150 h; have f5 := fact135 n03; have f6 := fact151 n03; have f7 := fact146 p
  have f8 := fact149 p; have f9 := fact148 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact50 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact24 h; have f6 := fact60 h; have f7 := fact3 h
  have f8 := fact4 h; have f9 := fact5 h; have f10 := fact6 h; have f11 := fact37 h
  have f12 := fact110 n00; have f13 := fact126 n00; have f14 := fact138 n00; have f15 := fact152 p
  have f16 := fact153 p; have f17 := fact154 p; have f18 := fact155 p; have f19 := fact156 p
  have f20 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact6 h; have f1 := fact37 h; have f2 := fact112 n01; have f3 := fact154 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact6 h; have f1 := fact37 h; have f2 := fact119 n02; have f3 := fact158 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact60 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact22 h
  have f8 := fact124 n03; have f9 := fact159 p; have f10 := fact154 p; have f11 := fact156 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 6) : False := by
  have f0 := fact6 h; have f1 := fact37 h; have f2 := fact110 n00; have f3 := fact160 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 6) : False := by
  have f0 := fact50 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact24 h; have f6 := fact16 h; have f7 := fact3 h
  have f8 := fact4 h; have f9 := fact5 h; have f10 := fact6 h; have f11 := fact37 h
  have f12 := fact112 n01; have f13 := fact114 n01; have f14 := fact147 n01; have f15 := fact161 p
  have f16 := fact162 p; have f17 := fact163 p; have f18 := fact164 p; have f19 := fact165 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact60 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact22 h
  have f8 := fact119 n02; have f9 := fact160 p; have f10 := fact166 p; have f11 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 6) : False := by
  have f0 := fact6 h; have f1 := fact37 h; have f2 := fact124 n03; have f3 := fact167 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact1 h; have f1 := fact32 h; have f2 := fact3 h; have f3 := fact5 h
  have f4 := fact110 n00; have f5 := fact168 p; have f6 := fact169 p; have f7 := fact170 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact15 h; have f1 := fact87 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact112 n01; have f7 := fact171 p
  have f8 := fact169 p; have f9 := fact170 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact119 n02; have f7 := fact168 p; have f8 := fact171 p
  have f9 := fact169 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact124 n03; have f6 := fact168 p; have f7 := fact171 p; have f8 := fact169 p
  have f9 := fact170 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact110 n00; have f7 := fact172 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 8) : False := by
  have f0 := fact1 h; have f1 := fact32 h; have f2 := fact3 h; have f3 := fact5 h
  have f4 := fact112 n01; have f5 := fact173 p; have f6 := fact174 p; have f7 := fact175 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact119 n02; have f6 := fact172 p; have f7 := fact173 p; have f8 := fact174 p
  have f9 := fact175 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact124 n03; have f7 := fact172 p; have f8 := fact173 p
  have f9 := fact175 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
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

private theorem cover3 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell15 h n40 n61 n71
  · exact cell16 h n13 n41 n61 p
  · exact cell17 h n13 n42 n61 p
  · exact cell18 h n43 p

private theorem cover4 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell22 h n13 n22 n71 n80
  · exact cell23 h n22 n31 n40 n63 n71 n81
  · exact cell24 h n40 n63 n71 n82
  · exact cell25 h n22 n31 n83

private theorem cover5 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell20 h n20 n31 n40 n63 n71 p
  · exact cell21 h n21 n40 p
  · exact cover4 h n13 n22 n31 n40 n63 n71 o8
  · exact cell26 h n23 n31 n40 n63 n71 p

private theorem cover6 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover5 h n13 n31 n40 n63 n71 o2 o8 p
  · exact cell27 h n41 n63 p
  · exact cell28 h n42 n63 p
  · exact cell18 h n43 p

private theorem cover7 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell14 h n13 n60 n71
  · exact cover3 h n13 n61 n71 o4 p
  · exact cell19 h n13 n31 n62 n71 p
  · exact cover6 h n13 n31 n63 n71 o2 o4 o8 p

private theorem cover8 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (n80 : Neg r 8 0) (o5 : Outside r 5) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell32 h n22 n31 n50 n73 n80
  · exact cell33 h n22 n31 n51 n73 n80
  · exact cell34 h n31 n52 n73 n80
  · exact cell35 h n22 n31 n53 n73 n80

private theorem cover9 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (o5 : Outside r 5) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover8 h n22 n31 n73 n80 o5
  · exact cell36 h n22 n31 n40 n73 n81
  · exact cell37 h n73 n82
  · exact cell25 h n22 n31 n83

private theorem cover10 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell30 h n20 n31
  · exact cell31 h n21 n31 n40 p
  · exact cover9 h n22 n31 n40 n73 o5 o8
  · exact cell38 h n23 n31 n40 n73 p

private theorem cover11 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover10 h n31 n40 n73 o2 o5 o8 p
  · exact cell39 h n41 n73 p
  · exact cell40 h n42 n73
  · exact cell18 h n43 p

private theorem cover12 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell13 h n13 n31 n70
  · exact cover7 h n13 n31 n71 o2 o4 o6 o8 p
  · exact cell29 h n13 n72 p
  · exact cover11 h n31 n73 o2 o4 o5 o8 p

private theorem cover13 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (o1 : Outside r 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell7 h n10 n31 p
  · exact cover2 h n11 n31 o4 p
  · exact cell12 h n12 n31 p
  · exact cover12 h n13 n31 o2 o4 o5 o6 o7 o8 p

private theorem cover14 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell44 h n22 n33 n50 p
  · exact cell45 h n22 n33 n51 n80
  · exact cell46 h n33 n52 p
  · exact cell47 h n22 n33 n40 n53 n60 n80 p

private theorem cover15 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover14 h n22 n33 n40 n60 n80 o5 p
  · exact cell48 h n40 n60 n81
  · exact cell49 h n33 n82
  · exact cell50 h n22 n60 n83 p

private theorem cover16 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell42 h n20 n33 n60 p
  · exact cell43 h n21 n40 n60
  · exact cover15 h n22 n33 n40 n60 o5 o8 p
  · exact cell51 h n23 n40 n60 p

private theorem cover17 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (n80 : Neg r 8 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell56 h n22 n33 n50 n63 n80 p
  · exact cell45 h n22 n33 n51 n80
  · exact cell57 h n52 n63
  · exact cell58 h n22 n33 n40 n53 n63 n80 p

private theorem cover18 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover17 h n22 n33 n40 n63 n80 o5 p
  · exact cell59 h n22 n33 n40 n81
  · exact cell49 h n33 n82
  · exact cell60 h n22 n63 n83 p

private theorem cover19 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell54 h n20 n33 n40 n63 p
  · exact cell55 h n21 n33 n40 p
  · exact cover18 h n22 n33 n40 n63 o5 o8 p
  · exact cell61 h n23 n33 n40 p

private theorem cover20 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o2 : Outside r 2) (o5 : Outside r 5) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover16 h n33 n40 n60 o2 o5 o8 p
  · exact cell52 h n40 n61
  · exact cell53 h n33 n62
  · exact cover19 h n33 n40 n63 o2 o5 o8 p

private theorem cover21 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell65 h n33 n42 n60 n71
  · exact cell66 h n33 n42 n51 n61 p
  · exact cell53 h n33 n62
  · exact cell67 h n33 n42 n63 p

private theorem cover22 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell64 h n33 n42 n51 n70
  · exact cover21 h n33 n42 n51 n71 o6 p
  · exact cell68 h n33 n72
  · exact cell40 h n42 n73

private theorem cover23 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell63 h n33 n42 n50 p
  · exact cover22 h n33 n42 n51 o6 o7 p
  · exact cell69 h n33 n52 p
  · exact cell70 h n42 n53

private theorem cover24 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover20 h n33 n40 o2 o5 o6 o8 p
  · exact cell62 h n33 n41 p
  · exact cover23 h n33 n42 o5 o6 o7 p
  · exact cell71 h n43 p

private theorem cover25 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover1 h n30 o2 o5 p
  · exact cover13 h n31 o1 o2 o4 o5 o6 o7 o8 p
  · exact cell41 h n32 p
  · exact cover24 h n33 o2 o4 o5 o6 o7 o8 p

private theorem cover26 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell72 h n00 p
  · exact cell73 h n01 p
  · exact cell74 h n02 p
  · exact cell75 h n03 p

private theorem cover27 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 2) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell76 h n00 p
  · exact cell77 h n01 p
  · exact cell78 h n02 p
  · exact cell79 h n03 p

private theorem cover28 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell80 h n00 p
  · exact cell81 h n01 p
  · exact cell82 h n02 p
  · exact cell83 h n03 p

private theorem cover29 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 4) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell84 h n00 p
  · exact cell85 h n01 p
  · exact cell86 h n02 p
  · exact cell87 h n03 p

private theorem cover30 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell88 h n00 p
  · exact cell89 h n01 p
  · exact cell90 h n02 p
  · exact cell91 h n03 p

private theorem cover31 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 6) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell92 h n00 p
  · exact cell93 h n01 p
  · exact cell94 h n02 p
  · exact cell95 h n03 p

private theorem cover32 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell96 h n00 p
  · exact cell97 h n01 p
  · exact cell98 h n02 p
  · exact cell99 h n03 p

private theorem cover33 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell100 h n00 p
  · exact cell101 h n01 p
  · exact cell102 h n02 p
  · exact cell103 h n03 p

private theorem valid {r : Register} (h : Regular r true 0) (i : Fin 9) (j : Fin 4) :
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
  exact cover25 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r false 0 (valid h.regular 1) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover26 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r false 0 (valid h.regular 2) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 0 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r false 0 (valid h.regular 3) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover28 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r false 0 (valid h.regular 4) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover29 h (outside 0 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r false 0 (valid h.regular 5) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover30 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r false 0 (valid h.regular 6) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover31 h (outside 0 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r false 0 (valid h.regular 7) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover32 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r false 0 (valid h.regular 8) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover33 h (outside 0 (by tauto)) p

/-- At an admissible register the target and the union of the eight pieces contain the same site. -/
theorem coverage (r : Register) (regular : Regular r true 0) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 9, (corrected r true 1 false i.val).lattice r (-1) false 0) :
    ((corrected r true 1 false 0).contains r false 0) ↔ ∃ i : Fin 8, (corrected r true 1 false (i.val+1)).contains r false 0 := by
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

end FLatticePaper.Tiles.CorrectedRegisterShortOneReverseLowEven
