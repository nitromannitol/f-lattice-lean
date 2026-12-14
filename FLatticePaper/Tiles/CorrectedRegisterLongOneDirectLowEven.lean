import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The elongated corrected diagram, with prefix letter 1, previous sign -1,
sector 0, and even physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterLongOneDirectLowEven

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r true (-1) true i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r false 0 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r false 0 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r true 0
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r 1 false 0

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 10) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,corrected,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Hyp r) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Hyp r) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact2 {r : Register} (b0 : Hyp r) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact3 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact4 {r : Register} (b0 : Neg r 3 0) :
    r.Y - 1 + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact5 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact6 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact7 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact8 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact9 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact10 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact11 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact12 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact13 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact14 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) < 3 ∨ 3 * (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 8

private theorem fact15 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0

private theorem fact16 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact17 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact18 {r : Register} (b0 : Pos r 0) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact19 {r : Register} (b0 : Pos r 0) :
    r.X < 1 + (r.M + (r.S + r.T)) + r.n ∨ 1 - (r.Y + (r.d + r.n)) + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact20 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact21 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact22 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨ r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 0 0

private theorem fact23 {r : Register} (b0 : Neg r 3 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact25 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * r.T < r.X + r.d := by
  normalize_fact b0 7

private theorem fact26 {r : Register} (b0 : Pos r 0) :
    -4 < r.X ∨ r.Y ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact27 {r : Register} (b0 : Pos r 0) :
    -3 < r.X ∨ r.Y ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact28 {r : Register} (b0 : Pos r 0) :
    -2 < r.X ∨ r.Y ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact29 {r : Register} (b0 : Pos r 0) :
    -1 < r.X ∨ r.Y + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact30 {r : Register} (b0 : Pos r 0) :
    r.X ≤ r.M + (r.S + r.T) + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact31 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact33 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact34 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 7

private theorem fact35 {r : Register} (b0 : Neg r 5 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact36 {r : Register} (b0 : Neg r 5 2) :
    r.X < 1 ∨ 2 * r.T < r.Y := by
  normalize_fact b0 6

private theorem fact37 {r : Register} (b0 : Neg r 5 3) :
    r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact38 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact39 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X - r.T + -r.n - r.M := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + r.M) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y - (-1 + r.M) + 2 * r.n) < -1 ∨ -r.T < 1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n)) + r.S := by
  normalize_fact b0 4

private theorem fact42 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact43 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 1 + (r.M + 2 * (r.S + r.T)) ∨ 1 - (r.X + (-r.d + -r.n)) + r.M + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact44 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < r.M + 2 * (r.S + r.T) ∨ 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact45 {r : Register} (b0 : Neg r 2 2) :
    r.X ≤ 4 + (-r.T + -r.S) := by
  normalize_fact b0 0

private theorem fact46 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.T + -r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact47 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - r.M + r.d := by
  normalize_fact b0 7

private theorem fact48 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T + r.n < r.X - (-r.T + -r.S) ∨ r.Y - (-1 + r.M) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact49 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (2 * (r.S + r.T) - 1 + r.M) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact50 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Neg r 1 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact54 {r : Register} (b0 : Hyp r) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact55 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) < r.Y - r.M := by
  normalize_fact b0 6

private theorem fact56 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact57 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y + 2 * r.n) < 1 ∨ r.T < 1 - (r.X + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact58 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d := by
  normalize_fact b0 6

private theorem fact59 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d := by
  normalize_fact b0 7

private theorem fact60 {r : Register} (b0 : Neg r 5 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : Neg r 1 2) :
    r.X < r.M ∨ r.M < r.Y := by
  normalize_fact b0 5

private theorem fact62 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 6

private theorem fact64 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact65 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - (r.M - 1) + 2 * r.n - r.M) := by
  normalize_fact b0 0

private theorem fact66 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact67 {r : Register} (b0 : Neg r 7 2) :
    r.X < r.M - r.T := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Neg r 7 3) :
    r.T + r.n < r.X - (r.M - r.T) := by
  normalize_fact b0 0

private theorem fact69 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T + r.n < r.X - r.M ∨ r.Y - r.M + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact70 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (-r.T + -r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y - (-1 + r.M) + (r.d + r.n)) := by
  normalize_fact b0 6

private theorem fact71 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -(4 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 0 1

private theorem fact72 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -(3 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 0 2

private theorem fact73 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -(2 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 0 3

private theorem fact74 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d + r.M + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact75 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (-r.T + -r.S) + -r.n) < -1 ∨ r.Y - (-1 + r.M) + (r.d + r.n) < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact76 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - 2 * r.T + 2 * r.n - r.M) := by
  normalize_fact b0 0

private theorem fact77 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S < r.Y - 2 * r.T + 2 * r.n - r.M ∨ 0 < r.n + r.d + (r.M - r.T + 1 + (r.T - r.M) - r.X) := by
  normalize_fact b0 5

private theorem fact78 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S - (r.Y - 2 * r.T + 2 * r.n - r.M) < 1 ∨ r.T < r.n + r.d + (r.M - r.T + 1 + (r.T - r.M) - r.X) := by
  normalize_fact b0 6

private theorem fact79 {r : Register} (b0 : Neg r 8 2) :
    r.X < r.M - r.T + 1 + (r.T - r.M) := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact81 {r : Register} (b0 : Neg r 8 3) :
    r.T + r.n < r.X - (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 0

private theorem fact82 {r : Register} (b0 : Pos r 0) :
    r.X < 4 + (r.M + (r.S + r.T)) + r.n ∨ 4 * (r.M + 2 * (r.S + r.T)) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact83 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact84 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M + 2 * r.n) < 1 ∨ r.S + r.T < 1 - (r.X - r.M + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact85 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 6

private theorem fact86 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 7

private theorem fact87 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S < r.Y - (r.M - 1) + 2 * r.n - r.M ∨ 0 < r.n + r.d + (r.M - r.T - r.X) := by
  normalize_fact b0 5

private theorem fact88 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact89 {r : Register} (b0 : Neg r 6 2) :
    r.X ≤ 4 + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 0

private theorem fact90 {r : Register} (b0 : Neg r 6 3) :
    r.T ≤ 4 + (r.X - (r.M + 1 - r.T - 1) + -r.n) := by
  normalize_fact b0 0

private theorem fact91 {r : Register} (b0 : Neg r 6 3) :
    r.T + r.n < r.X - (r.M + 1 - r.T - 1) ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact92 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X - r.M + -r.n) < -1 ∨ r.Y - r.M + (r.d + r.n) < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact93 {r : Register} (b0 : Pos r 0) :
    r.X < 3 + (r.M + (r.S + r.T)) + r.n ∨ 3 * (r.M + 2 * (r.S + r.T)) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact94 {r : Register} (b0 : Pos r 0) :
    r.X < 2 + (r.M + (r.S + r.T)) + r.n ∨ 2 * (r.M + 2 * (r.S + r.T)) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact95 {r : Register} (b0 : Pos r 0) :
    1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ r.M + (r.S + r.T) := by
  normalize_fact b0 0 6

private theorem fact96 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (2 * (r.S + r.T) - 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0

private theorem fact97 {r : Register} (b0 : Neg r 4 2) :
    r.X < 1 - r.T - r.S := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact99 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact100 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (1 - r.T - r.S) + -r.n - r.M := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M - 1) + 2 * r.n - r.M) < 1 ∨ r.T < r.n + r.d + (r.M - r.T - r.X) := by
  normalize_fact b0 6

private theorem fact102 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) < 1 ∨ 2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) := by
  normalize_fact b0 6

private theorem fact103 {r : Register} (b0 : Hyp r) :
    2 * r.S < r.Y - 2 * r.T + 2 * r.n - r.M ∨ r.Y - 2 * r.T + 2 * r.n - r.M < 2 * r.S ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) := by
  normalize_fact gap b0 8 1 0 0 0

private theorem fact104 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 4 + (r.M + 2 * (r.S + r.T)) ∨ 4 * (r.M + (r.S + r.T)) + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact105 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 3 + (r.M + 2 * (r.S + r.T)) ∨ 3 * (r.M + (r.S + r.T)) + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 2

private theorem fact106 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 2 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (r.M + (r.S + r.T)) + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 3

private theorem fact107 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ 0 < r.X - r.M + r.d := by
  normalize_fact b0 5

private theorem fact108 {r : Register} (b0 : Pos r 9) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact109 {r : Register} (b0 : Pos r 9) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ r.M + (r.S + r.T) := by
  normalize_fact b0 0 6

private theorem fact110 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) + 2 * r.n ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact111 {r : Register} (b0 : Pos r 9) :
    -r.T ≤ r.X + 4 + r.S := by
  normalize_fact b0 2 0

private theorem fact112 {r : Register} (b0 : Pos r 9) :
    r.X ≤ r.M + (r.S + r.T) + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact113 {r : Register} (b0 : Pos r 9) :
    r.X - (-r.T + -r.S) < 1 + (r.M + (r.S + r.T)) + r.n ∨ 1 - (r.Y - (r.M - 1) + (r.d + r.n)) + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact114 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M + 2 * r.n) < 2 ∨ 2 * (r.S + r.T) < 1 - (r.X - r.M + (-r.d + -r.n)) := by
  normalize_fact b0 7

private theorem fact115 {r : Register} (b0 : Pos r 9) :
    -r.T < r.X + r.S ∨ r.Y ≤ r.M - 1 := by
  normalize_fact b0 2 5

private theorem fact116 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) + 2 * r.n < 1 + (r.M + 2 * (r.S + r.T)) ∨ 1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n)) + r.M + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact117 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * (r.S + r.T) - 1 + r.M) + 2 * r.n ∨ r.Y - (2 * (r.S + r.T) - 1 + r.M) + 2 * r.n < r.M ∨ r.X - (1 - r.T - r.S) + (-r.d + -r.n) ≤ r.S ∨ r.S + r.M ≤ r.X - (1 - r.T - r.S) + (-r.d + -r.n) := by
  normalize_fact gap b0 4 1 0 0 1

private theorem fact118 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n ∨ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact119 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n) < 1 ∨ r.T < 1 - (r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact120 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact121 {r : Register} (b0 : Pos r 9) :
    r.X - (-r.T + -r.S) < 4 + (r.M + (r.S + r.T)) + r.n ∨ 4 * (r.M + 2 * (r.S + r.T)) + 1 ≤ r.Y - (r.M - 1) + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact122 {r : Register} (b0 : Pos r 9) :
    r.X - (-r.T + -r.S) < 3 + (r.M + (r.S + r.T)) + r.n ∨ 3 * (r.M + 2 * (r.S + r.T)) + 1 ≤ r.Y - (r.M - 1) + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact123 {r : Register} (b0 : Pos r 9) :
    r.X - (-r.T + -r.S) < 2 + (r.M + (r.S + r.T)) + r.n ∨ 2 * (r.M + 2 * (r.S + r.T)) + 1 ≤ r.Y - (r.M - 1) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact124 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + 1 - r.T - 1) + -r.n) < -1 ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact125 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < -4 ∨ -(4 * r.T) < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 1

private theorem fact126 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y - (-1 + r.M) + 2 * r.n) < 1 ∨ r.S + r.T < 1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact127 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) < 1 ∨ 2 * (r.S + r.T) < r.Y - (-1 + r.M) := by
  normalize_fact b0 6

private theorem fact128 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - r.M := by
  normalize_fact b0 7

private theorem fact129 {r : Register} (b0 : Pos r 9) :
    -r.T < 4 + r.X + r.S ∨ 4 * (r.M + 2 * (r.S + r.T)) + r.Y ≤ r.M - 1 := by
  normalize_fact b0 2 1

private theorem fact130 {r : Register} (b0 : Pos r 9) :
    -r.T < 3 + r.X + r.S ∨ 3 * (r.M + 2 * (r.S + r.T)) + r.Y ≤ r.M - 1 := by
  normalize_fact b0 2 2

private theorem fact131 {r : Register} (b0 : Pos r 9) :
    -r.T < 2 + r.X + r.S ∨ 2 * (r.M + 2 * (r.S + r.T)) + r.Y ≤ r.M - 1 := by
  normalize_fact b0 2 3

private theorem fact132 {r : Register} (b0 : Pos r 9) :
    -r.T < 1 + r.X + r.S ∨ r.Y - (r.M - 1) + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact133 {r : Register} (b0 : Neg r 2 2) :
    r.X + r.S < -r.T ∨ r.M < 1 + r.Y := by
  normalize_fact b0 5

private theorem fact134 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 6

private theorem fact135 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) + 2 * r.n < r.M + 2 * (r.S + r.T) ∨ 1 ≤ r.X - (-r.T + -r.S) + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact136 {r : Register} (b0 : Hyp r) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.Y - r.M + (r.d - r.n) < 0 ∨ r.X - r.M + r.d ≤ -r.M ∨ 0 ≤ r.X - r.M + r.d := by
  normalize_fact gap b0 1 0 0 (-1) 0

private theorem fact137 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) := by
  normalize_fact b0 0

private theorem fact138 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact139 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact140 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact141 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact142 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M + 2 * r.n < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - r.M + (-r.d + -r.n)) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact143 {r : Register} (b0 : Pos r 1) :
    r.M < 4 + r.X ∨ 4 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 1

private theorem fact144 {r : Register} (b0 : Pos r 1) :
    r.M < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 2

private theorem fact145 {r : Register} (b0 : Pos r 1) :
    r.M < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact146 {r : Register} (b0 : Pos r 1) :
    r.M < 1 + r.X ∨ 2 * (r.S + r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact147 {r : Register} (b0 : Pos r 1) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact148 {r : Register} (b0 : Pos r 1) :
    r.X ≤ r.S + r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact149 {r : Register} (b0 : Neg r 0 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact150 {r : Register} (b0 : Pos r 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact151 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact152 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) - (r.X + -r.n) < -1 ∨ -(2 * (r.S + r.T)) < 1 - (r.Y + (r.d + r.n)) + r.M := by
  normalize_fact b0 4

private theorem fact153 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact154 {r : Register} (b0 : Pos r 1) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact155 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M + 2 * r.n < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact156 {r : Register} (b0 : Pos r 1) :
    r.X - r.M < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - r.M + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact157 {r : Register} (b0 : Pos r 1) :
    r.X - r.M < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - r.M + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact158 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact159 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.M + (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 6

private theorem fact160 {r : Register} (b0 : Pos r 2) :
    0 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact161 {r : Register} (b0 : Pos r 2) :
    r.Y - (-1 + r.M) + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact162 {r : Register} (b0 : Pos r 2) :
    -r.T ≤ r.X + 4 + r.S := by
  normalize_fact b0 2 0

private theorem fact163 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact164 {r : Register} (b0 : Pos r 2) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact165 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact166 {r : Register} (b0 : Neg r 9 2) :
    r.X ≤ 4 + (-r.T + -r.S) := by
  normalize_fact b0 0

private theorem fact167 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.S < -r.T ∨ r.M - 1 < r.Y := by
  normalize_fact b0 5

private theorem fact168 {r : Register} (b0 : Neg r 9 2) :
    r.X - (-r.T + -r.S) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y - (r.M - 1) := by
  normalize_fact b0 6

private theorem fact169 {r : Register} (b0 : Pos r 2) :
    r.Y - (-1 + r.M) + 2 * r.n < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact170 {r : Register} (b0 : Pos r 2) :
    r.Y - (-1 + r.M) + 2 * r.n < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + (-r.d + -r.n) := by
  normalize_fact b0 1 2

private theorem fact171 {r : Register} (b0 : Pos r 2) :
    r.Y - (-1 + r.M) + 2 * r.n < 2 * (r.S + r.T) ∨ 1 ≤ r.X - (-r.T + -r.S) + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact172 {r : Register} (b0 : Pos r 2) :
    -r.T < 2 + r.X + r.S ∨ 1 + (2 * (2 * (r.S + r.T)) + r.Y) ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact173 {r : Register} (b0 : Pos r 2) :
    -r.T < 1 + r.X + r.S ∨ 1 + (2 * (r.S + r.T) + r.Y) ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact174 {r : Register} (b0 : Pos r 2) :
    -r.T < r.X + r.S ∨ 1 + r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact175 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) ≤ 4 + (r.X - (-r.T + -r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact176 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S + r.M ∨ r.S + 2 * r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 1 1

private theorem fact177 {r : Register} (b0 : Hyp r) :
    r.S < r.X - r.T + -r.n - r.M ∨ r.X - r.T + -r.n - r.M < r.S ∨ r.Y - 1 + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 + (r.d + r.n) := by
  normalize_fact gap b0 3 3 0 0 0

private theorem fact178 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.M + (r.S + r.T) < r.X + r.d := by
  normalize_fact b0 6

private theorem fact179 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * (r.M + (r.S + r.T)) < r.X + r.d := by
  normalize_fact b0 7

private theorem fact180 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact181 {r : Register} (b0 : Pos r 3) :
    r.Y - 1 + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact182 {r : Register} (b0 : Pos r 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact183 {r : Register} (b0 : Pos r 3) :
    r.X ≤ r.S + r.M + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact184 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact185 {r : Register} (b0 : Pos r 4) :
    r.Y - (2 * (r.S + r.T) - 1 + r.M) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact186 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * (r.S + r.T) - 1 + r.M) + 2 * r.n ∨ r.Y - (2 * (r.S + r.T) - 1 + r.M) + 2 * r.n < r.M ∨ r.X - (1 - r.T - r.S) + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (1 - r.T - r.S) + (-r.d + -r.n) := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact187 {r : Register} (b0 : Hyp r) :
    1 - r.T - r.S < r.X ∨ r.X < 1 - r.T - r.S ∨ r.Y ≤ 2 * (r.S + r.T) - 1 + r.M ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1 + r.M) := by
  normalize_fact gap b0 4 2 0 0 0

private theorem fact188 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) < r.Y - (r.M - 1) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact189 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) - (r.Y - (r.M - 1) + 2 * r.n) < 1 ∨ r.M + (r.S + r.T) < 1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact190 {r : Register} (b0 : Pos r 4) :
    1 ≤ r.X + r.S + r.T := by
  normalize_fact b0 2 0

private theorem fact191 {r : Register} (b0 : Pos r 4) :
    r.X ≤ r.S + r.M + r.n + (1 - r.T - r.S) := by
  normalize_fact b0 3 0

private theorem fact192 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact193 {r : Register} (b0 : Pos r 5) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact194 {r : Register} (b0 : Pos r 5) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact195 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact196 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact197 {r : Register} (b0 : Neg r 0 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact198 {r : Register} (b0 : Neg r 0 2) :
    r.X < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact199 {r : Register} (b0 : Pos r 5) :
    r.Y + 2 * r.n < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact200 {r : Register} (b0 : Pos r 5) :
    r.Y + 2 * r.n < 2 * r.T ∨ 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact201 {r : Register} (b0 : Pos r 5) :
    -1 < r.X ∨ r.Y ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact202 {r : Register} (b0 : Pos r 5) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact203 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact204 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) := by
  normalize_fact b0 1 2

private theorem fact205 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) := by
  normalize_fact b0 1 3

private theorem fact206 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) := by
  normalize_fact b0 1 4

private theorem fact207 {r : Register} (b0 : Pos r 6) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact208 {r : Register} (b0 : Pos r 6) :
    r.X ≤ r.T + 4 + r.n + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 3 0

private theorem fact209 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) - (r.X - (-r.T + -r.S) + -r.n) < -1 ∨ -(2 * (r.S + r.T)) < 1 - (r.Y - (r.M - 1) + (r.d + r.n)) + r.M := by
  normalize_fact b0 4

private theorem fact210 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) + r.n < r.X - (-r.T + -r.S) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact211 {r : Register} (b0 : Pos r 6) :
    1 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) ∨ r.X - (r.M + 1 - r.T - 1) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact212 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact213 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact214 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + 1 - r.T - 1) < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact215 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + 1 - r.T - 1) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact216 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact217 {r : Register} (b0 : Pos r 7) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact218 {r : Register} (b0 : Pos r 7) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact219 {r : Register} (b0 : Pos r 7) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 2 * r.S + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact220 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact221 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 2 * r.n) < 1 ∨ r.M + (r.S + r.T) < 1 - (r.X + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact222 {r : Register} (b0 : Pos r 8) :
    r.Y - 2 * r.T + 2 * r.n - r.M < 1 + 2 * r.S ∨ r.n + r.d + (r.M - r.T + 1 + (r.T - r.M) - r.X) ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact223 {r : Register} (b0 : Pos r 8) :
    r.Y - 2 * r.T + 2 * r.n - r.M < 2 * r.S ∨ r.n + r.d + (r.M - r.T + 1 + (r.T - r.M) - r.X) ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact224 {r : Register} (b0 : Pos r 8) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact225 {r : Register} (b0 : Pos r 8) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact226 {r : Register} (b0 : Pos r 8) :
    r.Y - 2 * r.T + 2 * r.n ≤ 2 * r.S + 4 + r.M := by
  normalize_fact b0 1 0

private theorem cell0 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 n30; have f5 := fact5 p; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact9 h; have f4 := fact2 h
  have f5 := fact10 h; have f6 := fact11 h; have f7 := fact12 h; have f8 := fact13 n20
  have f9 := fact14 n20; have f10 := fact15 n31; have f11 := fact16 p; have f12 := fact17 p
  have f13 := fact18 p; have f14 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact20 h
  have f4 := fact2 h; have f5 := fact10 h; have f6 := fact21 h; have f7 := fact3 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact22 h; have f11 := fact13 n20
  have f12 := fact23 n32; have f13 := fact24 n50; have f14 := fact25 n50; have f15 := fact16 p
  have f16 := fact5 p; have f17 := fact17 p; have f18 := fact6 p; have f19 := fact26 p
  have f20 := fact27 p; have f21 := fact28 p; have f22 := fact29 p; have f23 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact13 n20; have f6 := fact31 n51; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact1 h
  have f4 := fact20 h; have f5 := fact32 h; have f6 := fact2 h; have f7 := fact10 h
  have f8 := fact21 h; have f9 := fact3 h; have f10 := fact11 h; have f11 := fact12 h
  have f12 := fact33 h; have f13 := fact34 n20; have f14 := fact23 n32; have f15 := fact35 n52
  have f16 := fact36 n52; have f17 := fact16 p; have f18 := fact5 p; have f19 := fact17 p
  have f20 := fact6 p; have f21 := fact26 p; have f22 := fact27 p; have f23 := fact28 p
  have f24 := fact29 p; have f25 := fact18 p; have f26 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact20 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact23 n32; have f6 := fact37 n53; have f7 := fact5 p
  have f8 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact10 h; have f2 := fact11 h; have f3 := fact12 h
  have f4 := fact13 n20; have f5 := fact39 n33; have f6 := fact6 p; have f7 := fact30 p
  have f8 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact1 h; have f4 := fact9 h
  have f5 := fact32 h; have f6 := fact2 h; have f7 := fact10 h; have f8 := fact21 h
  have f9 := fact3 h; have f10 := fact11 h; have f11 := fact40 n21; have f12 := fact41 n21
  have f13 := fact42 n21; have f14 := fact16 p; have f15 := fact43 p; have f16 := fact44 p
  have f17 := fact26 p; have f18 := fact27 p; have f19 := fact28 p; have f20 := fact29 p
  have f21 := fact18 p; have f22 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact11 h; have f7 := fact45 n22
  have f8 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact46 n23; have f5 := fact4 n30; have f6 := fact5 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact11 h; have f6 := fact47 n10; have f7 := fact48 n23
  have f8 := fact15 n31; have f9 := fact49 n40; have f10 := fact50 n80; have f11 := fact16 p
  have f12 := fact17 p; have f13 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n80 : Neg r 8 0) : False := by
  have f0 := fact7 h; have f1 := fact8 h; have f2 := fact9 h; have f3 := fact11 h
  have f4 := fact51 n11; have f5 := fact15 n31; have f6 := fact49 n40; have f7 := fact50 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n50 : Neg r 5 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact8 h; have f2 := fact9 h; have f3 := fact52 n12
  have f4 := fact15 n31; have f5 := fact53 n50; have f6 := fact50 n80; have f7 := fact6 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact7 h; have f2 := fact0 h; have f3 := fact8 h
  have f4 := fact54 h; have f5 := fact9 h; have f6 := fact32 h; have f7 := fact2 h
  have f8 := fact10 h; have f9 := fact3 h; have f10 := fact33 h; have f11 := fact52 n12
  have f12 := fact55 n12; have f13 := fact48 n23; have f14 := fact15 n31; have f15 := fact49 n40
  have f16 := fact31 n51; have f17 := fact56 n51; have f18 := fact57 n51; have f19 := fact50 n80
  have f20 := fact58 n80; have f21 := fact59 n80; have f22 := fact17 p; have f23 := fact29 p
  have f24 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n52 : Neg r 5 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact7 h; have f2 := fact0 h; have f3 := fact8 h
  have f4 := fact54 h; have f5 := fact9 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact33 h; have f11 := fact52 n12
  have f12 := fact46 n23; have f13 := fact48 n23; have f14 := fact15 n31; have f15 := fact60 n52
  have f16 := fact36 n52; have f17 := fact50 n80; have f18 := fact58 n80; have f19 := fact16 p
  have f20 := fact29 p; have f21 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n53 : Neg r 5 3) (n70 : Neg r 7 0) : False := by
  have f0 := fact38 h; have f1 := fact7 h; have f2 := fact0 h; have f3 := fact9 h
  have f4 := fact2 h; have f5 := fact10 h; have f6 := fact12 h; have f7 := fact61 n12
  have f8 := fact15 n31; have f9 := fact37 n53; have f10 := fact62 n70; have f11 := fact63 n70
  have f12 := fact64 n70; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact21 h
  have f4 := fact11 h; have f5 := fact52 n12; have f6 := fact46 n23; have f7 := fact15 n31
  have f8 := fact65 n71; have f9 := fact50 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n53 : Neg r 5 3) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact7 h; have f1 := fact2 h; have f2 := fact10 h; have f3 := fact3 h
  have f4 := fact15 n31; have f5 := fact66 n53; have f6 := fact67 n72; have f7 := fact50 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n40 : Neg r 4 0) (n73 : Neg r 7 3) : False := by
  have f0 := fact38 h; have f1 := fact20 h; have f2 := fact55 n12; have f3 := fact49 n40
  have f4 := fact68 n73; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact2 h
  have f4 := fact11 h; have f5 := fact69 n13; have f6 := fact15 n31; have f7 := fact49 n40
  have f8 := fact50 n80; have f9 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact20 h
  have f4 := fact2 h; have f5 := fact10 h; have f6 := fact3 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact22 h; have f10 := fact46 n23; have f11 := fact70 n23
  have f12 := fact23 n32; have f13 := fact49 n40; have f14 := fact24 n50; have f15 := fact25 n50
  have f16 := fact50 n80; have f17 := fact5 p; have f18 := fact6 p; have f19 := fact28 p
  have f20 := fact29 p; have f21 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact9 h
  have f4 := fact32 h; have f5 := fact2 h; have f6 := fact10 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact46 n23; have f10 := fact48 n23; have f11 := fact23 n32
  have f12 := fact49 n40; have f13 := fact31 n51; have f14 := fact56 n51; have f15 := fact57 n51
  have f16 := fact50 n80; have f17 := fact58 n80; have f18 := fact59 n80; have f19 := fact28 p
  have f20 := fact29 p; have f21 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact54 h; have f3 := fact1 h
  have f4 := fact20 h; have f5 := fact9 h; have f6 := fact2 h; have f7 := fact10 h
  have f8 := fact3 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact46 n23
  have f12 := fact70 n23; have f13 := fact23 n32; have f14 := fact49 n40; have f15 := fact60 n52
  have f16 := fact36 n52; have f17 := fact50 n80; have f18 := fact58 n80; have f19 := fact5 p
  have f20 := fact6 p; have f21 := fact28 p; have f22 := fact29 p; have f23 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact20 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact12 h; have f7 := fact46 n23
  have f8 := fact23 n32; have f9 := fact49 n40; have f10 := fact66 n53; have f11 := fact37 n53
  have f12 := fact50 n80; have f13 := fact16 p; have f14 := fact71 p; have f15 := fact72 p
  have f16 := fact73 p; have f17 := fact74 p; have f18 := fact5 p; have f19 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact2 h; have f3 := fact11 h
  have f4 := fact39 n33; have f5 := fact49 n40; have f6 := fact50 n80; have f7 := fact16 p
  have f8 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact9 h; have f4 := fact2 h
  have f5 := fact10 h; have f6 := fact3 h; have f7 := fact11 h; have f8 := fact75 n23
  have f9 := fact49 n40; have f10 := fact76 n81; have f11 := fact77 n81; have f12 := fact78 n81
  have f13 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact20 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact11 h; have f7 := fact46 n23
  have f8 := fact70 n23; have f9 := fact49 n40; have f10 := fact79 n82; have f11 := fact5 p
  have f12 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact11 h; have f5 := fact33 h; have f6 := fact80 n10; have f7 := fact47 n10
  have f8 := fact15 n31; have f9 := fact49 n40; have f10 := fact81 n83; have f11 := fact16 p
  have f12 := fact17 p; have f13 := fact82 p; have f14 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) (n83 : Neg r 8 3) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact21 h; have f6 := fact11 h; have f7 := fact51 n11
  have f8 := fact83 n11; have f9 := fact84 n11; have f10 := fact49 n40; have f11 := fact81 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n70 : Neg r 7 0) (n83 : Neg r 8 3) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact9 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact61 n12; have f6 := fact15 n31; have f7 := fact62 n70
  have f8 := fact63 n70; have f9 := fact64 n70; have f10 := fact81 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact32 h
  have f4 := fact2 h; have f5 := fact10 h; have f6 := fact55 n12; have f7 := fact49 n40
  have f8 := fact85 n60; have f9 := fact86 n60; have f10 := fact65 n71; have f11 := fact87 n71
  have f12 := fact81 n83; have f13 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n40 : Neg r 4 0) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (n83 : Neg r 8 3) : False := by
  have f0 := fact7 h; have f1 := fact8 h; have f2 := fact9 h; have f3 := fact52 n12
  have f4 := fact49 n40; have f5 := fact88 n61; have f6 := fact65 n71; have f7 := fact81 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (n83 : Neg r 8 3) : False := by
  have f0 := fact7 h; have f1 := fact9 h; have f2 := fact10 h; have f3 := fact33 h
  have f4 := fact49 n40; have f5 := fact89 n62; have f6 := fact65 n71; have f7 := fact81 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (n83 : Neg r 8 3) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact20 h
  have f4 := fact32 h; have f5 := fact2 h; have f6 := fact33 h; have f7 := fact55 n12
  have f8 := fact49 n40; have f9 := fact90 n63; have f10 := fact91 n63; have f11 := fact65 n71
  have f12 := fact87 n71; have f13 := fact81 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact67 n72; have f6 := fact81 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact33 h; have f6 := fact92 n13; have f7 := fact69 n13
  have f8 := fact46 n23; have f9 := fact15 n31; have f10 := fact49 n40; have f11 := fact81 n83
  have f12 := fact16 p; have f13 := fact82 p; have f14 := fact93 p; have f15 := fact94 p
  have f16 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact20 h; have f1 := fact23 n32; have f2 := fact81 n83; clear * - f0 f1 f2
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact10 h; have f3 := fact11 h
  have f4 := fact80 n10; have f5 := fact39 n33; have f6 := fact49 n40; have f7 := fact81 n83
  have f8 := fact30 p; have f9 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact10 h; have f3 := fact11 h
  have f4 := fact51 n11; have f5 := fact83 n11; have f6 := fact39 n33; have f7 := fact49 n40
  have f8 := fact81 n83; have f9 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact11 h; have f6 := fact52 n12; have f7 := fact39 n33
  have f8 := fact81 n83; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact20 h; have f2 := fact10 h; have f3 := fact92 n13
  have f4 := fact39 n33; have f5 := fact49 n40; have f6 := fact81 n83; have f7 := fact95 p
  have f8 := fact17 p; have f9 := fact30 p; have f10 := fact82 p; have f11 := fact93 p
  have f12 := fact94 p; have f13 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact12 h; have f1 := fact96 n41; have f2 := fact17 p; clear * - f0 f1 f2
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n42 : Neg r 4 2) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact11 h; have f7 := fact46 n23
  have f8 := fact97 n42; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact9 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact80 n10; have f6 := fact98 n10; have f7 := fact47 n10
  have f8 := fact15 n31; have f9 := fact99 n60; have f10 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact51 n11; have f6 := fact99 n60; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact9 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact61 n12; have f6 := fact46 n23; have f7 := fact15 n31
  have f8 := fact62 n70; have f9 := fact63 n70; have f10 := fact64 n70
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n43 : Neg r 4 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact9 h
  have f4 := fact32 h; have f5 := fact2 h; have f6 := fact10 h; have f7 := fact3 h
  have f8 := fact52 n12; have f9 := fact55 n12; have f10 := fact46 n23; have f11 := fact100 n43
  have f12 := fact99 n60; have f13 := fact85 n60; have f14 := fact86 n60; have f15 := fact65 n71
  have f16 := fact87 n71; have f17 := fact101 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact20 h; have f1 := fact100 n43; have f2 := fact67 n72; clear * - f0 f1 f2
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact20 h; have f2 := fact3 h; have f3 := fact55 n12
  have f4 := fact68 n73; have f5 := fact17 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact69 n13; have f7 := fact15 n31
  have f8 := fact99 n60; have f9 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n50 : Neg r 5 0) (n60 : Neg r 6 0) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact8 h; have f1 := fact54 h; have f2 := fact1 h; have f3 := fact20 h
  have f4 := fact9 h; have f5 := fact3 h; have f6 := fact12 h; have f7 := fact22 h
  have f8 := fact23 n32; have f9 := fact100 n43; have f10 := fact24 n50; have f11 := fact25 n50
  have f12 := fact99 n60; have f13 := fact62 n70; have f14 := fact16 p; have f15 := fact71 p
  have f16 := fact5 p; have f17 := fact17 p; have f18 := fact6 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact7 h; have f1 := fact9 h; have f2 := fact10 h; have f3 := fact23 n32
  have f4 := fact100 n43; have f5 := fact31 n51; have f6 := fact62 n70
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n52 : Neg r 5 2) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact100 n43; have f6 := fact60 n52; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact54 h; have f1 := fact20 h; have f2 := fact9 h; have f3 := fact3 h
  have f4 := fact23 n32; have f5 := fact37 n53; have f6 := fact5 p; have f7 := fact6 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact9 h
  have f4 := fact32 h; have f5 := fact2 h; have f6 := fact23 n32; have f7 := fact100 n43
  have f8 := fact99 n60; have f9 := fact85 n60; have f10 := fact65 n71; have f11 := fact87 n71
  have f12 := fact101 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact23 n32; have f6 := fact68 n73; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact39 n33; have f6 := fact99 n60; have f7 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact88 n61; have f7 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact54 h; have f1 := fact1 h; have f2 := fact20 h; have f3 := fact9 h
  have f4 := fact3 h; have f5 := fact12 h; have f6 := fact100 n43; have f7 := fact102 n62
  have f8 := fact43 p; have f9 := fact30 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact20 h; have f2 := fact12 h; have f3 := fact4 n30
  have f4 := fact90 n63; have f5 := fact5 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact9 h; have f4 := fact2 h
  have f5 := fact10 h; have f6 := fact21 h; have f7 := fact11 h; have f8 := fact80 n10
  have f9 := fact47 n10; have f10 := fact15 n31; have f11 := fact100 n43; have f12 := fact16 p
  have f13 := fact17 p; have f14 := fact30 p; have f15 := fact82 p; have f16 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact11 h; have f7 := fact33 h
  have f8 := fact103 h; have f9 := fact51 n11; have f10 := fact83 n11; have f11 := fact84 n11
  have f12 := fact15 n31; have f13 := fact100 n43; have f14 := fact91 n63; have f15 := fact43 p
  have f16 := fact6 p; have f17 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n70 : Neg r 7 0) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact9 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact61 n12; have f6 := fact46 n23; have f7 := fact15 n31
  have f8 := fact100 n43; have f9 := fact62 n70; have f10 := fact64 n70
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact7 h; have f2 := fact20 h; have f3 := fact32 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact12 h; have f7 := fact52 n12
  have f8 := fact55 n12; have f9 := fact15 n31; have f10 := fact91 n63; have f11 := fact65 n71
  have f12 := fact16 p; have f13 := fact17 p; have f14 := fact104 p; have f15 := fact105 p
  have f16 := fact106 p; have f17 := fact43 p; have f18 := fact6 p; have f19 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact20 h; have f2 := fact12 h; have f3 := fact52 n12
  have f4 := fact55 n12; have f5 := fact15 n31; have f6 := fact68 n73; have f7 := fact16 p
  have f8 := fact17 p; have f9 := fact104 p; have f10 := fact105 p; have f11 := fact106 p
  have f12 := fact43 p; have f13 := fact6 p; have f14 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact92 n13; have f7 := fact69 n13
  have f8 := fact46 n23; have f9 := fact15 n31; have f10 := fact100 n43; have f11 := fact16 p
  have f12 := fact43 p; have f13 := fact30 p; have f14 := fact82 p; have f15 := fact93 p
  have f16 := fact94 p; have f17 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact23 n32; have f6 := fact90 n63; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact12 h; have f3 := fact80 n10
  have f4 := fact39 n33; have f5 := fact100 n43; have f6 := fact17 p; have f7 := fact30 p
  have f8 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact11 h; have f6 := fact12 h; have f7 := fact83 n11
  have f8 := fact39 n33; have f9 := fact43 p; have f10 := fact6 p; have f11 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (n43 : Neg r 4 3) : False := by
  have f0 := fact20 h; have f1 := fact11 h; have f2 := fact12 h; have f3 := fact52 n12
  have f4 := fact39 n33; have f5 := fact100 n43; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact8 h; have f2 := fact54 h; have f3 := fact1 h
  have f4 := fact20 h; have f5 := fact9 h; have f6 := fact3 h; have f7 := fact92 n13
  have f8 := fact39 n33; have f9 := fact100 n43; have f10 := fact90 n63; have f11 := fact95 p
  have f12 := fact43 p; have f13 := fact30 p; have f14 := fact82 p; have f15 := fact93 p
  have f16 := fact94 p; have f17 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact9 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact80 n10; have f9 := fact107 n10; have f10 := fact98 n10; have f11 := fact108 p
  have f12 := fact109 p; have f13 := fact110 p; have f14 := fact111 p; have f15 := fact112 p
  have f16 := fact113 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact9 h; have f4 := fact2 h
  have f5 := fact10 h; have f6 := fact21 h; have f7 := fact11 h; have f8 := fact51 n11
  have f9 := fact114 n11; have f10 := fact49 n40; have f11 := fact110 p; have f12 := fact115 p
  have f13 := fact113 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact9 h; have f3 := fact3 h
  have f4 := fact96 n41; have f5 := fact116 p; have f6 := fact112 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact10 h; have f2 := fact11 h; have f3 := fact12 h
  have f4 := fact51 n11; have f5 := fact97 n42; have f6 := fact111 p; have f7 := fact115 p
  have f8 := fact112 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact21 h; have f6 := fact3 h; have f7 := fact11 h
  have f8 := fact117 h; have f9 := fact51 n11; have f10 := fact100 n43; have f11 := fact118 n61
  have f12 := fact119 n61; have f13 := fact120 p; have f14 := fact116 p; have f15 := fact111 p
  have f16 := fact112 p; have f17 := fact121 p; have f18 := fact122 p; have f19 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact20 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact100 n43; have f6 := fact102 n62; have f7 := fact116 p
  have f8 := fact112 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact21 h; have f6 := fact3 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact84 n11; have f10 := fact100 n43; have f11 := fact90 n63
  have f12 := fact124 n63; have f13 := fact91 n63; have f14 := fact120 p; have f15 := fact116 p
  have f16 := fact111 p; have f17 := fact112 p; have f18 := fact121 p; have f19 := fact122 p
  have f20 := fact123 p; have f21 := fact113 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact12 h; have f1 := fact4 n30; have f2 := fact120 p; clear * - f0 f1 f2
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n70 : Neg r 7 0) (p : Pos r 9) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact9 h; have f4 := fact2 h
  have f5 := fact10 h; have f6 := fact21 h; have f7 := fact11 h; have f8 := fact61 n12
  have f9 := fact15 n31; have f10 := fact62 n70; have f11 := fact125 n70; have f12 := fact64 n70
  have f13 := fact120 p; have f14 := fact113 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact7 h; have f1 := fact8 h; have f2 := fact9 h; have f3 := fact11 h
  have f4 := fact13 n20; have f5 := fact15 n31; have f6 := fact49 n40; have f7 := fact65 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact11 h; have f6 := fact55 n12; have f7 := fact126 n21
  have f8 := fact15 n31; have f9 := fact49 n40; have f10 := fact65 n71; have f11 := fact120 p
  have f12 := fact110 p; have f13 := fact115 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact2 h
  have f4 := fact11 h; have f5 := fact127 n22; have f6 := fact15 n31; have f7 := fact49 n40
  have f8 := fact65 n71; have f9 := fact115 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact7 h; have f2 := fact0 h; have f3 := fact8 h
  have f4 := fact54 h; have f5 := fact9 h; have f6 := fact32 h; have f7 := fact2 h
  have f8 := fact10 h; have f9 := fact3 h; have f10 := fact55 n12; have f11 := fact46 n23
  have f12 := fact48 n23; have f13 := fact15 n31; have f14 := fact49 n40; have f15 := fact99 n60
  have f16 := fact85 n60; have f17 := fact86 n60; have f18 := fact65 n71; have f19 := fact87 n71
  have f20 := fact101 n71; have f21 := fact120 p; have f22 := fact113 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact7 h; have f1 := fact8 h; have f2 := fact9 h; have f3 := fact46 n23
  have f4 := fact49 n40; have f5 := fact88 n61; have f6 := fact65 n71; have f7 := fact112 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact21 h
  have f4 := fact11 h; have f5 := fact52 n12; have f6 := fact46 n23; have f7 := fact49 n40
  have f8 := fact65 n71; have f9 := fact50 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n81 : Neg r 8 1) : False := by
  have f0 := fact38 h; have f1 := fact7 h; have f2 := fact0 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact52 n12; have f7 := fact75 n23
  have f8 := fact49 n40; have f9 := fact102 n62; have f10 := fact76 n81; have f11 := fact77 n81
  have f12 := fact78 n81; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n82 : Neg r 8 2) : False := by
  have f0 := fact38 h; have f1 := fact20 h; have f2 := fact48 n23; have f3 := fact15 n31
  have f4 := fact79 n82; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact7 h; have f2 := fact8 h; have f3 := fact54 h
  have f4 := fact9 h; have f5 := fact3 h; have f6 := fact11 h; have f7 := fact12 h
  have f8 := fact33 h; have f9 := fact52 n12; have f10 := fact55 n12; have f11 := fact46 n23
  have f12 := fact49 n40; have f13 := fact90 n63; have f14 := fact91 n63; have f15 := fact65 n71
  have f16 := fact87 n71; have f17 := fact110 p; have f18 := fact123 p; have f19 := fact113 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact52 n12; have f5 := fact96 n41; have f6 := fact116 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact2 h; have f3 := fact11 h
  have f4 := fact15 n31; have f5 := fact97 n42; have f6 := fact65 n71; have f7 := fact110 p
  have f8 := fact115 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact9 h
  have f4 := fact32 h; have f5 := fact2 h; have f6 := fact10 h; have f7 := fact55 n12
  have f8 := fact15 n31; have f9 := fact100 n43; have f10 := fact99 n60; have f11 := fact85 n60
  have f12 := fact86 n60; have f13 := fact65 n71; have f14 := fact87 n71; have f15 := fact101 n71
  have f16 := fact123 p; have f17 := fact113 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact20 h
  have f4 := fact2 h; have f5 := fact10 h; have f6 := fact3 h; have f7 := fact11 h
  have f8 := fact117 h; have f9 := fact52 n12; have f10 := fact128 n12; have f11 := fact15 n31
  have f12 := fact100 n43; have f13 := fact118 n61; have f14 := fact119 n61; have f15 := fact65 n71
  have f16 := fact116 p; have f17 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact20 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact52 n12; have f6 := fact100 n43; have f7 := fact102 n62
  have f8 := fact116 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact54 h; have f3 := fact1 h
  have f4 := fact20 h; have f5 := fact9 h; have f6 := fact2 h; have f7 := fact10 h
  have f8 := fact3 h; have f9 := fact11 h; have f10 := fact52 n12; have f11 := fact128 n12
  have f12 := fact15 n31; have f13 := fact100 n43; have f14 := fact90 n63; have f15 := fact91 n63
  have f16 := fact65 n71; have f17 := fact87 n71; have f18 := fact116 p; have f19 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact11 h; have f6 := fact13 n20; have f7 := fact34 n20
  have f8 := fact15 n31; have f9 := fact49 n40; have f10 := fact67 n72; have f11 := fact110 p
  have f12 := fact129 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact11 h; have f5 := fact52 n12; have f6 := fact40 n21; have f7 := fact126 n21
  have f8 := fact15 n31; have f9 := fact49 n40; have f10 := fact67 n72; have f11 := fact120 p
  have f12 := fact110 p; have f13 := fact130 p; have f14 := fact131 p; have f15 := fact132 p
  have f16 := fact115 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact52 n12; have f6 := fact133 n22; have f7 := fact127 n22
  have f8 := fact15 n31; have f9 := fact49 n40; have f10 := fact67 n72; have f11 := fact110 p
  have f12 := fact130 p; have f13 := fact131 p; have f14 := fact132 p; have f15 := fact115 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n50 : Neg r 5 0) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact7 h; have f1 := fact8 h; have f2 := fact9 h; have f3 := fact46 n23
  have f4 := fact15 n31; have f5 := fact53 n50; have f6 := fact67 n72; have f7 := fact50 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact32 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact48 n23; have f6 := fact15 n31; have f7 := fact31 n51
  have f8 := fact56 n51; have f9 := fact57 n51; have f10 := fact67 n72; have f11 := fact50 n80
  have f12 := fact58 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact20 h
  have f4 := fact2 h; have f5 := fact33 h; have f6 := fact48 n23; have f7 := fact15 n31
  have f8 := fact60 n52; have f9 := fact36 n52; have f10 := fact67 n72; have f11 := fact50 n80
  have f12 := fact58 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (n81 : Neg r 8 1) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact75 n23; have f6 := fact49 n40; have f7 := fact67 n72
  have f8 := fact76 n81; have f9 := fact77 n81; have f10 := fact78 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact10 h; have f3 := fact11 h
  have f4 := fact134 n20; have f5 := fact15 n31; have f6 := fact97 n42; have f7 := fact67 n72
  have f8 := fact112 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact10 h; have f3 := fact11 h
  have f4 := fact40 n21; have f5 := fact15 n31; have f6 := fact97 n42; have f7 := fact67 n72
  have f8 := fact111 p; have f9 := fact115 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell104 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact20 h; have f2 := fact10 h; have f3 := fact133 n22
  have f4 := fact15 n31; have f5 := fact97 n42; have f6 := fact67 n72; have f7 := fact120 p
  have f8 := fact135 p; have f9 := fact111 p; have f10 := fact129 p; have f11 := fact130 p
  have f12 := fact131 p; have f13 := fact132 p; have f14 := fact115 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell105 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n42 : Neg r 4 2) (n72 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact11 h; have f6 := fact46 n23; have f7 := fact97 n42
  have f8 := fact67 n72; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell106 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact20 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact11 h; have f7 := fact52 n12
  have f8 := fact128 n12; have f9 := fact15 n31; have f10 := fact68 n73; have f11 := fact116 p
  have f12 := fact113 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell107 {r : Register} (h : Hyp r) (n50 : Neg r 5 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact53 n50; have f7 := fact120 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell108 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact9 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact40 n21; have f6 := fact42 n21; have f7 := fact126 n21
  have f8 := fact49 n40; have f9 := fact31 n51; have f10 := fact115 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell109 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact127 n22; have f7 := fact49 n40
  have f8 := fact31 n51; have f9 := fact115 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell110 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n80 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact9 h
  have f4 := fact32 h; have f5 := fact2 h; have f6 := fact10 h; have f7 := fact3 h
  have f8 := fact33 h; have f9 := fact46 n23; have f10 := fact48 n23; have f11 := fact23 n32
  have f12 := fact31 n51; have f13 := fact56 n51; have f14 := fact57 n51; have f15 := fact50 n80
  have f16 := fact58 n80; have f17 := fact59 n80; have f18 := fact120 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell111 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact52 n12; have f6 := fact75 n23; have f7 := fact49 n40
  have f8 := fact76 n81; have f9 := fact77 n81; have f10 := fact78 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell112 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact20 h
  have f4 := fact2 h; have f5 := fact10 h; have f6 := fact3 h; have f7 := fact46 n23
  have f8 := fact48 n23; have f9 := fact57 n51; have f10 := fact79 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell113 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact97 n42; have f6 := fact31 n51; have f7 := fact115 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell114 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact9 h
  have f4 := fact32 h; have f5 := fact2 h; have f6 := fact23 n32; have f7 := fact100 n43
  have f8 := fact99 n60; have f9 := fact85 n60; have f10 := fact65 n71; have f11 := fact101 n71
  have f12 := fact112 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell115 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact117 h; have f6 := fact52 n12; have f7 := fact23 n32; have f8 := fact100 n43
  have f9 := fact118 n61; have f10 := fact119 n61; have f11 := fact65 n71; have f12 := fact116 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell116 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact20 h; have f2 := fact12 h; have f3 := fact23 n32
  have f4 := fact100 n43; have f5 := fact89 n62; have f6 := fact102 n62; have f7 := fact116 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell117 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact1 h; have f4 := fact2 h
  have f5 := fact10 h; have f6 := fact3 h; have f7 := fact11 h; have f8 := fact136 h
  have f9 := fact13 n20; have f10 := fact134 n20; have f11 := fact34 n20; have f12 := fact23 n32
  have f13 := fact49 n40; have f14 := fact36 n52; have f15 := fact108 p; have f16 := fact111 p
  have f17 := fact112 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell118 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact9 h; have f4 := fact2 h
  have f5 := fact10 h; have f6 := fact21 h; have f7 := fact11 h; have f8 := fact40 n21
  have f9 := fact126 n21; have f10 := fact23 n32; have f11 := fact49 n40; have f12 := fact120 p
  have f13 := fact110 p; have f14 := fact132 p; have f15 := fact115 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell119 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact52 n12; have f7 := fact133 n22
  have f8 := fact127 n22; have f9 := fact23 n32; have f10 := fact49 n40; have f11 := fact108 p
  have f12 := fact110 p; have f13 := fact111 p; have f14 := fact129 p; have f15 := fact130 p
  have f16 := fact131 p; have f17 := fact132 p; have f18 := fact115 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell120 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n80 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact7 h; have f1 := fact54 h; have f2 := fact20 h; have f3 := fact9 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact48 n23; have f7 := fact36 n52
  have f8 := fact50 n80; have f9 := fact108 p; have f10 := fact111 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell121 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact52 n12; have f6 := fact75 n23; have f7 := fact23 n32
  have f8 := fact49 n40; have f9 := fact76 n81; have f10 := fact78 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell122 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n82 : Neg r 8 2) (p : Pos r 9) : False := by
  have f0 := fact54 h; have f1 := fact20 h; have f2 := fact9 h; have f3 := fact3 h
  have f4 := fact48 n23; have f5 := fact79 n82; have f6 := fact108 p; have f7 := fact111 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell123 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact20 h; have f2 := fact12 h; have f3 := fact96 n41
  have f4 := fact60 n52; have f5 := fact116 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell124 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact11 h; have f7 := fact33 h
  have f8 := fact134 n20; have f9 := fact23 n32; have f10 := fact97 n42; have f11 := fact108 p
  have f12 := fact111 p; have f13 := fact112 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell125 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact12 h; have f3 := fact40 n21
  have f4 := fact23 n32; have f5 := fact97 n42; have f6 := fact120 p; have f7 := fact111 p
  have f8 := fact115 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell126 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact20 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact11 h; have f6 := fact133 n22; have f7 := fact97 n42
  have f8 := fact120 p; have f9 := fact132 p; have f10 := fact115 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell127 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n42 : Neg r 4 2) : False := by
  have f0 := fact20 h; have f1 := fact11 h; have f2 := fact12 h; have f3 := fact46 n23
  have f4 := fact23 n32; have f5 := fact97 n42; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell128 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact23 n32; have f7 := fact37 n53
  have f8 := fact120 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell129 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact11 h; have f7 := fact52 n12
  have f8 := fact39 n33; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell130 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact11 h; have f7 := fact137 n13
  have f8 := fact112 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell131 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact138 n00; have f7 := fact139 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell132 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact1 h; have f4 := fact9 h
  have f5 := fact32 h; have f6 := fact2 h; have f7 := fact10 h; have f8 := fact21 h
  have f9 := fact3 h; have f10 := fact11 h; have f11 := fact140 n01; have f12 := fact141 n01
  have f13 := fact139 p; have f14 := fact142 p; have f15 := fact143 p; have f16 := fact144 p
  have f17 := fact145 p; have f18 := fact146 p; have f19 := fact147 p; have f20 := fact148 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell133 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact149 n02; have f7 := fact150 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell134 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact20 h
  have f4 := fact2 h; have f5 := fact10 h; have f6 := fact21 h; have f7 := fact3 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact151 n03; have f11 := fact152 n03
  have f12 := fact153 n03; have f13 := fact154 p; have f14 := fact155 p; have f15 := fact150 p
  have f16 := fact148 p; have f17 := fact156 p; have f18 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell135 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact7 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact1 h; have f4 := fact9 h
  have f5 := fact2 h; have f6 := fact10 h; have f7 := fact3 h; have f8 := fact11 h
  have f9 := fact12 h; have f10 := fact158 n90; have f11 := fact159 n90; have f12 := fact160 p
  have f13 := fact161 p; have f14 := fact162 p; have f15 := fact163 p; have f16 := fact164 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell136 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact165 n91; have f7 := fact161 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell137 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact54 h; have f3 := fact1 h
  have f4 := fact20 h; have f5 := fact9 h; have f6 := fact10 h; have f7 := fact21 h
  have f8 := fact3 h; have f9 := fact11 h; have f10 := fact12 h; have f11 := fact166 n92
  have f12 := fact167 n92; have f13 := fact168 n92; have f14 := fact160 p; have f15 := fact169 p
  have f16 := fact170 p; have f17 := fact171 p; have f18 := fact162 p; have f19 := fact172 p
  have f20 := fact173 p; have f21 := fact174 p; have f22 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell138 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact175 n93; have f7 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell139 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact8 h; have f1 := fact20 h; have f2 := fact10 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact178 n00; have f6 := fact179 n00; have f7 := fact180 p
  have f8 := fact181 p; have f9 := fact182 p; have f10 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell140 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact10 h; have f2 := fact3 h; have f3 := fact11 h
  have f4 := fact140 n01; have f5 := fact180 p; have f6 := fact181 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell141 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact149 n02; have f6 := fact180 p; have f7 := fact181 p
  have f8 := fact182 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell142 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact153 n03; have f3 := fact180 p
  have f4 := fact183 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell143 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact10 h; have f2 := fact3 h; have f3 := fact11 h
  have f4 := fact158 n90; have f5 := fact184 p; have f6 := fact185 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell144 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact8 h; have f1 := fact20 h; have f2 := fact10 h; have f3 := fact186 h
  have f4 := fact187 h; have f5 := fact188 n91; have f6 := fact189 n91; have f7 := fact184 p
  have f8 := fact185 p; have f9 := fact190 p; have f10 := fact191 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell145 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact168 n92; have f3 := fact185 p
  have f4 := fact190 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell146 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact175 n93; have f6 := fact184 p; have f7 := fact185 p
  have f8 := fact191 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell147 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact9 h; have f4 := fact3 h
  have f5 := fact11 h; have f6 := fact12 h; have f7 := fact178 n00; have f8 := fact192 p
  have f9 := fact193 p; have f10 := fact194 p; have f11 := fact195 p; have f12 := fact196 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell148 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact11 h; have f1 := fact12 h; have f2 := fact140 n01; have f3 := fact194 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell149 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact54 h; have f3 := fact1 h
  have f4 := fact20 h; have f5 := fact9 h; have f6 := fact10 h; have f7 := fact3 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact149 n02; have f11 := fact197 n02
  have f12 := fact198 n02; have f13 := fact193 p; have f14 := fact194 p; have f15 := fact199 p
  have f16 := fact200 p; have f17 := fact195 p; have f18 := fact201 p; have f19 := fact202 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell150 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact11 h; have f1 := fact12 h; have f2 := fact151 n03; have f3 := fact196 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell151 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact11 h; have f1 := fact12 h; have f2 := fact158 n90; have f3 := fact203 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell152 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact9 h
  have f4 := fact32 h; have f5 := fact2 h; have f6 := fact10 h; have f7 := fact3 h
  have f8 := fact11 h; have f9 := fact12 h; have f10 := fact188 n91; have f11 := fact203 p
  have f12 := fact204 p; have f13 := fact205 p; have f14 := fact206 p; have f15 := fact207 p
  have f16 := fact208 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell153 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact11 h; have f1 := fact12 h; have f2 := fact166 n92; have f3 := fact207 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell154 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact20 h
  have f4 := fact2 h; have f5 := fact10 h; have f6 := fact3 h; have f7 := fact11 h
  have f8 := fact12 h; have f9 := fact175 n93; have f10 := fact209 n93; have f11 := fact210 n93
  have f12 := fact211 p; have f13 := fact212 p; have f14 := fact213 p; have f15 := fact208 p
  have f16 := fact214 p; have f17 := fact215 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell155 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact8 h; have f1 := fact54 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact138 n00; have f5 := fact216 p; have f6 := fact217 p; have f7 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell156 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact140 n01; have f6 := fact219 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell157 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact149 n02; have f6 := fact217 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell158 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact10 h
  have f4 := fact3 h; have f5 := fact151 n03; have f6 := fact216 p; have f7 := fact219 p
  have f8 := fact218 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell159 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact138 n00; have f7 := fact220 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell160 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 8) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact8 h; have f3 := fact20 h
  have f4 := fact2 h; have f5 := fact10 h; have f6 := fact141 n01; have f7 := fact221 n01
  have f8 := fact220 p; have f9 := fact222 p; have f10 := fact223 p; have f11 := fact224 p
  have f12 := fact225 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell161 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact54 h; have f1 := fact20 h; have f2 := fact9 h; have f3 := fact3 h
  have f4 := fact149 n02; have f5 := fact198 n02; have f6 := fact223 p; have f7 := fact224 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell162 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact10 h; have f5 := fact3 h; have f6 := fact151 n03; have f7 := fact220 p
  have f8 := fact226 p; have f9 := fact225 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell2 h n20 n32 n50 p
  · exact cell3 h n20 n51
  · exact cell4 h n20 n32 n52 p
  · exact cell5 h n32 n53 p

private theorem cover1 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell0 h n30 p
  · exact cell1 h n20 n31 p
  · exact cover0 h n20 n32 o5 p
  · exact cell6 h n20 n33 p

private theorem cover2 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (n80 : Neg r 8 0) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell15 h n12 n31 n53 n70
  · exact cell16 h n12 n23 n31 n71 n80
  · exact cell17 h n31 n53 n72 n80
  · exact cell18 h n12 n40 n73

private theorem cover3 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n80 : Neg r 8 0) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell12 h n12 n31 n50 n80 p
  · exact cell13 h n12 n23 n31 n40 n51 n80 p
  · exact cell14 h n12 n23 n31 n52 n80 p
  · exact cover2 h n12 n23 n31 n40 n53 n80 o7

private theorem cover4 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n80 : Neg r 8 0) (o1 : Outside r 1) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell10 h n10 n23 n31 n40 n80 p
  · exact cell11 h n11 n31 n40 n80
  · exact cover3 h n12 n23 n31 n40 n80 o5 o7 p
  · exact cell19 h n13 n31 n40 n80 p

private theorem cover5 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n80 : Neg r 8 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell20 h n23 n32 n40 n50 n80 p
  · exact cell21 h n23 n32 n40 n51 n80 p
  · exact cell22 h n23 n32 n40 n52 n80 p
  · exact cell23 h n23 n32 n40 n53 n80 p

private theorem cover6 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n80 : Neg r 8 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell9 h n23 n30 p
  · exact cover4 h n23 n31 n40 n80 o1 o5 o7 p
  · exact cover5 h n23 n32 n40 n80 o5 p
  · exact cell24 h n33 n40 n80 p

private theorem cover7 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (n83 : Neg r 8 3) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell30 h n12 n40 n60 n71 n83 p
  · exact cell31 h n12 n40 n61 n71 n83
  · exact cell32 h n40 n62 n71 n83
  · exact cell33 h n12 n40 n63 n71 n83

private theorem cover8 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell29 h n12 n31 n70 n83
  · exact cover7 h n12 n40 n71 n83 o6 p
  · exact cell34 h n72 n83
  · exact cell18 h n12 n40 n73

private theorem cover9 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (o1 : Outside r 1) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell27 h n10 n31 n40 n83 p
  · exact cell28 h n11 n40 n83
  · exact cover8 h n12 n31 n40 n83 o6 o7 p
  · exact cell35 h n13 n23 n31 n40 n83 p

private theorem cover10 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell37 h n10 n33 n40 n83 p
  · exact cell38 h n11 n33 n40 n83 p
  · exact cell39 h n12 n33 n83
  · exact cell40 h n13 n33 n40 n83 p

private theorem cover11 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (o1 : Outside r 1) (o3 : Outside r 3) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell9 h n23 n30 p
  · exact cover9 h n23 n31 n40 n83 o1 o6 o7 p
  · exact cell36 h n32 n83
  · exact cover10 h n33 n40 n83 o1 p

private theorem cover12 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover6 h n23 n40 n80 o1 o3 o5 o7 p
  · exact cell25 h n23 n40 n81 p
  · exact cell26 h n23 n40 n82 p
  · exact cover11 h n23 n40 n83 o1 o3 o6 o7 p

private theorem cover13 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n60 : Neg r 6 0) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell45 h n12 n23 n31 n70
  · exact cell46 h n12 n23 n43 n60 n71
  · exact cell47 h n43 n72
  · exact cell48 h n12 n73 p

private theorem cover14 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n60 : Neg r 6 0) (o1 : Outside r 1) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell43 h n10 n31 n60 p
  · exact cell44 h n11 n60
  · exact cover13 h n12 n23 n31 n43 n60 o7 p
  · exact cell49 h n13 n31 n60 p

private theorem cover15 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n60 : Neg r 6 0) (n70 : Neg r 7 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell50 h n32 n43 n50 n60 n70 p
  · exact cell51 h n32 n43 n51 n70
  · exact cell52 h n43 n52
  · exact cell53 h n32 n53 p

private theorem cover16 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n60 : Neg r 6 0) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover15 h n32 n43 n60 n70 o5 p
  · exact cell54 h n32 n43 n60 n71
  · exact cell47 h n43 n72
  · exact cell55 h n32 n73

private theorem cover17 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n43 : Neg r 4 3) (n60 : Neg r 6 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell9 h n23 n30 p
  · exact cover14 h n23 n31 n43 n60 o1 o7 p
  · exact cover16 h n32 n43 n60 o5 o7 p
  · exact cell56 h n33 n60 p

private theorem cover18 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n63 : Neg r 6 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell62 h n12 n23 n31 n43 n70
  · exact cell63 h n12 n31 n63 n71 p
  · exact cell47 h n43 n72
  · exact cell64 h n12 n31 n73 p

private theorem cover19 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n63 : Neg r 6 3) (o1 : Outside r 1) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell60 h n10 n31 n43 p
  · exact cell61 h n11 n31 n43 n63 p
  · exact cover18 h n12 n23 n31 n43 n63 o7 p
  · exact cell65 h n13 n23 n31 n43 p

private theorem cover20 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (n63 : Neg r 6 3) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell67 h n10 n33 n43 p
  · exact cell68 h n11 n33 p
  · exact cell69 h n12 n33 n43
  · exact cell70 h n13 n33 n43 n63 p

private theorem cover21 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n43 : Neg r 4 3) (n63 : Neg r 6 3) (o1 : Outside r 1) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell59 h n30 n63 p
  · exact cover19 h n23 n31 n43 n63 o1 o7 p
  · exact cell66 h n32 n63
  · exact cover20 h n33 n43 n63 o1 p

private theorem cover22 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n43 : Neg r 4 3) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover17 h n23 n43 n60 o1 o3 o5 o7 p
  · exact cell57 h n61 p
  · exact cell58 h n43 n62 p
  · exact cover21 h n23 n43 n63 o1 o3 o7 p

private theorem cover23 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover12 h n23 n40 o1 o3 o5 o6 o7 o8 p
  · exact cell41 h n41 p
  · exact cell42 h n23 n42
  · exact cover22 h n23 n43 o1 o3 o5 o6 o7 p

private theorem cover24 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover1 h n20 o3 o5 p
  · exact cell7 h n21 p
  · exact cell8 h n22 p
  · exact cover23 h n23 o1 o3 o4 o5 o6 o7 o8 p

private theorem cover25 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell44 h n11 n60
  · exact cell75 h n11 n43 n61 p
  · exact cell76 h n43 n62 p
  · exact cell77 h n11 n43 n63 p

private theorem cover26 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o4 : Outside r 4) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell72 h n11 n40 p
  · exact cell73 h n41 p
  · exact cell74 h n11 n42 p
  · exact cover25 h n11 n43 o6 p

private theorem cover27 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell85 h n12 n23 n40 n71 n80
  · exact cell86 h n12 n23 n40 n62 n81
  · exact cell87 h n23 n31 n82
  · exact cell32 h n40 n62 n71 n83

private theorem cover28 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell83 h n12 n23 n31 n40 n60 n71 p
  · exact cell84 h n23 n40 n61 n71 p
  · exact cover27 h n12 n23 n31 n40 n62 n71 o8
  · exact cell88 h n12 n23 n40 n63 n71 p

private theorem cover29 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (o2 : Outside r 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell80 h n20 n31 n40 n71
  · exact cell81 h n12 n21 n31 n40 n71 p
  · exact cell82 h n22 n31 n40 n71 p
  · exact cover28 h n12 n23 n31 n40 n71 o6 o8 p

private theorem cover30 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n71 : Neg r 7 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell91 h n12 n31 n43 n60 n71 p
  · exact cell92 h n12 n31 n43 n61 n71 p
  · exact cell93 h n12 n43 n62 p
  · exact cell94 h n12 n31 n43 n63 n71 p

private theorem cover31 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover29 h n12 n31 n40 n71 o2 o6 o8 p
  · exact cell89 h n12 n41 p
  · exact cell90 h n31 n42 n71 p
  · exact cover30 h n12 n31 n43 n71 o6 p

private theorem cover32 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) (o5 : Outside r 5) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell98 h n23 n31 n50 n72 n80
  · exact cell99 h n23 n31 n51 n72 n80
  · exact cell100 h n23 n31 n52 n72 n80
  · exact cell17 h n31 n53 n72 n80

private theorem cover33 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o5 : Outside r 5) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover32 h n23 n31 n72 n80 o5
  · exact cell101 h n23 n40 n72 n81
  · exact cell87 h n23 n31 n82
  · exact cell34 h n72 n83

private theorem cover34 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell95 h n20 n31 n40 n72 p
  · exact cell96 h n12 n21 n31 n40 n72 p
  · exact cell97 h n12 n22 n31 n40 n72 p
  · exact cover33 h n23 n31 n40 n72 o5 o8

private theorem cover35 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell102 h n20 n31 n42 n72 p
  · exact cell103 h n21 n31 n42 n72 p
  · exact cell104 h n22 n31 n42 n72 p
  · exact cell105 h n23 n42 n72

private theorem cover36 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover34 h n12 n31 n40 n72 o2 o5 o8 p
  · exact cell89 h n12 n41 p
  · exact cover35 h n31 n42 n72 o2 p
  · exact cell47 h n43 n72

private theorem cover37 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell79 h n12 n31 n70 p
  · exact cover31 h n12 n31 n71 o2 o4 o6 o8 p
  · exact cover36 h n12 n31 n72 o2 o4 o5 o8 p
  · exact cell106 h n12 n31 n73 p

private theorem cover38 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell110 h n23 n32 n51 n80 p
  · exact cell111 h n12 n23 n40 n81
  · exact cell112 h n23 n51 n82
  · exact cell36 h n32 n83

private theorem cover39 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell3 h n20 n51
  · exact cell108 h n21 n40 n51 p
  · exact cell109 h n22 n40 n51 p
  · exact cover38 h n12 n23 n32 n40 n51 o8 p

private theorem cover40 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n71 : Neg r 7 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell114 h n32 n43 n60 n71 p
  · exact cell115 h n12 n32 n43 n61 n71 p
  · exact cell116 h n32 n43 n62 p
  · exact cell66 h n32 n63

private theorem cover41 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell51 h n32 n43 n51 n70
  · exact cover40 h n12 n32 n43 n71 o6 p
  · exact cell47 h n43 n72
  · exact cell55 h n32 n73

private theorem cover42 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover39 h n12 n32 n40 n51 o2 o8 p
  · exact cell89 h n12 n41 p
  · exact cell113 h n42 n51 p
  · exact cover41 h n12 n32 n43 n51 o6 o7 p

private theorem cover43 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell120 h n23 n52 n80 p
  · exact cell121 h n12 n23 n32 n40 n81
  · exact cell122 h n23 n82 p
  · exact cell36 h n32 n83

private theorem cover44 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell117 h n20 n32 n40 n52 p
  · exact cell118 h n21 n32 n40 p
  · exact cell119 h n12 n22 n32 n40 p
  · exact cover43 h n12 n23 n32 n40 n52 o8 p

private theorem cover45 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell124 h n20 n32 n42 p
  · exact cell125 h n21 n32 n42 p
  · exact cell126 h n22 n42 p
  · exact cell127 h n23 n32 n42

private theorem cover46 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n52 : Neg r 5 2) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover44 h n12 n32 n40 n52 o2 o8 p
  · exact cell123 h n41 n52 p
  · exact cover45 h n32 n42 o2 p
  · exact cell52 h n43 n52

private theorem cover47 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell107 h n50 p
  · exact cover42 h n12 n32 n51 o2 o4 o6 o7 o8 p
  · exact cover46 h n12 n32 n52 o2 o4 o8 p
  · exact cell128 h n32 n53 p

private theorem cover48 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell78 h n30 p
  · exact cover37 h n12 n31 o2 o4 o5 o6 o7 o8 p
  · exact cover47 h n12 n32 o2 o4 o5 o6 o7 o8 p
  · exact cell129 h n12 n33

private theorem cover49 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell71 h n10 p
  · exact cover26 h n11 o4 o6 p
  · exact cover48 h n12 o2 o3 o4 o5 o6 o7 o8 p
  · exact cell130 h n13 p

private theorem cover50 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell131 h n00 p
  · exact cell132 h n01 p
  · exact cell133 h n02 p
  · exact cell134 h n03 p

private theorem cover51 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell135 h n90 p
  · exact cell136 h n91 p
  · exact cell137 h n92 p
  · exact cell138 h n93 p

private theorem cover52 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell139 h n00 p
  · exact cell140 h n01 p
  · exact cell141 h n02 p
  · exact cell142 h n03 p

private theorem cover53 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell143 h n90 p
  · exact cell144 h n91 p
  · exact cell145 h n92 p
  · exact cell146 h n93 p

private theorem cover54 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell147 h n00 p
  · exact cell148 h n01 p
  · exact cell149 h n02 p
  · exact cell150 h n03 p

private theorem cover55 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell151 h n90 p
  · exact cell152 h n91 p
  · exact cell153 h n92 p
  · exact cell154 h n93 p

private theorem cover56 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell155 h n00 p
  · exact cell156 h n01 p
  · exact cell157 h n02 p
  · exact cell158 h n03 p

private theorem cover57 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell159 h n00 p
  · exact cell160 h n01 p
  · exact cell161 h n02 p
  · exact cell162 h n03 p

private theorem valid {r : Register} (h : Regular r true 0) (i : Fin 10) (j : Fin 4) :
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
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover24 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r false 0 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover50 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r false 0 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover51 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r false 0 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover52 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r false 0 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover53 h (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r false 0 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover54 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r false 0 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover55 h (outside 9 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r false 0 (valid h.regular 7) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover56 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r false 0 (valid h.regular 8) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover57 h (outside 0 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r false 0) :
    (Piece r 1).contains r false 0 ∨ (Piece r 2).contains r false 0 ∨ (Piece r 3).contains r false 0 ∨ (Piece r 4).contains r false 0 ∨ (Piece r 5).contains r false 0 ∨ (Piece r 6).contains r false 0 ∨ (Piece r 7).contains r false 0 ∨ (Piece r 8).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r false 0 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover49 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

/-- At an admissible register the target and the union of the eight pieces contain the same site. -/
theorem coverage (r : Register) (regular : Regular r true 0) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 10, (corrected r true (-1) true i.val).lattice r 1 false 0) :
    ((corrected r true (-1) true 0).contains r false 0 ∨ (corrected r true (-1) true 9).contains r false 0) ↔ ∃ i : Fin 8, (corrected r true (-1) true (i.val+1)).contains r false 0 := by
  let h : Hyp r := ⟨regular,multiple,lattice⟩
  constructor
  · intro p
    have hit := p.elim (inclusion0 h) (inclusion9 h)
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

end FLatticePaper.Tiles.CorrectedRegisterLongOneDirectLowEven
