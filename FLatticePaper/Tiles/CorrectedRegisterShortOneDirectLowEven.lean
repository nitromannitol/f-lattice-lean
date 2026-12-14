import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The ordinary corrected diagram, with prefix letter 1, previous sign -1,
sector 0, and even physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterShortOneDirectLowEven

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r true (-1) false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r false 0 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r false 0 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r true 0
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 9, (Piece r i.val).lattice r 1 false 0

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 9) (j : Fin 4) (l a k : ℤ) :=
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
    0 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    1 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 0 6

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    -r.T ≤ r.X + 4 + r.S := by
  normalize_fact b0 2 0

private theorem fact10 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact11 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact12 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact13 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact14 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact15 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact16 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0

private theorem fact17 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact18 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact19 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact20 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 7

private theorem fact21 {r : Register} (b0 : Neg r 3 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact22 {r : Register} (b0 : Pos r 0) :
    r.X ≤ r.M + (r.S + r.T) + (r.S + r.T) + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact23 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact24 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X - r.T + -r.n - r.M := by
  normalize_fact b0 0

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 + 2 * r.n ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact26 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) < 1 + (r.M + (r.S + r.T) + (r.S + r.T)) + r.n ∨ 2 - (r.Y + 1 + (r.d + r.n)) + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact27 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact28 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1 + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact30 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ -r.T < r.X - r.M + r.d + r.S := by
  normalize_fact b0 4

private theorem fact31 {r : Register} (b0 : Neg r 2 2) :
    r.X ≤ 4 + (-r.T + -r.S) := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Neg r 2 2) :
    r.X + r.S < -r.T ∨ 0 < r.Y + 1 := by
  normalize_fact b0 5

private theorem fact33 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) < 1 ∨ 2 * (r.S + r.T) < r.Y + 1 := by
  normalize_fact b0 6

private theorem fact34 {r : Register} (b0 : Pos r 0) :
    -r.T < 1 + r.X + r.S ∨ r.Y + 1 + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact35 {r : Register} (b0 : Pos r 0) :
    -r.T < r.X + r.S ∨ r.Y + 1 ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact36 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact37 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T + r.n < r.X - (-r.T + -r.S) ∨ r.Y + 1 + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact38 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact39 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact40 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - r.M + r.d := by
  normalize_fact b0 7

private theorem fact41 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨ r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 0 0

private theorem fact42 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.T + -r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact43 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact44 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * r.T < r.X + r.d := by
  normalize_fact b0 7

private theorem fact45 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact46 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ 0 < r.X - r.M + r.d := by
  normalize_fact b0 5

private theorem fact47 {r : Register} (b0 : Neg r 5 2) :
    r.X < 1 ∨ 2 * r.T < r.Y := by
  normalize_fact b0 6

private theorem fact48 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : Neg r 5 3) :
    r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact50 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Hyp r) :
    2 * (r.S + r.T) < r.Y - r.M + 2 * r.n ∨ r.Y - r.M + 2 * r.n < 2 * (r.S + r.T) ∨ r.M + (r.X - r.M + (-r.d + -r.n)) ≤ 1 ∨ 1 ≤ r.X - r.M + (-r.d + -r.n) := by
  normalize_fact gap b0 1 1 0 (-1) 0

private theorem fact53 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact54 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 + 2 * r.n < 2 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n))) ≤ -(2 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 3

private theorem fact56 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 + 2 * r.n < 1 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n))) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 1 4

private theorem fact57 {r : Register} (b0 : Neg r 4 2) :
    r.X < 1 - r.T - r.S := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact59 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M + 2 * r.n) < 1 ∨ r.S + r.T < 1 - (r.X - r.M + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact60 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (1 - r.T - r.S) + -r.n - r.M := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : Neg r 1 2) :
    r.X < r.M ∨ r.M < r.Y := by
  normalize_fact b0 5

private theorem fact62 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < -4 ∨ -(4 * r.T) < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 1

private theorem fact64 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact65 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) < r.Y - r.M := by
  normalize_fact b0 6

private theorem fact66 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact67 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < -3 ∨ -(3 * r.T) < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 2

private theorem fact68 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < -2 ∨ -(2 * r.T) < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 3

private theorem fact69 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < -1 ∨ -r.T < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 4

private theorem fact70 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 0 ∨ 0 < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 5

private theorem fact71 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 6

private theorem fact72 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 7

private theorem fact73 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - (r.M - 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact74 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S < r.Y - (r.M - 1) + 2 * r.n ∨ 0 < r.n + r.d + (r.M - r.T - r.X) := by
  normalize_fact b0 5

private theorem fact75 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M - 1) + 2 * r.n) < 1 ∨ r.T < r.n + r.d + (r.M - r.T - r.X) := by
  normalize_fact b0 6

private theorem fact76 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M - 1) + 2 * r.n) < 2 ∨ 2 * r.T < r.n + r.d + (r.M - r.T - r.X) := by
  normalize_fact b0 7

private theorem fact77 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M - 1) + 2 * r.n) < 3 ∨ 3 * r.T < r.n + r.d + (r.M - r.T - r.X) := by
  normalize_fact b0 8

private theorem fact78 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M - 1) + 2 * r.n) < 4 ∨ 4 * r.T < r.n + r.d + (r.M - r.T - r.X) := by
  normalize_fact b0 9

private theorem fact79 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Neg r 1 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact81 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 + 2 * r.n < 4 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n))) ≤ -(4 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 1

private theorem fact82 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 + 2 * r.n < 3 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n))) ≤ -(3 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 2

private theorem fact83 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n < r.M ∨ r.X - (1 - r.T - r.S) + (-r.d + -r.n) ≤ r.S ∨ r.S + r.M ≤ r.X - (1 - r.T - r.S) + (-r.d + -r.n) := by
  normalize_fact gap b0 4 1 0 0 1

private theorem fact84 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n ∨ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact85 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n) < 1 ∨ r.T < 1 - (r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact86 {r : Register} (b0 : Neg r 6 2) :
    r.X ≤ 4 + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 0

private theorem fact87 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) < r.Y + 1 + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact88 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y + 1 + 2 * r.n) < 1 ∨ r.S + r.T < 1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact89 {r : Register} (b0 : Pos r 0) :
    -r.T < 4 + r.X + r.S ∨ r.Y + 1 ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact90 {r : Register} (b0 : Pos r 0) :
    -r.T < 3 + r.X + r.S ∨ r.Y + 1 ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact91 {r : Register} (b0 : Pos r 0) :
    -r.T < 2 + r.X + r.S ∨ r.Y + 1 ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact92 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact93 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (-r.T + -r.S) + -r.n) < -1 ∨ r.Y + 1 + (r.d + r.n) < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact94 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) < 1 ∨ 2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) := by
  normalize_fact b0 6

private theorem fact95 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - 2 * r.T + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact96 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S < r.Y - 2 * r.T + 2 * r.n ∨ 0 < r.n + r.d + (r.M - r.T + 1 + (r.T - r.M) - r.X) := by
  normalize_fact b0 5

private theorem fact97 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S - (r.Y - 2 * r.T + 2 * r.n) < 1 ∨ r.T < r.n + r.d + (r.M - r.T + 1 + (r.T - r.M) - r.X) := by
  normalize_fact b0 6

private theorem fact98 {r : Register} (b0 : Neg r 8 2) :
    r.X < r.M - r.T + 1 + (r.T - r.M) := by
  normalize_fact b0 0

private theorem fact99 {r : Register} (b0 : Neg r 8 3) :
    r.T + r.n < r.X - (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 0

private theorem fact100 {r : Register} (b0 : Hyp r) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact101 {r : Register} (b0 : Neg r 6 3) :
    r.T ≤ 4 + (r.X - (r.M + 1 - r.T - 1) + -r.n) := by
  normalize_fact b0 0

private theorem fact102 {r : Register} (b0 : Neg r 6 3) :
    r.T + r.n < r.X - (r.M + 1 - r.T - 1) ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact103 {r : Register} (b0 : Neg r 7 2) :
    r.X < r.M - r.T := by
  normalize_fact b0 0

private theorem fact104 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact105 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact106 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y + 2 * r.n) < 1 ∨ r.T < 1 - (r.X + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact107 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d := by
  normalize_fact b0 6

private theorem fact108 {r : Register} (b0 : Neg r 5 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact109 {r : Register} (b0 : Neg r 7 3) :
    r.T + r.n < r.X - (r.M - r.T) := by
  normalize_fact b0 0

private theorem fact110 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 0 ∨ 0 < r.X + r.d := by
  normalize_fact b0 5

private theorem fact111 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < -4 ∨ -(4 * r.T) < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1

private theorem fact112 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 + 2 * r.n < r.M + 2 * (r.S + r.T) ∨ 2 * (1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n))) ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact113 {r : Register} (b0 : Neg r 5 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact114 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) := by
  normalize_fact b0 0

private theorem fact115 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X - r.M + -r.n) < -1 ∨ r.Y - r.M + (r.d + r.n) < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact116 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T + r.n < r.X - r.M ∨ r.Y - r.M + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact117 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) < 2 + (r.M + (r.S + r.T) + (r.S + r.T)) + r.n ∨ 2 * (r.M + 2 * (r.S + r.T)) + 2 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact118 {r : Register} (b0 : Pos r 0) :
    2 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 0 7

private theorem fact119 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact120 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact121 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y + 1 + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact122 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 1 + 2 * r.n) < -1 ∨ -r.T + -r.S + (-r.T + -r.S + -r.M) < 2 * (1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n))) := by
  normalize_fact b0 4

private theorem fact123 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M + 2 * r.n < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - r.M + (-r.d + -r.n)) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact124 {r : Register} (b0 : Pos r 1) :
    r.M < 4 + r.X ∨ 4 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 1

private theorem fact125 {r : Register} (b0 : Pos r 1) :
    r.M < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 2

private theorem fact126 {r : Register} (b0 : Pos r 1) :
    r.M < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact127 {r : Register} (b0 : Pos r 1) :
    r.M < 1 + r.X ∨ 2 * (r.S + r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact128 {r : Register} (b0 : Pos r 1) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact129 {r : Register} (b0 : Pos r 1) :
    r.X ≤ r.S + r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact130 {r : Register} (b0 : Neg r 0 2) :
    r.X ≤ 4 + (-r.T + -r.S) := by
  normalize_fact b0 0

private theorem fact131 {r : Register} (b0 : Pos r 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact132 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) ≤ 4 + (r.X - (-r.T + -r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact133 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) - (r.X - (-r.T + -r.S) + -r.n) < -1 ∨ -(2 * (r.S + r.T)) < 2 - (r.Y + 1 + (r.d + r.n)) + r.M := by
  normalize_fact b0 4

private theorem fact134 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) + r.n < r.X - (-r.T + -r.S) ∨ r.Y + 1 + (r.d + r.n) < 2 := by
  normalize_fact b0 5

private theorem fact135 {r : Register} (b0 : Pos r 1) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact136 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M + 2 * r.n < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact137 {r : Register} (b0 : Pos r 1) :
    r.X - r.M < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - r.M + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact138 {r : Register} (b0 : Pos r 1) :
    r.X - r.M < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - r.M + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact139 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < 2 * (r.X - (-r.T + -r.S) + r.d) := by
  normalize_fact b0 6

private theorem fact140 {r : Register} (b0 : Pos r 2) :
    0 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact141 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact142 {r : Register} (b0 : Pos r 2) :
    -r.T ≤ r.X + 4 + r.S := by
  normalize_fact b0 2 0

private theorem fact143 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact144 {r : Register} (b0 : Pos r 2) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact145 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S < -r.T ∨ 0 < r.Y + 1 := by
  normalize_fact b0 5

private theorem fact146 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y + 1 := by
  normalize_fact b0 6

private theorem fact147 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 + 2 * r.n < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact148 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 + 2 * r.n < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + (-r.d + -r.n) := by
  normalize_fact b0 1 2

private theorem fact149 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 + 2 * r.n < 2 * (r.S + r.T) ∨ 1 ≤ r.X - (-r.T + -r.S) + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact150 {r : Register} (b0 : Pos r 2) :
    -r.T < 2 + r.X + r.S ∨ r.Y + 1 ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact151 {r : Register} (b0 : Pos r 2) :
    -r.T < 1 + r.X + r.S ∨ r.Y + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact152 {r : Register} (b0 : Pos r 2) :
    -r.T < r.X + r.S ∨ r.Y + 1 ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact153 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S + r.M ∨ r.S + 2 * r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 1 1

private theorem fact154 {r : Register} (b0 : Hyp r) :
    r.S < r.X - r.T + -r.n - r.M ∨ r.X - r.T + -r.n - r.M < r.S ∨ r.Y - 1 + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 + (r.d + r.n) := by
  normalize_fact gap b0 3 3 0 0 0

private theorem fact155 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 2 ∨ r.M + (r.S + r.T) + (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 7

private theorem fact156 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 3 ∨ 3 * (r.M + (r.S + r.T) + (r.S + r.T)) < 2 * (r.X - (-r.T + -r.S) + r.d) := by
  normalize_fact b0 8

private theorem fact157 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact158 {r : Register} (b0 : Pos r 3) :
    r.Y - 1 + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact159 {r : Register} (b0 : Pos r 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact160 {r : Register} (b0 : Pos r 3) :
    r.X ≤ r.S + r.M + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact161 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact162 {r : Register} (b0 : Pos r 4) :
    r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact163 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n < r.M ∨ r.X - (1 - r.T - r.S) + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (1 - r.T - r.S) + (-r.d + -r.n) := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact164 {r : Register} (b0 : Hyp r) :
    1 - r.T - r.S < r.X ∨ r.X < 1 - r.T - r.S ∨ r.Y ≤ 2 * (r.S + r.T) - 1 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) := by
  normalize_fact gap b0 4 2 0 0 0

private theorem fact165 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) < r.Y + 1 + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact166 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 1 + 2 * r.n) < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < 2 * (1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n))) := by
  normalize_fact b0 6

private theorem fact167 {r : Register} (b0 : Pos r 4) :
    1 ≤ r.X + r.S + r.T := by
  normalize_fact b0 2 0

private theorem fact168 {r : Register} (b0 : Pos r 4) :
    r.X ≤ r.S + r.M + r.n + (1 - r.T - r.S) := by
  normalize_fact b0 3 0

private theorem fact169 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact170 {r : Register} (b0 : Pos r 5) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact171 {r : Register} (b0 : Pos r 5) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact172 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact173 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact174 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact175 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact176 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) := by
  normalize_fact b0 1 4

private theorem fact177 {r : Register} (b0 : Pos r 6) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact178 {r : Register} (b0 : Pos r 6) :
    r.X ≤ r.T + 4 + r.n + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 3 0

private theorem fact179 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact180 {r : Register} (b0 : Pos r 7) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact181 {r : Register} (b0 : Pos r 7) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact182 {r : Register} (b0 : Pos r 7) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact183 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact184 {r : Register} (b0 : Pos r 8) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact185 {r : Register} (b0 : Pos r 8) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact186 {r : Register} (b0 : Pos r 8) :
    r.Y - 2 * r.T + 2 * r.n ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem cell0 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n20; have f6 := fact6 n30; have f7 := fact7 p; have f8 := fact8 p
  have f9 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact12 h; have f3 := fact13 h
  have f4 := fact14 n10; have f5 := fact15 n20; have f6 := fact16 n31
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact17 h; have f5 := fact2 h; have f6 := fact13 h; have f7 := fact3 h
  have f8 := fact18 h; have f9 := fact19 h; have f10 := fact4 h; have f11 := fact5 n20
  have f12 := fact20 n20; have f13 := fact21 n32; have f14 := fact7 p; have f15 := fact9 p
  have f16 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact18 h; have f2 := fact23 h; have f3 := fact14 n10
  have f4 := fact24 n33; have f5 := fact25 p; have f6 := fact9 p; have f7 := fact22 p
  have f8 := fact26 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact27 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact14 n10; have f9 := fact28 n21; have f10 := fact25 p; have f11 := fact9 p
  have f12 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact29 h
  have f4 := fact2 h; have f5 := fact13 h; have f6 := fact3 h; have f7 := fact18 h
  have f8 := fact30 n10; have f9 := fact31 n22; have f10 := fact32 n22; have f11 := fact33 n22
  have f12 := fact7 p; have f13 := fact25 p; have f14 := fact9 p; have f15 := fact34 p
  have f16 := fact35 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact29 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact23 h; have f7 := fact4 h
  have f8 := fact37 n23; have f9 := fact6 n30; have f10 := fact7 p; have f11 := fact8 p
  have f12 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact38 h; have f6 := fact18 h; have f7 := fact14 n10
  have f8 := fact39 n10; have f9 := fact40 n10; have f10 := fact16 n31; have f11 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact29 h; have f5 := fact2 h; have f6 := fact13 h; have f7 := fact3 h
  have f8 := fact18 h; have f9 := fact23 h; have f10 := fact41 h; have f11 := fact4 h
  have f12 := fact14 n10; have f13 := fact42 n23; have f14 := fact37 n23; have f15 := fact21 n32
  have f16 := fact43 n50; have f17 := fact44 n50; have f18 := fact7 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact14 n10; have f6 := fact45 n51; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact29 h; have f5 := fact2 h; have f6 := fact13 h; have f7 := fact3 h
  have f8 := fact18 h; have f9 := fact23 h; have f10 := fact46 n10; have f11 := fact42 n23
  have f12 := fact37 n23; have f13 := fact21 n32; have f14 := fact47 n52; have f15 := fact7 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact29 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact21 n32; have f7 := fact48 n53
  have f8 := fact49 n53; have f9 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact23 h; have f3 := fact50 n11
  have f4 := fact51 n40; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact3 h
  have f4 := fact52 h; have f5 := fact53 n11; have f6 := fact54 n41; have f7 := fact55 p
  have f8 := fact56 p; have f9 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact18 h; have f2 := fact23 h; have f3 := fact50 n11
  have f4 := fact57 n42; have f5 := fact58 p; have f6 := fact9 p; have f7 := fact35 p
  have f8 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact52 h
  have f8 := fact53 n11; have f9 := fact59 n11; have f10 := fact60 n43; have f11 := fact55 p
  have f12 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact28 n21; have f7 := fact6 n30
  have f8 := fact9 p; have f9 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact29 h; have f5 := fact2 h; have f6 := fact13 h; have f7 := fact3 h
  have f8 := fact18 h; have f9 := fact32 n22; have f10 := fact6 n30; have f11 := fact7 p
  have f12 := fact25 p; have f13 := fact9 p; have f14 := fact34 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact13 h; have f6 := fact61 n12; have f7 := fact16 n31
  have f8 := fact62 n70; have f9 := fact63 n70; have f10 := fact64 n70
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact12 h
  have f4 := fact17 h; have f5 := fact2 h; have f6 := fact13 h; have f7 := fact65 n12
  have f8 := fact66 n60; have f9 := fact67 n60; have f10 := fact68 n60; have f11 := fact69 n60
  have f12 := fact70 n60; have f13 := fact71 n60; have f14 := fact72 n60; have f15 := fact73 n71
  have f16 := fact74 n71; have f17 := fact75 n71; have f18 := fact76 n71; have f19 := fact77 n71
  have f20 := fact78 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n61 : Neg r 6 1) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact51 n40; have f6 := fact79 n61; have f7 := fact73 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact29 h; have f2 := fact23 h; have f3 := fact52 h
  have f4 := fact80 n12; have f5 := fact65 n12; have f6 := fact16 n31; have f7 := fact54 n41
  have f8 := fact25 p; have f9 := fact81 p; have f10 := fact82 p; have f11 := fact55 p
  have f12 := fact56 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact12 h; have f3 := fact80 n12
  have f4 := fact16 n31; have f5 := fact57 n42; have f6 := fact73 n71; have f7 := fact25 p
  have f8 := fact9 p; have f9 := fact35 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact29 h; have f5 := fact2 h; have f6 := fact13 h; have f7 := fact3 h
  have f8 := fact23 h; have f9 := fact52 h; have f10 := fact83 h; have f11 := fact80 n12
  have f12 := fact65 n12; have f13 := fact16 n31; have f14 := fact60 n43; have f15 := fact84 n61
  have f16 := fact85 n61; have f17 := fact25 p; have f18 := fact81 p; have f19 := fact82 p
  have f20 := fact55 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact12 h; have f3 := fact15 n20
  have f4 := fact16 n31; have f5 := fact51 n40; have f6 := fact86 n62; have f7 := fact73 n71
  have f8 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact28 n21; have f6 := fact87 n21; have f7 := fact88 n21
  have f8 := fact16 n31; have f9 := fact51 n40; have f10 := fact73 n71; have f11 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact10 h; have f2 := fact11 h; have f3 := fact12 h
  have f4 := fact19 h; have f5 := fact33 n22; have f6 := fact16 n31; have f7 := fact51 n40
  have f8 := fact86 n62; have f9 := fact73 n71; have f10 := fact9 p; have f11 := fact89 p
  have f12 := fact90 p; have f13 := fact91 p; have f14 := fact34 p; have f15 := fact35 p
  have f16 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact38 h
  have f4 := fact18 h; have f5 := fact80 n12; have f6 := fact42 n23; have f7 := fact73 n71
  have f8 := fact92 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n81 : Neg r 8 1) : False := by
  have f0 := fact36 h; have f1 := fact10 h; have f2 := fact0 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact23 h; have f7 := fact93 n23
  have f8 := fact51 n40; have f9 := fact94 n62; have f10 := fact95 n81; have f11 := fact96 n81
  have f12 := fact97 n81; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n82 : Neg r 8 2) : False := by
  have f0 := fact36 h; have f1 := fact29 h; have f2 := fact23 h; have f3 := fact37 n23
  have f4 := fact16 n31; have f5 := fact98 n82; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (n83 : Neg r 8 3) : False := by
  have f0 := fact10 h; have f1 := fact12 h; have f2 := fact13 h; have f3 := fact19 h
  have f4 := fact51 n40; have f5 := fact86 n62; have f6 := fact73 n71; have f7 := fact99 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact54 n41; have f6 := fact86 n62; have f7 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact12 h; have f3 := fact16 n31
  have f4 := fact57 n42; have f5 := fact86 n62; have f6 := fact73 n71; have f7 := fact25 p
  have f8 := fact9 p; have f9 := fact35 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact29 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact60 n43; have f7 := fact86 n62
  have f8 := fact94 n62; have f9 := fact56 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact100 h
  have f4 := fact1 h; have f5 := fact29 h; have f6 := fact12 h; have f7 := fact2 h
  have f8 := fact13 h; have f9 := fact3 h; have f10 := fact23 h; have f11 := fact80 n12
  have f12 := fact65 n12; have f13 := fact16 n31; have f14 := fact101 n63; have f15 := fact102 n63
  have f16 := fact74 n71; have f17 := fact25 p; have f18 := fact81 p; have f19 := fact82 p
  have f20 := fact55 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact15 n20; have f7 := fact16 n31
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact13 h; have f6 := fact28 n21; have f7 := fact87 n21
  have f8 := fact88 n21; have f9 := fact16 n31; have f10 := fact51 n40; have f11 := fact103 n72
  have f12 := fact9 p; have f13 := fact89 p; have f14 := fact34 p; have f15 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact13 h; have f6 := fact3 h; have f7 := fact33 n22
  have f8 := fact16 n31; have f9 := fact51 n40; have f10 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n50 : Neg r 5 0) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact12 h; have f3 := fact42 n23
  have f4 := fact16 n31; have f5 := fact104 n50; have f6 := fact103 n72; have f7 := fact92 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact23 h; have f6 := fact37 n23; have f7 := fact16 n31
  have f8 := fact45 n51; have f9 := fact105 n51; have f10 := fact106 n51; have f11 := fact103 n72
  have f12 := fact92 n80; have f13 := fact107 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact29 h
  have f4 := fact2 h; have f5 := fact23 h; have f6 := fact19 h; have f7 := fact37 n23
  have f8 := fact16 n31; have f9 := fact108 n52; have f10 := fact47 n52; have f11 := fact103 n72
  have f12 := fact92 n80; have f13 := fact107 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n53 : Neg r 5 3) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact10 h; have f1 := fact2 h; have f2 := fact13 h; have f3 := fact3 h
  have f4 := fact16 n31; have f5 := fact48 n53; have f6 := fact103 n72; have f7 := fact92 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (n81 : Neg r 8 1) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact93 n23; have f6 := fact51 n40; have f7 := fact103 n72
  have f8 := fact95 n81; have f9 := fact96 n81; have f10 := fact97 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact103 n72; have f6 := fact99 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact54 n41; have f6 := fact103 n72; have f7 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact16 n31; have f7 := fact57 n42
  have f8 := fact35 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact29 h; have f1 := fact60 n43; have f2 := fact103 n72; clear * - f0 f1 f2
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact29 h; have f3 := fact2 h
  have f4 := fact23 h; have f5 := fact80 n12; have f6 := fact65 n12; have f7 := fact16 n31
  have f8 := fact109 n73; have f9 := fact81 p; have f10 := fact82 p; have f11 := fact55 p
  have f12 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact41 h; have f7 := fact4 h
  have f8 := fact80 n12; have f9 := fact21 n32; have f10 := fact110 n50; have f11 := fact43 n50
  have f12 := fact44 n50; have f13 := fact7 p; have f14 := fact9 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n51 : Neg r 5 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact45 n51; have f6 := fact62 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact12 h
  have f4 := fact17 h; have f5 := fact2 h; have f6 := fact13 h; have f7 := fact21 n32
  have f8 := fact66 n60; have f9 := fact111 n60; have f10 := fact67 n60; have f11 := fact68 n60
  have f12 := fact69 n60; have f13 := fact70 n60; have f14 := fact71 n60; have f15 := fact73 n71
  have f16 := fact75 n71; have f17 := fact76 n71; have f18 := fact77 n71; have f19 := fact78 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact100 h; have f2 := fact29 h; have f3 := fact12 h
  have f4 := fact3 h; have f5 := fact23 h; have f6 := fact52 h; have f7 := fact80 n12
  have f8 := fact21 n32; have f9 := fact54 n41; have f10 := fact45 n51; have f11 := fact25 p
  have f12 := fact81 p; have f13 := fact82 p; have f14 := fact55 p; have f15 := fact56 p
  have f16 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact10 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact29 h; have f5 := fact12 h; have f6 := fact13 h; have f7 := fact3 h
  have f8 := fact19 h; have f9 := fact21 n32; have f10 := fact57 n42; have f11 := fact45 n51
  have f12 := fact79 n61; have f13 := fact73 n71; have f14 := fact58 p; have f15 := fact112 p
  have f16 := fact90 p; have f17 := fact91 p; have f18 := fact34 p; have f19 := fact35 p
  have f20 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact100 h
  have f4 := fact1 h; have f5 := fact29 h; have f6 := fact12 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact23 h; have f10 := fact52 h; have f11 := fact83 h
  have f12 := fact80 n12; have f13 := fact21 n32; have f14 := fact60 n43; have f15 := fact45 n51
  have f16 := fact84 n61; have f17 := fact85 n61; have f18 := fact73 n71; have f19 := fact25 p
  have f20 := fact81 p; have f21 := fact82 p; have f22 := fact55 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n71 : Neg r 7 1) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact12 h; have f3 := fact15 n20
  have f4 := fact51 n40; have f5 := fact45 n51; have f6 := fact73 n71
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact12 h
  have f4 := fact17 h; have f5 := fact2 h; have f6 := fact88 n21; have f7 := fact21 n32
  have f8 := fact51 n40; have f9 := fact45 n51; have f10 := fact73 n71; have f11 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact10 h; have f2 := fact11 h; have f3 := fact12 h
  have f4 := fact33 n22; have f5 := fact51 n40; have f6 := fact45 n51; have f7 := fact73 n71
  have f8 := fact35 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact2 h; have f3 := fact38 h
  have f4 := fact18 h; have f5 := fact51 n40; have f6 := fact45 n51; have f7 := fact73 n71
  have f8 := fact92 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (n81 : Neg r 8 1) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact93 n23; have f6 := fact21 n32; have f7 := fact51 n40
  have f8 := fact73 n71; have f9 := fact95 n81; have f10 := fact97 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (n82 : Neg r 8 2) : False := by
  have f0 := fact36 h; have f1 := fact10 h; have f2 := fact29 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact13 h; have f6 := fact3 h; have f7 := fact23 h
  have f8 := fact42 n23; have f9 := fact93 n23; have f10 := fact37 n23; have f11 := fact51 n40
  have f12 := fact45 n51; have f13 := fact73 n71; have f14 := fact75 n71; have f15 := fact98 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact29 h; have f1 := fact21 n32; have f2 := fact99 n83; clear * - f0 f1 f2
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact29 h; have f2 := fact21 n32; have f3 := fact54 n41
  have f4 := fact86 n62; have f5 := fact56 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact12 h; have f3 := fact13 h
  have f4 := fact57 n42; have f5 := fact45 n51; have f6 := fact73 n71; have f7 := fact9 p
  have f8 := fact35 p; have f9 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact29 h; have f2 := fact21 n32; have f3 := fact60 n43
  have f4 := fact86 n62; have f5 := fact94 n62; have f6 := fact56 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact21 n32; have f6 := fact101 n63; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact15 n20; have f7 := fact45 n51
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact13 h; have f6 := fact28 n21; have f7 := fact87 n21
  have f8 := fact88 n21; have f9 := fact21 n32; have f10 := fact51 n40; have f11 := fact45 n51
  have f12 := fact103 n72; have f13 := fact9 p; have f14 := fact89 p; have f15 := fact34 p
  have f16 := fact35 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact13 h; have f6 := fact3 h; have f7 := fact33 n22
  have f8 := fact51 n40; have f9 := fact45 n51; have f10 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact10 h; have f1 := fact27 h; have f2 := fact0 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact13 h; have f6 := fact3 h; have f7 := fact42 n23
  have f8 := fact21 n32; have f9 := fact45 n51; have f10 := fact106 n51; have f11 := fact103 n72
  have f12 := fact92 n80; have f13 := fact107 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact29 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact42 n23; have f7 := fact37 n23
  have f8 := fact21 n32; have f9 := fact106 n51; have f10 := fact103 n72; have f11 := fact98 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact29 h; have f2 := fact21 n32; have f3 := fact54 n41
  have f4 := fact103 n72; have f5 := fact56 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact57 n42; have f7 := fact45 n51
  have f8 := fact35 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact21 n32; have f6 := fact109 n73; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact12 h; have f5 := fact2 h; have f6 := fact13 h; have f7 := fact3 h
  have f8 := fact18 h; have f9 := fact4 h; have f10 := fact15 n20; have f11 := fact5 n20
  have f12 := fact20 n20; have f13 := fact21 n32; have f14 := fact113 n52; have f15 := fact7 p
  have f16 := fact9 p; have f17 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact13 h; have f6 := fact38 h; have f7 := fact18 h
  have f8 := fact28 n21; have f9 := fact88 n21; have f10 := fact21 n32; have f11 := fact51 n40
  have f12 := fact58 p; have f13 := fact25 p; have f14 := fact34 p; have f15 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact80 n12; have f7 := fact32 n22
  have f8 := fact33 n22; have f9 := fact21 n32; have f10 := fact51 n40; have f11 := fact7 p
  have f12 := fact25 p; have f13 := fact9 p; have f14 := fact89 p; have f15 := fact90 p
  have f16 := fact91 p; have f17 := fact34 p; have f18 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact10 h; have f1 := fact100 h; have f2 := fact29 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact37 n23; have f7 := fact47 n52
  have f8 := fact92 n80; have f9 := fact7 p; have f10 := fact9 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact80 n12; have f6 := fact93 n23; have f7 := fact21 n32
  have f8 := fact51 n40; have f9 := fact95 n81; have f10 := fact97 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact100 h; have f1 := fact29 h; have f2 := fact12 h; have f3 := fact3 h
  have f4 := fact37 n23; have f5 := fact98 n82; have f6 := fact7 p; have f7 := fact9 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact29 h; have f2 := fact19 h; have f3 := fact80 n12
  have f4 := fact54 n41; have f5 := fact108 n52; have f6 := fact56 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact29 h
  have f4 := fact2 h; have f5 := fact13 h; have f6 := fact3 h; have f7 := fact18 h
  have f8 := fact5 n20; have f9 := fact21 n32; have f10 := fact57 n42; have f11 := fact7 p
  have f12 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact18 h; have f2 := fact23 h; have f3 := fact28 n21
  have f4 := fact21 n32; have f5 := fact57 n42; have f6 := fact58 p; have f7 := fact9 p
  have f8 := fact35 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact29 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact18 h; have f6 := fact32 n22; have f7 := fact57 n42
  have f8 := fact58 p; have f9 := fact34 p; have f10 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n42 : Neg r 4 2) : False := by
  have f0 := fact29 h; have f1 := fact18 h; have f2 := fact23 h; have f3 := fact42 n23
  have f4 := fact21 n32; have f5 := fact57 n42; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n52 : Neg r 5 2) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact60 n43; have f6 := fact108 n52; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact21 n32; have f6 := fact48 n53; have f7 := fact49 n53
  have f8 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact80 n12
  have f8 := fact24 n33; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact114 n13; have f5 := fact6 n30; have f6 := fact8 p; have f7 := fact9 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact29 h; have f5 := fact2 h; have f6 := fact13 h; have f7 := fact3 h
  have f8 := fact23 h; have f9 := fact115 n13; have f10 := fact116 n13; have f11 := fact16 n31
  have f12 := fact58 p; have f13 := fact25 p; have f14 := fact81 p; have f15 := fact22 p
  have f16 := fact117 p; have f17 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) : False := by
  have f0 := fact29 h; have f1 := fact18 h; have f2 := fact23 h; have f3 := fact114 n13
  have f4 := fact21 n32; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact36 h; have f1 := fact11 h; have f2 := fact100 h; have f3 := fact29 h
  have f4 := fact12 h; have f5 := fact13 h; have f6 := fact3 h; have f7 := fact18 h
  have f8 := fact115 n13; have f9 := fact24 n33; have f10 := fact118 p; have f11 := fact55 p
  have f12 := fact22 p; have f13 := fact117 p; have f14 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact119 n00; have f7 := fact120 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact12 h; have f5 := fact17 h; have f6 := fact2 h; have f7 := fact13 h
  have f8 := fact38 h; have f9 := fact3 h; have f10 := fact18 h; have f11 := fact121 n01
  have f12 := fact122 n01; have f13 := fact120 p; have f14 := fact123 p; have f15 := fact124 p
  have f16 := fact125 p; have f17 := fact126 p; have f18 := fact127 p; have f19 := fact128 p
  have f20 := fact129 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact130 n02; have f7 := fact131 p
  have f8 := fact129 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact29 h
  have f4 := fact2 h; have f5 := fact13 h; have f6 := fact38 h; have f7 := fact3 h
  have f8 := fact18 h; have f9 := fact23 h; have f10 := fact132 n03; have f11 := fact133 n03
  have f12 := fact134 n03; have f13 := fact135 p; have f14 := fact136 p; have f15 := fact131 p
  have f16 := fact129 p; have f17 := fact137 p; have f18 := fact138 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 2) : False := by
  have f0 := fact10 h; have f1 := fact0 h; have f2 := fact11 h; have f3 := fact1 h
  have f4 := fact12 h; have f5 := fact2 h; have f6 := fact13 h; have f7 := fact3 h
  have f8 := fact18 h; have f9 := fact23 h; have f10 := fact119 n00; have f11 := fact139 n00
  have f12 := fact140 p; have f13 := fact141 p; have f14 := fact142 p; have f15 := fact143 p
  have f16 := fact144 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact121 n01; have f7 := fact141 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact100 h; have f3 := fact1 h
  have f4 := fact29 h; have f5 := fact12 h; have f6 := fact13 h; have f7 := fact38 h
  have f8 := fact3 h; have f9 := fact18 h; have f10 := fact23 h; have f11 := fact130 n02
  have f12 := fact145 n02; have f13 := fact146 n02; have f14 := fact140 p; have f15 := fact147 p
  have f16 := fact148 p; have f17 := fact149 p; have f18 := fact142 p; have f19 := fact150 p
  have f20 := fact151 p; have f21 := fact152 p; have f22 := fact143 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact132 n03; have f7 := fact142 p
  have f8 := fact143 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact29 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact153 h; have f6 := fact154 h; have f7 := fact155 n00
  have f8 := fact156 n00; have f9 := fact157 p; have f10 := fact158 p; have f11 := fact159 p
  have f12 := fact160 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact13 h; have f2 := fact3 h; have f3 := fact18 h
  have f4 := fact121 n01; have f5 := fact157 p; have f6 := fact158 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact130 n02; have f6 := fact159 p; have f7 := fact160 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact134 n03; have f3 := fact157 p
  have f4 := fact160 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact13 h; have f2 := fact3 h; have f3 := fact18 h
  have f4 := fact119 n00; have f5 := fact161 p; have f6 := fact162 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell104 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact29 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact163 h; have f6 := fact164 h; have f7 := fact165 n01
  have f8 := fact166 n01; have f9 := fact161 p; have f10 := fact162 p; have f11 := fact167 p
  have f12 := fact168 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell105 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact146 n02; have f3 := fact162 p
  have f4 := fact167 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell106 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact132 n03; have f6 := fact167 p; have f7 := fact168 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell107 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact23 h; have f7 := fact155 n00
  have f8 := fact169 p; have f9 := fact170 p; have f10 := fact171 p; have f11 := fact172 p
  have f12 := fact173 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell108 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact18 h; have f1 := fact23 h; have f2 := fact121 n01; have f3 := fact171 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell109 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact130 n02; have f9 := fact169 p; have f10 := fact171 p; have f11 := fact172 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell110 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact18 h; have f1 := fact23 h; have f2 := fact132 n03; have f3 := fact173 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell111 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 6) : False := by
  have f0 := fact18 h; have f1 := fact23 h; have f2 := fact119 n00; have f3 := fact174 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell112 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact23 h; have f7 := fact165 n01
  have f8 := fact174 p; have f9 := fact175 p; have f10 := fact176 p; have f11 := fact177 p
  have f12 := fact178 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell113 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 6) : False := by
  have f0 := fact18 h; have f1 := fact23 h; have f2 := fact130 n02; have f3 := fact177 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell114 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact132 n03; have f9 := fact174 p; have f10 := fact175 p; have f11 := fact178 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell115 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact11 h; have f1 := fact100 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact119 n00; have f5 := fact179 p; have f6 := fact180 p; have f7 := fact181 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell116 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact121 n01; have f7 := fact182 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell117 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact130 n02; have f6 := fact179 p; have f7 := fact182 p
  have f8 := fact180 p; have f9 := fact181 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell118 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact132 n03; have f7 := fact179 p
  have f8 := fact182 p; have f9 := fact181 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell119 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact10 h; have f1 := fact27 h; have f2 := fact11 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact119 n00; have f7 := fact183 p
  have f8 := fact184 p; have f9 := fact185 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell120 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 8) : False := by
  have f0 := fact11 h; have f1 := fact100 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact121 n01; have f5 := fact186 p; have f6 := fact184 p; have f7 := fact185 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell121 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact130 n02; have f7 := fact183 p
  have f8 := fact186 p; have f9 := fact184 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell122 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact11 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact132 n03; have f6 := fact183 p; have f7 := fact186 p
  have f8 := fact184 p; have f9 := fact185 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n20 : Neg r 2 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell0 h n20 n30 p
  · exact cell1 h n10 n20 n31
  · exact cell2 h n20 n32 p
  · exact cell3 h n10 n33 p

private theorem cover1 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell8 h n10 n23 n32 n50 p
  · exact cell9 h n10 n51
  · exact cell10 h n10 n23 n32 n52 p
  · exact cell11 h n32 n53 p

private theorem cover2 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell6 h n23 n30 p
  · exact cell7 h n10 n31 p
  · exact cover1 h n10 n23 n32 o5 p
  · exact cell3 h n10 n33 p

private theorem cover3 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (o2 : Outside r 2) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover0 h n10 n20 o3 p
  · exact cell4 h n10 n21 p
  · exact cell5 h n10 n22 p
  · exact cover2 h n10 n23 o3 o5 p

private theorem cover4 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell12 h n11 n40
  · exact cell13 h n11 n41 p
  · exact cell14 h n11 n42 p
  · exact cell15 h n11 n43 p

private theorem cover5 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell0 h n20 n30 p
  · exact cell16 h n21 n30 p
  · exact cell17 h n22 n30 p
  · exact cell6 h n23 n30 p

private theorem cover6 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell20 h n40 n61 n71
  · exact cell21 h n12 n31 n41 p
  · exact cell22 h n12 n31 n42 n71 p
  · exact cell23 h n12 n31 n43 n61 p

private theorem cover7 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell27 h n12 n23 n71 n80
  · exact cell28 h n23 n40 n62 n81
  · exact cell29 h n23 n31 n82
  · exact cell30 h n40 n62 n71 n83

private theorem cover8 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell24 h n20 n31 n40 n62 n71 p
  · exact cell25 h n21 n31 n40 n71 p
  · exact cell26 h n22 n31 n40 n62 n71 p
  · exact cover7 h n12 n23 n31 n40 n62 n71 o8

private theorem cover9 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover8 h n12 n31 n40 n62 n71 o2 o8 p
  · exact cell31 h n41 n62 p
  · exact cell32 h n31 n42 n62 n71 p
  · exact cell33 h n43 n62 p

private theorem cover10 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell19 h n12 n60 n71
  · exact cover6 h n12 n31 n61 n71 o4 p
  · exact cover9 h n12 n31 n62 n71 o2 o4 o8 p
  · exact cell34 h n12 n31 n63 n71 p

private theorem cover11 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) (o5 : Outside r 5) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell38 h n23 n31 n50 n72 n80
  · exact cell39 h n23 n31 n51 n72 n80
  · exact cell40 h n23 n31 n52 n72 n80
  · exact cell41 h n31 n53 n72 n80

private theorem cover12 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o5 : Outside r 5) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover11 h n23 n31 n72 n80 o5
  · exact cell42 h n23 n40 n72 n81
  · exact cell29 h n23 n31 n82
  · exact cell43 h n72 n83

private theorem cover13 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell35 h n20 n31
  · exact cell36 h n21 n31 n40 n72 p
  · exact cell37 h n22 n31 n40 p
  · exact cover12 h n23 n31 n40 n72 o5 o8

private theorem cover14 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover13 h n31 n40 n72 o2 o5 o8 p
  · exact cell44 h n41 n72 p
  · exact cell45 h n31 n42 p
  · exact cell46 h n43 n72

private theorem cover15 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell18 h n12 n31 n70
  · exact cover10 h n12 n31 n71 o2 o4 o6 o8 p
  · exact cover14 h n31 n72 o2 o4 o5 o8 p
  · exact cell47 h n12 n31 n73 p

private theorem cover16 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell20 h n40 n61 n71
  · exact cell51 h n12 n32 n41 n51 p
  · exact cell52 h n32 n42 n51 n61 n71 p
  · exact cell53 h n12 n32 n43 n51 n61 n71 p

private theorem cover17 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell57 h n40 n51 n71 n80
  · exact cell58 h n23 n32 n40 n71 n81
  · exact cell59 h n23 n40 n51 n71 n82
  · exact cell60 h n32 n83

private theorem cover18 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell54 h n20 n40 n51 n71
  · exact cell55 h n21 n32 n40 n51 n71 p
  · exact cell56 h n22 n40 n51 n71 p
  · exact cover17 h n23 n32 n40 n51 n71 o8

private theorem cover19 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover18 h n32 n40 n51 n71 o2 o8 p
  · exact cell61 h n32 n41 n62 p
  · exact cell62 h n42 n51 n71 p
  · exact cell63 h n32 n43 n62 p

private theorem cover20 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell50 h n32 n60 n71
  · exact cover16 h n12 n32 n51 n61 n71 o4 p
  · exact cover19 h n32 n51 n62 n71 o2 o4 o8 p
  · exact cell64 h n32 n63

private theorem cover21 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell68 h n23 n32 n51 n72 n80
  · exact cell42 h n23 n40 n72 n81
  · exact cell69 h n23 n32 n51 n72 n82
  · exact cell60 h n32 n83

private theorem cover22 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell65 h n20 n51
  · exact cell66 h n21 n32 n40 n51 n72 p
  · exact cell67 h n22 n40 n51 p
  · exact cover21 h n23 n32 n40 n51 n72 o8

private theorem cover23 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover22 h n32 n40 n51 n72 o2 o8 p
  · exact cell70 h n32 n41 n72 p
  · exact cell71 h n42 n51 p
  · exact cell46 h n43 n72

private theorem cover24 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell49 h n51 n70
  · exact cover20 h n12 n32 n51 n71 o2 o4 o6 o8 p
  · exact cover23 h n32 n51 n72 o2 o4 o8 p
  · exact cell72 h n32 n73

private theorem cover25 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell76 h n23 n52 n80 p
  · exact cell77 h n12 n23 n32 n40 n81
  · exact cell78 h n23 n82 p
  · exact cell60 h n32 n83

private theorem cover26 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell73 h n20 n32 n52 p
  · exact cell74 h n21 n32 n40 p
  · exact cell75 h n12 n22 n32 n40 p
  · exact cover25 h n12 n23 n32 n40 n52 o8 p

private theorem cover27 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell80 h n20 n32 n42 p
  · exact cell81 h n21 n32 n42 p
  · exact cell82 h n22 n42 p
  · exact cell83 h n23 n32 n42

private theorem cover28 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n52 : Neg r 5 2) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover26 h n12 n32 n40 n52 o2 o8 p
  · exact cell79 h n12 n41 n52 p
  · exact cover27 h n32 n42 o2 p
  · exact cell84 h n43 n52

private theorem cover29 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell48 h n12 n32 n50 p
  · exact cover24 h n12 n32 n51 o2 o4 o6 o7 o8 p
  · exact cover28 h n12 n32 n52 o2 o4 o8 p
  · exact cell85 h n32 n53 p

private theorem cover30 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover5 h n30 o2 p
  · exact cover15 h n12 n31 o2 o4 o5 o6 o7 o8 p
  · exact cover29 h n12 n32 o2 o4 o5 o6 o7 o8 p
  · exact cell86 h n12 n33

private theorem cover31 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell87 h n13 n30 p
  · exact cell88 h n13 n31 p
  · exact cell89 h n13 n32
  · exact cell90 h n13 n33 p

private theorem cover32 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover3 h n10 o2 o3 o5 p
  · exact cover4 h n11 o4 p
  · exact cover30 h n12 o2 o3 o4 o5 o6 o7 o8 p
  · exact cover31 h n13 o3 p

private theorem cover33 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell91 h n00 p
  · exact cell92 h n01 p
  · exact cell93 h n02 p
  · exact cell94 h n03 p

private theorem cover34 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 2) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell95 h n00 p
  · exact cell96 h n01 p
  · exact cell97 h n02 p
  · exact cell98 h n03 p

private theorem cover35 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell99 h n00 p
  · exact cell100 h n01 p
  · exact cell101 h n02 p
  · exact cell102 h n03 p

private theorem cover36 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 4) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell103 h n00 p
  · exact cell104 h n01 p
  · exact cell105 h n02 p
  · exact cell106 h n03 p

private theorem cover37 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell107 h n00 p
  · exact cell108 h n01 p
  · exact cell109 h n02 p
  · exact cell110 h n03 p

private theorem cover38 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 6) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell111 h n00 p
  · exact cell112 h n01 p
  · exact cell113 h n02 p
  · exact cell114 h n03 p

private theorem cover39 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell115 h n00 p
  · exact cell116 h n01 p
  · exact cell117 h n02 p
  · exact cell118 h n03 p

private theorem cover40 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell119 h n00 p
  · exact cell120 h n01 p
  · exact cell121 h n02 p
  · exact cell122 h n03 p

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
  exact cover32 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r false 0 (valid h.regular 1) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover33 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r false 0 (valid h.regular 2) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover34 h (outside 0 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r false 0 (valid h.regular 3) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover35 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r false 0 (valid h.regular 4) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover36 h (outside 0 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r false 0 (valid h.regular 5) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover37 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r false 0 (valid h.regular 6) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover38 h (outside 0 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r false 0 (valid h.regular 7) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover39 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r false 0) :
    (Piece r 0).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r false 0 (valid h.regular 8) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover40 h (outside 0 (by tauto)) p

/-- At an admissible register the target and the union of the eight pieces contain the same site. -/
theorem coverage (r : Register) (regular : Regular r true 0) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 9, (corrected r true (-1) false i.val).lattice r 1 false 0) :
    ((corrected r true (-1) false 0).contains r false 0) ↔ ∃ i : Fin 8, (corrected r true (-1) false (i.val+1)).contains r false 0 := by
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

end FLatticePaper.Tiles.CorrectedRegisterShortOneDirectLowEven
