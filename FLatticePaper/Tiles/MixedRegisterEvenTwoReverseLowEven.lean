import FLatticePaper.Tiles.CorrectedMixedDiagram
import Mathlib.Tactic.ClearExcept

/-! The even mixed alternate diagram, with prefix letter 2, previous sign 1,
sector 0, and even physical parity. -/

namespace FLatticePaper.Tiles.MixedRegisterEvenTwoReverseLowEven

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram CorrectedMixedDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := mixed r false 1 true i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r false 0 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r false 0 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r false 0
  multiple : r.M ∣ r.S
  scaleRun : r.S=r.M
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r 1 false 0

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 10) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,mixed,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Hyp r) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Hyp r) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact2 {r : Register} (b0 : Hyp r) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact3 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact4 {r : Register} (b0 : Neg r 1 0) :
    r.Y - 1 + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact5 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact6 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact7 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact8 {r : Register} (b0 : Neg r 1 1) :
    r.M < r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0

private theorem fact9 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + 2 * r.T - 1) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact10 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact11 {r : Register} (b0 : Neg r 5 0) :
    r.Y - r.M + (r.d - r.n) < 1 ∨ r.T < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact12 {r : Register} (b0 : Neg r 5 0) :
    r.Y - r.M + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - r.M + r.d := by
  normalize_fact b0 7

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    r.X < 1 + (r.M + r.T) + r.n ∨ 1 - (r.Y + (r.d + r.n)) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact14 {r : Register} (b0 : Hyp r) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact15 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact16 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + (r.Y - r.M + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact17 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X + r.T + r.d := by
  normalize_fact b0 7

private theorem fact18 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact19 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact20 {r : Register} (b0 : Neg r 8 1) :
    r.M ≤ 4 + (r.Y - (r.M + 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact21 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 3 ∨ 3 * r.T < r.X + r.T + r.d := by
  normalize_fact b0 8

private theorem fact22 {r : Register} (b0 : Neg r 5 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact23 {r : Register} (b0 : Neg r 8 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Pos r 0) :
    -4 < r.X ∨ r.Y ≤ -(4 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact25 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact26 {r : Register} (b0 : Neg r 5 2) :
    r.X < r.M ∨ r.M < r.Y := by
  normalize_fact b0 5

private theorem fact27 {r : Register} (b0 : Neg r 8 3) :
    r.M - r.T + r.n < r.X - r.T := by
  normalize_fact b0 0

private theorem fact28 {r : Register} (b0 : Neg r 5 3) :
    r.T + r.n < r.X - r.M ∨ r.Y - r.M + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact29 {r : Register} (b0 : Hyp r) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact30 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨ r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 1 0 0 0 0

private theorem fact31 {r : Register} (b0 : Neg r 1 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Neg r 3 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact33 {r : Register} (b0 : Neg r 3 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * r.T < r.X + r.d := by
  normalize_fact b0 7

private theorem fact34 {r : Register} (b0 : Neg r 7 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Pos r 0) :
    -1 < r.X ∨ r.Y + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact36 {r : Register} (b0 : Pos r 0) :
    r.X ≤ r.M + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact37 {r : Register} (b0 : Neg r 3 1) :
    2 * r.T ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact38 {r : Register} (b0 : Neg r 3 1) :
    2 * r.T < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact39 {r : Register} (b0 : Neg r 3 1) :
    2 * r.T - (r.Y + 2 * r.n) < 1 ∨ r.T < 1 - (r.X + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact40 {r : Register} (b0 : Neg r 7 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.d < 1 - r.X := by
  normalize_fact b0 5

private theorem fact41 {r : Register} (b0 : Pos r 0) :
    -2 < r.X ∨ r.Y ≤ -(2 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact42 {r : Register} (b0 : Pos r 0) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact43 {r : Register} (b0 : Neg r 3 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact44 {r : Register} (b0 : Neg r 3 2) :
    r.X < 1 ∨ 2 * r.T < r.Y := by
  normalize_fact b0 6

private theorem fact45 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact46 {r : Register} (b0 : Neg r 3 3) :
    r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact47 {r : Register} (b0 : Neg r 7 1) :
    r.M ≤ 4 + (r.Y - 2 * r.T + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact48 {r : Register} (b0 : Neg r 7 2) :
    r.X < 1 := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : Pos r 0) :
    -3 < r.X ∨ r.Y ≤ -(3 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact50 {r : Register} (b0 : Neg r 3 3) :
    r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Neg r 7 3) :
    r.M - r.T + r.n < r.X - 1 := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Neg r 1 3) :
    r.M + r.n < r.X - r.T := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact54 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T - (r.Y - (r.M - 1) + 2 * r.n) < -1 ∨ r.X + r.T + (-r.d + -r.n) < r.T + 1 := by
  normalize_fact b0 4

private theorem fact55 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T < r.Y - (r.M - 1) + 2 * r.n ∨ r.X + r.T + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact56 {r : Register} (b0 : Neg r 4 2) :
    r.X + r.T ≤ 4 := by
  normalize_fact b0 0

private theorem fact57 {r : Register} (b0 : Neg r 4 3) :
    r.T ≤ 4 + (r.X + r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact59 {r : Register} (b0 : Neg r 7 1) :
    r.M - (r.Y - 2 * r.T + 2 * r.n) < 3 ∨ 3 * (r.M - r.T) < r.X - 1 + (-r.d + -r.n) := by
  normalize_fact b0 8

private theorem fact60 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact61 {r : Register} (b0 : Neg r 5 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y - r.M + 2 * r.n) < 1 ∨ r.T < 1 - (r.X - r.M + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact63 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y - r.M + 2 * r.n) < 2 ∨ 2 * r.T < 1 - (r.X - r.M + (-r.d + -r.n)) := by
  normalize_fact b0 7

private theorem fact64 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M < 1 ∨ 2 * r.T < r.Y - r.M := by
  normalize_fact b0 6

private theorem fact66 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact67 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + -r.n) < -1 ∨ r.Y - r.M + (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact68 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact69 {r : Register} (b0 : Pos r 0) :
    r.X < 4 + (r.M + r.T) + r.n ∨ 4 * (r.M + 2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact70 {r : Register} (b0 : Pos r 0) :
    r.X < 3 + (r.M + r.T) + r.n ∨ 3 * (r.M + 2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact71 {r : Register} (b0 : Pos r 0) :
    r.X < 2 + (r.M + r.T) + r.n ∨ 2 * (r.M + 2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact72 {r : Register} (b0 : Neg r 7 1) :
    r.M - (r.Y - 2 * r.T + 2 * r.n) < 1 ∨ r.M - r.T < r.X - 1 + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact73 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact74 {r : Register} (b0 : Pos r 0) :
    1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ r.M + r.T := by
  normalize_fact b0 0 6

private theorem fact75 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact76 {r : Register} (b0 : Neg r 2 1) :
    r.M < r.Y - (r.M + 2 * r.T - 1) + 2 * r.n := by
  normalize_fact b0 0

private theorem fact77 {r : Register} (b0 : Neg r 2 2) :
    r.X < 1 - r.T := by
  normalize_fact b0 0

private theorem fact78 {r : Register} (b0 : Neg r 2 3) :
    r.M + r.n < r.X - (1 - r.T) := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - 2 * r.T + 2 * r.n ∨ r.Y - 2 * r.T + 2 * r.n < r.M ∨ r.X - 1 + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X - 1 + (-r.d + -r.n) := by
  normalize_fact gap b0 7 1 0 0 0

private theorem fact80 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 4 + (r.M + 2 * r.T) ∨ 4 * (r.M + r.T) + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact81 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 1 + (r.M + 2 * r.T) ∨ 1 - (r.X + (-r.d + -r.n)) + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact82 {r : Register} (b0 : Pos r 0) :
    r.Y + 2 * r.n < 2 + (r.M + 2 * r.T) ∨ 2 * (r.M + r.T) + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 3

private theorem fact83 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact84 {r : Register} (b0 : Neg r 5 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ 0 < r.X - r.M + r.d := by
  normalize_fact b0 5

private theorem fact85 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) + 2 * r.n ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact86 {r : Register} (b0 : Pos r 9) :
    -3 < r.X + r.T ∨ 3 * (r.M + 2 * r.T) + r.Y + 1 ≤ r.M := by
  normalize_fact b0 2 2

private theorem fact87 {r : Register} (b0 : Pos r 9) :
    -2 < r.X + r.T ∨ 2 * (r.M + 2 * r.T) + r.Y + 1 ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact88 {r : Register} (b0 : Pos r 9) :
    -1 < r.X + r.T ∨ r.Y - (r.M + -1) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact89 {r : Register} (b0 : Pos r 9) :
    r.X + r.T ≤ r.M + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact90 {r : Register} (b0 : Pos r 9) :
    r.X + r.T < 4 + (r.M + r.T) + r.n ∨ 4 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + -1) + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact91 {r : Register} (b0 : Pos r 9) :
    r.X + r.T < 3 + (r.M + r.T) + r.n ∨ 3 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + -1) + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact92 {r : Register} (b0 : Pos r 9) :
    r.X + r.T < 2 + (r.M + r.T) + r.n ∨ 2 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + -1) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact93 {r : Register} (b0 : Pos r 9) :
    r.X + r.T < 1 + (r.M + r.T) + r.n ∨ 1 - (r.Y - (r.M + -1) + (r.d + r.n)) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact94 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T - (r.Y - (r.M - 1) + 2 * r.n) < 1 ∨ r.T < 1 - (r.X + r.T + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact95 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact96 {r : Register} (b0 : Neg r 4 2) :
    r.X + r.T < 1 ∨ 2 * r.T < r.Y - (r.M - 1) := by
  normalize_fact b0 6

private theorem fact97 {r : Register} (b0 : Pos r 9) :
    0 < r.X + r.T ∨ r.Y + 1 ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact98 {r : Register} (b0 : Neg r 4 3) :
    r.T - (r.X + r.T + -r.n) < -1 ∨ r.Y - (r.M - 1) + (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact99 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) + 2 * r.n < 1 + (r.M + 2 * r.T) ∨ 1 - (r.X + r.T + (-r.d + -r.n)) + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact100 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + (r.M - 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + (r.M - 1)) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M + -r.T) + r.d := by
  normalize_fact b0 6

private theorem fact102 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + (r.M - 1)) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M + -r.T) + r.d := by
  normalize_fact b0 7

private theorem fact103 {r : Register} (b0 : Neg r 8 1) :
    r.M - (r.Y - (r.M + 1) + 2 * r.n) < 1 ∨ r.M - r.T < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact104 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (r.M + 2 * r.T - 1) + 2 * r.n ∨ r.Y - (r.M + 2 * r.T - 1) + 2 * r.n < r.M ∨ r.X - (1 - r.T) + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X - (1 - r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 2 1 0 0 0

private theorem fact105 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + (r.M - 1)) + 2 * r.n ∨ r.X - (r.M + -r.T) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact106 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + (r.M - 1)) + 2 * r.n) < 1 ∨ r.T < 1 - (r.X - (r.M + -r.T) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact107 {r : Register} (b0 : Neg r 6 2) :
    r.X ≤ 4 + (r.M + -r.T) := by
  normalize_fact b0 0

private theorem fact108 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -r.T) < 1 ∨ 2 * r.T < r.Y - (r.M + (r.M - 1)) := by
  normalize_fact b0 6

private theorem fact109 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) + 2 * r.n < 4 + (r.M + 2 * r.T) ∨ 4 * (r.M + r.T) + 1 ≤ r.X + r.T + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact110 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -r.T) + -r.n) < -1 ∨ r.Y - (r.M + (r.M - 1)) + (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact111 {r : Register} (b0 : Neg r 6 3) :
    r.T + r.n < r.X - (r.M + -r.T) ∨ r.Y - (r.M + (r.M - 1)) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact112 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 2 ∨ r.d + 2 * (r.M - r.T) < r.T - r.X := by
  normalize_fact b0 7

private theorem fact113 {r : Register} (b0 : Pos r 9) :
    -4 < r.X + r.T ∨ 4 * (r.M + 2 * r.T) + r.Y + 1 ≤ r.M := by
  normalize_fact b0 2 1

private theorem fact114 {r : Register} (b0 : Neg r 4 2) :
    r.X + r.T < 0 ∨ r.M - 1 < r.Y := by
  normalize_fact b0 5

private theorem fact115 {r : Register} (b0 : Neg r 4 3) :
    r.T + r.n < r.X + r.T ∨ r.Y - (r.M - 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact116 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.T < r.X + r.T + r.d := by
  normalize_fact b0 6

private theorem fact117 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) + 2 * r.n < r.M + 2 * r.T ∨ 1 ≤ r.X + r.T + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact118 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X - r.M + -r.n) := by
  normalize_fact b0 0

private theorem fact119 {r : Register} (b0 : Hyp r) :
    r.S = r.M := by
  normalize_fact b0.scaleRun

private theorem fact120 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact121 {r : Register} (b0 : Hyp r) :
    0 < r.X ∨ r.X < 0 ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 3 2 0 0 0

private theorem fact122 {r : Register} (b0 : Hyp r) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.Y - r.M + (r.d - r.n) < 0 ∨ r.X - r.M + r.d ≤ -r.S ∨ r.M ≤ r.S + (r.X - r.M + r.d) := by
  normalize_fact gap b0 5 0 0 0 (-1)

private theorem fact123 {r : Register} (b0 : Pos r 9) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X + r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact124 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 1 0 0 0 1

private theorem fact125 {r : Register} (b0 : Hyp r) :
    r.M + r.n < r.X - r.T ∨ r.X - r.T < r.M + r.n ∨ r.Y - 1 + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 + (r.d + r.n) := by
  normalize_fact gap b0 1 3 0 0 0

private theorem fact126 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.M + r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact127 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * (r.M + r.T) < r.X + r.d := by
  normalize_fact b0 7

private theorem fact128 {r : Register} (b0 : Pos r 1) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact129 {r : Register} (b0 : Pos r 1) :
    r.Y - 1 + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact130 {r : Register} (b0 : Pos r 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact131 {r : Register} (b0 : Pos r 1) :
    r.X ≤ r.M + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact132 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact133 {r : Register} (b0 : Neg r 0 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact134 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact135 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact136 {r : Register} (b0 : Pos r 2) :
    0 ≤ r.Y - (r.M + 2 * r.T - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact137 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (r.M + 2 * r.T - 1) + 2 * r.n ∨ r.Y - (r.M + 2 * r.T - 1) + 2 * r.n < r.M ∨ r.X - (1 - r.T) + (-r.d + -r.n) ≤ -r.S ∨ r.M ≤ r.S + (r.X - (1 - r.T) + (-r.d + -r.n)) := by
  normalize_fact gap b0 2 1 0 0 (-1)

private theorem fact138 {r : Register} (b0 : Hyp r) :
    1 - r.T < r.X ∨ r.X < 1 - r.T ∨ r.Y ≤ r.M + 2 * r.T - 1 ∨ r.M ≤ r.Y - (r.M + 2 * r.T - 1) := by
  normalize_fact gap b0 2 2 0 0 0

private theorem fact139 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T < r.Y - (r.M + -1) + 2 * r.n ∨ r.X + r.T + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact140 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T - (r.Y - (r.M + -1) + 2 * r.n) < 1 ∨ r.M + r.T < 1 - (r.X + r.T + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact141 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + 2 * r.T - 1) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact142 {r : Register} (b0 : Pos r 2) :
    1 ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact143 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.M + r.n + (1 - r.T) := by
  normalize_fact b0 3 0

private theorem fact144 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T < 1 ∨ r.M + 2 * r.T < r.Y - (r.M + -1) := by
  normalize_fact b0 6

private theorem fact145 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T ≤ 4 + (r.X + r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact146 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact147 {r : Register} (b0 : Pos r 3) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact148 {r : Register} (b0 : Pos r 3) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact149 {r : Register} (b0 : Pos r 3) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact150 {r : Register} (b0 : Pos r 3) :
    -1 < r.X ∨ r.Y ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact151 {r : Register} (b0 : Pos r 3) :
    r.X < 4 + r.T + r.n ∨ 4 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact152 {r : Register} (b0 : Pos r 3) :
    r.X < 3 + r.T + r.n ∨ 3 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact153 {r : Register} (b0 : Pos r 3) :
    r.X < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact154 {r : Register} (b0 : Pos r 3) :
    r.X < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact155 {r : Register} (b0 : Pos r 3) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact156 {r : Register} (b0 : Neg r 0 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact157 {r : Register} (b0 : Neg r 0 2) :
    r.X < 1 ∨ r.M + 2 * r.T < r.Y := by
  normalize_fact b0 6

private theorem fact158 {r : Register} (b0 : Pos r 3) :
    r.Y + 2 * r.n < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact159 {r : Register} (b0 : Pos r 3) :
    r.Y + 2 * r.n < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 2

private theorem fact160 {r : Register} (b0 : Pos r 3) :
    r.Y + 2 * r.n < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 3

private theorem fact161 {r : Register} (b0 : Pos r 3) :
    r.Y + 2 * r.n < 2 * r.T ∨ 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact162 {r : Register} (b0 : Pos r 3) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact163 {r : Register} (b0 : Pos r 3) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact164 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact165 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + -1) + (r.d - r.n) < 1 ∨ r.M + r.T < r.X + r.T + r.d := by
  normalize_fact b0 6

private theorem fact166 {r : Register} (b0 : Pos r 4) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X + r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact167 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact168 {r : Register} (b0 : Pos r 4) :
    -4 ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact169 {r : Register} (b0 : Pos r 4) :
    -1 < r.X + r.T ∨ 2 * r.T + r.Y ≤ r.M - 1 := by
  normalize_fact b0 2 4

private theorem fact170 {r : Register} (b0 : Pos r 4) :
    r.X + r.T < 4 + r.T + r.n ∨ 4 * (2 * r.T) + 1 ≤ r.Y - (r.M - 1) + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact171 {r : Register} (b0 : Pos r 4) :
    r.X + r.T < 3 + r.T + r.n ∨ 3 * (2 * r.T) + 1 ≤ r.Y - (r.M - 1) + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact172 {r : Register} (b0 : Pos r 4) :
    r.X + r.T < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M - 1) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact173 {r : Register} (b0 : Pos r 4) :
    r.X + r.T < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M - 1) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact174 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y - (r.M + -1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact175 {r : Register} (b0 : Pos r 4) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact176 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T ≤ 4 := by
  normalize_fact b0 0

private theorem fact177 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T < 0 ∨ r.M < r.Y + 1 := by
  normalize_fact b0 5

private theorem fact178 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M - 1) + 2 * r.n < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X + r.T + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact179 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M - 1) + 2 * r.n < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + r.T + (-r.d + -r.n) := by
  normalize_fact b0 1 2

private theorem fact180 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M - 1) + 2 * r.n < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X + r.T + (-r.d + -r.n) := by
  normalize_fact b0 1 3

private theorem fact181 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M - 1) + 2 * r.n < 2 * r.T ∨ 1 ≤ r.X + r.T + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact182 {r : Register} (b0 : Pos r 4) :
    0 < r.X + r.T ∨ r.Y ≤ r.M - 1 := by
  normalize_fact b0 2 5

private theorem fact183 {r : Register} (b0 : Pos r 4) :
    r.X + r.T ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact184 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact185 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact186 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact187 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact188 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M + 2 * r.n < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 1 2

private theorem fact189 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M + 2 * r.n < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 1 4

private theorem fact190 {r : Register} (b0 : Pos r 5) :
    r.M < 1 + r.X ∨ 2 * r.T + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact191 {r : Register} (b0 : Pos r 5) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact192 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact193 {r : Register} (b0 : Pos r 5) :
    r.X - r.M < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - r.M + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact194 {r : Register} (b0 : Pos r 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact195 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - (r.X + -r.n) < -1 ∨ -(2 * r.T) < 1 - (r.Y + (r.d + r.n)) + r.M := by
  normalize_fact b0 4

private theorem fact196 {r : Register} (b0 : Pos r 5) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact197 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M + 2 * r.n < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact198 {r : Register} (b0 : Pos r 5) :
    r.X - r.M < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - r.M + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact199 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + (r.M - 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact200 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M - 1)) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact201 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M - 1)) + 2 * r.n < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + -r.T) + (-r.d + -r.n) := by
  normalize_fact b0 1 2

private theorem fact202 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M - 1)) + 2 * r.n < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + -r.T) + (-r.d + -r.n) := by
  normalize_fact b0 1 4

private theorem fact203 {r : Register} (b0 : Pos r 6) :
    r.M < 1 + r.X + r.T ∨ 2 * r.T + r.Y ≤ r.M + (r.M - 1) := by
  normalize_fact b0 2 4

private theorem fact204 {r : Register} (b0 : Pos r 6) :
    r.M < r.X + r.T ∨ r.Y ≤ r.M + (r.M - 1) := by
  normalize_fact b0 2 5

private theorem fact205 {r : Register} (b0 : Pos r 6) :
    r.X ≤ r.T + 4 + r.n + (r.M + -r.T) := by
  normalize_fact b0 3 0

private theorem fact206 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -r.T) < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + (r.M - 1)) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact207 {r : Register} (b0 : Pos r 6) :
    r.M ≤ r.X + 4 + r.T := by
  normalize_fact b0 2 0

private theorem fact208 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T - (r.X + r.T + -r.n) < -1 ∨ -(2 * r.T) < 1 - (r.Y - (r.M + -1) + (r.d + r.n)) + r.M := by
  normalize_fact b0 4

private theorem fact209 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T + r.n < r.X + r.T ∨ r.Y - (r.M + -1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact210 {r : Register} (b0 : Pos r 6) :
    1 < r.Y - (r.M + (r.M - 1)) + (r.d - r.n) ∨ r.X - (r.M + -r.T) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact211 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M - 1)) + 2 * r.n < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - (r.M + -r.T) + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact212 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -r.T) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + (r.M - 1)) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact213 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact214 {r : Register} (b0 : Pos r 7) :
    r.Y - 2 * r.T + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact215 {r : Register} (b0 : Pos r 7) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact216 {r : Register} (b0 : Pos r 7) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact217 {r : Register} (b0 : Pos r 7) :
    -1 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact218 {r : Register} (b0 : Pos r 7) :
    r.Y - 2 * r.T + 2 * r.n < 2 + r.M ∨ r.X - 1 + (-r.d + -r.n) ≤ -(2 * (r.M - r.T)) := by
  normalize_fact b0 1 3

private theorem fact219 {r : Register} (b0 : Pos r 7) :
    r.Y - 2 * r.T + 2 * r.n < 1 + r.M ∨ r.X - 1 + (-r.d + -r.n) ≤ r.T - r.M := by
  normalize_fact b0 1 4

private theorem fact220 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact221 {r : Register} (b0 : Pos r 8) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact222 {r : Register} (b0 : Pos r 8) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact223 {r : Register} (b0 : Pos r 8) :
    r.Y - (r.M + 1) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem cell0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 n10; have f5 := fact5 p; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact2 h; have f3 := fact8 n11
  have f4 := fact9 n20; have f5 := fact10 n40; have f6 := fact11 n50; have f7 := fact12 n50
  have f8 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact14 h; have f1 := fact7 h; have f2 := fact15 h; have f3 := fact8 n11
  have f4 := fact10 n40; have f5 := fact16 n51; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact8 n11; have f3 := fact17 n40
  have f4 := fact18 n80; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact14 h; have f1 := fact15 h; have f2 := fact19 h; have f3 := fact8 n11
  have f4 := fact9 n20; have f5 := fact10 n40; have f6 := fact20 n81; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact15 h
  have f4 := fact2 h; have f5 := fact8 n11; have f6 := fact10 n40; have f7 := fact21 n40
  have f8 := fact22 n52; have f9 := fact23 n82; have f10 := fact6 p; have f11 := fact24 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact25 h; have f1 := fact14 h; have f2 := fact15 h; have f3 := fact8 n11
  have f4 := fact10 n40; have f5 := fact26 n52; have f6 := fact27 n83
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact2 h
  have f4 := fact8 n11; have f5 := fact9 n20; have f6 := fact10 n40; have f7 := fact28 n53
  have f8 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact29 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact3 h; have f6 := fact30 h; have f7 := fact31 n12
  have f8 := fact32 n30; have f9 := fact33 n30; have f10 := fact10 n40; have f11 := fact34 n70
  have f12 := fact5 p; have f13 := fact6 p; have f14 := fact35 p; have f15 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact29 h
  have f4 := fact15 h; have f5 := fact2 h; have f6 := fact19 h; have f7 := fact3 h
  have f8 := fact31 n12; have f9 := fact9 n20; have f10 := fact37 n31; have f11 := fact38 n31
  have f12 := fact39 n31; have f13 := fact34 n70; have f14 := fact40 n70; have f15 := fact41 p
  have f16 := fact35 p; have f17 := fact42 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact7 h; have f2 := fact29 h; have f3 := fact1 h
  have f4 := fact15 h; have f5 := fact3 h; have f6 := fact43 n32; have f7 := fact44 n32
  have f8 := fact10 n40; have f9 := fact34 n70; have f10 := fact40 n70; have f11 := fact5 p
  have f12 := fact6 p; have f13 := fact35 p; have f14 := fact42 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact45 h; have f2 := fact15 h; have f3 := fact3 h
  have f4 := fact31 n12; have f5 := fact46 n33; have f6 := fact5 p; have f7 := fact6 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact14 h; have f1 := fact7 h; have f2 := fact15 h; have f3 := fact9 n20
  have f4 := fact10 n40; have f5 := fact47 n71; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact29 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact3 h; have f5 := fact31 n12; have f6 := fact32 n30; have f7 := fact48 n72
  have f8 := fact5 p; have f9 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact7 h; have f2 := fact15 h; have f3 := fact2 h
  have f4 := fact19 h; have f5 := fact3 h; have f6 := fact31 n12; have f7 := fact9 n20
  have f8 := fact37 n31; have f9 := fact10 n40; have f10 := fact48 n72; have f11 := fact6 p
  have f12 := fact24 p; have f13 := fact49 p; have f14 := fact41 p; have f15 := fact35 p
  have f16 := fact42 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact29 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact3 h; have f5 := fact31 n12; have f6 := fact9 n20; have f7 := fact43 n32
  have f8 := fact10 n40; have f9 := fact48 n72; have f10 := fact5 p; have f11 := fact6 p
  have f12 := fact41 p; have f13 := fact35 p; have f14 := fact42 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact50 n33; have f6 := fact48 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact31 n12; have f6 := fact51 n73; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact2 h; have f3 := fact52 n13
  have f4 := fact9 n20; have f5 := fact10 n40; have f6 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact15 h
  have f4 := fact2 h; have f5 := fact19 h; have f6 := fact9 n20; have f7 := fact53 n41
  have f8 := fact54 n41; have f9 := fact55 n41; have f10 := fact42 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact56 n42; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 n10; have f5 := fact57 n43; have f6 := fact5 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact8 n11; have f6 := fact34 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact15 h; have f3 := fact58 h
  have f4 := fact2 h; have f5 := fact19 h; have f6 := fact9 n20; have f7 := fact47 n71
  have f8 := fact59 n71; have f9 := fact36 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact60 h; have f1 := fact8 n11; have f2 := fact57 n43; have f3 := fact48 n72
  have f4 := fact42 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact2 h; have f3 := fact8 n11
  have f4 := fact9 n20; have f5 := fact61 n50; have f6 := fact11 n50; have f7 := fact12 n50
  have f8 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) (n73 : Neg r 7 3) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact2 h; have f3 := fact9 n20
  have f4 := fact16 n51; have f5 := fact62 n51; have f6 := fact63 n51; have f7 := fact51 n73
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n73 : Neg r 7 3) (n80 : Neg r 8 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact15 h; have f3 := fact2 h
  have f4 := fact19 h; have f5 := fact8 n11; have f6 := fact51 n73; have f7 := fact64 n80
  have f8 := fact18 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact9 n20; have f6 := fact20 n81; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n73 : Neg r 7 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact51 n73; have f6 := fact23 n82; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact25 h; have f1 := fact45 h; have f2 := fact9 n20; have f3 := fact65 n52
  have f4 := fact27 n83; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact2 h
  have f4 := fact19 h; have f5 := fact66 h; have f6 := fact8 n11; have f7 := fact9 n20
  have f8 := fact57 n43; have f9 := fact67 n53; have f10 := fact28 n53; have f11 := fact68 p
  have f12 := fact69 p; have f13 := fact70 p; have f14 := fact71 p; have f15 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact29 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact19 h; have f5 := fact3 h; have f6 := fact30 h; have f7 := fact31 n12
  have f8 := fact9 n20; have f9 := fact32 n30; have f10 := fact33 n30; have f11 := fact57 n43
  have f12 := fact5 p; have f13 := fact6 p; have f14 := fact41 p; have f15 := fact35 p
  have f16 := fact36 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact7 h
  have f4 := fact45 h; have f5 := fact15 h; have f6 := fact2 h; have f7 := fact31 n12
  have f8 := fact9 n20; have f9 := fact37 n31; have f10 := fact38 n31; have f11 := fact39 n31
  have f12 := fact34 n70; have f13 := fact40 n70; have f14 := fact35 p; have f15 := fact42 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact7 h; have f2 := fact29 h; have f3 := fact1 h
  have f4 := fact15 h; have f5 := fact3 h; have f6 := fact9 n20; have f7 := fact43 n32
  have f8 := fact44 n32; have f9 := fact57 n43; have f10 := fact40 n70; have f11 := fact5 p
  have f12 := fact6 p; have f13 := fact41 p; have f14 := fact35 p; have f15 := fact42 p
  have f16 := fact36 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact15 h; have f3 := fact2 h
  have f4 := fact19 h; have f5 := fact31 n12; have f6 := fact9 n20; have f7 := fact47 n71
  have f8 := fact72 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact7 h; have f2 := fact15 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact31 n12; have f6 := fact9 n20; have f7 := fact37 n31
  have f8 := fact48 n72; have f9 := fact6 p; have f10 := fact41 p; have f11 := fact35 p
  have f12 := fact42 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact7 h; have f1 := fact29 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact3 h; have f5 := fact9 n20; have f6 := fact43 n32; have f7 := fact57 n43
  have f8 := fact48 n72; have f9 := fact5 p; have f10 := fact6 p; have f11 := fact41 p
  have f12 := fact35 p; have f13 := fact42 p; have f14 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact2 h; have f3 := fact52 n13
  have f4 := fact9 n20; have f5 := fact61 n50; have f6 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact15 h
  have f4 := fact2 h; have f5 := fact52 n13; have f6 := fact9 n20; have f7 := fact16 n51
  have f8 := fact73 n51; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n52 : Neg r 5 2) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact52 n13; have f6 := fact22 n52; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact7 h; have f2 := fact45 h; have f3 := fact52 n13
  have f4 := fact9 n20; have f5 := fact57 n43; have f6 := fact67 n53; have f7 := fact74 p
  have f8 := fact75 p; have f9 := fact36 p; have f10 := fact69 p; have f11 := fact70 p
  have f12 := fact71 p; have f13 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact60 h; have f1 := fact76 n21; have f2 := fact75 p; clear * - f0 f1 f2
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact77 n22; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n80 : Neg r 8 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact15 h; have f3 := fact2 h
  have f4 := fact19 h; have f5 := fact8 n11; have f6 := fact78 n23; have f7 := fact64 n80
  have f8 := fact18 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact20 n81; have f6 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact78 n23; have f6 := fact23 n82; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact15 h
  have f4 := fact58 h; have f5 := fact2 h; have f6 := fact19 h; have f7 := fact8 n11
  have f8 := fact78 n23; have f9 := fact61 n50; have f10 := fact11 n50; have f11 := fact12 n50
  have f12 := fact6 p; have f13 := fact36 p; have f14 := fact69 p; have f15 := fact70 p
  have f16 := fact71 p; have f17 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact19 h; have f6 := fact3 h; have f7 := fact60 h
  have f8 := fact66 h; have f9 := fact79 h; have f10 := fact8 n11; have f11 := fact78 n23
  have f12 := fact73 n51; have f13 := fact62 n51; have f14 := fact27 n83; have f15 := fact68 p
  have f16 := fact80 p; have f17 := fact81 p; have f18 := fact6 p; have f19 := fact36 p
  have f20 := fact70 p; have f21 := fact71 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact45 h; have f2 := fact60 h; have f3 := fact8 n11
  have f4 := fact78 n23; have f5 := fact22 n52; have f6 := fact65 n52; have f7 := fact27 n83
  have f8 := fact82 p; have f9 := fact81 p; have f10 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact19 h; have f6 := fact3 h; have f7 := fact60 h
  have f8 := fact66 h; have f9 := fact8 n11; have f10 := fact78 n23; have f11 := fact67 n53
  have f12 := fact28 n53; have f13 := fact68 p; have f14 := fact80 p; have f15 := fact81 p
  have f16 := fact6 p; have f17 := fact36 p; have f18 := fact70 p; have f19 := fact71 p
  have f20 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact31 n12; have f6 := fact78 n23; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact7 h
  have f4 := fact1 h; have f5 := fact45 h; have f6 := fact15 h; have f7 := fact58 h
  have f8 := fact2 h; have f9 := fact19 h; have f10 := fact3 h; have f11 := fact66 h
  have f12 := fact52 n13; have f13 := fact78 n23; have f14 := fact61 n50; have f15 := fact74 p
  have f16 := fact75 p; have f17 := fact69 p; have f18 := fact70 p; have f19 := fact71 p
  have f20 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact52 n13; have f6 := fact78 n23; have f7 := fact73 n51; have f8 := fact81 p
  have f9 := fact36 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact7 h; have f2 := fact29 h; have f3 := fact1 h
  have f4 := fact45 h; have f5 := fact15 h; have f6 := fact3 h; have f7 := fact52 n13
  have f8 := fact67 n53; have f9 := fact74 p; have f10 := fact81 p; have f11 := fact6 p
  have f12 := fact36 p; have f13 := fact69 p; have f14 := fact70 p; have f15 := fact71 p
  have f16 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact60 h; have f1 := fact4 n10; have f2 := fact83 p; clear * - f0 f1 f2
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact15 h
  have f4 := fact2 h; have f5 := fact19 h; have f6 := fact8 n11; have f7 := fact61 n50
  have f8 := fact84 n50; have f9 := fact11 n50; have f10 := fact85 p; have f11 := fact86 p
  have f12 := fact87 p; have f13 := fact88 p; have f14 := fact89 p; have f15 := fact90 p
  have f16 := fact91 p; have f17 := fact92 p; have f18 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact14 h; have f1 := fact7 h; have f2 := fact15 h; have f3 := fact9 n20
  have f4 := fact10 n40; have f5 := fact16 n51; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact29 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact9 n20; have f6 := fact94 n41; have f7 := fact95 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact2 h
  have f4 := fact8 n11; have f5 := fact9 n20; have f6 := fact96 n42; have f7 := fact16 n51
  have f8 := fact97 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n51 : Neg r 5 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact14 h; have f1 := fact15 h; have f2 := fact19 h; have f3 := fact8 n11
  have f4 := fact9 n20; have f5 := fact16 n51; have f6 := fact34 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact9 n20; have f3 := fact62 n51
  have f4 := fact72 n71; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n72 : Neg r 7 2) : False := by
  have f0 := fact25 h; have f1 := fact14 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact9 n20; have f5 := fact98 n43; have f6 := fact16 n51; have f7 := fact48 n72
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact76 n21; have f5 := fact99 p; have f6 := fact89 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact2 h; have f3 := fact8 n11
  have f4 := fact77 n22; have f5 := fact16 n51; have f6 := fact97 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n51 : Neg r 5 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact14 h; have f1 := fact7 h; have f2 := fact15 h; have f3 := fact8 n11
  have f4 := fact16 n51; have f5 := fact64 n80; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n60 : Neg r 6 0) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact29 h
  have f4 := fact15 h; have f5 := fact58 h; have f6 := fact2 h; have f7 := fact19 h
  have f8 := fact3 h; have f9 := fact78 n23; have f10 := fact16 n51; have f11 := fact100 n60
  have f12 := fact101 n60; have f13 := fact102 n60; have f14 := fact20 n81; have f15 := fact103 n81
  have f16 := fact91 p; have f17 := fact92 p; have f18 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact19 h; have f5 := fact3 h; have f6 := fact104 h; have f7 := fact78 n23
  have f8 := fact105 n61; have f9 := fact106 n61; have f10 := fact83 p; have f11 := fact85 p
  have f12 := fact99 p; have f13 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact45 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact60 h; have f6 := fact78 n23; have f7 := fact107 n62
  have f8 := fact108 n62; have f9 := fact20 n81; have f10 := fact83 p; have f11 := fact85 p
  have f12 := fact109 p; have f13 := fact99 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact29 h
  have f4 := fact1 h; have f5 := fact15 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact8 n11; have f9 := fact78 n23; have f10 := fact16 n51; have f11 := fact110 n63
  have f12 := fact111 n63; have f13 := fact103 n81; have f14 := fact99 p; have f15 := fact89 p
  have f16 := fact91 p; have f17 := fact92 p; have f18 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n60 : Neg r 6 0) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact15 h
  have f4 := fact58 h; have f5 := fact2 h; have f6 := fact19 h; have f7 := fact8 n11
  have f8 := fact78 n23; have f9 := fact16 n51; have f10 := fact100 n60; have f11 := fact27 n83
  have f12 := fact89 p; have f13 := fact90 p; have f14 := fact91 p; have f15 := fact92 p
  have f16 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n61 : Neg r 6 1) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact78 n23; have f6 := fact105 n61; have f7 := fact27 n83; have f8 := fact99 p
  have f9 := fact89 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n62 : Neg r 6 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact107 n62; have f6 := fact27 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact8 n11; have f6 := fact78 n23; have f7 := fact16 n51; have f8 := fact110 n63
  have f9 := fact27 n83; have f10 := fact99 p; have f11 := fact89 p; have f12 := fact91 p
  have f13 := fact92 p; have f14 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n80 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact15 h; have f3 := fact58 h
  have f4 := fact2 h; have f5 := fact19 h; have f6 := fact8 n11; have f7 := fact64 n80
  have f8 := fact112 n80; have f9 := fact95 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact8 n11; have f5 := fact9 n20; have f6 := fact10 n40; have f7 := fact21 n40
  have f8 := fact23 n82; have f9 := fact85 p; have f10 := fact113 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact2 h; have f3 := fact8 n11
  have f4 := fact9 n20; have f5 := fact53 n41; have f6 := fact55 n41; have f7 := fact94 n41
  have f8 := fact97 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact2 h
  have f4 := fact19 h; have f5 := fact8 n11; have f6 := fact9 n20; have f7 := fact114 n42
  have f8 := fact96 n42; have f9 := fact22 n52; have f10 := fact85 p; have f11 := fact86 p
  have f12 := fact87 p; have f13 := fact88 p; have f14 := fact97 p; have f15 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n71 : Neg r 7 1) (n82 : Neg r 8 2) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact15 h; have f3 := fact2 h
  have f4 := fact19 h; have f5 := fact9 n20; have f6 := fact47 n71; have f7 := fact72 n71
  have f8 := fact23 n82; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact25 h; have f1 := fact45 h; have f2 := fact8 n11; have f3 := fact115 n43
  have f4 := fact48 n72; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact60 h; have f1 := fact9 n20; have f2 := fact22 n52; have f3 := fact27 n83
  have f4 := fact93 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact76 n21; have f5 := fact22 n52; have f6 := fact99 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n40 : Neg r 4 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact15 h
  have f4 := fact2 h; have f5 := fact8 n11; have f6 := fact77 n22; have f7 := fact10 n40
  have f8 := fact116 n40; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact2 h; have f3 := fact8 n11
  have f4 := fact77 n22; have f5 := fact53 n41; have f6 := fact97 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact7 h; have f2 := fact45 h; have f3 := fact8 n11
  have f4 := fact77 n22; have f5 := fact114 n42; have f6 := fact22 n52; have f7 := fact83 p
  have f8 := fact117 p; have f9 := fact95 p; have f10 := fact113 p; have f11 := fact86 p
  have f12 := fact87 p; have f13 := fact88 p; have f14 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact77 n22; have f6 := fact57 n43; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n60 : Neg r 6 0) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact7 h
  have f4 := fact45 h; have f5 := fact15 h; have f6 := fact58 h; have f7 := fact2 h
  have f8 := fact8 n11; have f9 := fact78 n23; have f10 := fact100 n60; have f11 := fact101 n60
  have f12 := fact102 n60; have f13 := fact20 n81; have f14 := fact103 n81; have f15 := fact92 p
  have f16 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n61 : Neg r 6 1) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact45 h
  have f4 := fact2 h; have f5 := fact19 h; have f6 := fact3 h; have f7 := fact60 h
  have f8 := fact104 h; have f9 := fact78 n23; have f10 := fact22 n52; have f11 := fact105 n61
  have f12 := fact106 n61; have f13 := fact20 n81; have f14 := fact83 p; have f15 := fact85 p
  have f16 := fact109 p; have f17 := fact99 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact45 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact78 n23; have f6 := fact22 n52; have f7 := fact108 n62
  have f8 := fact99 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (n63 : Neg r 6 3) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact29 h
  have f4 := fact1 h; have f5 := fact15 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact8 n11; have f9 := fact22 n52; have f10 := fact110 n63; have f11 := fact111 n63
  have f12 := fact103 n81; have f13 := fact99 p; have f14 := fact95 p; have f15 := fact92 p
  have f16 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n60 : Neg r 6 0) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact15 h
  have f4 := fact58 h; have f5 := fact2 h; have f6 := fact8 n11; have f7 := fact78 n23
  have f8 := fact100 n60; have f9 := fact27 n83; have f10 := fact89 p; have f11 := fact92 p
  have f12 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n61 : Neg r 6 1) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact78 n23; have f6 := fact22 n52; have f7 := fact105 n61; have f8 := fact27 n83
  have f9 := fact99 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (n63 : Neg r 6 3) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact8 n11; have f6 := fact22 n52; have f7 := fact110 n63; have f8 := fact27 n83
  have f9 := fact99 p; have f10 := fact95 p; have f11 := fact92 p; have f12 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact118 n53; have f6 := fact89 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n70 : Neg r 7 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact34 n70; have f6 := fact83 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact119 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact19 h; have f6 := fact3 h; have f7 := fact120 h
  have f8 := fact66 h; have f9 := fact121 h; have f10 := fact122 h; have f11 := fact31 n12
  have f12 := fact116 n40; have f13 := fact17 n40; have f14 := fact48 n72; have f15 := fact123 p
  have f16 := fact85 p; have f17 := fact95 p; have f18 := fact113 p; have f19 := fact86 p
  have f20 := fact87 p; have f21 := fact88 p; have f22 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact15 h
  have f4 := fact2 h; have f5 := fact9 n20; have f6 := fact53 n41; have f7 := fact55 n41
  have f8 := fact94 n41; have f9 := fact97 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact66 h; have f7 := fact9 n20
  have f8 := fact114 n42; have f9 := fact96 n42; have f10 := fact123 p; have f11 := fact85 p
  have f12 := fact95 p; have f13 := fact113 p; have f14 := fact86 p; have f15 := fact87 p
  have f16 := fact88 p; have f17 := fact97 p; have f18 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n43 : Neg r 4 3) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact45 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact31 n12; have f6 := fact57 n43; have f7 := fact115 n43
  have f8 := fact48 n72; have f9 := fact123 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact31 n12; have f6 := fact77 n22; have f7 := fact116 n40; have f8 := fact123 p
  have f9 := fact95 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact14 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact45 h; have f5 := fact15 h; have f6 := fact19 h; have f7 := fact3 h
  have f8 := fact66 h; have f9 := fact31 n12; have f10 := fact77 n22; have f11 := fact53 n41
  have f12 := fact83 p; have f13 := fact117 p; have f14 := fact87 p; have f15 := fact88 p
  have f16 := fact97 p; have f17 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact45 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact77 n22
  have f8 := fact114 n42; have f9 := fact123 p; have f10 := fact117 p; have f11 := fact95 p
  have f12 := fact113 p; have f13 := fact86 p; have f14 := fact87 p; have f15 := fact88 p
  have f16 := fact97 p; have f17 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact52 n13; have f6 := fact89 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact119 h; have f1 := fact7 h; have f2 := fact45 h; have f3 := fact19 h
  have f4 := fact120 h; have f5 := fact124 h; have f6 := fact125 h; have f7 := fact126 n00
  have f8 := fact127 n00; have f9 := fact128 p; have f10 := fact129 p; have f11 := fact130 p
  have f12 := fact131 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell104 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact132 n01; have f6 := fact129 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell105 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact133 n02; have f6 := fact130 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell106 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact45 h; have f1 := fact134 n03; have f2 := fact128 p; have f3 := fact131 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell107 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact135 n90; have f6 := fact136 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell108 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact119 h; have f1 := fact7 h; have f2 := fact45 h; have f3 := fact19 h
  have f4 := fact120 h; have f5 := fact137 h; have f6 := fact138 h; have f7 := fact139 n91
  have f8 := fact140 n91; have f9 := fact136 p; have f10 := fact141 p; have f11 := fact142 p
  have f12 := fact143 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell109 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact45 h; have f1 := fact144 n92; have f2 := fact141 p; have f3 := fact142 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell110 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact145 n93; have f6 := fact143 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell111 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact15 h; have f5 := fact2 h; have f6 := fact19 h; have f7 := fact3 h
  have f8 := fact146 n00; have f9 := fact126 n00; have f10 := fact147 p; have f11 := fact148 p
  have f12 := fact149 p; have f13 := fact150 p; have f14 := fact151 p; have f15 := fact152 p
  have f16 := fact153 p; have f17 := fact154 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell112 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact132 n01; have f6 := fact155 p; have f7 := fact148 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell113 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact29 h; have f3 := fact1 h
  have f4 := fact45 h; have f5 := fact15 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact60 h; have f9 := fact133 n02; have f10 := fact156 n02; have f11 := fact157 n02
  have f12 := fact147 p; have f13 := fact148 p; have f14 := fact158 p; have f15 := fact159 p
  have f16 := fact160 p; have f17 := fact161 p; have f18 := fact149 p; have f19 := fact150 p
  have f20 := fact162 p; have f21 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell114 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact164 n03; have f6 := fact155 p; have f7 := fact148 p
  have f8 := fact163 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell115 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact15 h; have f5 := fact2 h; have f6 := fact19 h; have f7 := fact3 h
  have f8 := fact135 n90; have f9 := fact165 n90; have f10 := fact166 p; have f11 := fact167 p
  have f12 := fact168 p; have f13 := fact169 p; have f14 := fact170 p; have f15 := fact171 p
  have f16 := fact172 p; have f17 := fact173 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell116 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact174 n91; have f6 := fact175 p; have f7 := fact167 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell117 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact29 h; have f3 := fact1 h
  have f4 := fact45 h; have f5 := fact15 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact60 h; have f9 := fact176 n92; have f10 := fact177 n92; have f11 := fact144 n92
  have f12 := fact166 p; have f13 := fact167 p; have f14 := fact178 p; have f15 := fact179 p
  have f16 := fact180 p; have f17 := fact181 p; have f18 := fact168 p; have f19 := fact169 p
  have f20 := fact182 p; have f21 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell118 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact145 n93; have f6 := fact175 p; have f7 := fact167 p
  have f8 := fact183 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell119 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact146 n00; have f6 := fact184 p; have f7 := fact185 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell120 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact14 h; have f1 := fact186 h; have f2 := fact0 h; have f3 := fact7 h
  have f4 := fact1 h; have f5 := fact15 h; have f6 := fact2 h; have f7 := fact19 h
  have f8 := fact3 h; have f9 := fact132 n01; have f10 := fact187 n01; have f11 := fact184 p
  have f12 := fact188 p; have f13 := fact189 p; have f14 := fact190 p; have f15 := fact191 p
  have f16 := fact192 p; have f17 := fact193 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell121 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact133 n02; have f6 := fact184 p; have f7 := fact185 p
  have f8 := fact194 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell122 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact45 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact60 h; have f7 := fact164 n03
  have f8 := fact195 n03; have f9 := fact134 n03; have f10 := fact196 p; have f11 := fact185 p
  have f12 := fact197 p; have f13 := fact192 p; have f14 := fact193 p; have f15 := fact198 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell123 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact135 n90; have f6 := fact199 p; have f7 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell124 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact14 h; have f1 := fact186 h; have f2 := fact0 h; have f3 := fact7 h
  have f4 := fact1 h; have f5 := fact15 h; have f6 := fact2 h; have f7 := fact19 h
  have f8 := fact3 h; have f9 := fact174 n91; have f10 := fact139 n91; have f11 := fact199 p
  have f12 := fact201 p; have f13 := fact202 p; have f14 := fact203 p; have f15 := fact204 p
  have f16 := fact205 p; have f17 := fact206 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell125 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact176 n92; have f6 := fact199 p; have f7 := fact200 p
  have f8 := fact207 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell126 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact45 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact60 h; have f7 := fact145 n93
  have f8 := fact208 n93; have f9 := fact209 n93; have f10 := fact210 p; have f11 := fact200 p
  have f12 := fact211 p; have f13 := fact205 p; have f14 := fact206 p; have f15 := fact212 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell127 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact146 n00; have f6 := fact213 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell128 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n90 : Neg r 9 0) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact132 n01; have f6 := fact135 n90; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell129 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact174 n91; have f6 := fact214 p; have f7 := fact215 p; have f8 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell130 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact176 n92; have f6 := fact215 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell131 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact145 n93; have f6 := fact216 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell132 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact45 h; have f3 := fact58 h
  have f4 := fact2 h; have f5 := fact19 h; have f6 := fact66 h; have f7 := fact133 n02
  have f8 := fact157 n02; have f9 := fact217 p; have f10 := fact218 p; have f11 := fact219 p
  have f12 := fact215 p; have f13 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell133 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact164 n03; have f6 := fact216 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell134 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact146 n00; have f6 := fact220 p; have f7 := fact221 p; have f8 := fact222 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell135 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact174 n91; have f6 := fact223 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell136 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact176 n92; have f6 := fact221 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell137 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 8) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact209 n93; have f3 := fact220 p
  have f4 := fact222 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell138 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact133 n02; have f6 := fact221 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell139 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact2 h; have f4 := fact3 h
  have f5 := fact164 n03; have f6 := fact222 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell3 h n11 n40 n80
  · exact cell4 h n11 n20 n40 n81
  · exact cell5 h n11 n40 n52 n82 p
  · exact cell6 h n11 n40 n52 n83

private theorem cover1 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell1 h n11 n20 n40 n50 p
  · exact cell2 h n11 n40 n51
  · exact cover0 h n11 n20 n40 n52 o8 p
  · exact cell7 h n11 n20 n40 n53 p

private theorem cover2 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell8 h n12 n30 n40 n70 p
  · exact cell9 h n12 n20 n31 n70 p
  · exact cell10 h n32 n40 n70 p
  · exact cell11 h n12 n33 p

private theorem cover3 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell13 h n12 n30 n72 p
  · exact cell14 h n12 n20 n31 n40 n72 p
  · exact cell15 h n12 n20 n32 n40 n72 p
  · exact cell16 h n33 n72

private theorem cover4 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover2 h n12 n20 n40 n70 o3 p
  · exact cell12 h n20 n40 n71
  · exact cover3 h n12 n20 n40 n72 o3 p
  · exact cell17 h n12 n73

private theorem cover5 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell0 h n10 p
  · exact cover1 h n11 n20 n40 o5 o8 p
  · exact cover4 h n12 n20 n40 o3 o7 p
  · exact cell18 h n13 n20 n40 p

private theorem cover6 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n73 : Neg r 7 3) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell27 h n11 n73 n80
  · exact cell28 h n20 n81
  · exact cell29 h n73 n82
  · exact cell30 h n20 n52 n83

private theorem cover7 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n73 : Neg r 7 3) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell25 h n11 n20 n50 p
  · exact cell26 h n20 n51 n73
  · exact cover6 h n11 n20 n52 n73 o8
  · exact cell31 h n11 n20 n43 n53 p

private theorem cover8 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell22 h n11 n70
  · exact cell23 h n20 n71 p
  · exact cell24 h n11 n43 n72 p
  · exact cover7 h n11 n20 n43 n73 o5 o8 p

private theorem cover9 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n70 : Neg r 7 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell32 h n12 n20 n30 n43 p
  · exact cell33 h n12 n20 n31 n70 p
  · exact cell34 h n20 n32 n43 n70 p
  · exact cell11 h n12 n33 p

private theorem cover10 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n72 : Neg r 7 2) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell13 h n12 n30 n72 p
  · exact cell36 h n12 n20 n31 n72 p
  · exact cell37 h n20 n32 n43 n72 p
  · exact cell16 h n33 n72

private theorem cover11 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover9 h n12 n20 n43 n70 o3 p
  · exact cell35 h n12 n20 n71
  · exact cover10 h n12 n20 n43 n72 o3 p
  · exact cell17 h n12 n73

private theorem cover12 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell38 h n13 n20 n50 p
  · exact cell39 h n13 n20 n51
  · exact cell40 h n13 n52
  · exact cell41 h n13 n20 n43 n53 p

private theorem cover13 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell21 h n10 n43 p
  · exact cover8 h n11 n20 n43 o5 o7 o8 p
  · exact cover11 h n12 n20 n43 o3 o7 p
  · exact cover12 h n13 n20 n43 o5 p

private theorem cover14 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover5 h n20 n40 o1 o3 o5 o7 o8 p
  · exact cell19 h n20 n41 p
  · exact cell20 h n42 p
  · exact cover13 h n20 n43 o1 o3 o5 o7 o8 p

private theorem cover15 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n83 : Neg r 8 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell47 h n11 n23 n50 p
  · exact cell48 h n11 n23 n51 n83 p
  · exact cell49 h n11 n23 n52 n83 p
  · exact cell50 h n11 n23 n53 p

private theorem cover16 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell44 h n11 n23 n80
  · exact cell45 h n81 p
  · exact cell46 h n23 n82
  · exact cover15 h n11 n23 n83 o5 p

private theorem cover17 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell52 h n13 n23 n50 p
  · exact cell53 h n13 n23 n51 p
  · exact cell40 h n13 n52
  · exact cell54 h n13 n53 p

private theorem cover18 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (o1 : Outside r 1) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell0 h n10 p
  · exact cover16 h n11 n23 o5 o8 p
  · exact cell51 h n12 n23
  · exact cover17 h n13 n23 o5 p

private theorem cover19 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover14 h n20 o1 o3 o4 o5 o7 o8 p
  · exact cell42 h n21 p
  · exact cell43 h n22 p
  · exact cover18 h n23 o1 o5 o8 p

private theorem cover20 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell60 h n11 n20 n51 n70
  · exact cell61 h n20 n51 n71
  · exact cell62 h n20 n43 n51 n72
  · exact cell26 h n20 n51 n73

private theorem cover21 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n51 : Neg r 5 1) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell57 h n20 n40 n51
  · exact cell58 h n20 n41 p
  · exact cell59 h n11 n20 n42 n51 p
  · exact cover20 h n11 n20 n43 n51 o7

private theorem cover22 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell66 h n23 n51 n60 n81 p
  · exact cell67 h n23 n61 p
  · exact cell68 h n23 n62 n81 p
  · exact cell69 h n11 n23 n51 n63 n81 p

private theorem cover23 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n83 : Neg r 8 3) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell70 h n11 n23 n51 n60 n83 p
  · exact cell71 h n23 n61 n83 p
  · exact cell72 h n62 n83
  · exact cell73 h n11 n23 n51 n63 n83 p

private theorem cover24 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell65 h n11 n51 n80
  · exact cover22 h n11 n23 n51 n81 o6 p
  · exact cell46 h n23 n82
  · exact cover23 h n11 n23 n51 n83 o6 p

private theorem cover25 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n51 : Neg r 5 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover21 h n11 n20 n51 o4 o7 p
  · exact cell63 h n21 p
  · exact cell64 h n11 n22 n51 p
  · exact cover24 h n11 n23 n51 o6 o8 p

private theorem cover26 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n82 : Neg r 8 2) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell22 h n11 n70
  · exact cell78 h n20 n71 n82
  · exact cell79 h n11 n43 n72
  · exact cell29 h n73 n82

private theorem cover27 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n82 : Neg r 8 2) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell75 h n11 n20 n40 n82 p
  · exact cell76 h n11 n20 n41 p
  · exact cell77 h n11 n20 n42 n52 p
  · exact cover26 h n11 n20 n43 n82 o7

private theorem cover28 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (o4 : Outside r 4) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell74 h n11 n80 p
  · exact cell28 h n20 n81
  · exact cover27 h n11 n20 n52 n82 o4 o7 p
  · exact cell80 h n20 n52 n83 p

private theorem cover29 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n52 : Neg r 5 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell82 h n11 n22 n40
  · exact cell83 h n11 n22 n41 p
  · exact cell84 h n11 n22 n42 n52 p
  · exact cell85 h n22 n43

private theorem cover30 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell86 h n11 n23 n60 n81 p
  · exact cell87 h n23 n52 n61 n81 p
  · exact cell88 h n23 n52 n62 p
  · exact cell89 h n11 n52 n63 n81 p

private theorem cover31 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n83 : Neg r 8 3) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell90 h n11 n23 n60 n83 p
  · exact cell91 h n23 n52 n61 n83 p
  · exact cell72 h n62 n83
  · exact cell92 h n11 n52 n63 n83 p

private theorem cover32 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell44 h n11 n23 n80
  · exact cover30 h n11 n23 n52 n81 o6 p
  · exact cell46 h n23 n82
  · exact cover31 h n11 n23 n52 n83 o6 p

private theorem cover33 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover28 h n11 n20 n52 o4 o7 o8 p
  · exact cell81 h n21 n52 p
  · exact cover29 h n11 n22 n52 o4 p
  · exact cover32 h n11 n23 n52 o6 o8 p

private theorem cover34 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell56 h n11 n50 p
  · exact cover25 h n11 n51 o2 o4 o6 o7 o8 p
  · exact cover33 h n11 n52 o2 o4 o6 o7 o8 p
  · exact cell93 h n53 p

private theorem cover35 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n72 : Neg r 7 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell95 h n12 n40 n72 p
  · exact cell96 h n20 n41 p
  · exact cell97 h n20 n42 p
  · exact cell98 h n12 n43 n72 p

private theorem cover36 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell94 h n70 p
  · exact cell35 h n12 n20 n71
  · exact cover35 h n12 n20 n72 o4 p
  · exact cell17 h n12 n73

private theorem cover37 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell99 h n12 n22 n40 p
  · exact cell100 h n12 n22 n41 p
  · exact cell101 h n22 n42 p
  · exact cell85 h n22 n43

private theorem cover38 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (o2 : Outside r 2) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover36 h n12 n20 o4 o7 p
  · exact cell63 h n21 p
  · exact cover37 h n12 n22 o4 p
  · exact cell51 h n12 n23

private theorem cover39 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell55 h n10 p
  · exact cover34 h n11 o2 o4 o5 o6 o7 o8 p
  · exact cover38 h n12 o2 o4 o7 p
  · exact cell102 h n13 p

private theorem cover40 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell103 h n00 p
  · exact cell104 h n01 p
  · exact cell105 h n02 p
  · exact cell106 h n03 p

private theorem cover41 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell107 h n90 p
  · exact cell108 h n91 p
  · exact cell109 h n92 p
  · exact cell110 h n93 p

private theorem cover42 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell111 h n00 p
  · exact cell112 h n01 p
  · exact cell113 h n02 p
  · exact cell114 h n03 p

private theorem cover43 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell115 h n90 p
  · exact cell116 h n91 p
  · exact cell117 h n92 p
  · exact cell118 h n93 p

private theorem cover44 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell119 h n00 p
  · exact cell120 h n01 p
  · exact cell121 h n02 p
  · exact cell122 h n03 p

private theorem cover45 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell123 h n90 p
  · exact cell124 h n91 p
  · exact cell125 h n92 p
  · exact cell126 h n93 p

private theorem cover46 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (o9 : Outside r 9) (p : Pos r 7) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell128 h n01 n90
  · exact cell129 h n91 p
  · exact cell130 h n92 p
  · exact cell131 h n93 p

private theorem cover47 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell127 h n00 p
  · exact cover46 h n01 o9 p
  · exact cell132 h n02 p
  · exact cell133 h n03 p

private theorem cover48 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell128 h n01 n90
  · exact cell135 h n91 p
  · exact cell136 h n92 p
  · exact cell137 h n93 p

private theorem cover49 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell134 h n00 p
  · exact cover48 h n01 o9 p
  · exact cell138 h n02 p
  · exact cell139 h n03 p

private theorem valid {r : Register} (h : Regular r false 0) (i : Fin 10) (j : Fin 4) :
    ((Piece r i.val).line r false 0 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,mixed,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk,Fin.ext_iff] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r false 0) :
    (Piece r 1).contains r false 0 ∨ (Piece r 2).contains r false 0 ∨ (Piece r 3).contains r false 0 ∨ (Piece r 4).contains r false 0 ∨ (Piece r 5).contains r false 0 ∨ (Piece r 6).contains r false 0 ∨ (Piece r 7).contains r false 0 ∨ (Piece r 8).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r false 0 (valid h.regular 0) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover19 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r false 0 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover40 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r false 0 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover41 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r false 0 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover42 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r false 0 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover43 h (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r false 0 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover44 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r false 0 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover45 h (outside 9 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r false 0 (valid h.regular 7) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover47 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r false 0) :
    (Piece r 0).contains r false 0 ∨ (Piece r 9).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r false 0 (valid h.regular 8) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover49 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r false 0) :
    (Piece r 1).contains r false 0 ∨ (Piece r 2).contains r false 0 ∨ (Piece r 3).contains r false 0 ∨ (Piece r 4).contains r false 0 ∨ (Piece r 5).contains r false 0 ∨ (Piece r 6).contains r false 0 ∨ (Piece r 7).contains r false 0 ∨ (Piece r 8).contains r false 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r false 0 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover39 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 0) (multiple : r.M ∣ r.S) (scaleRun : r.S=r.M)
    (lattice : ∀ i : Fin 10, (mixed r false 1 true i.val).lattice r 1 false 0) :
    ((mixed r false 1 true 0).contains r false 0 ∨ (mixed r false 1 true 9).contains r false 0) ↔ ∃ i : Fin 8, (mixed r false 1 true (i.val+1)).contains r false 0 := by
  let h : Hyp r := ⟨regular,multiple,scaleRun,lattice⟩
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

end FLatticePaper.Tiles.MixedRegisterEvenTwoReverseLowEven
