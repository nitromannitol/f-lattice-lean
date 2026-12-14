import FLatticePaper.Tiles.CorrectedMixedDiagram
import Mathlib.Tactic.ClearExcept

/-! The odd mixed alternate diagram, with prefix letter 2, previous sign 1,
sector 0, and odd physical parity. -/

namespace FLatticePaper.Tiles.MixedRegisterOddTwoReverseLowOdd

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram CorrectedMixedDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := mixed r false 1 false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r true 0 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r true 0 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r false 0
  multiple : r.M ∣ r.S
  scaleRun : r.S=r.M
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r 1 true 0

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
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact2 {r : Register} (b0 : Hyp r) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact3 {r : Register} (b0 : Hyp r) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact4 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact5 {r : Register} (b0 : Neg r 3 0) :
    r.Y - 1 + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact6 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact7 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    -2 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ -(2 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    r.X + r.n ≤ r.M + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact11 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact12 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y - 1 := by
  normalize_fact b0 0

private theorem fact13 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (1 + (r.M + 1)) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact14 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact15 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (1 + (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact16 {r : Register} (b0 : Pos r 0) :
    r.Y ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact17 {r : Register} (b0 : Neg r 5 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact18 {r : Register} (b0 : Neg r 4 2) :
    r.X - (r.T + r.T) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact19 {r : Register} (b0 : Neg r 5 1) :
    r.M < r.Y - 2 * r.T := by
  normalize_fact b0 0

private theorem fact20 {r : Register} (b0 : Pos r 0) :
    r.Y < 1 + (r.M + 2 * r.T) ∨ 1 - r.X + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact21 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact22 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact23 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact24 {r : Register} (b0 : Neg r 5 2) :
    r.X - 1 + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact26 {r : Register} (b0 : Neg r 5 3) :
    r.M < r.X - 1 + r.n := by
  normalize_fact b0 0

private theorem fact27 {r : Register} (b0 : Neg r 4 3) :
    r.M < r.X - (r.T + r.T) + r.n := by
  normalize_fact b0 0

private theorem fact28 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨ r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 0 0

private theorem fact29 {r : Register} (b0 : Neg r 1 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact30 {r : Register} (b0 : Neg r 1 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * r.T < r.X + r.d := by
  normalize_fact b0 7

private theorem fact31 {r : Register} (b0 : Neg r 3 2) :
    r.X - r.T + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact33 {r : Register} (b0 : Hyp r) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact34 {r : Register} (b0 : Neg r 1 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Hyp r) :
    0 < r.X - 1 + (r.d + -r.n) ∨ r.X - 1 + (r.d + -r.n) < 0 ∨ r.Y - 2 * r.T + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - 2 * r.T + 2 * r.d := by
  normalize_fact gap b0 5 2 0 0 0

private theorem fact36 {r : Register} (b0 : Neg r 1 2) :
    r.X + (r.d + -r.n) < 1 ∨ 2 * r.T < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact37 {r : Register} (b0 : Neg r 1 2) :
    r.X + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 7

private theorem fact38 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -(4 * (r.M + r.T)) := by
  normalize_fact b0 0 1

private theorem fact39 {r : Register} (b0 : Neg r 1 3) :
    r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Neg r 1 3) :
    r.T < r.X + r.n ∨ r.Y + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact41 {r : Register} (b0 : Neg r 1 3) :
    r.T - (r.X + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact42 {r : Register} (b0 : Hyp r) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact43 {r : Register} (b0 : Neg r 3 3) :
    r.M < r.X - r.T + r.n := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Pos r 0) :
    1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ r.M + r.T := by
  normalize_fact b0 0 6

private theorem fact45 {r : Register} (b0 : Pos r 0) :
    r.Y < 4 + (r.M + 2 * r.T) ∨ 4 * (r.M + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 1

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    r.Y < 3 + (r.M + 2 * r.T) ∨ 3 * (r.M + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 2

private theorem fact47 {r : Register} (b0 : Pos r 0) :
    r.Y < 2 + (r.M + 2 * r.T) ∨ 2 * (r.M + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact48 {r : Register} (b0 : Pos r 0) :
    r.X + r.n < 1 + (r.M + r.T) ∨ 1 - (r.Y + (-r.d - r.n)) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact49 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact50 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (2 * r.T + (r.M + 1)) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Neg r 6 1) :
    r.M < r.Y - (2 * r.T + (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Pos r 9) :
    r.Y ≤ r.M + 2 * r.T + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact53 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 4 + (r.M + 2 * r.T) ∨ 4 * (r.M + r.T) + 1 ≤ r.X - r.T := by
  normalize_fact b0 1 1

private theorem fact54 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 3 + (r.M + 2 * r.T) ∨ 3 * (r.M + r.T) + 1 ≤ r.X - r.T := by
  normalize_fact b0 1 2

private theorem fact55 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 2 + (r.M + 2 * r.T) ∨ 2 * (r.M + r.T) + 1 ≤ r.X - r.T := by
  normalize_fact b0 1 3

private theorem fact56 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 1 + (r.M + 2 * r.T) ∨ 1 - (r.X - r.T) + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact57 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact58 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n ≤ r.M + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact59 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < 4 + (r.M + r.T) ∨ 4 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + 1) + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact60 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < 3 + (r.M + r.T) ∨ 3 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + 1) + (-r.d - r.n) := by
  normalize_fact b0 3 2

private theorem fact61 {r : Register} (b0 : Neg r 6 2) :
    r.X - (1 + r.T) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Pos r 9) :
    0 < r.X - r.T + (r.d + -r.n) ∨ r.Y - (r.M + 1) + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact63 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * r.T + (r.M + 1)) ∨ r.Y - (2 * r.T + (r.M + 1)) < r.M ∨ r.X ≤ 1 + r.T ∨ r.M ≤ r.X - (1 + r.T) := by
  normalize_fact gap b0 6 1 0 0 0

private theorem fact65 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T < r.Y - (r.M + r.M + 1) ∨ r.X - (r.M + r.T) < 1 := by
  normalize_fact b0 5

private theorem fact66 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T - (r.Y - (r.M + r.M + 1)) < 1 ∨ r.T < 1 - (r.X - (r.M + r.T)) := by
  normalize_fact b0 6

private theorem fact67 {r : Register} (b0 : Neg r 6 3) :
    r.M < r.X - (1 + r.T) + r.n := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < 1 + (r.M + r.T) ∨ 1 - (r.Y - (r.M + 1) + (-r.d - r.n)) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact69 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact70 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact71 {r : Register} (b0 : Hyp r) :
    r.M < r.X - (r.T + r.T) + r.n ∨ r.X - (r.T + r.T) + r.n < r.M ∨ r.Y - (1 + (r.M + 1)) + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - (1 + (r.M + 1)) + (-r.d - r.n) := by
  normalize_fact gap b0 4 3 0 0 0

private theorem fact72 {r : Register} (b0 : Neg r 2 3) :
    r.T < r.X - (r.M + r.T) + r.n ∨ r.Y - (r.M + r.M + 1) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact73 {r : Register} (b0 : Neg r 2 3) :
    r.T - (r.X - (r.M + r.T) + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y - (r.M + r.M + 1) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact74 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact75 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact76 {r : Register} (b0 : Pos r 9) :
    -1 < r.X - r.T + (r.d + -r.n) ∨ r.Y - (r.M + 1) + 2 * r.d + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact77 {r : Register} (b0 : Pos r 9) :
    0 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact78 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.M + r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact80 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact81 {r : Register} (b0 : Pos r 1) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact82 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact83 {r : Register} (b0 : Pos r 1) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact84 {r : Register} (b0 : Pos r 1) :
    r.X + r.n < r.T ∨ 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact85 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact87 {r : Register} (b0 : Pos r 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact88 {r : Register} (b0 : Neg r 0 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact89 {r : Register} (b0 : Neg r 0 2) :
    r.X + (r.d + -r.n) < 1 ∨ r.M + 2 * r.T < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact90 {r : Register} (b0 : Pos r 1) :
    r.Y < 2 * r.T ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact91 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact92 {r : Register} (b0 : Pos r 1) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact93 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact94 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.Y - (r.M + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact95 {r : Register} (b0 : Pos r 2) :
    r.Y ≤ 2 * r.T + 4 + (r.M + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact96 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y - (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact97 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T < r.Y - (r.M + 1) ∨ r.X - r.T < 1 := by
  normalize_fact b0 5

private theorem fact98 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + r.T) := by
  normalize_fact b0 1 3

private theorem fact99 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + r.T) := by
  normalize_fact b0 1 4

private theorem fact100 {r : Register} (b0 : Pos r 2) :
    1 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ r.Y - (r.M + r.M + 1) + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact101 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact102 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) + r.n < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y - (r.M + r.M + 1) + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact103 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + r.M + 1) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact104 {r : Register} (b0 : Neg r 9 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact105 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.X - (r.M + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact106 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T ≤ 4 + (r.X - r.T + r.n) := by
  normalize_fact b0 0

private theorem fact107 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T < r.X - r.T + r.n ∨ r.Y - (r.M + 1) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact108 {r : Register} (b0 : Pos r 2) :
    1 < r.Y - (r.M + r.M + 1) + (r.d - r.n) ∨ r.X - (r.M + r.T) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact109 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - (r.M + r.T) := by
  normalize_fact b0 1 1

private theorem fact110 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + r.T) := by
  normalize_fact b0 1 2

private theorem fact111 {r : Register} (b0 : Hyp r) :
    r.S = r.M := by
  normalize_fact b0.scaleRun

private theorem fact112 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact113 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 0 1

private theorem fact114 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * (r.M + r.T) < r.X + r.d := by
  normalize_fact b0 7

private theorem fact115 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact116 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact117 {r : Register} (b0 : Pos r 3) :
    r.X - r.T + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact118 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact119 {r : Register} (b0 : Hyp r) :
    r.M < r.X - r.T + r.n ∨ r.X - r.T + r.n < r.M ∨ r.Y - 1 + (-r.d - r.n) ≤ -r.S ∨ r.M ≤ r.S + (r.Y - 1 + (-r.d - r.n)) := by
  normalize_fact gap b0 3 3 0 0 (-1)

private theorem fact120 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T < r.X + r.n ∨ r.Y + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact121 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - (r.X + r.n) < 1 ∨ r.M + 2 * r.T < 1 - (r.Y + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact122 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (1 + (r.M + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact123 {r : Register} (b0 : Pos r 4) :
    r.Y ≤ r.M + (1 + (r.M + 1)) := by
  normalize_fact b0 1 0

private theorem fact124 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.X - (r.T + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact125 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T - r.Y < -1 ∨ -r.T < 1 - r.X + r.M := by
  normalize_fact b0 4

private theorem fact126 {r : Register} (b0 : Pos r 4) :
    r.X - (r.T + r.T) + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact127 {r : Register} (b0 : Hyp r) :
    0 < r.Y - (1 + (r.M + 1)) + (r.d - r.n) ∨ r.Y - (1 + (r.M + 1)) + (r.d - r.n) < 0 ∨ r.X - (r.T + r.T) + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - (r.T + r.T) + r.d := by
  normalize_fact gap b0 4 0 0 0 1

private theorem fact128 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 1 ∨ r.M + r.T < r.X - r.T + r.d := by
  normalize_fact b0 6

private theorem fact129 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 2 ∨ 2 * (r.M + r.T) < r.X - r.T + r.d := by
  normalize_fact b0 7

private theorem fact130 {r : Register} (b0 : Hyp r) :
    r.M < r.X - (r.T + r.T) + r.n ∨ r.X - (r.T + r.T) + r.n < r.M ∨ r.Y - (1 + (r.M + 1)) + (-r.d - r.n) ≤ -r.S ∨ r.M ≤ r.S + (r.Y - (1 + (r.M + 1)) + (-r.d - r.n)) := by
  normalize_fact gap b0 4 3 0 0 (-1)

private theorem fact131 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T - (r.X - r.T + r.n) < 1 ∨ r.M + 2 * r.T < 1 - (r.Y - (r.M + 1) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact132 {r : Register} (b0 : Pos r 5) :
    0 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact133 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - 2 * r.T ∨ r.Y - 2 * r.T < r.M ∨ r.S + r.X ≤ 1 ∨ r.M ≤ r.S + (r.X - 1) := by
  normalize_fact gap b0 5 1 0 0 (-1)

private theorem fact134 {r : Register} (b0 : Hyp r) :
    0 < r.X - 1 + (r.d + -r.n) ∨ r.X - 1 + (r.d + -r.n) < 0 ∨ r.Y - 2 * r.T + 2 * r.d ≤ r.S ∨ r.S + r.M ≤ r.Y - 2 * r.T + 2 * r.d := by
  normalize_fact gap b0 5 2 0 0 1

private theorem fact135 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T < r.Y ∨ r.X < 1 := by
  normalize_fact b0 5

private theorem fact136 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T - r.Y < 1 ∨ r.M + r.T < 1 - r.X := by
  normalize_fact b0 6

private theorem fact137 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ r.M + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact138 {r : Register} (b0 : Pos r 5) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact139 {r : Register} (b0 : Pos r 5) :
    r.X - 1 + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact140 {r : Register} (b0 : Neg r 0 2) :
    r.X + (r.d + -r.n) < 2 ∨ 2 * (r.M + 2 * r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 7

private theorem fact141 {r : Register} (b0 : Pos r 6) :
    0 ≤ r.Y - (2 * r.T + (r.M + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact142 {r : Register} (b0 : Pos r 6) :
    0 ≤ r.X - (1 + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact143 {r : Register} (b0 : Pos r 6) :
    r.X - (1 + r.T) + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact144 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * r.T + (r.M + 1)) ∨ r.Y - (2 * r.T + (r.M + 1)) < r.M ∨ r.S + r.X ≤ 1 + r.T ∨ r.M ≤ r.S + (r.X - (1 + r.T)) := by
  normalize_fact gap b0 6 1 0 0 (-1)

private theorem fact145 {r : Register} (b0 : Hyp r) :
    0 < r.X - (1 + r.T) + (r.d + -r.n) ∨ r.X - (1 + r.T) + (r.d + -r.n) < 0 ∨ r.Y - (2 * r.T + (r.M + 1)) + 2 * r.d ≤ r.S ∨ r.S + r.M ≤ r.Y - (2 * r.T + (r.M + 1)) + 2 * r.d := by
  normalize_fact gap b0 6 2 0 0 1

private theorem fact146 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T - (r.Y - (r.M + 1)) < 1 ∨ r.M + r.T < 1 - (r.X - r.T) := by
  normalize_fact b0 6

private theorem fact147 {r : Register} (b0 : Pos r 6) :
    r.Y ≤ r.M + (2 * r.T + (r.M + 1)) := by
  normalize_fact b0 1 0

private theorem fact148 {r : Register} (b0 : Neg r 9 2) :
    r.X - r.T + (r.d + -r.n) < 1 ∨ r.M + 2 * r.T < r.Y - (r.M + 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact149 {r : Register} (b0 : Neg r 9 2) :
    r.X - r.T + (r.d + -r.n) < 2 ∨ 2 * (r.M + 2 * r.T) < r.Y - (r.M + 1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact150 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - (r.X + r.n) < -1 ∨ -(2 * r.T) < 1 - (r.Y + (-r.d - r.n)) + r.M := by
  normalize_fact b0 4

private theorem fact151 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact152 {r : Register} (b0 : Hyp r) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact153 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem cell0 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n30; have f6 := fact6 p; have f7 := fact7 p; have f8 := fact8 p
  have f9 := fact9 p; have f10 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact11 h; have f3 := fact12 n31
  have f4 := fact13 n40; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact14 h
  have f4 := fact4 h; have f5 := fact15 n41; have f6 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact14 h
  have f4 := fact4 h; have f5 := fact12 n31; have f6 := fact17 n50; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact14 h
  have f4 := fact4 h; have f5 := fact18 n42; have f6 := fact19 n51; have f7 := fact20 p
  have f8 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact22 h; have f2 := fact23 h; have f3 := fact12 n31
  have f4 := fact24 n52; have f5 := fact25 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n53 : Neg r 5 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact14 h
  have f4 := fact4 h; have f5 := fact18 n42; have f6 := fact26 n53; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact27 n43; have f6 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n32 : Neg r 3 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact22 h; have f5 := fact3 h; have f6 := fact14 h; have f7 := fact4 h
  have f8 := fact23 h; have f9 := fact28 h; have f10 := fact29 n10; have f11 := fact30 n10
  have f12 := fact31 n32; have f13 := fact17 n50; have f14 := fact6 p; have f15 := fact32 p
  have f16 := fact7 p; have f17 := fact8 p; have f18 := fact25 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact33 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact34 n11
  have f4 := fact17 n50; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact23 h; have f7 := fact35 h
  have f8 := fact36 n12; have f9 := fact37 n12; have f10 := fact31 n32; have f11 := fact17 n50
  have f12 := fact38 p; have f13 := fact32 p; have f14 := fact8 p; have f15 := fact25 p
  have f16 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact11 h
  have f4 := fact3 h; have f5 := fact39 n13; have f6 := fact40 n13; have f7 := fact41 n13
  have f8 := fact31 n32; have f9 := fact7 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact23 h; have f2 := fact31 n32; have f3 := fact19 n51
  have f4 := fact20 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact42 h; have f1 := fact2 h; have f2 := fact22 h; have f3 := fact11 h
  have f4 := fact4 h; have f5 := fact23 h; have f6 := fact31 n32; have f7 := fact24 n52
  have f8 := fact32 p; have f9 := fact8 p; have f10 := fact25 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact14 h
  have f4 := fact4 h; have f5 := fact31 n32; have f6 := fact26 n53; have f7 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact42 h; have f2 := fact2 h; have f3 := fact11 h
  have f4 := fact14 h; have f5 := fact4 h; have f6 := fact43 n33; have f7 := fact44 p
  have f8 := fact16 p; have f9 := fact45 p; have f10 := fact46 p; have f11 := fact47 p
  have f12 := fact10 p; have f13 := fact48 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact23 h; have f1 := fact5 n30; have f2 := fact49 p; clear * - f0 f1 f2
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact14 h
  have f4 := fact4 h; have f5 := fact15 n41; have f6 := fact50 n60; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact2 h; have f1 := fact22 h; have f2 := fact4 h; have f3 := fact23 h
  have f4 := fact12 n31; have f5 := fact15 n41; have f6 := fact51 n61; have f7 := fact52 p
  have f8 := fact53 p; have f9 := fact54 p; have f10 := fact55 p; have f11 := fact56 p
  have f12 := fact57 p; have f13 := fact58 p; have f14 := fact59 p; have f15 := fact60 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact42 h; have f1 := fact11 h; have f2 := fact4 h; have f3 := fact12 n31
  have f4 := fact61 n62; have f5 := fact62 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact11 h; have f3 := fact63 n20
  have f4 := fact15 n41; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact23 h; have f7 := fact64 h
  have f8 := fact65 n21; have f9 := fact66 n21; have f10 := fact67 n63; have f11 := fact55 p
  have f12 := fact56 p; have f13 := fact58 p; have f14 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact69 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact70 n22; have f6 := fact67 n63; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact23 h; have f7 := fact71 h
  have f8 := fact72 n23; have f9 := fact73 n23; have f10 := fact15 n41; have f11 := fact67 n63
  have f12 := fact52 p; have f13 := fact55 p; have f14 := fact57 p; have f15 := fact58 p
  have f16 := fact68 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n51 : Neg r 5 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact11 h; have f3 := fact19 n51
  have f4 := fact50 n60; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact23 h; have f2 := fact74 h; have f3 := fact12 n31
  have f4 := fact18 n42; have f5 := fact19 n51; have f6 := fact51 n61; have f7 := fact49 p
  have f8 := fact52 p; have f9 := fact53 p; have f10 := fact54 p; have f11 := fact55 p
  have f12 := fact56 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact14 h
  have f4 := fact4 h; have f5 := fact18 n42; have f6 := fact67 n63; have f7 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact24 n52; have f6 := fact57 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact22 h; have f2 := fact23 h; have f3 := fact12 n31
  have f4 := fact27 n43; have f5 := fact52 p; have f6 := fact53 p; have f7 := fact54 p
  have f8 := fact55 p; have f9 := fact58 p; have f10 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact14 h; have f5 := fact4 h; have f6 := fact31 n32; have f7 := fact75 p
  have f8 := fact52 p; have f9 := fact53 p; have f10 := fact57 p; have f11 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact23 h; have f2 := fact43 n33; have f3 := fact13 n40
  have f4 := fact77 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact2 h; have f1 := fact22 h; have f2 := fact4 h; have f3 := fact23 h
  have f4 := fact43 n33; have f5 := fact15 n41; have f6 := fact51 n61; have f7 := fact55 p
  have f8 := fact56 p; have f9 := fact57 p; have f10 := fact58 p; have f11 := fact59 p
  have f12 := fact60 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact14 h
  have f4 := fact4 h; have f5 := fact43 n33; have f6 := fact61 n62; have f7 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n33 : Neg r 3 3) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact23 h; have f7 := fact64 h
  have f8 := fact65 n21; have f9 := fact66 n21; have f10 := fact43 n33; have f11 := fact67 n63
  have f12 := fact55 p; have f13 := fact56 p; have f14 := fact58 p; have f15 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact23 h; have f7 := fact71 h
  have f8 := fact72 n23; have f9 := fact73 n23; have f10 := fact43 n33; have f11 := fact15 n41
  have f12 := fact52 p; have f13 := fact55 p; have f14 := fact57 p; have f15 := fact58 p
  have f16 := fact68 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact14 h
  have f4 := fact4 h; have f5 := fact43 n33; have f6 := fact18 n42; have f7 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact42 h; have f1 := fact2 h; have f2 := fact22 h; have f3 := fact11 h
  have f4 := fact4 h; have f5 := fact23 h; have f6 := fact43 n33; have f7 := fact27 n43
  have f8 := fact55 p; have f9 := fact58 p; have f10 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact42 h
  have f4 := fact2 h; have f5 := fact22 h; have f6 := fact11 h; have f7 := fact3 h
  have f8 := fact14 h; have f9 := fact4 h; have f10 := fact78 n00; have f11 := fact79 n00
  have f12 := fact80 p; have f13 := fact81 p; have f14 := fact82 p; have f15 := fact83 p
  have f16 := fact84 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact69 h; have f3 := fact3 h
  have f4 := fact14 h; have f5 := fact4 h; have f6 := fact85 n01; have f7 := fact86 p
  have f8 := fact87 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact42 h
  have f4 := fact2 h; have f5 := fact11 h; have f6 := fact3 h; have f7 := fact14 h
  have f8 := fact4 h; have f9 := fact88 n02; have f10 := fact89 n02; have f11 := fact80 p
  have f12 := fact90 p; have f13 := fact82 p; have f14 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact69 h; have f3 := fact3 h
  have f4 := fact14 h; have f5 := fact4 h; have f6 := fact91 n03; have f7 := fact86 p
  have f8 := fact87 p; have f9 := fact92 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact69 h; have f3 := fact3 h
  have f4 := fact14 h; have f5 := fact4 h; have f6 := fact93 n90; have f7 := fact94 p
  have f8 := fact95 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact42 h; have f3 := fact2 h
  have f4 := fact11 h; have f5 := fact3 h; have f6 := fact14 h; have f7 := fact4 h
  have f8 := fact96 n91; have f9 := fact97 n91; have f10 := fact98 p; have f11 := fact99 p
  have f12 := fact100 p; have f13 := fact101 p; have f14 := fact102 p; have f15 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact69 h; have f3 := fact3 h
  have f4 := fact14 h; have f5 := fact4 h; have f6 := fact104 n92; have f7 := fact94 p
  have f8 := fact95 p; have f9 := fact105 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact33 h; have f1 := fact1 h; have f2 := fact42 h; have f3 := fact2 h
  have f4 := fact11 h; have f5 := fact69 h; have f6 := fact3 h; have f7 := fact14 h
  have f8 := fact4 h; have f9 := fact106 n93; have f10 := fact107 n93; have f11 := fact108 p
  have f12 := fact95 p; have f13 := fact109 p; have f14 := fact110 p; have f15 := fact98 p
  have f16 := fact101 p; have f17 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact111 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact14 h
  have f4 := fact4 h; have f5 := fact112 h; have f6 := fact113 h; have f7 := fact79 n00
  have f8 := fact114 n00; have f9 := fact115 p; have f10 := fact116 p; have f11 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact85 n01; have f6 := fact118 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact88 n02; have f6 := fact116 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact111 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact4 h; have f7 := fact112 h
  have f8 := fact113 h; have f9 := fact119 h; have f10 := fact120 n03; have f11 := fact121 n03
  have f12 := fact115 p; have f13 := fact116 p; have f14 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact23 h; have f1 := fact78 n00; have f2 := fact122 p; clear * - f0 f1 f2
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n90 : Neg r 9 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact85 n01; have f6 := fact93 n90; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact96 n91; have f6 := fact123 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact104 n92; have f6 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact125 n01; have f6 := fact106 n93; have f7 := fact107 n93; have f8 := fact122 p
  have f9 := fact126 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact88 n02; have f6 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact111 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact14 h
  have f4 := fact4 h; have f5 := fact112 h; have f6 := fact127 h; have f7 := fact91 n03
  have f8 := fact128 n90; have f9 := fact129 n90; have f10 := fact122 p; have f11 := fact124 p
  have f12 := fact126 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (n92 : Neg r 9 2) : False := by
  have f0 := fact0 h; have f1 := fact22 h; have f2 := fact69 h; have f3 := fact3 h
  have f4 := fact23 h; have f5 := fact91 n03; have f6 := fact104 n92; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact111 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact4 h; have f7 := fact112 h
  have f8 := fact127 h; have f9 := fact130 h; have f10 := fact91 n03; have f11 := fact107 n93
  have f12 := fact131 n93; have f13 := fact122 p; have f14 := fact124 p; have f15 := fact126 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact78 n00; have f6 := fact132 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact111 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact22 h
  have f4 := fact14 h; have f5 := fact4 h; have f6 := fact112 h; have f7 := fact133 h
  have f8 := fact134 h; have f9 := fact135 n01; have f10 := fact136 n01; have f11 := fact132 p
  have f12 := fact137 p; have f13 := fact138 p; have f14 := fact139 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact111 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact14 h
  have f4 := fact4 h; have f5 := fact112 h; have f6 := fact134 h; have f7 := fact89 n02
  have f8 := fact140 n02; have f9 := fact132 p; have f10 := fact137 p; have f11 := fact138 p
  have f12 := fact139 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact91 n03; have f6 := fact139 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact78 n00; have f6 := fact141 p; have f7 := fact142 p; have f8 := fact143 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact111 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact22 h
  have f4 := fact14 h; have f5 := fact4 h; have f6 := fact112 h; have f7 := fact144 h
  have f8 := fact145 h; have f9 := fact97 n91; have f10 := fact146 n91; have f11 := fact141 p
  have f12 := fact147 p; have f13 := fact142 p; have f14 := fact143 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact111 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact4 h; have f7 := fact112 h
  have f8 := fact145 h; have f9 := fact135 n01; have f10 := fact148 n92; have f11 := fact149 n92
  have f12 := fact141 p; have f13 := fact147 p; have f14 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact106 n93; have f6 := fact143 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact88 n02; have f6 := fact142 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact93 n90; have f6 := fact141 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact14 h; have f3 := fact4 h
  have f4 := fact150 n03; have f5 := fact96 n91; have f6 := fact142 p; have f7 := fact143 p
  have f8 := fact22 h; have f9 := fact21 h; have f10 := fact23 h; have f11 := fact112 h
  have f12 := fact151 h; have f13 := fact11 h; have f14 := fact42 h; have f15 := fact33 h
  have f16 := fact69 h; have f17 := fact152 h; have f18 := fact153 h; have f19 := fact74 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell3 h n31 n50
  · exact cell4 h n42 n51 p
  · exact cell5 h n31 n52 p
  · exact cell6 h n42 n53

private theorem cover1 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (o4 : Outside r 4) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell1 h n31 n40
  · exact cell2 h n41 p
  · exact cover0 h n31 n42 o5 p
  · exact cell7 h n43 p

private theorem cover2 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n50 : Neg r 5 0) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell8 h n10 n32 n50 p
  · exact cell9 h n11 n50
  · exact cell10 h n12 n32 n50 p
  · exact cell11 h n13 n32 p

private theorem cover3 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (o1 : Outside r 1) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cover2 h n32 n50 o1 p
  · exact cell12 h n32 n51 p
  · exact cell13 h n32 n52 p
  · exact cell14 h n32 n53 p

private theorem cover4 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell0 h n30 p
  · exact cover1 h n31 o4 o5 p
  · exact cover3 h n32 o1 o5 p
  · exact cell15 h n33 p

private theorem cover5 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell20 h n20 n41
  · exact cell21 h n21 n63 p
  · exact cell22 h n22 n63
  · exact cell23 h n23 n41 n63 p

private theorem cover6 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (o2 : Outside r 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell17 h n41 n60
  · exact cell18 h n31 n41 n61 p
  · exact cell19 h n31 n62 p
  · exact cover5 h n41 n63 o2 p

private theorem cover7 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell24 h n51 n60
  · exact cell25 h n31 n42 n51 n61 p
  · exact cell19 h n31 n62 p
  · exact cell26 h n42 n63 p

private theorem cover8 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (o5 : Outside r 5) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell3 h n31 n50
  · exact cover7 h n31 n42 n51 o6 p
  · exact cell27 h n52 p
  · exact cell6 h n42 n53

private theorem cover9 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell1 h n31 n40
  · exact cover6 h n31 n41 o2 o6 p
  · exact cover8 h n31 n42 o5 o6 p
  · exact cell28 h n31 n43 p

private theorem cover10 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell20 h n20 n41
  · exact cell33 h n21 n33 n63 p
  · exact cell22 h n22 n63
  · exact cell34 h n23 n33 n41 p

private theorem cover11 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n41 : Neg r 4 1) (o2 : Outside r 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell17 h n41 n60
  · exact cell31 h n33 n41 n61 p
  · exact cell32 h n33 n62 p
  · exact cover10 h n33 n41 n63 o2 p

private theorem cover12 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell30 h n33 n40 p
  · exact cover11 h n33 n41 o2 o6 p
  · exact cell35 h n33 n42 p
  · exact cell36 h n33 n43 p

private theorem cover13 {r : Register} (h : Hyp r) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell16 h n30 p
  · exact cover9 h n31 o2 o4 o5 o6 p
  · exact cell29 h n32 p
  · exact cover12 h n33 o2 o4 o6 p

private theorem cover14 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell37 h n00 p
  · exact cell38 h n01 p
  · exact cell39 h n02 p
  · exact cell40 h n03 p

private theorem cover15 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell41 h n90 p
  · exact cell42 h n91 p
  · exact cell43 h n92 p
  · exact cell44 h n93 p

private theorem cover16 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell45 h n00 p
  · exact cell46 h n01 p
  · exact cell47 h n02 p
  · exact cell48 h n03 p

private theorem cover17 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell50 h n01 n90
  · exact cell51 h n91 p
  · exact cell52 h n92 p
  · exact cell53 h n01 n93 p

private theorem cover18 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell55 h n03 n90 p
  · exact cell51 h n91 p
  · exact cell56 h n03 n92
  · exact cell57 h n03 n93 p

private theorem cover19 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell49 h n00 p
  · exact cover17 h n01 o9 p
  · exact cell54 h n02 p
  · exact cover18 h n03 o9 p

private theorem cover20 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell58 h n00 p
  · exact cell59 h n01 p
  · exact cell60 h n02 p
  · exact cell61 h n03 p

private theorem cover21 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell50 h n01 n90
  · exact cell63 h n91 p
  · exact cell64 h n01 n92 p
  · exact cell65 h n93 p

private theorem cover22 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell67 h n90 p
  · exact cell68 h n03 n91 p
  · exact cell56 h n03 n92
  · exact cell65 h n93 p

private theorem cover23 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell62 h n00 p
  · exact cover21 h n01 o9 p
  · exact cell66 h n02 p
  · exact cover22 h n03 o9 p

private theorem valid {r : Register} (h : Regular r false 0) (i : Fin 10) (j : Fin 4) :
    ((Piece r i.val).line r true 0 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,mixed,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk,Fin.ext_iff] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r true 0) :
    (Piece r 1).contains r true 0 ∨ (Piece r 2).contains r true 0 ∨ (Piece r 3).contains r true 0 ∨ (Piece r 4).contains r true 0 ∨ (Piece r 5).contains r true 0 ∨ (Piece r 6).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r true 0 (valid h.regular 0) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover4 h (outside 1 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r true 0 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover14 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r true 0 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover15 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r true 0 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover16 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r true 0 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover19 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r true 0 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover20 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r true 0 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover23 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r true 0) :
    (Piece r 1).contains r true 0 ∨ (Piece r 2).contains r true 0 ∨ (Piece r 3).contains r true 0 ∨ (Piece r 4).contains r true 0 ∨ (Piece r 5).contains r true 0 ∨ (Piece r 6).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r true 0 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover13 h (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 0) (multiple : r.M ∣ r.S) (scaleRun : r.S=r.M)
    (lattice : ∀ i : Fin 10, (mixed r false 1 false i.val).lattice r 1 true 0) :
    ((mixed r false 1 false 0).contains r true 0 ∨ (mixed r false 1 false 9).contains r true 0) ↔ ∃ i : Fin 6, (mixed r false 1 false (i.val+1)).contains r true 0 := by
  let h : Hyp r := ⟨regular,multiple,scaleRun,lattice⟩
  constructor
  · intro p
    have hit := p.elim (inclusion0 h) (inclusion9 h)
    rcases hit with h | h | h | h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact inclusion1 h hi
    · exact inclusion2 h hi
    · exact inclusion3 h hi
    · exact inclusion4 h hi
    · exact inclusion5 h hi
    · exact inclusion6 h hi

end FLatticePaper.Tiles.MixedRegisterOddTwoReverseLowOdd
