import FLatticePaper.Tiles.CorrectedMixedDiagram
import Mathlib.Tactic.ClearExcept

/-! The odd mixed alternate diagram, with prefix letter 2, previous sign -1,
sector 2, and odd physical parity. -/

namespace FLatticePaper.Tiles.MixedRegisterOddTwoDirectHighOdd

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram CorrectedMixedDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := mixed r false (-1) false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r true 2 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r true 2 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r false 2
  multiple : r.M ∣ r.S
  scaleRun : r.S=r.M
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r (-1) true 2

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 10) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,mixed,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Hyp r) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact1 {r : Register} (b0 : Hyp r) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact2 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact3 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact4 {r : Register} (b0 : Hyp r) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact5 {r : Register} (b0 : Neg r 1 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d < r.M - r.X + r.T := by
  normalize_fact b0 4

private theorem fact6 {r : Register} (b0 : Neg r 3 0) :
    r.Y + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact7 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + (r.d - r.n) ∨ 4 * (r.M + r.T) ≤ r.X + r.d := by
  normalize_fact b0 0 1

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + (r.d - r.n) ∨ 3 * (r.M + r.T) ≤ r.X + r.d := by
  normalize_fact b0 0 2

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + (r.d - r.n) ∨ 2 * (r.M + r.T) ≤ r.X + r.d := by
  normalize_fact b0 0 3

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + (r.d - r.n) ∨ -r.d + -r.X + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    r.X + (r.d + -r.n) ≤ r.M + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact14 {r : Register} (b0 : Neg r 1 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact15 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact16 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact17 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact18 {r : Register} (b0 : Neg r 1 3) :
    r.T - (r.X - r.M + (r.d + -r.n)) < 1 ∨ 2 * r.T < r.Y + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact19 {r : Register} (b0 : Pos r 0) :
    r.X + (r.d + -r.n) < r.M + r.T ∨ r.Y + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact20 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y := by
  normalize_fact b0 0

private theorem fact21 {r : Register} (b0 : Hyp r) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact22 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact23 {r : Register} (b0 : Neg r 3 2) :
    r.X + r.n < 0 := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Pos r 0) :
    r.Y ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    -1 < r.X + r.n ∨ r.n + r.d + -r.Y + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact26 {r : Register} (b0 : Hyp r) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact27 {r : Register} (b0 : Neg r 1 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.X := by
  normalize_fact b0 5

private theorem fact28 {r : Register} (b0 : Neg r 3 3) :
    r.M < r.X + (r.d + -r.n) := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Neg r 5 0) :
    r.Y - (-1 + 2 * r.T) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact30 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + r.n < 0 ∨ r.Y < r.n + r.d := by
  normalize_fact b0 5

private theorem fact31 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + r.n < 1 ∨ 2 * r.T + r.Y < r.n + r.d := by
  normalize_fact b0 6

private theorem fact32 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact33 {r : Register} (b0 : Hyp r) :
    r.M < r.X - (r.T + -1) + (r.d + -r.n) ∨ r.X - (r.T + -1) + (r.d + -r.n) < r.M ∨ r.Y - (-1 + 2 * r.T) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (-1 + 2 * r.T) + 2 * r.d := by
  normalize_fact gap b0 5 3 0 0 0

private theorem fact34 {r : Register} (b0 : Neg r 1 3) :
    r.T - (r.X - r.M + (r.d + -r.n)) < 2 ∨ 2 * (2 * r.T) < r.Y + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem fact35 {r : Register} (b0 : Neg r 5 1) :
    r.M < r.Y - (-1 + 2 * r.T) := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : Neg r 5 2) :
    r.X - (r.T + -1) + r.n < 0 := by
  normalize_fact b0 0

private theorem fact37 {r : Register} (b0 : Neg r 5 3) :
    r.M < r.X - (r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 0

private theorem fact38 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (r.M + 1) := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Neg r 4 2) :
    r.X + r.T + r.n < 0 := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact41 {r : Register} (b0 : Neg r 4 3) :
    r.M < r.X + r.T + (r.d + -r.n) := by
  normalize_fact b0 0

private theorem fact42 {r : Register} (b0 : Pos r 0) :
    r.Y < r.M + 2 * r.T ∨ r.X + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact43 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact44 {r : Register} (b0 : Pos r 9) :
    r.Y ≤ r.M + 2 * r.T + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact45 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (-1 + 2 * r.T + (r.M + 1)) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact46 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact47 {r : Register} (b0 : Neg r 6 1) :
    r.M < r.Y - (-1 + 2 * r.T + (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact48 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T < r.Y - (r.M + r.M + 1) ∨ 0 < r.X + r.T + 1 := by
  normalize_fact b0 5

private theorem fact49 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 4 + (r.M + 2 * r.T) ∨ r.X + r.T + 1 ≤ -(4 * (r.M + r.T)) := by
  normalize_fact b0 1 1

private theorem fact50 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 3 + (r.M + 2 * r.T) ∨ r.X + r.T + 1 ≤ -(3 * (r.M + r.T)) := by
  normalize_fact b0 1 2

private theorem fact51 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 2 + (r.M + 2 * r.T) ∨ r.X + r.T + 1 ≤ -(2 * (r.M + r.T)) := by
  normalize_fact b0 1 3

private theorem fact52 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 1 + (r.M + 2 * r.T) ∨ r.X + r.T + 1 + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact53 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < r.M + 2 * r.T ∨ r.X + r.T + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact54 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.X + r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact55 {r : Register} (b0 : Neg r 2 2) :
    r.X + r.T + r.n < 0 ∨ 0 < r.n + r.d + (r.M + r.M + 1 - r.Y) := by
  normalize_fact b0 5

private theorem fact56 {r : Register} (b0 : Pos r 9) :
    -4 < r.X + r.T + r.n ∨ r.n + r.d + (r.M + 1 - r.Y) ≤ -(4 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact57 {r : Register} (b0 : Pos r 9) :
    -3 < r.X + r.T + r.n ∨ r.n + r.d + (r.M + 1 - r.Y) ≤ -(3 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact58 {r : Register} (b0 : Pos r 9) :
    -2 < r.X + r.T + r.n ∨ r.n + r.d + (r.M + 1 - r.Y) ≤ -(2 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact59 {r : Register} (b0 : Pos r 9) :
    -1 < r.X + r.T + r.n ∨ r.n + r.d + (r.M + 1 - r.Y) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact60 {r : Register} (b0 : Neg r 2 3) :
    r.T ≤ 4 + (r.X + r.T + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact62 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) < 0 ∨ r.d + r.X < -r.T := by
  normalize_fact b0 5

private theorem fact63 {r : Register} (b0 : Neg r 6 2) :
    r.X + 1 + r.n < 0 := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T - (r.Y - (r.M + r.M + 1)) < 1 ∨ r.T < r.X + r.T + 1 := by
  normalize_fact b0 6

private theorem fact65 {r : Register} (b0 : Hyp r) :
    0 < r.X + r.T + r.n ∨ r.X + r.T + r.n < 0 ∨ r.Y - (r.M + 1) + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + 1) + (-r.d - r.n) := by
  normalize_fact gap b0 4 2 0 0 0

private theorem fact66 {r : Register} (b0 : Neg r 2 2) :
    r.X + r.T + r.n < 1 ∨ 2 * r.T < r.n + r.d + (r.M + r.M + 1 - r.Y) := by
  normalize_fact b0 6

private theorem fact67 {r : Register} (b0 : Neg r 2 3) :
    r.T - (r.X + r.T + (r.d + -r.n)) < 1 ∨ 2 * r.T < r.Y - (r.M + r.M + 1) + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact68 {r : Register} (b0 : Neg r 2 3) :
    r.T - (r.X + r.T + (r.d + -r.n)) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M + r.M + 1) + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem fact69 {r : Register} (b0 : Neg r 6 3) :
    r.M < r.X + 1 + (r.d + -r.n) := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + (r.d + -r.n) < r.M + r.T ∨ r.Y - (r.M + 1) + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact71 {r : Register} (b0 : Hyp r) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact72 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact73 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + (r.d + -r.n) ≤ r.M + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact74 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M + 1) + (r.d - r.n) ∨ -r.d + (-r.T + -r.X) + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact75 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact76 {r : Register} (b0 : Pos r 9) :
    -2 < r.Y - (r.M + 1) + (r.d - r.n) ∨ -r.T + -r.X + 2 * (r.M + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact77 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + (r.d + -r.n) < 1 + (r.M + r.T) ∨ r.Y - (r.M + 1) + 2 * r.d + 1 + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact78 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < -1 ∨ -r.T + -r.M + r.X < -r.d := by
  normalize_fact b0 4

private theorem fact80 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.X < -r.d := by
  normalize_fact b0 5

private theorem fact81 {r : Register} (b0 : Pos r 1) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact82 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact83 {r : Register} (b0 : Pos r 1) :
    0 < r.X - r.M + r.n ∨ r.n + r.d ≤ r.Y := by
  normalize_fact b0 2 5

private theorem fact84 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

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
    r.X + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact89 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact90 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T ≤ 4 + (r.X + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact91 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - (r.X + (r.d + -r.n)) < 1 ∨ r.M + 2 * r.T < r.Y + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact92 {r : Register} (b0 : Pos r 1) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact93 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + (r.d + -r.n) < r.T ∨ r.Y + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact94 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact95 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.Y - (r.M + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact96 {r : Register} (b0 : Pos r 2) :
    r.Y ≤ 2 * r.T + 4 + (r.M + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact97 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y - (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T < r.Y - (r.M + 1) ∨ 0 < r.X + r.T + 1 := by
  normalize_fact b0 5

private theorem fact99 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T - (r.Y - (r.M + 1)) < 1 ∨ r.M + r.T < r.X + r.T + 1 := by
  normalize_fact b0 6

private theorem fact100 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 1 + 2 * r.T ∨ r.X + r.T + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact101 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 2 * r.T ∨ r.X + r.T + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact102 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.X + r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact103 {r : Register} (b0 : Pos r 2) :
    1 < r.T - (r.X + r.T + (r.d + -r.n)) ∨ r.Y - (r.M + r.M + 1) + 2 * r.d + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact104 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact105 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T + r.n < 0 ∨ 0 < r.n + r.d + (r.M + 1 - r.Y) := by
  normalize_fact b0 5

private theorem fact106 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y - (r.M + r.M + 1) + (r.d - r.n) ∨ -r.X ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact107 {r : Register} (b0 : Pos r 2) :
    -1 < r.X + r.T + r.n ∨ r.n + r.d + (r.M + r.M + 1 - r.Y) ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact108 {r : Register} (b0 : Pos r 2) :
    r.X + r.T + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact109 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T ≤ 4 + (r.X + r.T + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact110 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact111 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact112 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact113 {r : Register} (b0 : Hyp r) :
    r.S = r.M := by
  normalize_fact b0.scaleRun

private theorem fact114 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact115 {r : Register} (b0 : Hyp r) :
    0 < r.X + r.n ∨ r.X + r.n < 0 ∨ r.Y + (-r.d - r.n) ≤ -r.S ∨ r.M ≤ r.S + (r.Y + (-r.d - r.n)) := by
  normalize_fact gap b0 3 2 0 0 (-1)

private theorem fact116 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.n < 0 ∨ r.Y < r.n + r.d := by
  normalize_fact b0 5

private theorem fact117 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.n < 1 ∨ r.M + 2 * r.T + r.Y < r.n + r.d := by
  normalize_fact b0 6

private theorem fact118 {r : Register} (b0 : Pos r 3) :
    r.X + (r.d + -r.n) ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact119 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 0 ∨ r.d + r.X < -r.T := by
  normalize_fact b0 5

private theorem fact120 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact121 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.X + r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact122 {r : Register} (b0 : Pos r 4) :
    r.Y ≤ r.M + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact123 {r : Register} (b0 : Hyp r) :
    0 < r.X + r.T + r.n ∨ r.X + r.T + r.n < 0 ∨ r.Y - (r.M + 1) + (-r.d - r.n) ≤ -r.S ∨ r.M ≤ r.S + (r.Y - (r.M + 1) + (-r.d - r.n)) := by
  normalize_fact gap b0 4 2 0 0 (-1)

private theorem fact124 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T + r.n < 1 ∨ r.M + 2 * r.T < r.n + r.d + (r.M + 1 - r.Y) := by
  normalize_fact b0 6

private theorem fact125 {r : Register} (b0 : Pos r 4) :
    r.X + r.T + (r.d + -r.n) ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact126 {r : Register} (b0 : Pos r 5) :
    0 ≤ r.Y - (-1 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact127 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T - r.Y < 1 ∨ r.M + r.T < r.X + 1 := by
  normalize_fact b0 6

private theorem fact128 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ r.M + (-1 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact129 {r : Register} (b0 : Pos r 5) :
    r.X - (r.T + -1) + (r.d + -r.n) ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact130 {r : Register} (b0 : Pos r 5) :
    0 ≤ r.X - (r.T + -1) + r.n := by
  normalize_fact b0 2 0

private theorem fact131 {r : Register} (b0 : Hyp r) :
    r.M < r.X - (r.T + -1) + (r.d + -r.n) ∨ r.X - (r.T + -1) + (r.d + -r.n) < r.M ∨ r.Y - (-1 + 2 * r.T) + 2 * r.d ≤ r.S ∨ r.S + r.M ≤ r.Y - (-1 + 2 * r.T) + 2 * r.d := by
  normalize_fact gap b0 5 3 0 0 1

private theorem fact132 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - (r.X + (r.d + -r.n)) < 2 ∨ 2 * (r.M + 2 * r.T) < r.Y + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem fact133 {r : Register} (b0 : Pos r 6) :
    0 ≤ r.Y - (-1 + 2 * r.T + (r.M + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact134 {r : Register} (b0 : Pos r 6) :
    r.Y ≤ r.M + (-1 + 2 * r.T + (r.M + 1)) := by
  normalize_fact b0 1 0

private theorem fact135 {r : Register} (b0 : Pos r 6) :
    r.X + 1 + (r.d + -r.n) ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact136 {r : Register} (b0 : Pos r 6) :
    0 ≤ r.X + 1 + r.n := by
  normalize_fact b0 2 0

private theorem fact137 {r : Register} (b0 : Hyp r) :
    r.M < r.X + 1 + (r.d + -r.n) ∨ r.X + 1 + (r.d + -r.n) < r.M ∨ r.Y - (-1 + 2 * r.T + (r.M + 1)) + 2 * r.d ≤ r.S ∨ r.S + r.M ≤ r.Y - (-1 + 2 * r.T + (r.M + 1)) + 2 * r.d := by
  normalize_fact gap b0 6 3 0 0 1

private theorem fact138 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T - (r.X + r.T + (r.d + -r.n)) < 1 ∨ r.M + 2 * r.T < r.Y - (r.M + 1) + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact139 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T - (r.X + r.T + (r.d + -r.n)) < 2 ∨ 2 * (r.M + 2 * r.T) < r.Y - (r.M + 1) + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem cell0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n10; have f6 := fact6 n30; have f7 := fact7 n40; have f8 := fact8 p
  have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p; have f12 := fact12 p
  have f13 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n30 : Neg r 3 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact14 n11; have f6 := fact6 n30; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact15 n12; have f6 := fact6 n30; have f7 := fact12 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact18 n13
  have f8 := fact6 n30; have f9 := fact7 n40; have f10 := fact8 p; have f11 := fact9 p
  have f12 := fact10 p; have f13 := fact11 p; have f14 := fact13 p; have f15 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact20 n31; have f3 := fact7 n40
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact17 h; have f2 := fact3 h; have f3 := fact22 h
  have f4 := fact23 n32; have f5 := fact24 p; have f6 := fact25 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact26 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact22 h; have f7 := fact5 n10
  have f8 := fact27 n10; have f9 := fact28 n33; have f10 := fact7 n40; have f11 := fact8 p
  have f12 := fact9 p; have f13 := fact10 p; have f14 := fact11 p; have f15 := fact12 p
  have f16 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact14 n11; have f3 := fact29 n50
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact15 n12; have f6 := fact30 n12; have f7 := fact31 n12; have f8 := fact28 n33
  have f9 := fact12 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact32 h
  have f8 := fact33 h; have f9 := fact18 n13; have f10 := fact34 n13; have f11 := fact28 n33
  have f12 := fact7 n40; have f13 := fact29 n50; have f14 := fact8 p; have f15 := fact9 p
  have f16 := fact10 p; have f17 := fact11 p; have f18 := fact24 p; have f19 := fact13 p
  have f20 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact7 n40; have f6 := fact35 n51; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact28 n33; have f6 := fact36 n52; have f7 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact7 n40
  have f8 := fact37 n53; have f9 := fact8 p; have f10 := fact9 p; have f11 := fact10 p
  have f12 := fact11 p; have f13 := fact13 p; have f14 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact38 n41; have f6 := fact24 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact39 n42; have f6 := fact40 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact5 n10; have f6 := fact6 n30; have f7 := fact41 n43
  have f8 := fact11 p; have f9 := fact12 p; have f10 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (n43 : Neg r 4 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact32 h
  have f8 := fact18 n13; have f9 := fact6 n30; have f10 := fact41 n43; have f11 := fact29 n50
  have f12 := fact11 p; have f13 := fact13 p; have f14 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact20 n31; have f6 := fact29 n50; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact23 n32; have f6 := fact41 n43; have f7 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact26 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact32 h; have f6 := fact22 h; have f7 := fact5 n10
  have f8 := fact27 n10; have f9 := fact28 n33; have f10 := fact41 n43; have f11 := fact11 p
  have f12 := fact12 p; have f13 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact32 h
  have f8 := fact33 h; have f9 := fact18 n13; have f10 := fact34 n13; have f11 := fact28 n33
  have f12 := fact41 n43; have f13 := fact29 n50; have f14 := fact11 p; have f15 := fact24 p
  have f16 := fact13 p; have f17 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact41 n43; have f6 := fact35 n51; have f7 := fact42 p
  have f8 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n52 : Neg r 5 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact41 n43; have f6 := fact36 n52; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact21 h; have f3 := fact26 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact32 h; have f7 := fact22 h
  have f8 := fact41 n43; have f9 := fact37 n53; have f10 := fact11 p; have f11 := fact13 p
  have f12 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact6 n30; have f6 := fact43 p; have f7 := fact44 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact38 n41; have f6 := fact45 n60; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n61 : Neg r 6 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact46 n20; have f6 := fact47 n61; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact48 n21; have f6 := fact38 n41; have f7 := fact47 n61
  have f8 := fact44 p; have f9 := fact49 p; have f10 := fact50 p; have f11 := fact51 p
  have f12 := fact52 p; have f13 := fact53 p; have f14 := fact54 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact21 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact32 h; have f7 := fact22 h
  have f8 := fact55 n22; have f9 := fact20 n31; have f10 := fact38 n41; have f11 := fact47 n61
  have f12 := fact44 p; have f13 := fact49 p; have f14 := fact50 p; have f15 := fact51 p
  have f16 := fact52 p; have f17 := fact53 p; have f18 := fact54 p; have f19 := fact56 p
  have f20 := fact57 p; have f21 := fact58 p; have f22 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact60 n23; have f6 := fact47 n61; have f7 := fact53 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact61 h
  have f8 := fact46 n20; have f9 := fact62 n20; have f10 := fact20 n31; have f11 := fact38 n41
  have f12 := fact63 n62; have f13 := fact56 p; have f14 := fact57 p; have f15 := fact58 p
  have f16 := fact59 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact26 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact32 h; have f6 := fact22 h; have f7 := fact48 n21
  have f8 := fact64 n21; have f9 := fact63 n62; have f10 := fact52 p; have f11 := fact53 p
  have f12 := fact54 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact32 h
  have f8 := fact65 h; have f9 := fact55 n22; have f10 := fact66 n22; have f11 := fact38 n41
  have f12 := fact63 n62; have f13 := fact43 p; have f14 := fact52 p; have f15 := fact54 p
  have f16 := fact59 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact60 n23; have f6 := fact67 n23; have f7 := fact68 n23; have f8 := fact63 n62
  have f9 := fact53 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact3 h; have f2 := fact22 h; have f3 := fact20 n31
  have f4 := fact69 n63; have f5 := fact70 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact32 h
  have f8 := fact39 n42; have f9 := fact52 p; have f10 := fact54 p; have f11 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n51 : Neg r 5 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact35 n51; have f3 := fact45 n60
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact71 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact32 h; have f7 := fact72 h
  have f8 := fact20 n31; have f9 := fact41 n43; have f10 := fact35 n51; have f11 := fact47 n61
  have f12 := fact44 p; have f13 := fact49 p; have f14 := fact50 p; have f15 := fact51 p
  have f16 := fact52 p; have f17 := fact53 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact41 n43; have f6 := fact63 n62; have f7 := fact73 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact37 n53; have f6 := fact73 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact23 n32; have f6 := fact7 n40; have f7 := fact74 p
  have f8 := fact54 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact46 n20; have f7 := fact62 n20
  have f8 := fact23 n32; have f9 := fact38 n41; have f10 := fact54 p; have f11 := fact56 p
  have f12 := fact59 p; have f13 := fact73 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact32 h; have f6 := fact48 n21; have f7 := fact64 n21
  have f8 := fact23 n32; have f9 := fact52 p; have f10 := fact53 p; have f11 := fact54 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact32 h
  have f8 := fact65 h; have f9 := fact55 n22; have f10 := fact66 n22; have f11 := fact23 n32
  have f12 := fact38 n41; have f13 := fact44 p; have f14 := fact49 p; have f15 := fact52 p
  have f16 := fact54 p; have f17 := fact59 p; have f18 := fact73 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact71 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact60 n23; have f7 := fact67 n23
  have f8 := fact68 n23; have f9 := fact23 n32; have f10 := fact53 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact21 h; have f3 := fact26 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact32 h; have f7 := fact22 h
  have f8 := fact23 n32; have f9 := fact39 n42; have f10 := fact52 p; have f11 := fact54 p
  have f12 := fact59 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact23 n32; have f6 := fact41 n43; have f7 := fact73 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact71 h; have f1 := fact0 h; have f2 := fact75 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact17 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact32 h; have f9 := fact28 n33; have f10 := fact76 p; have f11 := fact44 p
  have f12 := fact49 p; have f13 := fact50 p; have f14 := fact51 p; have f15 := fact52 p
  have f16 := fact53 p; have f17 := fact73 p; have f18 := fact77 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact61 h; have f7 := fact78 n00
  have f8 := fact79 n00; have f9 := fact80 n00; have f10 := fact81 p; have f11 := fact82 p
  have f12 := fact83 p; have f13 := fact84 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact85 n01; have f6 := fact86 p; have f7 := fact87 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact88 n02; have f6 := fact86 p; have f7 := fact87 p
  have f8 := fact89 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact21 h
  have f4 := fact26 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact32 h
  have f8 := fact22 h; have f9 := fact90 n03; have f10 := fact91 n03; have f11 := fact81 p
  have f12 := fact92 p; have f13 := fact89 p; have f14 := fact84 p; have f15 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact94 n90; have f6 := fact95 p; have f7 := fact96 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact21 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact22 h
  have f8 := fact61 h; have f9 := fact97 n91; have f10 := fact98 n91; have f11 := fact99 n91
  have f12 := fact100 p; have f13 := fact101 p; have f14 := fact102 p; have f15 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact32 h
  have f8 := fact104 n92; have f9 := fact105 n92; have f10 := fact106 p; have f11 := fact100 p
  have f12 := fact102 p; have f13 := fact107 p; have f14 := fact108 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact32 h; have f5 := fact109 n93; have f6 := fact95 p; have f7 := fact96 p
  have f8 := fact108 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact80 n00; have f3 := fact110 p
  have f4 := fact111 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact85 n01; have f6 := fact112 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact113 h; have f1 := fact2 h; have f2 := fact32 h; have f3 := fact114 h
  have f4 := fact115 h; have f5 := fact116 n02; have f6 := fact117 n02; have f7 := fact110 p
  have f8 := fact111 p; have f9 := fact118 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact90 n03; have f6 := fact118 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact119 n90; have f3 := fact120 p
  have f4 := fact121 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact97 n91; have f6 := fact122 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact113 h; have f1 := fact2 h; have f2 := fact32 h; have f3 := fact114 h
  have f4 := fact123 h; have f5 := fact105 n92; have f6 := fact124 n92; have f7 := fact120 p
  have f8 := fact121 p; have f9 := fact125 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact109 n93; have f6 := fact125 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact78 n00; have f6 := fact126 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact127 n01; have f3 := fact128 p
  have f4 := fact129 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact88 n02; have f6 := fact130 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact113 h; have f1 := fact2 h; have f2 := fact32 h; have f3 := fact114 h
  have f4 := fact131 h; have f5 := fact91 n03; have f6 := fact132 n03; have f7 := fact128 p
  have f8 := fact130 p; have f9 := fact129 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact94 n90; have f6 := fact133 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact99 n91; have f3 := fact134 p
  have f4 := fact135 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact104 n92; have f6 := fact136 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact113 h; have f1 := fact2 h; have f2 := fact32 h; have f3 := fact114 h
  have f4 := fact137 h; have f5 := fact138 n93; have f6 := fact139 n93; have f7 := fact134 p
  have f8 := fact136 p; have f9 := fact135 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell0 h n10 n30 n40 p
  · exact cell1 h n11 n30
  · exact cell2 h n12 n30 p
  · exact cell3 h n13 n30 n40 p

private theorem cover1 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell6 h n10 n33 n40 p
  · exact cell7 h n11 n50
  · exact cell8 h n12 n33 p
  · exact cell9 h n13 n33 n40 n50 p

private theorem cover2 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o1 : Outside r 1) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cover1 h n33 n40 n50 o1 p
  · exact cell10 h n40 n51
  · exact cell11 h n33 n52 p
  · exact cell12 h n40 n53 p

private theorem cover3 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover0 h n30 n40 o1 p
  · exact cell4 h n31 n40
  · exact cell5 h n32 p
  · exact cover2 h n33 n40 o1 o5 p

private theorem cover4 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n43 : Neg r 4 3) (n50 : Neg r 5 0) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell15 h n10 n30 n43 p
  · exact cell7 h n11 n50
  · exact cell2 h n12 n30 p
  · exact cell16 h n13 n30 n43 n50 p

private theorem cover5 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (n50 : Neg r 5 0) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell19 h n10 n33 n43 p
  · exact cell7 h n11 n50
  · exact cell8 h n12 n33 p
  · exact cell20 h n13 n33 n43 n50 p

private theorem cover6 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n50 : Neg r 5 0) (o1 : Outside r 1) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover4 h n30 n43 n50 o1 p
  · exact cell17 h n31 n50
  · exact cell18 h n32 n43 p
  · exact cover5 h n33 n43 n50 o1 p

private theorem cover7 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cover6 h n43 n50 o1 o3 p
  · exact cell21 h n43 n51 p
  · exact cell22 h n43 n52
  · exact cell23 h n43 n53 p

private theorem cover8 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover3 h n40 o1 o3 o5 p
  · exact cell13 h n41 p
  · exact cell14 h n42 p
  · exact cover7 h n43 o1 o3 o5 p

private theorem cover9 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell26 h n20 n61
  · exact cell27 h n21 n41 n61 p
  · exact cell28 h n22 n31 n41 n61 p
  · exact cell29 h n23 n61 p

private theorem cover10 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell30 h n20 n31 n41 n62 p
  · exact cell31 h n21 n62 p
  · exact cell32 h n22 n41 n62 p
  · exact cell33 h n23 n62 p

private theorem cover11 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (o2 : Outside r 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell25 h n41 n60
  · exact cover9 h n31 n41 n61 o2 p
  · exact cover10 h n31 n41 n62 o2 p
  · exact cell34 h n31 n63 p

private theorem cover12 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell36 h n51 n60
  · exact cell37 h n31 n43 n51 n61 p
  · exact cell38 h n43 n62 p
  · exact cell34 h n31 n63 p

private theorem cover13 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (o5 : Outside r 5) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell17 h n31 n50
  · exact cover12 h n31 n43 n51 o6 p
  · exact cell22 h n43 n52
  · exact cell39 h n53 p

private theorem cover14 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell4 h n31 n40
  · exact cover11 h n31 n41 o2 o6 p
  · exact cell35 h n42 p
  · exact cover13 h n31 n43 o5 o6 p

private theorem cover15 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell41 h n20 n32 n41 p
  · exact cell42 h n21 n32 p
  · exact cell43 h n22 n32 n41 p
  · exact cell44 h n23 n32 p

private theorem cover16 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (o2 : Outside r 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell40 h n32 n40 p
  · exact cover15 h n32 n41 o2 p
  · exact cell45 h n32 n42 p
  · exact cell46 h n32 n43 p

private theorem cover17 {r : Register} (h : Hyp r) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell24 h n30 p
  · exact cover14 h n31 o2 o4 o5 o6 p
  · exact cover16 h n32 o2 o4 p
  · exact cell47 h n33 p

private theorem cover18 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell48 h n00 p
  · exact cell49 h n01 p
  · exact cell50 h n02 p
  · exact cell51 h n03 p

private theorem cover19 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell52 h n90 p
  · exact cell53 h n91 p
  · exact cell54 h n92 p
  · exact cell55 h n93 p

private theorem cover20 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell56 h n00 p
  · exact cell57 h n01 p
  · exact cell58 h n02 p
  · exact cell59 h n03 p

private theorem cover21 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell60 h n90 p
  · exact cell61 h n91 p
  · exact cell62 h n92 p
  · exact cell63 h n93 p

private theorem cover22 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell64 h n00 p
  · exact cell65 h n01 p
  · exact cell66 h n02 p
  · exact cell67 h n03 p

private theorem cover23 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell68 h n90 p
  · exact cell69 h n91 p
  · exact cell70 h n92 p
  · exact cell71 h n93 p

private theorem valid {r : Register} (h : Regular r false 2) (i : Fin 10) (j : Fin 4) :
    ((Piece r i.val).line r true 2 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,mixed,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk,Fin.ext_iff] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r true 2) :
    (Piece r 1).contains r true 2 ∨ (Piece r 2).contains r true 2 ∨ (Piece r 3).contains r true 2 ∨ (Piece r 4).contains r true 2 ∨ (Piece r 5).contains r true 2 ∨ (Piece r 6).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r true 2 (valid h.regular 0) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover8 h (outside 1 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r true 2) :
    (Piece r 0).contains r true 2 ∨ (Piece r 9).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r true 2 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover18 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r true 2) :
    (Piece r 0).contains r true 2 ∨ (Piece r 9).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r true 2 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover19 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r true 2) :
    (Piece r 0).contains r true 2 ∨ (Piece r 9).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r true 2 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover20 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r true 2) :
    (Piece r 0).contains r true 2 ∨ (Piece r 9).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r true 2 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover21 h (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r true 2) :
    (Piece r 0).contains r true 2 ∨ (Piece r 9).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r true 2 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover22 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r true 2) :
    (Piece r 0).contains r true 2 ∨ (Piece r 9).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r true 2 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover23 h (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r true 2) :
    (Piece r 1).contains r true 2 ∨ (Piece r 2).contains r true 2 ∨ (Piece r 3).contains r true 2 ∨ (Piece r 4).contains r true 2 ∨ (Piece r 5).contains r true 2 ∨ (Piece r 6).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r true 2 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover17 h (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 2) (multiple : r.M ∣ r.S) (scaleRun : r.S=r.M)
    (lattice : ∀ i : Fin 10, (mixed r false (-1) false i.val).lattice r (-1) true 2) :
    ((mixed r false (-1) false 0).contains r true 2 ∨ (mixed r false (-1) false 9).contains r true 2) ↔ ∃ i : Fin 6, (mixed r false (-1) false (i.val+1)).contains r true 2 := by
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

end FLatticePaper.Tiles.MixedRegisterOddTwoDirectHighOdd
