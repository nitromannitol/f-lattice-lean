import FLatticePaper.Tiles.CorrectedMixedDiagram
import Mathlib.Tactic.ClearExcept

/-! The even mixed alternate diagram, with prefix letter 2, previous sign 1,
sector 0, and odd physical parity. -/

namespace FLatticePaper.Tiles.MixedRegisterEvenTwoReverseLowOdd

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram CorrectedMixedDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := mixed r false 1 true i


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

private theorem fact5 {r : Register} (b0 : Neg r 1 0) :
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

private theorem fact12 {r : Register} (b0 : Neg r 1 1) :
    r.M < r.Y - 1 := by
  normalize_fact b0 0

private theorem fact13 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact14 {r : Register} (b0 : Hyp r) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact15 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact16 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact17 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact18 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T - (r.Y - (r.M - 1)) < -2 ∨ r.X + r.T < 2 * r.T + 1 := by
  normalize_fact b0 3

private theorem fact19 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T - (r.Y - (r.M - 1)) < -1 ∨ r.X + r.T < r.T + 1 := by
  normalize_fact b0 4

private theorem fact20 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T < r.Y - (r.M - 1) ∨ r.X + r.T < 1 := by
  normalize_fact b0 5

private theorem fact21 {r : Register} (b0 : Pos r 0) :
    r.Y ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact22 {r : Register} (b0 : Pos r 0) :
    r.Y < 4 + (r.M + 2 * r.T) ∨ 4 * (r.M + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 1

private theorem fact23 {r : Register} (b0 : Pos r 0) :
    r.Y < 3 + (r.M + 2 * r.T) ∨ 3 * (r.M + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 2

private theorem fact24 {r : Register} (b0 : Pos r 0) :
    r.Y < 2 + (r.M + 2 * r.T) ∨ 2 * (r.M + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    r.Y < 1 + (r.M + 2 * r.T) ∨ 1 - r.X + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact26 {r : Register} (b0 : Pos r 0) :
    r.Y < r.M + 2 * r.T ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact27 {r : Register} (b0 : Pos r 0) :
    1 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ r.M + 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact28 {r : Register} (b0 : Pos r 0) :
    r.X + r.n < 1 + (r.M + r.T) ∨ 1 - (r.Y + (-r.d - r.n)) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact29 {r : Register} (b0 : Neg r 4 2) :
    r.X + r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact30 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact31 {r : Register} (b0 : Neg r 7 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + 2 * r.T - 1) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact33 {r : Register} (b0 : Neg r 7 1) :
    r.M ≤ 4 + (r.Y - 2 * r.T) := by
  normalize_fact b0 0

private theorem fact34 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact35 {r : Register} (b0 : Neg r 4 3) :
    r.T ≤ 4 + (r.X + r.T + r.n) := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : Neg r 7 2) :
    r.X - 1 + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact37 {r : Register} (b0 : Pos r 0) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact38 {r : Register} (b0 : Hyp r) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact39 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Neg r 8 1) :
    r.M ≤ 4 + (r.Y - (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Neg r 7 3) :
    r.M - r.T < r.X - 1 + r.n := by
  normalize_fact b0 0

private theorem fact42 {r : Register} (b0 : Neg r 8 2) :
    r.X - r.T + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact43 {r : Register} (b0 : Neg r 5 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + (r.Y - r.M) := by
  normalize_fact b0 0

private theorem fact45 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M + (r.d + -r.n) < 1 ∨ 2 * r.T < r.Y - r.M + 2 * r.d := by
  normalize_fact b0 6

private theorem fact46 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - r.M + 2 * r.d := by
  normalize_fact b0 7

private theorem fact47 {r : Register} (b0 : Neg r 8 3) :
    r.M - r.T < r.X - r.T + r.n := by
  normalize_fact b0 0

private theorem fact48 {r : Register} (b0 : Hyp r) :
    r.M < r.X - r.T + r.n ∨ r.X - r.T + r.n < r.M ∨ r.Y - 1 + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 + (-r.d - r.n) := by
  normalize_fact gap b0 1 3 0 0 0

private theorem fact49 {r : Register} (b0 : Neg r 5 3) :
    r.T < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact50 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y - r.M + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact51 {r : Register} (b0 : Neg r 2 1) :
    r.M < r.Y - (r.M + 2 * r.T - 1) := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Neg r 2 2) :
    r.X - (1 - r.T) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : Neg r 2 3) :
    r.M < r.X - (1 - r.T) + r.n := by
  normalize_fact b0 0

private theorem fact54 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - 2 * r.T ∨ r.Y - 2 * r.T < r.M ∨ r.X ≤ 1 ∨ r.M ≤ r.X - 1 := by
  normalize_fact gap b0 7 1 0 0 0

private theorem fact55 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T < r.Y - r.M ∨ r.X - r.M < 1 := by
  normalize_fact b0 5

private theorem fact56 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y - r.M) < 1 ∨ r.T < 1 - (r.X - r.M) := by
  normalize_fact b0 6

private theorem fact57 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨ r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 1 0 0 0 0

private theorem fact59 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.T + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact60 {r : Register} (b0 : Neg r 3 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact61 {r : Register} (b0 : Neg r 3 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * r.T < r.X + r.d := by
  normalize_fact b0 7

private theorem fact62 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact63 {r : Register} (b0 : Neg r 3 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Neg r 7 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.d < 1 - r.X := by
  normalize_fact b0 5

private theorem fact65 {r : Register} (b0 : Pos r 0) :
    -4 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ -(4 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact66 {r : Register} (b0 : Pos r 0) :
    -3 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ -(3 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact67 {r : Register} (b0 : Pos r 0) :
    -1 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact68 {r : Register} (b0 : Hyp r) :
    0 < r.X - 1 + (r.d + -r.n) ∨ r.X - 1 + (r.d + -r.n) < 0 ∨ r.Y - 2 * r.T + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - 2 * r.T + 2 * r.d := by
  normalize_fact gap b0 7 2 0 0 0

private theorem fact69 {r : Register} (b0 : Neg r 3 2) :
    r.X + (r.d + -r.n) < 1 ∨ 2 * r.T < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact70 {r : Register} (b0 : Neg r 3 2) :
    r.X + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 7

private theorem fact71 {r : Register} (b0 : Neg r 3 3) :
    r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact72 {r : Register} (b0 : Neg r 3 3) :
    r.T < r.X + r.n ∨ r.Y + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact73 {r : Register} (b0 : Neg r 3 3) :
    r.T - (r.X + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact74 {r : Register} (b0 : Neg r 1 3) :
    r.M < r.X - r.T + r.n := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : Pos r 0) :
    1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ r.M + r.T := by
  normalize_fact b0 0 6

private theorem fact76 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact77 {r : Register} (b0 : Hyp r) :
    0 < r.X - (1 - r.T) + (r.d + -r.n) ∨ r.X - (1 - r.T) + (r.d + -r.n) < 0 ∨ r.Y - (r.M + 2 * r.T - 1) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * r.T - 1) + 2 * r.d := by
  normalize_fact gap b0 2 2 0 0 0

private theorem fact78 {r : Register} (b0 : Neg r 4 2) :
    r.X + r.T + (r.d + -r.n) < 1 ∨ 2 * r.T < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact79 {r : Register} (b0 : Neg r 4 2) :
    r.X + r.T + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact80 {r : Register} (b0 : Pos r 9) :
    0 < r.X + r.T + (r.d + -r.n) ∨ r.Y - (r.M + -1) + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact81 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n ≤ r.M + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact82 {r : Register} (b0 : Neg r 4 3) :
    r.T < r.X + r.T + r.n ∨ r.Y - (r.M - 1) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact83 {r : Register} (b0 : Neg r 4 3) :
    r.T - (r.X + r.T + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y - (r.M - 1) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact84 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n < 1 + (r.M + r.T) ∨ 1 - (r.Y - (r.M + -1) + (-r.d - r.n)) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact85 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X - r.M + r.n) := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Pos r 9) :
    r.Y ≤ r.M + 2 * r.T + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact87 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) < 4 + (r.M + 2 * r.T) ∨ 4 * (r.M + r.T) + 1 ≤ r.X + r.T := by
  normalize_fact b0 1 1

private theorem fact88 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) < 1 + (r.M + 2 * r.T) ∨ 1 - (r.X + r.T) + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact89 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n < 3 + (r.M + r.T) ∨ 3 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + -1) + (-r.d - r.n) := by
  normalize_fact b0 3 2

private theorem fact90 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + (r.M - 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact91 {r : Register} (b0 : Neg r 8 1) :
    r.M - (r.Y - (r.M + 1)) < 1 ∨ r.M < r.X := by
  normalize_fact b0 6

private theorem fact92 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n < 4 + (r.M + r.T) ∨ 4 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + -1) + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact93 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n < 2 + (r.M + r.T) ∨ 2 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + -1) + (-r.d - r.n) := by
  normalize_fact b0 3 3

private theorem fact94 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (r.M + 2 * r.T - 1) ∨ r.Y - (r.M + 2 * r.T - 1) < r.M ∨ r.X ≤ 1 - r.T ∨ r.M ≤ r.X - (1 - r.T) := by
  normalize_fact gap b0 2 1 0 0 0

private theorem fact95 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + (r.M - 1)) ∨ r.X - (r.M + -r.T) < 1 := by
  normalize_fact b0 5

private theorem fact96 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + (r.M - 1))) < 1 ∨ r.T < 1 - (r.X - (r.M + -r.T)) := by
  normalize_fact b0 6

private theorem fact97 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) < 2 + (r.M + 2 * r.T) ∨ 2 * (r.M + r.T) + 1 ≤ r.X + r.T := by
  normalize_fact b0 1 3

private theorem fact98 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact99 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact100 {r : Register} (b0 : Hyp r) :
    r.M - r.T < r.X - r.T + r.n ∨ r.X - r.T + r.n < r.M - r.T ∨ r.Y - (r.M + 1) + (-r.d - r.n) + 1 ≤ 0 ∨ r.M ≤ r.Y - (r.M + 1) + (-r.d - r.n) + 1 := by
  normalize_fact gap b0 8 3 0 0 0

private theorem fact101 {r : Register} (b0 : Neg r 6 3) :
    r.T < r.X - (r.M + -r.T) + r.n ∨ r.Y - (r.M + (r.M - 1)) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact102 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -r.T) + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y - (r.M + (r.M - 1)) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact103 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.X + r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact104 {r : Register} (b0 : Hyp r) :
    r.S = r.M := by
  normalize_fact b0.scaleRun

private theorem fact105 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact106 {r : Register} (b0 : Hyp r) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.Y - r.M + (r.d - r.n) < 0 ∨ r.X - r.M + r.d ≤ -r.S ∨ r.M ≤ r.S + (r.X - r.M + r.d) := by
  normalize_fact gap b0 5 0 0 0 (-1)

private theorem fact107 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.T < r.X + r.T + r.d := by
  normalize_fact b0 6

private theorem fact108 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X + r.T + r.d := by
  normalize_fact b0 7

private theorem fact109 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X + r.T + r.d + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact110 {r : Register} (b0 : Pos r 9) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X + r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact111 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 1 0 0 0 1

private theorem fact112 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.M + r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact113 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * (r.M + r.T) < r.X + r.d := by
  normalize_fact b0 7

private theorem fact114 {r : Register} (b0 : Pos r 1) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact115 {r : Register} (b0 : Pos r 1) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact116 {r : Register} (b0 : Pos r 1) :
    r.X - r.T + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact117 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact118 {r : Register} (b0 : Pos r 1) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact119 {r : Register} (b0 : Neg r 0 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact120 {r : Register} (b0 : Hyp r) :
    r.M < r.X - r.T + r.n ∨ r.X - r.T + r.n < r.M ∨ r.Y - 1 + (-r.d - r.n) ≤ -r.S ∨ r.M ≤ r.S + (r.Y - 1 + (-r.d - r.n)) := by
  normalize_fact gap b0 1 3 0 0 (-1)

private theorem fact121 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T < r.X + r.n ∨ r.Y + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact122 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - (r.X + r.n) < 1 ∨ r.M + 2 * r.T < 1 - (r.Y + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact123 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact124 {r : Register} (b0 : Pos r 2) :
    0 ≤ r.Y - (r.M + 2 * r.T - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact125 {r : Register} (b0 : Pos r 2) :
    0 ≤ r.X - (1 - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact126 {r : Register} (b0 : Pos r 2) :
    r.X - (1 - r.T) + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact127 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact128 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (r.M + 2 * r.T - 1) ∨ r.Y - (r.M + 2 * r.T - 1) < r.M ∨ r.S + r.X ≤ 1 - r.T ∨ r.M ≤ r.S + (r.X - (1 - r.T)) := by
  normalize_fact gap b0 2 1 0 0 (-1)

private theorem fact129 {r : Register} (b0 : Hyp r) :
    0 < r.X - (1 - r.T) + (r.d + -r.n) ∨ r.X - (1 - r.T) + (r.d + -r.n) < 0 ∨ r.Y - (r.M + 2 * r.T - 1) + 2 * r.d ≤ r.S ∨ r.S + r.M ≤ r.Y - (r.M + 2 * r.T - 1) + 2 * r.d := by
  normalize_fact gap b0 2 2 0 0 1

private theorem fact130 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T < r.Y - (r.M + -1) ∨ r.X + r.T < 1 := by
  normalize_fact b0 5

private theorem fact131 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T - (r.Y - (r.M + -1)) < 1 ∨ r.M + r.T < 1 - (r.X + r.T) := by
  normalize_fact b0 6

private theorem fact132 {r : Register} (b0 : Pos r 2) :
    r.Y ≤ r.M + (r.M + 2 * r.T - 1) := by
  normalize_fact b0 1 0

private theorem fact133 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T - r.Y < 1 ∨ r.M + r.T < 1 - r.X := by
  normalize_fact b0 6

private theorem fact134 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T + (r.d + -r.n) < 1 ∨ r.M + 2 * r.T < r.Y - (r.M + -1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact135 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T + (r.d + -r.n) < 2 ∨ 2 * (r.M + 2 * r.T) < r.Y - (r.M + -1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact136 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T ≤ 4 + (r.X + r.T + r.n) := by
  normalize_fact b0 0

private theorem fact137 {r : Register} (b0 : Neg r 0 2) :
    r.X + (r.d + -r.n) < 2 ∨ 2 * (r.M + 2 * r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 7

private theorem fact138 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact139 {r : Register} (b0 : Pos r 3) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact140 {r : Register} (b0 : Pos r 3) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact141 {r : Register} (b0 : Pos r 3) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact142 {r : Register} (b0 : Pos r 3) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact143 {r : Register} (b0 : Pos r 3) :
    r.X + r.n < r.T ∨ 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact144 {r : Register} (b0 : Pos r 3) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact145 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact146 {r : Register} (b0 : Neg r 0 2) :
    r.X + (r.d + -r.n) < 1 ∨ r.M + 2 * r.T < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact147 {r : Register} (b0 : Pos r 3) :
    r.Y < 2 * r.T ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact148 {r : Register} (b0 : Pos r 3) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact149 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + -1) + (r.d - r.n) < 1 ∨ r.M + r.T < r.X + r.T + r.d := by
  normalize_fact b0 6

private theorem fact150 {r : Register} (b0 : Pos r 4) :
    -1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X + r.T + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact151 {r : Register} (b0 : Pos r 4) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X + r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact152 {r : Register} (b0 : Pos r 4) :
    -4 ≤ r.X + r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact153 {r : Register} (b0 : Pos r 4) :
    0 < r.X + r.T + (r.d + -r.n) ∨ r.Y - (r.M - 1) + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact154 {r : Register} (b0 : Pos r 4) :
    r.X + r.T + r.n < r.T ∨ 1 ≤ r.Y - (r.M - 1) + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact155 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y - (r.M + -1)) := by
  normalize_fact b0 0

private theorem fact156 {r : Register} (b0 : Pos r 4) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact157 {r : Register} (b0 : Pos r 4) :
    r.Y ≤ 2 * r.T + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact158 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact159 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M - 1) < 2 * r.T ∨ 1 ≤ r.X + r.T := by
  normalize_fact b0 1 5

private theorem fact160 {r : Register} (b0 : Pos r 4) :
    r.X + r.T + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact161 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact162 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ 2 * r.T + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact163 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T < r.Y ∨ r.X < 1 := by
  normalize_fact b0 5

private theorem fact164 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - r.M := by
  normalize_fact b0 1 3

private theorem fact165 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - r.M := by
  normalize_fact b0 1 4

private theorem fact166 {r : Register} (b0 : Pos r 5) :
    1 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact167 {r : Register} (b0 : Pos r 5) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact168 {r : Register} (b0 : Pos r 5) :
    r.X - r.M + r.n < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y - r.M + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact169 {r : Register} (b0 : Pos r 5) :
    r.X - r.M + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - r.M + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact170 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact171 {r : Register} (b0 : Pos r 5) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact172 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - r.M := by
  normalize_fact b0 1 1

private theorem fact173 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - r.M := by
  normalize_fact b0 1 2

private theorem fact174 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + (r.M - 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact175 {r : Register} (b0 : Pos r 6) :
    r.Y ≤ 2 * r.T + 4 + (r.M + (r.M - 1)) := by
  normalize_fact b0 1 0

private theorem fact176 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M - 1)) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + -r.T) := by
  normalize_fact b0 1 3

private theorem fact177 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M - 1)) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + -r.T) := by
  normalize_fact b0 1 4

private theorem fact178 {r : Register} (b0 : Pos r 6) :
    1 < r.X - (r.M + -r.T) + (r.d + -r.n) ∨ r.Y - (r.M + (r.M - 1)) + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact179 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -r.T) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact180 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -r.T) + r.n < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y - (r.M + (r.M - 1)) + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact181 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -r.T) + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + (r.M - 1)) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact182 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.X - (r.M + -r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact183 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T < r.X + r.T + r.n ∨ r.Y - (r.M + -1) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact184 {r : Register} (b0 : Pos r 6) :
    1 < r.Y - (r.M + (r.M - 1)) + (r.d - r.n) ∨ r.X - (r.M + -r.T) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact185 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M - 1)) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - (r.M + -r.T) := by
  normalize_fact b0 1 1

private theorem fact186 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M - 1)) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + -r.T) := by
  normalize_fact b0 1 2

private theorem fact187 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact188 {r : Register} (b0 : Pos r 7) :
    r.Y ≤ r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact189 {r : Register} (b0 : Pos r 7) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact190 {r : Register} (b0 : Pos r 7) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact191 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact192 {r : Register} (b0 : Pos r 8) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact193 {r : Register} (b0 : Pos r 8) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact194 {r : Register} (b0 : Pos r 8) :
    r.Y ≤ r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact195 {r : Register} (b0 : Pos r 8) :
    r.Y - (r.M + 1) < 4 + r.M ∨ 4 * (r.M - r.T) + r.X ≤ r.T := by
  normalize_fact b0 1 1

private theorem cell0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n10; have f6 := fact6 p; have f7 := fact7 p; have f8 := fact8 p
  have f9 := fact9 p; have f10 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact11 h; have f3 := fact12 n11
  have f4 := fact13 n40; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact14 h; have f2 := fact2 h; have f3 := fact15 h
  have f4 := fact11 h; have f5 := fact4 h; have f6 := fact16 h; have f7 := fact12 n11
  have f8 := fact17 n41; have f9 := fact18 n41; have f10 := fact19 n41; have f11 := fact20 n41
  have f12 := fact21 p; have f13 := fact22 p; have f14 := fact23 p; have f15 := fact24 p
  have f16 := fact25 p; have f17 := fact26 p; have f18 := fact27 p; have f19 := fact10 p
  have f20 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact29 n42; have f6 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact30 h
  have f4 := fact4 h; have f5 := fact12 n11; have f6 := fact31 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact11 h; have f3 := fact32 n20
  have f4 := fact33 n71; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact34 h; have f1 := fact16 h; have f2 := fact12 n11; have f3 := fact35 n43
  have f4 := fact36 n72; have f5 := fact37 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact38 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact12 n11
  have f4 := fact39 n80; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact30 h
  have f4 := fact4 h; have f5 := fact32 n20; have f6 := fact40 n81; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n73 : Neg r 7 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact30 h
  have f4 := fact4 h; have f5 := fact41 n73; have f6 := fact42 n82; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact38 h; have f1 := fact11 h; have f2 := fact12 n11; have f3 := fact43 n50
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact38 h; have f1 := fact11 h; have f2 := fact32 n20; have f3 := fact44 n51
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact11 h
  have f4 := fact3 h; have f5 := fact12 n11; have f6 := fact32 n20; have f7 := fact45 n52
  have f8 := fact46 n52; have f9 := fact47 n83; have f10 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n53 : Neg r 5 3) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact14 h; have f3 := fact11 h
  have f4 := fact3 h; have f5 := fact30 h; have f6 := fact4 h; have f7 := fact48 h
  have f8 := fact12 n11; have f9 := fact32 n20; have f10 := fact49 n53; have f11 := fact50 n53
  have f12 := fact47 n83; have f13 := fact21 p; have f14 := fact8 p; have f15 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact51 n21; have f2 := fact21 p; clear * - f0 f1 f2
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact1 h; have f2 := fact11 h; have f3 := fact12 n11
  have f4 := fact52 n22; have f5 := fact35 n43; have f6 := fact21 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact30 h
  have f4 := fact4 h; have f5 := fact40 n81; have f6 := fact21 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact30 h
  have f4 := fact4 h; have f5 := fact53 n23; have f6 := fact42 n82; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact34 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact15 h; have f5 := fact3 h; have f6 := fact30 h; have f7 := fact4 h
  have f8 := fact16 h; have f9 := fact54 h; have f10 := fact53 n23; have f11 := fact55 n51
  have f12 := fact56 n51; have f13 := fact47 n83; have f14 := fact24 p; have f15 := fact25 p
  have f16 := fact10 p; have f17 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact34 h; have f1 := fact38 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact11 h; have f5 := fact3 h; have f6 := fact16 h; have f7 := fact12 n11
  have f8 := fact57 n52; have f9 := fact45 n52; have f10 := fact46 n52; have f11 := fact47 n83
  have f12 := fact6 p; have f13 := fact21 p; have f14 := fact22 p; have f15 := fact23 p
  have f16 := fact24 p; have f17 := fact25 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact34 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact3 h; have f5 := fact30 h; have f6 := fact16 h; have f7 := fact48 h
  have f8 := fact12 n11; have f9 := fact53 n23; have f10 := fact49 n53; have f11 := fact50 n53
  have f12 := fact24 p; have f13 := fact8 p; have f14 := fact10 p; have f15 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact34 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact15 h; have f5 := fact3 h; have f6 := fact30 h; have f7 := fact4 h
  have f8 := fact16 h; have f9 := fact58 h; have f10 := fact59 n12; have f11 := fact60 n30
  have f12 := fact61 n30; have f13 := fact62 p; have f14 := fact7 p; have f15 := fact8 p
  have f16 := fact37 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact34 h; have f1 := fact38 h; have f2 := fact15 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact16 h; have f6 := fact59 n12; have f7 := fact63 n31
  have f8 := fact64 n70; have f9 := fact6 p; have f10 := fact8 p; have f11 := fact65 p
  have f12 := fact66 p; have f13 := fact9 p; have f14 := fact67 p; have f15 := fact37 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact34 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact15 h; have f5 := fact3 h; have f6 := fact30 h; have f7 := fact4 h
  have f8 := fact16 h; have f9 := fact68 h; have f10 := fact59 n12; have f11 := fact69 n32
  have f12 := fact70 n32; have f13 := fact64 n70; have f14 := fact62 p; have f15 := fact8 p
  have f16 := fact37 p; have f17 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact11 h
  have f4 := fact3 h; have f5 := fact59 n12; have f6 := fact71 n33; have f7 := fact72 n33
  have f8 := fact73 n33; have f9 := fact7 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact34 h; have f1 := fact15 h; have f2 := fact16 h; have f3 := fact59 n12
  have f4 := fact36 n72; have f5 := fact62 p; have f6 := fact8 p; have f7 := fact37 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact30 h
  have f4 := fact4 h; have f5 := fact59 n12; have f6 := fact41 n73; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact52 n22; have f6 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact30 h
  have f4 := fact4 h; have f5 := fact59 n12; have f6 := fact53 n23; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (p : Pos r 0) : False := by
  have f0 := fact34 h; have f1 := fact14 h; have f2 := fact2 h; have f3 := fact11 h
  have f4 := fact30 h; have f5 := fact4 h; have f6 := fact74 n13; have f7 := fact75 p
  have f8 := fact21 p; have f9 := fact22 p; have f10 := fact23 p; have f11 := fact24 p
  have f12 := fact10 p; have f13 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact16 h; have f1 := fact5 n10; have f2 := fact76 p; clear * - f0 f1 f2
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact11 h; have f3 := fact12 n11
  have f4 := fact43 n50; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact11 h; have f3 := fact32 n20
  have f4 := fact44 n51; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact38 h; have f1 := fact11 h; have f2 := fact32 n20; have f3 := fact33 n71
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact38 h; have f1 := fact11 h; have f2 := fact12 n11; have f3 := fact13 n40
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) : False := by
  have f0 := fact38 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact32 n20
  have f4 := fact17 n41; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact14 h; have f3 := fact11 h
  have f4 := fact3 h; have f5 := fact30 h; have f6 := fact4 h; have f7 := fact77 h
  have f8 := fact12 n11; have f9 := fact32 n20; have f10 := fact78 n42; have f11 := fact79 n42
  have f12 := fact36 n72; have f13 := fact80 p; have f14 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact11 h
  have f4 := fact3 h; have f5 := fact12 n11; have f6 := fact82 n43; have f7 := fact83 n43
  have f8 := fact36 n72; have f9 := fact76 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact11 h; have f2 := fact30 h; have f3 := fact12 n11
  have f4 := fact32 n20; have f5 := fact57 n52; have f6 := fact47 n83; have f7 := fact84 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact85 n53; have f6 := fact81 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (p : Pos r 9) : False := by
  have f0 := fact34 h; have f1 := fact2 h; have f2 := fact15 h; have f3 := fact4 h
  have f4 := fact16 h; have f5 := fact12 n11; have f6 := fact51 n21; have f7 := fact86 p
  have f8 := fact87 p; have f9 := fact88 p; have f10 := fact81 p; have f11 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact11 h; have f2 := fact4 h; have f3 := fact12 n11
  have f4 := fact52 n22; have f5 := fact80 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n60 : Neg r 6 0) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact34 h; have f1 := fact38 h; have f2 := fact15 h; have f3 := fact11 h
  have f4 := fact16 h; have f5 := fact12 n11; have f6 := fact53 n23; have f7 := fact90 n60
  have f8 := fact91 n81; have f9 := fact81 p; have f10 := fact92 p; have f11 := fact89 p
  have f12 := fact93 p; have f13 := fact84 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact34 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact3 h; have f5 := fact30 h; have f6 := fact16 h; have f7 := fact94 h
  have f8 := fact53 n23; have f9 := fact95 n61; have f10 := fact96 n61; have f11 := fact97 p
  have f12 := fact88 p; have f13 := fact81 p; have f14 := fact84 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n62 : Neg r 6 2) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact98 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact53 n23; have f6 := fact99 n62; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n63 : Neg r 6 3) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact34 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact3 h; have f5 := fact30 h; have f6 := fact16 h; have f7 := fact100 h
  have f8 := fact53 n23; have f9 := fact101 n63; have f10 := fact102 n63; have f11 := fact91 n81
  have f12 := fact97 p; have f13 := fact103 p; have f14 := fact81 p; have f15 := fact84 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact34 h; have f1 := fact15 h; have f2 := fact16 h; have f3 := fact53 n23
  have f4 := fact47 n83; have f5 := fact97 p; have f6 := fact81 p; have f7 := fact84 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n70 : Neg r 7 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact30 h
  have f4 := fact4 h; have f5 := fact31 n70; have f6 := fact76 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact104 h; have f1 := fact34 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact15 h; have f6 := fact3 h; have f7 := fact30 h
  have f8 := fact4 h; have f9 := fact105 h; have f10 := fact16 h; have f11 := fact106 h
  have f12 := fact59 n12; have f13 := fact107 n40; have f14 := fact108 n40; have f15 := fact36 n72
  have f16 := fact109 p; have f17 := fact110 p; have f18 := fact103 p; have f19 := fact80 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact34 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact15 h
  have f4 := fact3 h; have f5 := fact30 h; have f6 := fact16 h; have f7 := fact77 h
  have f8 := fact59 n12; have f9 := fact32 n20; have f10 := fact78 n42; have f11 := fact79 n42
  have f12 := fact109 p; have f13 := fact103 p; have f14 := fact80 p; have f15 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact11 h
  have f4 := fact3 h; have f5 := fact35 n43; have f6 := fact82 n43; have f7 := fact83 n43
  have f8 := fact36 n72; have f9 := fact110 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact30 h
  have f4 := fact4 h; have f5 := fact59 n12; have f6 := fact51 n21; have f7 := fact88 p
  have f8 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact2 h; have f2 := fact15 h; have f3 := fact11 h
  have f4 := fact4 h; have f5 := fact16 h; have f6 := fact59 n12; have f7 := fact52 n22
  have f8 := fact109 p; have f9 := fact103 p; have f10 := fact80 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact74 n13; have f6 := fact81 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact104 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact30 h
  have f4 := fact4 h; have f5 := fact105 h; have f6 := fact111 h; have f7 := fact112 n00
  have f8 := fact113 n00; have f9 := fact114 p; have f10 := fact115 p; have f11 := fact116 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact117 n01; have f6 := fact118 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact119 n02; have f6 := fact115 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact104 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact30 h; have f6 := fact4 h; have f7 := fact105 h
  have f8 := fact111 h; have f9 := fact120 h; have f10 := fact121 n03; have f11 := fact122 n03
  have f12 := fact114 p; have f13 := fact115 p; have f14 := fact116 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact123 n00; have f6 := fact124 p; have f7 := fact125 p; have f8 := fact126 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n90 : Neg r 9 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact117 n01; have f6 := fact127 n90; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact104 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact15 h
  have f4 := fact30 h; have f5 := fact4 h; have f6 := fact105 h; have f7 := fact128 h
  have f8 := fact129 h; have f9 := fact130 n91; have f10 := fact131 n91; have f11 := fact124 p
  have f12 := fact132 p; have f13 := fact125 p; have f14 := fact126 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact104 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact30 h
  have f4 := fact4 h; have f5 := fact105 h; have f6 := fact129 h; have f7 := fact133 n01
  have f8 := fact134 n92; have f9 := fact135 n92; have f10 := fact124 p; have f11 := fact132 p
  have f12 := fact125 p; have f13 := fact126 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact136 n93; have f6 := fact126 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact127 n90; have f6 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact104 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact15 h
  have f4 := fact30 h; have f5 := fact4 h; have f6 := fact105 h; have f7 := fact128 h
  have f8 := fact129 h; have f9 := fact119 n02; have f10 := fact137 n02; have f11 := fact130 n91
  have f12 := fact131 n91; have f13 := fact132 p; have f14 := fact125 p; have f15 := fact126 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact104 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact30 h; have f6 := fact4 h; have f7 := fact105 h
  have f8 := fact129 h; have f9 := fact119 n02; have f10 := fact134 n92; have f11 := fact135 n92
  have f12 := fact132 p; have f13 := fact125 p; have f14 := fact126 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (n93 : Neg r 9 3) : False := by
  have f0 := fact0 h; have f1 := fact15 h; have f2 := fact98 h; have f3 := fact3 h
  have f4 := fact16 h; have f5 := fact119 n02; have f6 := fact136 n93
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact138 n03; have f6 := fact126 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact34 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact14 h
  have f4 := fact2 h; have f5 := fact15 h; have f6 := fact11 h; have f7 := fact3 h
  have f8 := fact30 h; have f9 := fact4 h; have f10 := fact123 n00; have f11 := fact112 n00
  have f12 := fact139 p; have f13 := fact140 p; have f14 := fact141 p; have f15 := fact142 p
  have f16 := fact143 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact98 h; have f3 := fact3 h
  have f4 := fact30 h; have f5 := fact4 h; have f6 := fact117 n01; have f7 := fact144 p
  have f8 := fact145 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact14 h
  have f4 := fact2 h; have f5 := fact11 h; have f6 := fact3 h; have f7 := fact30 h
  have f8 := fact4 h; have f9 := fact119 n02; have f10 := fact146 n02; have f11 := fact139 p
  have f12 := fact147 p; have f13 := fact141 p; have f14 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact98 h; have f3 := fact3 h
  have f4 := fact30 h; have f5 := fact4 h; have f6 := fact138 n03; have f7 := fact144 p
  have f8 := fact145 p; have f9 := fact148 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact34 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact14 h
  have f4 := fact2 h; have f5 := fact15 h; have f6 := fact11 h; have f7 := fact3 h
  have f8 := fact30 h; have f9 := fact4 h; have f10 := fact127 n90; have f11 := fact149 n90
  have f12 := fact150 p; have f13 := fact151 p; have f14 := fact152 p; have f15 := fact153 p
  have f16 := fact154 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact98 h; have f3 := fact3 h
  have f4 := fact30 h; have f5 := fact4 h; have f6 := fact155 n91; have f7 := fact156 p
  have f8 := fact157 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact38 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact14 h
  have f4 := fact2 h; have f5 := fact11 h; have f6 := fact3 h; have f7 := fact30 h
  have f8 := fact4 h; have f9 := fact158 n92; have f10 := fact134 n92; have f11 := fact150 p
  have f12 := fact159 p; have f13 := fact152 p; have f14 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact98 h; have f3 := fact3 h
  have f4 := fact30 h; have f5 := fact4 h; have f6 := fact136 n93; have f7 := fact156 p
  have f8 := fact157 p; have f9 := fact160 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact98 h; have f3 := fact3 h
  have f4 := fact30 h; have f5 := fact4 h; have f6 := fact123 n00; have f7 := fact161 p
  have f8 := fact162 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact14 h; have f3 := fact2 h
  have f4 := fact11 h; have f5 := fact3 h; have f6 := fact30 h; have f7 := fact4 h
  have f8 := fact117 n01; have f9 := fact163 n01; have f10 := fact164 p; have f11 := fact165 p
  have f12 := fact166 p; have f13 := fact167 p; have f14 := fact168 p; have f15 := fact169 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact98 h; have f3 := fact3 h
  have f4 := fact30 h; have f5 := fact4 h; have f6 := fact119 n02; have f7 := fact161 p
  have f8 := fact162 p; have f9 := fact170 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact38 h; have f1 := fact1 h; have f2 := fact14 h; have f3 := fact2 h
  have f4 := fact11 h; have f5 := fact98 h; have f6 := fact3 h; have f7 := fact30 h
  have f8 := fact4 h; have f9 := fact138 n03; have f10 := fact121 n03; have f11 := fact171 p
  have f12 := fact162 p; have f13 := fact172 p; have f14 := fact173 p; have f15 := fact164 p
  have f16 := fact167 p; have f17 := fact169 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact98 h; have f3 := fact3 h
  have f4 := fact30 h; have f5 := fact4 h; have f6 := fact127 n90; have f7 := fact174 p
  have f8 := fact175 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact14 h; have f3 := fact2 h
  have f4 := fact11 h; have f5 := fact3 h; have f6 := fact30 h; have f7 := fact4 h
  have f8 := fact155 n91; have f9 := fact130 n91; have f10 := fact176 p; have f11 := fact177 p
  have f12 := fact178 p; have f13 := fact179 p; have f14 := fact180 p; have f15 := fact181 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact98 h; have f3 := fact3 h
  have f4 := fact30 h; have f5 := fact4 h; have f6 := fact158 n92; have f7 := fact174 p
  have f8 := fact175 p; have f9 := fact182 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact38 h; have f1 := fact1 h; have f2 := fact14 h; have f3 := fact2 h
  have f4 := fact11 h; have f5 := fact98 h; have f6 := fact3 h; have f7 := fact30 h
  have f8 := fact4 h; have f9 := fact136 n93; have f10 := fact183 n93; have f11 := fact184 p
  have f12 := fact175 p; have f13 := fact185 p; have f14 := fact186 p; have f15 := fact176 p
  have f16 := fact179 p; have f17 := fact181 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact123 n00; have f6 := fact187 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (n90 : Neg r 9 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact146 n02; have f6 := fact149 n90; have f7 := fact188 p; have f8 := fact189 p
  have f9 := fact190 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact138 n03; have f6 := fact190 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact155 n91; have f6 := fact188 p; have f7 := fact189 p; have f8 := fact190 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact158 n92; have f6 := fact189 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact136 n93; have f6 := fact190 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact123 n00; have f6 := fact191 p; have f7 := fact192 p; have f8 := fact193 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact155 n91; have f6 := fact194 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact158 n92; have f6 := fact192 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n93 : Neg r 9 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact117 n01; have f6 := fact163 n01; have f7 := fact136 n93; have f8 := fact183 n93
  have f9 := fact191 p; have f10 := fact194 p; have f11 := fact195 p; have f12 := fact192 p
  have f13 := fact193 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact119 n02; have f6 := fact192 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact138 n03; have f6 := fact193 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n83 : Neg r 8 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell10 h n11 n50
  · exact cell11 h n20 n51
  · exact cell12 h n11 n20 n52 n83 p
  · exact cell13 h n11 n20 n53 n83 p

private theorem cover1 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n73 : Neg r 7 3) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell7 h n11 n80
  · exact cell8 h n20 n81
  · exact cell9 h n73 n82
  · exact cover0 h n11 n20 n83 o5 p

private theorem cover2 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell4 h n11 n70
  · exact cell5 h n20 n71
  · exact cell6 h n11 n43 n72 p
  · exact cover1 h n11 n20 n73 o5 o8 p

private theorem cover3 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n83 : Neg r 8 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell10 h n11 n50
  · exact cell18 h n23 n51 n83 p
  · exact cell19 h n11 n52 n83 p
  · exact cell20 h n11 n23 n53 p

private theorem cover4 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell7 h n11 n80
  · exact cell16 h n81 p
  · exact cell17 h n23 n82
  · exact cover3 h n11 n23 n83 o5 p

private theorem cover5 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (o2 : Outside r 2) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover2 h n11 n20 n43 o5 o7 o8 p
  · exact cell14 h n21 p
  · exact cell15 h n11 n22 n43 p
  · exact cover4 h n11 n23 o5 o8 p

private theorem cover6 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell1 h n11 n40
  · exact cell2 h n11 n41 p
  · exact cell3 h n42 p
  · exact cover5 h n11 n43 o2 o5 o7 o8 p

private theorem cover7 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n70 : Neg r 7 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell21 h n12 n30 p
  · exact cell22 h n12 n31 n70 p
  · exact cell23 h n12 n32 n70 p
  · exact cell24 h n12 n33 p

private theorem cover8 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover7 h n12 n70 o3 p
  · exact cell5 h n20 n71
  · exact cell25 h n12 n72 p
  · exact cell26 h n12 n73

private theorem cover9 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (o2 : Outside r 2) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover8 h n12 n20 o3 o7 p
  · exact cell14 h n21 p
  · exact cell27 h n22 p
  · exact cell28 h n12 n23

private theorem cover10 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell0 h n10 p
  · exact cover6 h n11 o2 o4 o5 o7 o8 p
  · exact cover9 h n12 o2 o3 o7 p
  · exact cell29 h n13 p

private theorem cover11 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n72 : Neg r 7 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell34 h n11 n40
  · exact cell35 h n20 n41
  · exact cell36 h n11 n20 n42 n72 p
  · exact cell37 h n11 n43 n72 p

private theorem cover12 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n82 : Neg r 8 2) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell4 h n11 n70
  · exact cell33 h n20 n71
  · exact cover11 h n11 n20 n72 o4 p
  · exact cell9 h n73 n82

private theorem cover13 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (o4 : Outside r 4) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell7 h n11 n80
  · exact cell8 h n20 n81
  · exact cover12 h n11 n20 n82 o4 o7 p
  · exact cell38 h n11 n20 n52 n83 p

private theorem cover14 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell31 h n11 n50
  · exact cell32 h n20 n51
  · exact cover13 h n11 n20 n52 o4 o7 o8 p
  · exact cell39 h n53 p

private theorem cover15 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell42 h n11 n23 n60 n81 p
  · exact cell43 h n23 n61 p
  · exact cell44 h n23 n62
  · exact cell45 h n23 n63 n81 p

private theorem cover16 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell7 h n11 n80
  · exact cover15 h n11 n23 n81 o6 p
  · exact cell17 h n23 n82
  · exact cell46 h n23 n83 p

private theorem cover17 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover14 h n11 n20 o4 o5 o7 o8 p
  · exact cell40 h n11 n21 p
  · exact cell41 h n11 n22 p
  · exact cover16 h n11 n23 o6 o8 p

private theorem cover18 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n72 : Neg r 7 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell48 h n12 n40 n72 p
  · exact cell35 h n20 n41
  · exact cell49 h n12 n20 n42 p
  · exact cell50 h n43 n72 p

private theorem cover19 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell47 h n70 p
  · exact cell5 h n20 n71
  · exact cover18 h n12 n20 n72 o4 p
  · exact cell26 h n12 n73

private theorem cover20 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (o2 : Outside r 2) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover19 h n12 n20 o4 o7 p
  · exact cell51 h n12 n21 p
  · exact cell52 h n12 n22 p
  · exact cell28 h n12 n23

private theorem cover21 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell30 h n10 p
  · exact cover17 h n11 o2 o4 o5 o6 o7 o8 p
  · exact cover20 h n12 o2 o4 o7 p
  · exact cell53 h n13 p

private theorem cover22 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell54 h n00 p
  · exact cell55 h n01 p
  · exact cell56 h n02 p
  · exact cell57 h n03 p

private theorem cover23 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell59 h n01 n90
  · exact cell60 h n91 p
  · exact cell61 h n01 n92 p
  · exact cell62 h n93 p

private theorem cover24 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell63 h n90 p
  · exact cell64 h n02 n91 p
  · exact cell65 h n02 n92 p
  · exact cell66 h n02 n93

private theorem cover25 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell58 h n00 p
  · exact cover23 h n01 o9 p
  · exact cover24 h n02 o9 p
  · exact cell67 h n03 p

private theorem cover26 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell68 h n00 p
  · exact cell69 h n01 p
  · exact cell70 h n02 p
  · exact cell71 h n03 p

private theorem cover27 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell72 h n90 p
  · exact cell73 h n91 p
  · exact cell74 h n92 p
  · exact cell75 h n93 p

private theorem cover28 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell76 h n00 p
  · exact cell77 h n01 p
  · exact cell78 h n02 p
  · exact cell79 h n03 p

private theorem cover29 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell80 h n90 p
  · exact cell81 h n91 p
  · exact cell82 h n92 p
  · exact cell83 h n93 p

private theorem cover30 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell84 h n00 p
  · exact cell59 h n01 n90
  · exact cell85 h n02 n90 p
  · exact cell86 h n03 p

private theorem cover31 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 7) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cover30 h n90 o0 p
  · exact cell87 h n91 p
  · exact cell88 h n92 p
  · exact cell89 h n93 p

private theorem cover32 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell59 h n01 n90
  · exact cell91 h n91 p
  · exact cell92 h n92 p
  · exact cell93 h n01 n93 p

private theorem cover33 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell90 h n00 p
  · exact cover32 h n01 o9 p
  · exact cell94 h n02 p
  · exact cell95 h n03 p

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
    (Piece r 1).contains r true 0 ∨ (Piece r 2).contains r true 0 ∨ (Piece r 3).contains r true 0 ∨ (Piece r 4).contains r true 0 ∨ (Piece r 5).contains r true 0 ∨ (Piece r 6).contains r true 0 ∨ (Piece r 7).contains r true 0 ∨ (Piece r 8).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r true 0 (valid h.regular 0) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover10 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r true 0 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover22 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r true 0 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover25 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r true 0 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover26 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r true 0 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r true 0 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover28 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r true 0 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover29 h (outside 9 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r true 0 (valid h.regular 7) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover31 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r true 0 (valid h.regular 8) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover33 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r true 0) :
    (Piece r 1).contains r true 0 ∨ (Piece r 2).contains r true 0 ∨ (Piece r 3).contains r true 0 ∨ (Piece r 4).contains r true 0 ∨ (Piece r 5).contains r true 0 ∨ (Piece r 6).contains r true 0 ∨ (Piece r 7).contains r true 0 ∨ (Piece r 8).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r true 0 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover21 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 0) (multiple : r.M ∣ r.S) (scaleRun : r.S=r.M)
    (lattice : ∀ i : Fin 10, (mixed r false 1 true i.val).lattice r 1 true 0) :
    ((mixed r false 1 true 0).contains r true 0 ∨ (mixed r false 1 true 9).contains r true 0) ↔ ∃ i : Fin 8, (mixed r false 1 true (i.val+1)).contains r true 0 := by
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

end FLatticePaper.Tiles.MixedRegisterEvenTwoReverseLowOdd
