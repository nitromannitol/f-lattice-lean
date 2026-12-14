import FLatticePaper.Tiles.CorrectedMixedDiagram
import Mathlib.Tactic.ClearExcept

/-! The odd mixed alternate diagram, with prefix letter 2, previous sign -1,
sector 0, and odd physical parity. -/

namespace FLatticePaper.Tiles.MixedRegisterOddTwoDirectLowOdd

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram CorrectedMixedDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := mixed r false (-1) false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r true 0 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r true 0 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r false 0
  multiple : r.M ∣ r.S
  scaleRun : r.S=r.M
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r (-1) true 0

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
    r.X + r.n ≤ r.M + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact14 {r : Register} (b0 : Neg r 1 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact15 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact16 {r : Register} (b0 : Hyp r) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact17 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact18 {r : Register} (b0 : Neg r 1 3) :
    r.T < r.X - r.M + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact19 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact20 {r : Register} (b0 : Pos r 0) :
    r.X + r.n < 4 + (r.M + r.T) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(4 * (r.M + 2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact21 {r : Register} (b0 : Pos r 0) :
    r.X + r.n < 1 + (r.M + r.T) ∨ r.Y + (-r.d + -r.n) + 1 + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact22 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y := by
  normalize_fact b0 0

private theorem fact23 {r : Register} (b0 : Neg r 3 2) :
    r.X + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Pos r 0) :
    -1 < r.X + (r.d + -r.n) ∨ -(2 * r.d) + -r.Y + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact25 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact26 {r : Register} (b0 : Neg r 1 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.X := by
  normalize_fact b0 5

private theorem fact27 {r : Register} (b0 : Neg r 3 3) :
    r.M < r.X + r.n := by
  normalize_fact b0 0

private theorem fact28 {r : Register} (b0 : Neg r 5 0) :
    r.Y - (-1 + 2 * r.T) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Neg r 5 1) :
    r.M < r.Y - (-1 + 2 * r.T) := by
  normalize_fact b0 0

private theorem fact30 {r : Register} (b0 : Hyp r) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact31 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact32 {r : Register} (b0 : Neg r 5 2) :
    r.X - (r.T + -1) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact33 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact34 {r : Register} (b0 : Neg r 5 3) :
    r.M < r.X - (r.T + -1) + r.n := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Pos r 0) :
    r.X + r.n < 2 + (r.M + r.T) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * (r.M + 2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact36 {r : Register} (b0 : Pos r 0) :
    r.X + r.n < r.M + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact37 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact38 {r : Register} (b0 : Neg r 1 3) :
    r.T - (r.X - r.M + r.n) < 1 ∨ 2 * r.T < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact39 {r : Register} (b0 : Neg r 1 3) :
    r.T ≤ 4 + (r.X - r.M + r.n) := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (r.M + 1) := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Pos r 0) :
    r.Y ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact42 {r : Register} (b0 : Neg r 4 2) :
    r.X + r.T + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact43 {r : Register} (b0 : Neg r 4 3) :
    r.M < r.X + r.T + r.n := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact45 {r : Register} (b0 : Neg r 1 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    r.Y < r.M + 2 * r.T ∨ r.X + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact47 {r : Register} (b0 : Pos r 0) :
    r.Y < 4 + (r.M + 2 * r.T) ∨ r.X + 1 ≤ -(4 * (r.M + r.T)) := by
  normalize_fact b0 1 1

private theorem fact48 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact49 {r : Register} (b0 : Pos r 0) :
    r.Y < 3 + (r.M + 2 * r.T) ∨ r.X + 1 ≤ -(3 * (r.M + r.T)) := by
  normalize_fact b0 1 2

private theorem fact50 {r : Register} (b0 : Pos r 0) :
    r.Y < 2 + (r.M + 2 * r.T) ∨ r.X + 1 ≤ -(2 * (r.M + r.T)) := by
  normalize_fact b0 1 3

private theorem fact51 {r : Register} (b0 : Pos r 0) :
    r.Y < 1 + (r.M + 2 * r.T) ∨ r.X + 1 + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact52 {r : Register} (b0 : Pos r 0) :
    r.X + r.n < 3 + (r.M + r.T) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(3 * (r.M + 2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact53 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact54 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (-1 + 2 * r.T + (r.M + 1)) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact56 {r : Register} (b0 : Neg r 6 1) :
    r.M < r.Y - (-1 + 2 * r.T + (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact57 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T < r.Y - (r.M + r.M + 1) ∨ 0 < r.X + r.T + 1 := by
  normalize_fact b0 5

private theorem fact58 {r : Register} (b0 : Pos r 9) :
    r.Y ≤ r.M + 2 * r.T + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact59 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 4 + (r.M + 2 * r.T) ∨ r.X + r.T + 1 ≤ -(4 * (r.M + r.T)) := by
  normalize_fact b0 1 1

private theorem fact60 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 3 + (r.M + 2 * r.T) ∨ r.X + r.T + 1 ≤ -(3 * (r.M + r.T)) := by
  normalize_fact b0 1 2

private theorem fact61 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 2 + (r.M + 2 * r.T) ∨ r.X + r.T + 1 ≤ -(2 * (r.M + r.T)) := by
  normalize_fact b0 1 3

private theorem fact62 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 1 + (r.M + 2 * r.T) ∨ r.X + r.T + 1 + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact63 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < r.M + 2 * r.T ∨ r.X + r.T + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact64 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.X + r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact65 {r : Register} (b0 : Neg r 2 2) :
    r.X + r.T + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M + r.M + 1 - r.Y + 2 * r.T := by
  normalize_fact b0 4

private theorem fact66 {r : Register} (b0 : Pos r 9) :
    -2 < r.X + r.T + (r.d + -r.n) ∨ r.M + 1 - r.Y + 2 * (r.M + 2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact67 {r : Register} (b0 : Neg r 2 3) :
    r.T ≤ 4 + (r.X + r.T + r.n) := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact69 {r : Register} (b0 : Neg r 6 2) :
    r.X + 1 + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Pos r 9) :
    -1 < r.X + r.T + (r.d + -r.n) ∨ -(2 * r.d) + (r.M + 1 - r.Y) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact71 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T - (r.Y - (r.M + r.M + 1)) < 1 ∨ r.T < r.X + r.T + 1 := by
  normalize_fact b0 6

private theorem fact72 {r : Register} (b0 : Neg r 2 2) :
    r.X + r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + r.M + 1 - r.Y := by
  normalize_fact b0 5

private theorem fact73 {r : Register} (b0 : Pos r 9) :
    -3 < r.X + r.T + (r.d + -r.n) ∨ r.M + 1 - r.Y + 3 * (r.M + 2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact74 {r : Register} (b0 : Neg r 2 2) :
    r.X + r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : Neg r 6 3) :
    r.M < r.X + 1 + r.n := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n < r.M + r.T ∨ r.Y - (r.M + 1) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact77 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact78 {r : Register} (b0 : Pos r 9) :
    -4 < r.X + r.T + (r.d + -r.n) ∨ r.M + 1 - r.Y + 4 * (r.M + 2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 1

private theorem fact79 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n ≤ r.M + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact80 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M + 1) + (r.d - r.n) ∨ -r.d + (-r.T + -r.X) + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact81 {r : Register} (b0 : Neg r 2 3) :
    r.T - (r.X + r.T + r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + r.M + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact82 {r : Register} (b0 : Pos r 9) :
    -2 < r.Y - (r.M + 1) + (r.d - r.n) ∨ -r.T + -r.X + 2 * (r.M + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact83 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n < 1 + (r.M + r.T) ∨ r.Y - (r.M + 1) + (-r.d + -r.n) + 1 + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact84 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact85 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < -1 ∨ -r.T + -r.M + r.X < -r.d := by
  normalize_fact b0 4

private theorem fact87 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.X < -r.d := by
  normalize_fact b0 5

private theorem fact88 {r : Register} (b0 : Pos r 1) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact89 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact90 {r : Register} (b0 : Pos r 1) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ 2 * r.T ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact91 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact92 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact93 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact94 {r : Register} (b0 : Pos r 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact95 {r : Register} (b0 : Neg r 0 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact96 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact97 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T < r.X + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact99 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - (r.X + r.n) < 1 ∨ r.M + 2 * r.T < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact100 {r : Register} (b0 : Pos r 1) :
    r.Y < 4 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact101 {r : Register} (b0 : Pos r 1) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact102 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + r.n < 1 + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact103 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + r.n < r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact104 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact105 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.Y - (r.M + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact106 {r : Register} (b0 : Pos r 2) :
    r.Y ≤ 2 * r.T + 4 + (r.M + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact107 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y - (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact108 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T < r.Y - (r.M + 1) ∨ 0 < r.X + r.T + 1 := by
  normalize_fact b0 5

private theorem fact109 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T - (r.Y - (r.M + 1)) < 1 ∨ r.M + r.T < r.X + r.T + 1 := by
  normalize_fact b0 6

private theorem fact110 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 1 + 2 * r.T ∨ r.X + r.T + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact111 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 2 * r.T ∨ r.X + r.T + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact112 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.X + r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact113 {r : Register} (b0 : Pos r 2) :
    -3 < r.X + r.T + (r.d + -r.n) ∨ r.M + r.M + 1 - r.Y + 3 * (2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact114 {r : Register} (b0 : Pos r 2) :
    -2 < r.X + r.T + (r.d + -r.n) ∨ r.M + r.M + 1 - r.Y + 2 * (2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact115 {r : Register} (b0 : Pos r 2) :
    r.X + r.T + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact116 {r : Register} (b0 : Pos r 2) :
    r.X + r.T + r.n < 4 + r.T ∨ r.Y - (r.M + r.M + 1) + (-r.d + -r.n) + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact117 {r : Register} (b0 : Pos r 2) :
    r.X + r.T + r.n < 3 + r.T ∨ r.Y - (r.M + r.M + 1) + (-r.d + -r.n) + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact118 {r : Register} (b0 : Pos r 2) :
    r.X + r.T + r.n < 2 + r.T ∨ r.Y - (r.M + r.M + 1) + (-r.d + -r.n) + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact119 {r : Register} (b0 : Pos r 2) :
    r.X + r.T + r.n < 1 + r.T ∨ r.Y - (r.M + r.M + 1) + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact120 {r : Register} (b0 : Pos r 2) :
    r.X + r.T + r.n < r.T ∨ r.Y - (r.M + r.M + 1) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact121 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact122 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T + (r.d + -r.n) < -1 ∨ 2 * r.d + (-(2 * r.T) + -r.M) < r.M + 1 - r.Y := by
  normalize_fact b0 4

private theorem fact123 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + 1 - r.Y := by
  normalize_fact b0 5

private theorem fact124 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y - (r.M + r.M + 1) + (r.d - r.n) ∨ -r.X ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact125 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 3 + 2 * r.T ∨ r.X + r.T + 1 ≤ -(3 * r.T) := by
  normalize_fact b0 1 2

private theorem fact126 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 2 + 2 * r.T ∨ r.X + r.T + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact127 {r : Register} (b0 : Pos r 2) :
    -1 < r.X + r.T + (r.d + -r.n) ∨ r.M + r.M + 1 - r.Y + 2 * r.T ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact128 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T ≤ 4 + (r.X + r.T + r.n) := by
  normalize_fact b0 0

private theorem fact129 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact130 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact131 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact132 {r : Register} (b0 : Neg r 0 2) :
    r.X + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact133 {r : Register} (b0 : Pos r 3) :
    r.X + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact134 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 0 ∨ r.d + r.X < -r.T := by
  normalize_fact b0 5

private theorem fact135 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact136 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.X + r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact137 {r : Register} (b0 : Pos r 4) :
    r.Y ≤ r.M + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact138 {r : Register} (b0 : Pos r 4) :
    r.X + r.T + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact139 {r : Register} (b0 : Pos r 5) :
    0 ≤ r.Y - (-1 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact140 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T - r.Y < 1 ∨ r.M + r.T < r.X + 1 := by
  normalize_fact b0 6

private theorem fact141 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ r.M + (-1 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact142 {r : Register} (b0 : Pos r 5) :
    r.X - (r.T + -1) + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact143 {r : Register} (b0 : Pos r 5) :
    0 ≤ r.X - (r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact144 {r : Register} (b0 : Pos r 6) :
    0 ≤ r.Y - (-1 + 2 * r.T + (r.M + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact145 {r : Register} (b0 : Pos r 6) :
    r.Y ≤ r.M + (-1 + 2 * r.T + (r.M + 1)) := by
  normalize_fact b0 1 0

private theorem fact146 {r : Register} (b0 : Pos r 6) :
    r.X + 1 + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact147 {r : Register} (b0 : Pos r 6) :
    0 ≤ r.X + 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact148 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T - (r.X + r.T + r.n) < 1 ∨ r.M + 2 * r.T < r.Y - (r.M + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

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
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact16 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact18 n13
  have f8 := fact6 n30; have f9 := fact7 n40; have f10 := fact8 p; have f11 := fact9 p
  have f12 := fact10 p; have f13 := fact11 p; have f14 := fact19 p; have f15 := fact13 p
  have f16 := fact20 p; have f17 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact17 h; have f3 := fact22 n31
  have f4 := fact7 n40; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact23 n32; have f6 := fact7 n40; have f7 := fact24 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 n10; have f7 := fact26 n10
  have f8 := fact27 n33; have f9 := fact7 n40; have f10 := fact8 p; have f11 := fact9 p
  have f12 := fact10 p; have f13 := fact11 p; have f14 := fact12 p; have f15 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact17 h; have f3 := fact14 n11
  have f4 := fact28 n50; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact7 n40; have f6 := fact29 n51; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact30 h; have f1 := fact17 h; have f2 := fact31 h; have f3 := fact14 n11
  have f4 := fact27 n33; have f5 := fact7 n40; have f6 := fact32 n52; have f7 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact30 h; have f1 := fact33 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact14 n11
  have f8 := fact27 n33; have f9 := fact7 n40; have f10 := fact34 n53; have f11 := fact35 p
  have f12 := fact21 p; have f13 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact30 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact16 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact15 n12
  have f8 := fact37 n12; have f9 := fact27 n33; have f10 := fact7 n40; have f11 := fact8 p
  have f12 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact16 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact18 n13
  have f8 := fact38 n13; have f9 := fact7 n40; have f10 := fact28 n50; have f11 := fact8 p
  have f12 := fact9 p; have f13 := fact10 p; have f14 := fact11 p; have f15 := fact13 p
  have f16 := fact21 p; have f17 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact30 h; have f1 := fact17 h; have f2 := fact31 h; have f3 := fact39 n13
  have f4 := fact27 n33; have f5 := fact7 n40; have f6 := fact32 n52; have f7 := fact8 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact18 n13; have f6 := fact27 n33; have f7 := fact7 n40; have f8 := fact34 n53
  have f9 := fact8 p; have f10 := fact9 p; have f11 := fact10 p; have f12 := fact11 p
  have f13 := fact13 p; have f14 := fact35 p; have f15 := fact21 p; have f16 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact40 n41; have f6 := fact41 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact42 n42; have f6 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact5 n10; have f6 := fact6 n30; have f7 := fact43 n43
  have f8 := fact11 p; have f9 := fact12 p; have f10 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact25 h; have f1 := fact44 h; have f2 := fact45 n10; have f3 := fact22 n31
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact23 n32; have f6 := fact43 n43; have f7 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact31 h; have f5 := fact4 h; have f6 := fact5 n10; have f7 := fact26 n10
  have f8 := fact27 n33; have f9 := fact43 n43; have f10 := fact11 p; have f11 := fact12 p
  have f12 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact30 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact15 n12; have f5 := fact6 n30; have f6 := fact43 n43; have f7 := fact12 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact22 n31; have f6 := fact28 n50; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n43 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact15 n12; have f6 := fact23 n32; have f7 := fact43 n43
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact30 h; have f1 := fact0 h; have f2 := fact16 h; have f3 := fact17 h
  have f4 := fact3 h; have f5 := fact31 h; have f6 := fact4 h; have f7 := fact15 n12
  have f8 := fact37 n12; have f9 := fact27 n33; have f10 := fact43 n43; have f11 := fact9 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n43 : Neg r 4 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact2 h; have f3 := fact17 h
  have f4 := fact3 h; have f5 := fact31 h; have f6 := fact4 h; have f7 := fact18 n13
  have f8 := fact38 n13; have f9 := fact43 n43; have f10 := fact28 n50; have f11 := fact11 p
  have f12 := fact19 p; have f13 := fact13 p; have f14 := fact20 p; have f15 := fact21 p
  have f16 := fact36 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact43 n43; have f6 := fact29 n51; have f7 := fact46 p
  have f8 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n52 : Neg r 5 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact43 n43; have f6 := fact32 n52; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact31 h; have f5 := fact4 h; have f6 := fact5 n10; have f7 := fact43 n43
  have f8 := fact34 n53; have f9 := fact11 p; have f10 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact30 h; have f1 := fact33 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact14 n11
  have f8 := fact43 n43; have f9 := fact34 n53; have f10 := fact41 p; have f11 := fact47 p
  have f12 := fact21 p; have f13 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n43 : Neg r 4 3) (n53 : Neg r 5 3) : False := by
  have f0 := fact30 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact15 n12
  have f4 := fact43 n43; have f5 := fact34 n53; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact48 h; have f6 := fact18 n13; have f7 := fact43 n43
  have f8 := fact34 n53; have f9 := fact11 p; have f10 := fact49 p; have f11 := fact50 p
  have f12 := fact51 p; have f13 := fact46 p; have f14 := fact19 p; have f15 := fact13 p
  have f16 := fact20 p; have f17 := fact52 p; have f18 := fact35 p; have f19 := fact21 p
  have f20 := fact36 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact44 h; have f1 := fact6 n30; have f2 := fact53 p; clear * - f0 f1 f2
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n51 : Neg r 5 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact17 h; have f3 := fact29 n51
  have f4 := fact54 n60; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n61 : Neg r 6 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact55 n20; have f6 := fact56 n61; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact57 n21; have f6 := fact29 n51; have f7 := fact56 n61; have f8 := fact58 p
  have f9 := fact59 p; have f10 := fact60 p; have f11 := fact61 p; have f12 := fact62 p
  have f13 := fact63 p; have f14 := fact64 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact16 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact65 n22
  have f8 := fact22 n31; have f9 := fact29 n51; have f10 := fact56 n61; have f11 := fact58 p
  have f12 := fact59 p; have f13 := fact60 p; have f14 := fact61 p; have f15 := fact62 p
  have f16 := fact64 p; have f17 := fact66 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact67 n23; have f6 := fact56 n61; have f7 := fact63 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact25 h; have f1 := fact22 n31; have f2 := fact7 n40; clear * - f0 f1 f2
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) : False := by
  have f0 := fact30 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact55 n20
  have f4 := fact40 n41; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact30 h; have f1 := fact33 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact68 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact55 n20; have f9 := fact42 n42; have f10 := fact29 n51; have f11 := fact69 n62
  have f12 := fact66 p; have f13 := fact70 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n62 : Neg r 6 2) : False := by
  have f0 := fact30 h; have f1 := fact0 h; have f2 := fact17 h; have f3 := fact3 h
  have f4 := fact55 n20; have f5 := fact22 n31; have f6 := fact43 n43; have f7 := fact29 n51
  have f8 := fact69 n62; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact57 n21; have f7 := fact71 n21
  have f8 := fact29 n51; have f9 := fact69 n62; have f10 := fact58 p; have f11 := fact59 p
  have f12 := fact60 p; have f13 := fact61 p; have f14 := fact62 p; have f15 := fact63 p
  have f16 := fact64 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact16 h; have f3 := fact2 h
  have f4 := fact17 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact65 n22
  have f8 := fact72 n22; have f9 := fact40 n41; have f10 := fact29 n51; have f11 := fact58 p
  have f12 := fact59 p; have f13 := fact60 p; have f14 := fact61 p; have f15 := fact62 p
  have f16 := fact64 p; have f17 := fact66 p; have f18 := fact70 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact65 n22; have f6 := fact22 n31; have f7 := fact42 n42; have f8 := fact29 n51
  have f9 := fact69 n62; have f10 := fact58 p; have f11 := fact59 p; have f12 := fact60 p
  have f13 := fact61 p; have f14 := fact62 p; have f15 := fact64 p; have f16 := fact73 p
  have f17 := fact66 p; have f18 := fact70 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact30 h; have f1 := fact17 h; have f2 := fact31 h; have f3 := fact74 n22
  have f4 := fact43 n43; have f5 := fact29 n51; have f6 := fact69 n62; have f7 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n62 : Neg r 6 2) : False := by
  have f0 := fact30 h; have f1 := fact0 h; have f2 := fact68 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact67 n23; have f6 := fact69 n62; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact22 n31
  have f4 := fact29 n51; have f5 := fact75 n63; have f6 := fact76 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact25 h; have f1 := fact44 h; have f2 := fact77 n21; have f3 := fact54 n60
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n52 : Neg r 5 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact57 n21; have f6 := fact32 n52; have f7 := fact56 n61
  have f8 := fact62 p; have f9 := fact63 p; have f10 := fact64 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact31 h; have f5 := fact4 h; have f6 := fact57 n21; have f7 := fact71 n21
  have f8 := fact69 n62; have f9 := fact62 p; have f10 := fact63 p; have f11 := fact64 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact32 n52; have f6 := fact75 n63; have f7 := fact64 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact2 h; have f3 := fact17 h
  have f4 := fact3 h; have f5 := fact31 h; have f6 := fact4 h; have f7 := fact65 n22
  have f8 := fact72 n22; have f9 := fact22 n31; have f10 := fact40 n41; have f11 := fact32 n52
  have f12 := fact62 p; have f13 := fact64 p; have f14 := fact66 p; have f15 := fact70 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact40 n41; have f6 := fact54 n60; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact30 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact67 n23
  have f4 := fact32 n52; have f5 := fact56 n61; have f6 := fact63 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact67 n23; have f6 := fact32 n52; have f7 := fact75 n63
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact30 h; have f1 := fact33 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact68 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact55 n20; have f9 := fact22 n31; have f10 := fact42 n42; have f11 := fact32 n52
  have f12 := fact66 p; have f13 := fact70 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact31 h; have f5 := fact4 h; have f6 := fact57 n21; have f7 := fact42 n42
  have f8 := fact32 n52; have f9 := fact62 p; have f10 := fact64 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact48 h; have f6 := fact65 n22; have f7 := fact22 n31
  have f8 := fact42 n42; have f9 := fact32 n52; have f10 := fact62 p; have f11 := fact64 p
  have f12 := fact78 p; have f13 := fact73 p; have f14 := fact66 p; have f15 := fact70 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n42 : Neg r 4 2) (n52 : Neg r 5 2) : False := by
  have f0 := fact30 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact67 n23
  have f4 := fact42 n42; have f5 := fact32 n52; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact34 n53; have f6 := fact79 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact23 n32; have f6 := fact7 n40; have f7 := fact80 p
  have f8 := fact64 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact55 n20; have f6 := fact42 n42; have f7 := fact70 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact23 n32; have f6 := fact43 n43; have f7 := fact79 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact31 h; have f5 := fact4 h; have f6 := fact57 n21; have f7 := fact71 n21
  have f8 := fact23 n32; have f9 := fact62 p; have f10 := fact63 p; have f11 := fact64 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact2 h; have f3 := fact17 h
  have f4 := fact3 h; have f5 := fact31 h; have f6 := fact4 h; have f7 := fact65 n22
  have f8 := fact72 n22; have f9 := fact23 n32; have f10 := fact40 n41; have f11 := fact62 p
  have f12 := fact64 p; have f13 := fact78 p; have f14 := fact73 p; have f15 := fact66 p
  have f16 := fact70 p; have f17 := fact79 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact68 h
  have f4 := fact3 h; have f5 := fact31 h; have f6 := fact4 h; have f7 := fact48 h
  have f8 := fact65 n22; have f9 := fact23 n32; have f10 := fact42 n42; have f11 := fact80 p
  have f12 := fact59 p; have f13 := fact60 p; have f14 := fact61 p; have f15 := fact62 p
  have f16 := fact64 p; have f17 := fact66 p; have f18 := fact70 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact31 h
  have f4 := fact4 h; have f5 := fact74 n22; have f6 := fact43 n43; have f7 := fact79 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact30 h; have f1 := fact0 h; have f2 := fact16 h; have f3 := fact17 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact67 n23; have f7 := fact81 n23
  have f8 := fact23 n32; have f9 := fact58 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact31 h; have f5 := fact4 h; have f6 := fact27 n33; have f7 := fact82 p
  have f8 := fact59 p; have f9 := fact79 p; have f10 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact84 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact44 h; have f7 := fact85 n00
  have f8 := fact86 n00; have f9 := fact87 n00; have f10 := fact88 p; have f11 := fact89 p
  have f12 := fact90 p; have f13 := fact91 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact68 h; have f3 := fact3 h
  have f4 := fact31 h; have f5 := fact4 h; have f6 := fact92 n01; have f7 := fact93 p
  have f8 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact68 h; have f3 := fact3 h
  have f4 := fact31 h; have f5 := fact4 h; have f6 := fact95 n02; have f7 := fact93 p
  have f8 := fact94 p; have f9 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact84 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact44 h
  have f8 := fact97 n03; have f9 := fact98 n03; have f10 := fact99 n03; have f11 := fact88 p
  have f12 := fact100 p; have f13 := fact101 p; have f14 := fact91 p; have f15 := fact102 p
  have f16 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact68 h; have f3 := fact3 h
  have f4 := fact31 h; have f5 := fact4 h; have f6 := fact104 n90; have f7 := fact105 p
  have f8 := fact106 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact84 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact44 h; have f7 := fact107 n91
  have f8 := fact108 n91; have f9 := fact109 n91; have f10 := fact105 p; have f11 := fact110 p
  have f12 := fact111 p; have f13 := fact112 p; have f14 := fact113 p; have f15 := fact114 p
  have f16 := fact115 p; have f17 := fact116 p; have f18 := fact117 p; have f19 := fact118 p
  have f20 := fact119 p; have f21 := fact120 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact84 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact44 h
  have f8 := fact121 n92; have f9 := fact122 n92; have f10 := fact123 n92; have f11 := fact124 p
  have f12 := fact125 p; have f13 := fact126 p; have f14 := fact110 p; have f15 := fact112 p
  have f16 := fact114 p; have f17 := fact127 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact68 h; have f3 := fact3 h
  have f4 := fact31 h; have f5 := fact4 h; have f6 := fact128 n93; have f7 := fact105 p
  have f8 := fact106 p; have f9 := fact115 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact84 h; have f1 := fact87 n00; have f2 := fact129 p; have f3 := fact130 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact92 n01; have f6 := fact131 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact84 h; have f2 := fact3 h; have f3 := fact132 n02
  have f4 := fact129 p; have f5 := fact130 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact97 n03; have f6 := fact133 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact84 h; have f1 := fact134 n90; have f2 := fact135 p; have f3 := fact136 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact107 n91; have f6 := fact137 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact84 h; have f2 := fact3 h; have f3 := fact123 n92
  have f4 := fact135 p; have f5 := fact136 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact128 n93; have f6 := fact138 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact85 n00; have f6 := fact139 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact84 h; have f1 := fact140 n01; have f2 := fact141 p; have f3 := fact142 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact95 n02; have f6 := fact143 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact84 h; have f2 := fact3 h; have f3 := fact99 n03
  have f4 := fact141 p; have f5 := fact142 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact104 n90; have f6 := fact144 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact84 h; have f1 := fact109 n91; have f2 := fact145 p; have f3 := fact146 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact121 n92; have f6 := fact147 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact84 h; have f2 := fact3 h; have f3 := fact148 n93
  have f4 := fact145 p; have f5 := fact146 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell0 h n10 n30 n40 p
  · exact cell1 h n11 n30
  · exact cell2 h n12 n30 p
  · exact cell3 h n13 n30 n40 p

private theorem cover1 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell7 h n11 n50
  · exact cell8 h n40 n51
  · exact cell9 h n11 n33 n40 n52 p
  · exact cell10 h n11 n33 n40 n53 p

private theorem cover2 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell12 h n13 n40 n50 p
  · exact cell8 h n40 n51
  · exact cell13 h n13 n33 n40 n52 p
  · exact cell14 h n13 n33 n40 n53 p

private theorem cover3 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o1 : Outside r 1) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell6 h n10 n33 n40 p
  · exact cover1 h n11 n33 n40 o5 p
  · exact cell11 h n12 n33 n40 p
  · exact cover2 h n13 n33 n40 o5 p

private theorem cover4 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover0 h n30 n40 o1 p
  · exact cell4 h n31 n40
  · exact cell5 h n32 n40 p
  · exact cover3 h n33 n40 o1 o5 p

private theorem cover5 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n43 : Neg r 4 3) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell17 h n10 n30 n43 p
  · exact cell18 h n10 n31
  · exact cell19 h n32 n43 p
  · exact cell20 h n10 n33 n43 p

private theorem cover6 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n43 : Neg r 4 3) (n50 : Neg r 5 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell21 h n12 n30 n43 p
  · exact cell22 h n31 n50
  · exact cell23 h n12 n32 n43
  · exact cell24 h n12 n33 n43 p

private theorem cover7 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n50 : Neg r 5 0) (o1 : Outside r 1) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover5 h n10 n43 o3 p
  · exact cell7 h n11 n50
  · exact cover6 h n12 n43 n50 o3 p
  · exact cell25 h n13 n43 n50 p

private theorem cover8 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell28 h n10 n43 n53 p
  · exact cell29 h n11 n43 n53 p
  · exact cell30 h n12 n43 n53
  · exact cell31 h n13 n43 n53 p

private theorem cover9 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cover7 h n43 n50 o1 o3 p
  · exact cell26 h n43 n51 p
  · exact cell27 h n43 n52
  · exact cover8 h n43 n53 o1 p

private theorem cover10 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover4 h n40 o1 o3 o5 p
  · exact cell15 h n41 p
  · exact cell16 h n42 p
  · exact cover9 h n43 o1 o3 o5 p

private theorem cover11 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell34 h n20 n61
  · exact cell35 h n21 n51 n61 p
  · exact cell36 h n22 n31 n51 n61 p
  · exact cell37 h n23 n61 p

private theorem cover12 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell38 h n31 n40
  · exact cell39 h n20 n41
  · exact cell40 h n20 n42 n51 n62 p
  · exact cell41 h n20 n31 n43 n51 n62

private theorem cover13 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell38 h n31 n40
  · exact cell43 h n22 n41 n51 p
  · exact cell44 h n22 n31 n42 n51 n62 p
  · exact cell45 h n22 n43 n51 n62 p

private theorem cover14 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (o2 : Outside r 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover12 h n20 n31 n51 n62 o4 p
  · exact cell42 h n21 n51 n62 p
  · exact cover13 h n22 n31 n51 n62 o4 p
  · exact cell46 h n23 n62

private theorem cover15 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell33 h n51 n60
  · exact cover11 h n31 n51 n61 o2 p
  · exact cover14 h n31 n51 n62 o2 o4 p
  · exact cell47 h n31 n51 n63 p

private theorem cover16 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n52 : Neg r 5 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell48 h n21 n60
  · exact cell49 h n21 n52 n61 p
  · exact cell50 h n21 n62 p
  · exact cell51 h n52 n63 p

private theorem cover17 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell53 h n41 n60
  · exact cell54 h n23 n52 n61 p
  · exact cell46 h n23 n62
  · exact cell55 h n23 n52 n63

private theorem cover18 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (o2 : Outside r 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell39 h n20 n41
  · exact cover16 h n21 n52 o6 p
  · exact cell52 h n22 n31 n41 n52 p
  · exact cover17 h n23 n41 n52 o6 p

private theorem cover19 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell56 h n20 n31 n42 n52 p
  · exact cell57 h n21 n42 n52 p
  · exact cell58 h n22 n31 n42 n52 p
  · exact cell59 h n23 n42 n52

private theorem cover20 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n52 : Neg r 5 2) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell4 h n31 n40
  · exact cover18 h n31 n41 n52 o2 o6 p
  · exact cover19 h n31 n42 n52 o2 p
  · exact cell27 h n43 n52

private theorem cover21 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell22 h n31 n50
  · exact cover15 h n31 n51 o2 o4 o6 p
  · exact cover20 h n31 n52 o2 o4 o6 p
  · exact cell60 h n53 p

private theorem cover22 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell61 h n32 n40 p
  · exact cell39 h n20 n41
  · exact cell62 h n20 n42 p
  · exact cell63 h n32 n43 p

private theorem cover23 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell61 h n32 n40 p
  · exact cell65 h n22 n32 n41 p
  · exact cell66 h n22 n32 n42 p
  · exact cell67 h n22 n43 p

private theorem cover24 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (o2 : Outside r 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover22 h n20 n32 o4 p
  · exact cell64 h n21 n32 p
  · exact cover23 h n22 n32 o4 p
  · exact cell68 h n23 n32 p

private theorem cover25 {r : Register} (h : Hyp r) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell32 h n30 p
  · exact cover21 h n31 o2 o4 o5 o6 p
  · exact cover24 h n32 o2 o4 p
  · exact cell69 h n33 p

private theorem cover26 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell70 h n00 p
  · exact cell71 h n01 p
  · exact cell72 h n02 p
  · exact cell73 h n03 p

private theorem cover27 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell74 h n90 p
  · exact cell75 h n91 p
  · exact cell76 h n92 p
  · exact cell77 h n93 p

private theorem cover28 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell78 h n00 p
  · exact cell79 h n01 p
  · exact cell80 h n02 p
  · exact cell81 h n03 p

private theorem cover29 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell82 h n90 p
  · exact cell83 h n91 p
  · exact cell84 h n92 p
  · exact cell85 h n93 p

private theorem cover30 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell86 h n00 p
  · exact cell87 h n01 p
  · exact cell88 h n02 p
  · exact cell89 h n03 p

private theorem cover31 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell90 h n90 p
  · exact cell91 h n91 p
  · exact cell92 h n92 p
  · exact cell93 h n93 p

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
  exact cover10 h (outside 1 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r true 0 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover26 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r true 0 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r true 0 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover28 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r true 0 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover29 h (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r true 0 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover30 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r true 0 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover31 h (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r true 0) :
    (Piece r 1).contains r true 0 ∨ (Piece r 2).contains r true 0 ∨ (Piece r 3).contains r true 0 ∨ (Piece r 4).contains r true 0 ∨ (Piece r 5).contains r true 0 ∨ (Piece r 6).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r true 0 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover25 h (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 0) (multiple : r.M ∣ r.S) (scaleRun : r.S=r.M)
    (lattice : ∀ i : Fin 10, (mixed r false (-1) false i.val).lattice r (-1) true 0) :
    ((mixed r false (-1) false 0).contains r true 0 ∨ (mixed r false (-1) false 9).contains r true 0) ↔ ∃ i : Fin 6, (mixed r false (-1) false (i.val+1)).contains r true 0 := by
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

end FLatticePaper.Tiles.MixedRegisterOddTwoDirectLowOdd
