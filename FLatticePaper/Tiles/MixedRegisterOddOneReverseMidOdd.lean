import FLatticePaper.Tiles.CorrectedMixedDiagram
import Mathlib.Tactic.ClearExcept

/-! The odd mixed alternate diagram, with prefix letter 1, previous sign 1,
sector 1, and odd physical parity. -/

namespace FLatticePaper.Tiles.MixedRegisterOddOneReverseMidOdd

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram CorrectedMixedDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := mixed r true 1 false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r true 1 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r true 1 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r true 1
  multiple : r.M ∣ r.S
  scaleRun : r.S=r.M
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r (-1) true 1

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 10) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,mixed,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Hyp r) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Hyp r) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact2 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact3 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact4 {r : Register} (b0 : Hyp r) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact5 {r : Register} (b0 : Hyp r) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact6 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact7 {r : Register} (b0 : Neg r 1 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d < r.M - r.X + r.T := by
  normalize_fact b0 4

private theorem fact8 {r : Register} (b0 : Neg r 3 0) :
    r.Y + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + (r.d - r.n) ∨ 2 * (r.M + r.T) ≤ r.X + r.d := by
  normalize_fact b0 0 3

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + (r.d - r.n) ∨ -r.d + -r.X + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    r.X + r.n ≤ r.M + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact12 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y := by
  normalize_fact b0 0

private theorem fact13 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact14 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact15 {r : Register} (b0 : Neg r 3 2) :
    r.X + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact16 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact17 {r : Register} (b0 : Pos r 0) :
    -1 < r.X + (r.d + -r.n) ∨ -(2 * r.d) + -r.Y + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact18 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact19 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact20 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact21 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact22 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact23 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact24 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact25 {r : Register} (b0 : Hyp r) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact26 {r : Register} (b0 : Hyp r) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact27 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact28 {r : Register} (b0 : Hyp r) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact29 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact30 {r : Register} (b0 : Neg r 1 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.X := by
  normalize_fact b0 5

private theorem fact31 {r : Register} (b0 : Neg r 3 3) :
    r.M < r.X + r.n := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Neg r 1 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact33 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact34 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + (r.d - r.n) ∨ 4 * (r.M + r.T) ≤ r.X + r.d := by
  normalize_fact b0 0 1

private theorem fact35 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + (r.d - r.n) ∨ 3 * (r.M + r.T) ≤ r.X + r.d := by
  normalize_fact b0 0 2

private theorem fact36 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact37 {r : Register} (b0 : Neg r 1 3) :
    r.T < r.X - r.M + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact38 {r : Register} (b0 : Neg r 1 3) :
    r.T - (r.X - r.M + r.n) < 1 ∨ 2 * r.T < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact39 {r : Register} (b0 : Pos r 0) :
    r.X + r.n < 1 + (r.M + r.T) ∨ r.Y + (-r.d + -r.n) + 1 + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact40 {r : Register} (b0 : Pos r 0) :
    r.X + r.n < r.M + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact41 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact42 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) < -1 ∨ r.d + -r.T + r.X < -r.T := by
  normalize_fact b0 4

private theorem fact43 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (r.M + 1) := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Neg r 4 2) :
    r.X + r.T + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact45 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact46 {r : Register} (b0 : Neg r 4 3) :
    r.M < r.X + r.T + r.n := by
  normalize_fact b0 0

private theorem fact47 {r : Register} (b0 : Neg r 1 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact48 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 0 ∨ r.d < r.M - r.T - r.X := by
  normalize_fact b0 5

private theorem fact50 {r : Register} (b0 : Neg r 1 3) :
    r.T ≤ 4 + (r.X - r.M + r.n) := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < -1 ∨ r.d < r.M - r.T - r.X + r.T := by
  normalize_fact b0 4

private theorem fact52 {r : Register} (b0 : Pos r 0) :
    r.X + r.n < 4 + (r.M + r.T) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(4 * (r.M + 2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact53 {r : Register} (b0 : Pos r 0) :
    r.X + r.n < 3 + (r.M + r.T) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(3 * (r.M + 2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact54 {r : Register} (b0 : Pos r 0) :
    r.X + r.n < 2 + (r.M + r.T) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * (r.M + 2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact55 {r : Register} (b0 : Neg r 7 1) :
    r.M ≤ 4 + (r.Y - (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact56 {r : Register} (b0 : Neg r 7 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact57 {r : Register} (b0 : Neg r 7 3) :
    r.T < r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Neg r 5 0) :
    r.Y - (-1 + 2 * r.T) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Neg r 5 1) :
    r.M < r.Y - (-1 + 2 * r.T) := by
  normalize_fact b0 0

private theorem fact60 {r : Register} (b0 : Neg r 5 2) :
    r.X - (r.T + -1) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : Neg r 5 3) :
    r.M < r.X - (r.T + -1) + r.n := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Pos r 0) :
    r.Y ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact64 {r : Register} (b0 : Neg r 2 2) :
    r.X + r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1 + (2 * r.T - r.M) - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact66 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (-1 + 2 * r.T + (r.M + 1)) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact67 {r : Register} (b0 : Neg r 1 1) :
    2 * r.T < r.Y ∨ 0 < r.X - r.M + 1 := by
  normalize_fact b0 5

private theorem fact68 {r : Register} (b0 : Neg r 2 3) :
    r.T < r.X + r.T + r.n ∨ 0 < r.Y - (r.M + r.M + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact69 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1 + (2 * r.T - r.M) - 1) + (r.d - r.n) < -1 ∨ r.d + -r.T + r.X < -1 := by
  normalize_fact b0 4

private theorem fact70 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1 + (2 * r.T - r.M) - 1) + (r.d - r.n) < 0 ∨ r.d + r.X < -1 := by
  normalize_fact b0 5

private theorem fact71 {r : Register} (b0 : Neg r 2 3) :
    r.T ≤ 4 + (r.X + r.T + r.n) := by
  normalize_fact b0 0

private theorem fact72 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1 + (2 * r.T - r.M) - 1) + (r.d - r.n) < -2 ∨ r.d + -(2 * r.T) + r.X < -1 := by
  normalize_fact b0 3

private theorem fact73 {r : Register} (b0 : Neg r 8 1) :
    r.M ≤ 4 + (r.Y - (r.M + 1 + (2 * r.T - r.M) - 1)) := by
  normalize_fact b0 0

private theorem fact74 {r : Register} (b0 : Neg r 8 1) :
    r.M - (r.Y - (r.M + 1 + (2 * r.T - r.M) - 1)) < 3 ∨ 3 * r.T < r.X + 1 := by
  normalize_fact b0 8

private theorem fact75 {r : Register} (b0 : Neg r 8 2) :
    r.X + 1 + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Pos r 0) :
    -3 < r.X + (r.d + -r.n) ∨ 3 * (r.M + 2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact77 {r : Register} (b0 : Pos r 0) :
    -2 < r.X + (r.d + -r.n) ∨ 2 * (r.M + 2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact78 {r : Register} (b0 : Neg r 8 3) :
    r.T < r.X + 1 + r.n := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Neg r 6 1) :
    r.M < r.Y - (-1 + 2 * r.T + (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Neg r 6 2) :
    r.X + 1 + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact81 {r : Register} (b0 : Pos r 0) :
    r.Y < 1 + (r.M + 2 * r.T) ∨ r.X + 1 + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact82 {r : Register} (b0 : Neg r 6 3) :
    r.M < r.X + 1 + r.n := by
  normalize_fact b0 0

private theorem fact83 {r : Register} (b0 : Pos r 0) :
    r.Y < r.M + 2 * r.T ∨ r.X + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact84 {r : Register} (b0 : Pos r 0) :
    r.Y < 3 + (r.M + 2 * r.T) ∨ r.X + 1 ≤ -(3 * (r.M + r.T)) := by
  normalize_fact b0 1 2

private theorem fact85 {r : Register} (b0 : Pos r 0) :
    r.Y < 2 + (r.M + 2 * r.T) ∨ r.X + 1 ≤ -(2 * (r.M + r.T)) := by
  normalize_fact b0 1 3

private theorem fact86 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact87 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T < r.Y - (r.M + r.M + 1) ∨ 0 < r.X + r.T + 1 := by
  normalize_fact b0 5

private theorem fact88 {r : Register} (b0 : Pos r 9) :
    r.Y ≤ r.M + 2 * r.T + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact89 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 3 + (r.M + 2 * r.T) ∨ r.X + r.T + 1 ≤ -(3 * (r.M + r.T)) := by
  normalize_fact b0 1 2

private theorem fact90 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 2 + (r.M + 2 * r.T) ∨ r.X + r.T + 1 ≤ -(2 * (r.M + r.T)) := by
  normalize_fact b0 1 3

private theorem fact91 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 1 + (r.M + 2 * r.T) ∨ r.X + r.T + 1 + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact92 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < r.M + 2 * r.T ∨ r.X + r.T + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact93 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.X + r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact94 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T - (r.Y - (r.M + r.M + 1)) < 1 ∨ r.T < r.X + r.T + 1 := by
  normalize_fact b0 6

private theorem fact95 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) < 4 + (r.M + 2 * r.T) ∨ r.X + r.T + 1 ≤ -(4 * (r.M + r.T)) := by
  normalize_fact b0 1 1

private theorem fact96 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n < r.M + r.T ∨ r.Y - (r.M + 1) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact97 {r : Register} (b0 : Neg r 2 2) :
    r.X + r.T + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M + r.M + 1 - r.Y + 2 * r.T := by
  normalize_fact b0 4

private theorem fact98 {r : Register} (b0 : Neg r 2 2) :
    r.X + r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + r.M + 1 - r.Y := by
  normalize_fact b0 5

private theorem fact99 {r : Register} (b0 : Pos r 9) :
    -2 < r.X + r.T + (r.d + -r.n) ∨ r.M + 1 - r.Y + 2 * (r.M + 2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact100 {r : Register} (b0 : Pos r 9) :
    -1 < r.X + r.T + (r.d + -r.n) ∨ -(2 * r.d) + (r.M + 1 - r.Y) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact101 {r : Register} (b0 : Neg r 2 3) :
    r.T - (r.X + r.T + r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + r.M + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact102 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) < 0 ∨ r.d + r.X < -r.T := by
  normalize_fact b0 5

private theorem fact103 {r : Register} (b0 : Neg r 7 1) :
    r.M - (r.Y - (r.M + 1)) < 1 ∨ r.T < r.X - (r.M - r.T) := by
  normalize_fact b0 6

private theorem fact104 {r : Register} (b0 : Neg r 7 1) :
    r.M - (r.Y - (r.M + 1)) < -1 ∨ r.M - r.T < r.T + r.X := by
  normalize_fact b0 4

private theorem fact105 {r : Register} (b0 : Pos r 9) :
    -4 < r.X + r.T + (r.d + -r.n) ∨ r.M + 1 - r.Y + 4 * (r.M + 2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 1

private theorem fact106 {r : Register} (b0 : Pos r 9) :
    -3 < r.X + r.T + (r.d + -r.n) ∨ r.M + 1 - r.Y + 3 * (r.M + 2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact107 {r : Register} (b0 : Neg r 8 1) :
    r.M - (r.Y - (r.M + 1 + (2 * r.T - r.M) - 1)) < 1 ∨ r.T < r.X + 1 := by
  normalize_fact b0 6

private theorem fact108 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n ≤ r.M + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact109 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 2 ∨ r.d + 2 * r.T < r.M - r.T - r.X := by
  normalize_fact b0 7

private theorem fact110 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + (r.d + -r.n) < -1 ∨ r.Y + 2 * r.d < 2 * r.T := by
  normalize_fact b0 4

private theorem fact111 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n < 3 + (r.M + r.T) ∨ r.Y - (r.M + 1) + (-r.d + -r.n) + 1 ≤ -(3 * (r.M + 2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact112 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n < 2 + (r.M + r.T) ∨ r.Y - (r.M + 1) + (-r.d + -r.n) + 1 ≤ -(2 * (r.M + 2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact113 {r : Register} (b0 : Pos r 9) :
    r.X + r.T + r.n < 1 + (r.M + r.T) ∨ r.Y - (r.M + 1) + (-r.d + -r.n) + 1 + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact114 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M + 1) + (r.d - r.n) ∨ -r.d + (-r.T + -r.X) + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact115 {r : Register} (b0 : Pos r 9) :
    -3 < r.Y - (r.M + 1) + (r.d - r.n) ∨ -r.T + -r.X + 3 * (r.M + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact116 {r : Register} (b0 : Pos r 9) :
    -2 < r.Y - (r.M + 1) + (r.d - r.n) ∨ -r.T + -r.X + 2 * (r.M + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact117 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact118 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < -1 ∨ -r.T + -r.M + r.X < -r.d := by
  normalize_fact b0 4

private theorem fact119 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.X < -r.d := by
  normalize_fact b0 5

private theorem fact120 {r : Register} (b0 : Pos r 1) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact121 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact122 {r : Register} (b0 : Pos r 1) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ 2 * r.T ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact123 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact124 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact125 {r : Register} (b0 : Pos r 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact126 {r : Register} (b0 : Neg r 0 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact127 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact128 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact129 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T < r.X + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact130 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - (r.X + r.n) < 1 ∨ r.M + 2 * r.T < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact131 {r : Register} (b0 : Pos r 1) :
    r.Y < 2 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact132 {r : Register} (b0 : Pos r 1) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact133 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + r.n < 1 + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact134 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + r.n < r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact135 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact136 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.Y - (r.M + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact137 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y - (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact138 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T < r.Y - (r.M + 1) ∨ 0 < r.X + r.T + 1 := by
  normalize_fact b0 5

private theorem fact139 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T - (r.Y - (r.M + 1)) < 1 ∨ r.M + r.T < r.X + r.T + 1 := by
  normalize_fact b0 6

private theorem fact140 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 1 + 2 * r.T ∨ r.X + r.T + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact141 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 2 * r.T ∨ r.X + r.T + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact142 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.X + r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact143 {r : Register} (b0 : Pos r 2) :
    r.X + r.T + r.n < r.T ∨ r.Y - (r.M + r.M + 1) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact144 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact145 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T + (r.d + -r.n) < -1 ∨ 2 * r.d + (-(2 * r.T) + -r.M) < r.M + 1 - r.Y := by
  normalize_fact b0 4

private theorem fact146 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + 1 - r.Y := by
  normalize_fact b0 5

private theorem fact147 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y - (r.M + r.M + 1) + (r.d - r.n) ∨ -r.X ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact148 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) < 2 + 2 * r.T ∨ r.X + r.T + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact149 {r : Register} (b0 : Pos r 2) :
    -2 < r.X + r.T + (r.d + -r.n) ∨ r.M + r.M + 1 - r.Y + 2 * (2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact150 {r : Register} (b0 : Pos r 2) :
    -1 < r.X + r.T + (r.d + -r.n) ∨ r.M + r.M + 1 - r.Y + 2 * r.T ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact151 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T ≤ 4 + (r.X + r.T + r.n) := by
  normalize_fact b0 0

private theorem fact152 {r : Register} (b0 : Pos r 2) :
    r.X + r.T + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact153 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact154 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact155 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact156 {r : Register} (b0 : Pos r 3) :
    r.X + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact157 {r : Register} (b0 : Neg r 0 2) :
    r.X + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact158 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 0 ∨ r.d + r.X < -r.T := by
  normalize_fact b0 5

private theorem fact159 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact160 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.X + r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact161 {r : Register} (b0 : Pos r 4) :
    r.Y ≤ r.M + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact162 {r : Register} (b0 : Pos r 4) :
    r.X + r.T + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact163 {r : Register} (b0 : Pos r 5) :
    0 ≤ r.Y - (-1 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact164 {r : Register} (b0 : Pos r 5) :
    0 ≤ r.X - (r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact165 {r : Register} (b0 : Pos r 5) :
    r.X - (r.T + -1) + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact166 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T - r.Y < 1 ∨ r.M + r.T < r.X + 1 := by
  normalize_fact b0 6

private theorem fact167 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ r.M + (-1 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact168 {r : Register} (b0 : Pos r 6) :
    0 ≤ r.Y - (-1 + 2 * r.T + (r.M + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact169 {r : Register} (b0 : Pos r 6) :
    0 ≤ r.X + 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact170 {r : Register} (b0 : Pos r 6) :
    r.X + 1 + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact171 {r : Register} (b0 : Pos r 6) :
    r.Y ≤ r.M + (-1 + 2 * r.T + (r.M + 1)) := by
  normalize_fact b0 1 0

private theorem fact172 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T - (r.X + r.T + r.n) < 1 ∨ r.M + 2 * r.T < r.Y - (r.M + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact173 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact174 {r : Register} (b0 : Pos r 7) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact175 {r : Register} (b0 : Pos r 7) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact176 {r : Register} (b0 : Pos r 7) :
    r.Y ≤ r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact177 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - (r.M + 1 + (2 * r.T - r.M) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact178 {r : Register} (b0 : Pos r 8) :
    r.Y ≤ r.M + 4 + (r.M + 1 + (2 * r.T - r.M) - 1) := by
  normalize_fact b0 1 0

private theorem fact179 {r : Register} (b0 : Pos r 8) :
    0 ≤ r.X + 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact180 {r : Register} (b0 : Pos r 8) :
    r.X + 1 + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem cell0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10; have f8 := fact8 n30
  have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact12 n31; have f5 := fact13 n40; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact15 n32; have f7 := fact13 n40
  have f8 := fact16 p; have f9 := fact17 p; have f10 := fact18 h; have f11 := fact19 h
  have f12 := fact20 h; have f13 := fact21 h; have f14 := fact22 h; have f15 := fact23 h
  have f16 := fact24 h; have f17 := fact25 h; have f18 := fact26 h; have f19 := fact27 h
  have f20 := fact2 h; have f21 := fact3 h; have f22 := fact28 h; have f23 := fact29 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10; have f8 := fact30 n10
  have f9 := fact31 n33; have f10 := fact9 p; have f11 := fact10 p; have f12 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact32 n11; have f7 := fact13 n40
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact29 h
  have f8 := fact33 n12; have f9 := fact8 n30; have f10 := fact13 n40; have f11 := fact16 p
  have f12 := fact34 p; have f13 := fact35 p; have f14 := fact9 p; have f15 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact33 n12; have f9 := fact36 n12; have f10 := fact31 n33; have f11 := fact13 n40
  have f12 := fact35 p; have f13 := fact9 p; have f14 := fact10 p; have f15 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact37 n13; have f10 := fact38 n13; have f11 := fact13 n40
  have f12 := fact9 p; have f13 := fact11 p; have f14 := fact39 p; have f15 := fact40 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact27 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact41 n20
  have f8 := fact42 n20; have f9 := fact43 n41; have f10 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact41 n20
  have f8 := fact44 n42; have f9 := fact16 p; have f10 := fact45 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact7 n10
  have f8 := fact8 n30; have f9 := fact46 n43; have f10 := fact9 p; have f11 := fact10 p
  have f12 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact47 n10; have f7 := fact12 n31
  have f8 := fact46 n43; have f9 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact15 n32; have f6 := fact46 n43; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact27 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact7 n10; have f9 := fact30 n10; have f10 := fact31 n33; have f11 := fact46 n43
  have f12 := fact9 p; have f13 := fact10 p; have f14 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact32 n11; have f7 := fact48 n70
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact33 n12; have f9 := fact41 n20; have f10 := fact8 n30; have f11 := fact46 n43
  have f12 := fact9 p; have f13 := fact10 p; have f14 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact12 n31; have f5 := fact46 n43; have f6 := fact49 n70
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact33 n12; have f9 := fact36 n12; have f10 := fact41 n20; have f11 := fact31 n33
  have f12 := fact46 n43; have f13 := fact9 p; have f14 := fact10 p; have f15 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n43 : Neg r 4 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact29 h; have f10 := fact50 n13; have f11 := fact37 n13; have f12 := fact38 n13
  have f13 := fact46 n43; have f14 := fact48 n70; have f15 := fact51 n70; have f16 := fact9 p
  have f17 := fact11 p; have f18 := fact52 p; have f19 := fact53 p; have f20 := fact54 p
  have f21 := fact39 p; have f22 := fact40 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n71 : Neg r 7 1) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact42 n20
  have f8 := fact46 n43; have f9 := fact55 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact1 h; have f1 := fact5 h; have f2 := fact46 n43; have f3 := fact56 n72
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n43 : Neg r 4 3) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact7 n10
  have f8 := fact30 n10; have f9 := fact46 n43; have f10 := fact57 n73; have f11 := fact9 p
  have f12 := fact10 p; have f13 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact32 n11; have f7 := fact58 n50
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact41 n20; have f7 := fact59 n51
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact32 n11; have f6 := fact41 n20; have f7 := fact60 n52
  have f8 := fact57 n73; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact32 n11; have f7 := fact41 n20
  have f8 := fact61 n53; have f9 := fact40 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact33 n12; have f9 := fact36 n12; have f10 := fact41 n20; have f11 := fact46 n43
  have f12 := fact57 n73; have f13 := fact34 p; have f14 := fact10 p; have f15 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact37 n13
  have f8 := fact38 n13; have f9 := fact41 n20; have f10 := fact46 n43; have f11 := fact58 n50
  have f12 := fact35 p; have f13 := fact9 p; have f14 := fact11 p; have f15 := fact39 p
  have f16 := fact40 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact60 n52; have f6 := fact57 n73; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact29 h; have f9 := fact37 n13; have f10 := fact41 n20; have f11 := fact46 n43
  have f12 := fact61 n53; have f13 := fact57 n73; have f14 := fact9 p; have f15 := fact11 p
  have f16 := fact52 p; have f17 := fact53 p; have f18 := fact54 p; have f19 := fact39 p
  have f20 := fact40 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact62 n21
  have f8 := fact63 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact64 n22
  have f8 := fact45 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10
  have f8 := fact8 n30; have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact47 n10; have f7 := fact12 n31
  have f8 := fact65 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n32 : Neg r 3 2) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact5 h; have f3 := fact6 h
  have f4 := fact47 n10; have f5 := fact15 n32; have f6 := fact66 n60; have f7 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact27 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact7 n10; have f9 := fact30 n10; have f10 := fact31 n33; have f11 := fact9 p
  have f12 := fact10 p; have f13 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n80 : Neg r 8 0) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact32 n11; have f9 := fact67 n11; have f10 := fact68 n23; have f11 := fact65 n80
  have f12 := fact69 n80; have f13 := fact70 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact33 n12
  have f8 := fact8 n30; have f9 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact43 n41; have f7 := fact65 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n60 : Neg r 6 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact71 n23; have f7 := fact12 n31
  have f8 := fact44 n42; have f9 := fact66 n60; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact55 n71; have f7 := fact65 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact36 n12; have f6 := fact57 n73; have f7 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact5 h; have f3 := fact6 h
  have f4 := fact15 n32; have f5 := fact66 n60; have f6 := fact65 n80; have f7 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact33 n12
  have f8 := fact36 n12; have f9 := fact31 n33; have f10 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact50 n13; have f10 := fact37 n13; have f11 := fact38 n13
  have f12 := fact66 n60; have f13 := fact72 n80; have f14 := fact9 p; have f15 := fact11 p
  have f16 := fact39 p; have f17 := fact40 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n60 : Neg r 6 0) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact27 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact66 n60; have f9 := fact73 n81; have f10 := fact74 n81; have f11 := fact40 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n60 : Neg r 6 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact29 h; have f8 := fact66 n60
  have f9 := fact75 n82; have f10 := fact16 p; have f11 := fact34 p; have f12 := fact35 p
  have f13 := fact9 p; have f14 := fact10 p; have f15 := fact45 p; have f16 := fact76 p
  have f17 := fact77 p; have f18 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact7 n10; have f9 := fact8 n30; have f10 := fact58 n50; have f11 := fact16 p
  have f12 := fact34 p; have f13 := fact35 p; have f14 := fact9 p; have f15 := fact10 p
  have f16 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact47 n10; have f7 := fact12 n31; have f8 := fact58 n50
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n50 : Neg r 5 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact1 h; have f2 := fact5 h; have f3 := fact15 n32
  have f4 := fact58 n50; have f5 := fact78 n83; have f6 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact27 h; have f2 := fact14 h; have f3 := fact0 h
  have f4 := fact1 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact4 h; have f8 := fact5 h
  have f9 := fact7 n10; have f10 := fact30 n10; have f11 := fact31 n33; have f12 := fact58 n50
  have f13 := fact34 p; have f14 := fact35 p; have f15 := fact9 p; have f16 := fact10 p
  have f17 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact33 n12; have f7 := fact8 n30
  have f8 := fact78 n83; have f9 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n50 : Neg r 5 0) (n70 : Neg r 7 0) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact12 n31; have f5 := fact58 n50; have f6 := fact49 n70; have f7 := fact78 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n50 : Neg r 5 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact58 n50; have f7 := fact55 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n50 : Neg r 5 0) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact12 n31; have f5 := fact58 n50; have f6 := fact56 n72; have f7 := fact78 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact33 n12; have f7 := fact36 n12
  have f8 := fact31 n33; have f9 := fact78 n83; have f10 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n50 : Neg r 5 0) (n60 : Neg r 6 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact37 n13; have f9 := fact38 n13; have f10 := fact58 n50; have f11 := fact66 n60
  have f12 := fact78 n83; have f13 := fact16 p; have f14 := fact34 p; have f15 := fact35 p
  have f16 := fact9 p; have f17 := fact11 p; have f18 := fact52 p; have f19 := fact53 p
  have f20 := fact54 p; have f21 := fact39 p; have f22 := fact40 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n51 : Neg r 5 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact59 n51; have f5 := fact66 n60; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact5 h; have f2 := fact60 n52; have f3 := fact78 n83
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10
  have f8 := fact61 n53; have f9 := fact9 p; have f10 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n53 : Neg r 5 3) (n60 : Neg r 6 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact32 n11; have f9 := fact61 n53; have f10 := fact66 n60; have f11 := fact78 n83
  have f12 := fact52 p; have f13 := fact53 p; have f14 := fact54 p; have f15 := fact39 p
  have f16 := fact40 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n53 : Neg r 5 3) (n83 : Neg r 8 3) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact33 n12; have f7 := fact61 n53
  have f8 := fact78 n83; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n53 : Neg r 5 3) (n60 : Neg r 6 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact37 n13; have f10 := fact61 n53; have f11 := fact66 n60
  have f12 := fact78 n83; have f13 := fact9 p; have f14 := fact11 p; have f15 := fact52 p
  have f16 := fact53 p; have f17 := fact54 p; have f18 := fact39 p; have f19 := fact40 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact79 n61
  have f8 := fact16 p; have f9 := fact63 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact29 h
  have f8 := fact80 n62; have f9 := fact10 p; have f10 := fact81 p; have f11 := fact45 p
  have f12 := fact77 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10
  have f8 := fact30 n10; have f9 := fact82 n63; have f10 := fact9 p; have f11 := fact10 p
  have f12 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact59 n51; have f7 := fact82 n63
  have f8 := fact83 p; have f9 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact60 n52; have f6 := fact82 n63; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n53 : Neg r 5 3) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact32 n11; have f9 := fact61 n53; have f10 := fact82 n63; have f11 := fact83 p
  have f12 := fact11 p; have f13 := fact40 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact33 n12; have f8 := fact36 n12
  have f9 := fact82 n63; have f10 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact29 h
  have f8 := fact37 n13; have f9 := fact38 n13; have f10 := fact71 n23; have f11 := fact58 n50
  have f12 := fact16 p; have f13 := fact34 p; have f14 := fact35 p; have f15 := fact9 p
  have f16 := fact63 p; have f17 := fact45 p; have f18 := fact11 p; have f19 := fact53 p
  have f20 := fact54 p; have f21 := fact39 p; have f22 := fact40 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n53 : Neg r 5 3) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact37 n13; have f10 := fact61 n53; have f11 := fact82 n63
  have f12 := fact9 p; have f13 := fact84 p; have f14 := fact85 p; have f15 := fact11 p
  have f16 := fact39 p; have f17 := fact40 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact47 n10
  have f8 := fact86 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact41 n20; have f7 := fact59 n51
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact29 h
  have f8 := fact32 n11; have f9 := fact87 n21; have f10 := fact59 n51; have f11 := fact79 n61
  have f12 := fact88 p; have f13 := fact89 p; have f14 := fact90 p; have f15 := fact91 p
  have f16 := fact92 p; have f17 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact87 n21
  have f8 := fact94 n21; have f9 := fact80 n62; have f10 := fact91 p; have f11 := fact92 p
  have f12 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact32 n11; have f10 := fact59 n51; have f11 := fact82 n63
  have f12 := fact88 p; have f13 := fact95 p; have f14 := fact89 p; have f15 := fact90 p
  have f16 := fact91 p; have f17 := fact92 p; have f18 := fact96 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact32 n11; have f10 := fact97 n22; have f11 := fact98 n22
  have f12 := fact59 n51; have f13 := fact88 p; have f14 := fact95 p; have f15 := fact89 p
  have f16 := fact90 p; have f17 := fact91 p; have f18 := fact93 p; have f19 := fact99 p
  have f20 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact32 n11; have f10 := fact71 n23; have f11 := fact59 n51
  have f12 := fact79 n61; have f13 := fact88 p; have f14 := fact95 p; have f15 := fact89 p
  have f16 := fact90 p; have f17 := fact91 p; have f18 := fact92 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact71 n23; have f9 := fact101 n23; have f10 := fact59 n51; have f11 := fact80 n62
  have f12 := fact91 p; have f13 := fact92 p; have f14 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact32 n11; have f7 := fact41 n20
  have f8 := fact102 n20; have f9 := fact60 n52; have f10 := fact103 n71; have f11 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact32 n11; have f7 := fact62 n21
  have f8 := fact66 n60; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n52 : Neg r 5 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact87 n21
  have f8 := fact60 n52; have f9 := fact79 n61; have f10 := fact91 p; have f11 := fact92 p
  have f12 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact27 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact87 n21; have f9 := fact94 n21; have f10 := fact80 n62; have f11 := fact91 p
  have f12 := fact92 p; have f13 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n52 : Neg r 5 2) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact29 h; have f9 := fact32 n11; have f10 := fact64 n22; have f11 := fact97 n22
  have f12 := fact98 n22; have f13 := fact60 n52; have f14 := fact55 n71; have f15 := fact104 n71
  have f16 := fact91 p; have f17 := fact93 p; have f18 := fact105 p; have f19 := fact106 p
  have f20 := fact99 p; have f21 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact55 n71; have f7 := fact65 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact60 n52; have f5 := fact66 n60; have f6 := fact107 n81
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n82 : Neg r 8 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact101 n23; have f7 := fact75 n82
  have f8 := fact88 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact32 n11; have f10 := fact71 n23; have f11 := fact60 n52
  have f12 := fact79 n61; have f13 := fact55 n71; have f14 := fact90 p; have f15 := fact91 p
  have f16 := fact92 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact32 n11; have f10 := fact71 n23; have f11 := fact101 n23
  have f12 := fact60 n52; have f13 := fact80 n62; have f14 := fact55 n71; have f15 := fact90 p
  have f16 := fact91 p; have f17 := fact92 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact41 n20; have f10 := fact102 n20; have f11 := fact43 n41; have f12 := fact60 n52
  have f13 := fact56 n72; have f14 := fact93 p; have f15 := fact105 p; have f16 := fact106 p
  have f17 := fact99 p; have f18 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact87 n21
  have f8 := fact43 n41; have f9 := fact60 n52; have f10 := fact79 n61; have f11 := fact95 p
  have f12 := fact89 p; have f13 := fact90 p; have f14 := fact91 p; have f15 := fact92 p
  have f16 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact27 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact87 n21; have f9 := fact94 n21; have f10 := fact43 n41; have f11 := fact60 n52
  have f12 := fact80 n62; have f13 := fact95 p; have f14 := fact89 p; have f15 := fact90 p
  have f16 := fact91 p; have f17 := fact92 p; have f18 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (n63 : Neg r 6 3) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact1 h; have f2 := fact5 h; have f3 := fact60 n52
  have f4 := fact82 n63; have f5 := fact56 n72; have f6 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact32 n11
  have f8 := fact97 n22; have f9 := fact98 n22; have f10 := fact43 n41; have f11 := fact60 n52
  have f12 := fact56 n72; have f13 := fact89 p; have f14 := fact90 p; have f15 := fact91 p
  have f16 := fact93 p; have f17 := fact105 p; have f18 := fact106 p; have f19 := fact99 p
  have f20 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact43 n41; have f7 := fact65 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n61 : Neg r 6 1) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact71 n23; have f7 := fact79 n61
  have f8 := fact56 n72; have f9 := fact92 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n62 : Neg r 6 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact71 n23; have f7 := fact101 n23
  have f8 := fact80 n62; have f9 := fact56 n72; have f10 := fact92 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n63 : Neg r 6 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact28 h; have f1 := fact1 h; have f2 := fact5 h; have f3 := fact71 n23
  have f4 := fact60 n52; have f5 := fact82 n63; have f6 := fact56 n72
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact41 n20; have f10 := fact44 n42; have f11 := fact60 n52; have f12 := fact56 n72
  have f13 := fact93 p; have f14 := fact105 p; have f15 := fact106 p; have f16 := fact99 p
  have f17 := fact100 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact87 n21
  have f8 := fact44 n42; have f9 := fact60 n52; have f10 := fact91 p; have f11 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact29 h; have f9 := fact97 n22; have f10 := fact44 n42; have f11 := fact60 n52
  have f12 := fact56 n72; have f13 := fact91 p; have f14 := fact93 p; have f15 := fact105 p
  have f16 := fact106 p; have f17 := fact99 p; have f18 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n42 : Neg r 4 2) (n72 : Neg r 7 2) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact71 n23; have f7 := fact44 n42
  have f8 := fact56 n72; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact32 n11
  have f8 := fact61 n53; have f9 := fact88 p; have f10 := fact108 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell104 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact8 n30
  have f8 := fact86 p; have f9 := fact88 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell105 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) (p : Pos r 9) : False := by
  have f0 := fact27 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact12 n31; have f9 := fact48 n70; have f10 := fact109 n70; have f11 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell106 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact27 h; have f2 := fact14 h; have f3 := fact0 h
  have f4 := fact1 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact4 h; have f8 := fact5 h
  have f9 := fact6 h; have f10 := fact110 n12; have f11 := fact41 n20; have f12 := fact102 n20
  have f13 := fact12 n31; have f14 := fact55 n71; have f15 := fact103 n71; have f16 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell107 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact62 n21; have f7 := fact66 n60
  have f8 := fact55 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell108 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact87 n21
  have f8 := fact79 n61; have f9 := fact55 n71; have f10 := fact88 p; have f11 := fact95 p
  have f12 := fact89 p; have f13 := fact90 p; have f14 := fact91 p; have f15 := fact92 p
  have f16 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell109 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact27 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact6 h; have f5 := fact12 n31; have f6 := fact82 n63; have f7 := fact55 n71
  have f8 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell110 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact29 h; have f10 := fact64 n22; have f11 := fact97 n22; have f12 := fact98 n22
  have f13 := fact12 n31; have f14 := fact55 n71; have f15 := fact104 n71; have f16 := fact88 p
  have f17 := fact95 p; have f18 := fact89 p; have f19 := fact90 p; have f20 := fact91 p
  have f21 := fact93 p; have f22 := fact99 p; have f23 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell111 {r : Register} (h : Hyp r) (n50 : Neg r 5 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact58 n50; have f7 := fact55 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell112 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n60 : Neg r 6 0) (n82 : Neg r 8 2) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact33 n12; have f6 := fact71 n23; have f7 := fact101 n23
  have f8 := fact66 n60; have f9 := fact75 n82; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell113 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n53 : Neg r 5 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact33 n12; have f7 := fact61 n53
  have f8 := fact66 n60; have f9 := fact55 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell114 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact71 n23
  have f8 := fact79 n61; have f9 := fact92 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell115 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact71 n23
  have f8 := fact101 n23; have f9 := fact80 n62; have f10 := fact92 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell116 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact41 n20; have f10 := fact102 n20; have f11 := fact43 n41; have f12 := fact56 n72
  have f13 := fact88 p; have f14 := fact106 p; have f15 := fact99 p; have f16 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell117 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact62 n21; have f6 := fact43 n41; have f7 := fact66 n60
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell118 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact87 n21
  have f8 := fact43 n41; have f9 := fact79 n61; have f10 := fact88 p; have f11 := fact95 p
  have f12 := fact89 p; have f13 := fact90 p; have f14 := fact91 p; have f15 := fact92 p
  have f16 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell119 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact27 h; have f2 := fact14 h; have f3 := fact0 h
  have f4 := fact1 h; have f5 := fact2 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact87 n21; have f9 := fact94 n21; have f10 := fact43 n41; have f11 := fact80 n62
  have f12 := fact95 p; have f13 := fact89 p; have f14 := fact90 p; have f15 := fact91 p
  have f16 := fact92 p; have f17 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell120 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact1 h; have f2 := fact5 h; have f3 := fact43 n41
  have f4 := fact82 n63; have f5 := fact56 n72; have f6 := fact88 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell121 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact97 n22; have f9 := fact98 n22; have f10 := fact12 n31; have f11 := fact43 n41
  have f12 := fact56 n72; have f13 := fact88 p; have f14 := fact95 p; have f15 := fact89 p
  have f16 := fact90 p; have f17 := fact91 p; have f18 := fact93 p; have f19 := fact105 p
  have f20 := fact106 p; have f21 := fact99 p; have f22 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell122 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n60 : Neg r 6 0) (n72 : Neg r 7 2) (n81 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact43 n41; have f5 := fact66 n60; have f6 := fact56 n72; have f7 := fact107 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell123 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n60 : Neg r 6 0) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact43 n41; have f5 := fact66 n60; have f6 := fact56 n72; have f7 := fact78 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell124 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact41 n20; have f9 := fact12 n31; have f10 := fact44 n42; have f11 := fact56 n72
  have f12 := fact105 p; have f13 := fact106 p; have f14 := fact99 p; have f15 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell125 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact87 n21
  have f8 := fact44 n42; have f9 := fact91 p; have f10 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell126 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact97 n22; have f10 := fact12 n31; have f11 := fact44 n42
  have f12 := fact56 n72; have f13 := fact91 p; have f14 := fact93 p; have f15 := fact105 p
  have f16 := fact106 p; have f17 := fact99 p; have f18 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell127 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact12 n31; have f10 := fact57 n73; have f11 := fact88 p
  have f12 := fact95 p; have f13 := fact89 p; have f14 := fact90 p; have f15 := fact91 p
  have f16 := fact92 p; have f17 := fact93 p; have f18 := fact108 p; have f19 := fact111 p
  have f20 := fact112 p; have f21 := fact113 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell128 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact15 n32; have f7 := fact13 n40
  have f8 := fact114 p; have f9 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell129 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact41 n20
  have f8 := fact102 n20; have f9 := fact43 n41; have f10 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell130 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact41 n20; have f9 := fact15 n32; have f10 := fact44 n42; have f11 := fact115 p
  have f12 := fact93 p; have f13 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell131 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact87 n21; have f8 := fact94 n21
  have f9 := fact15 n32; have f10 := fact91 p; have f11 := fact92 p; have f12 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell132 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact28 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact33 n12; have f9 := fact97 n22; have f10 := fact98 n22; have f11 := fact43 n41
  have f12 := fact86 p; have f13 := fact88 p; have f14 := fact95 p; have f15 := fact89 p
  have f16 := fact90 p; have f17 := fact91 p; have f18 := fact93 p; have f19 := fact106 p
  have f20 := fact99 p; have f21 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell133 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact29 h
  have f8 := fact97 n22; have f9 := fact15 n32; have f10 := fact44 n42; have f11 := fact114 p
  have f12 := fact91 p; have f13 := fact93 p; have f14 := fact99 p; have f15 := fact100 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell134 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact27 h; have f1 := fact14 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact71 n23; have f9 := fact101 n23; have f10 := fact15 n32; have f11 := fact92 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell135 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact29 h; have f8 := fact33 n12
  have f9 := fact31 n33; have f10 := fact116 p; have f11 := fact89 p; have f12 := fact113 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell136 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (p : Pos r 9) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact50 n13
  have f8 := fact108 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell137 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact117 n00; have f9 := fact118 n00; have f10 := fact119 n00; have f11 := fact120 p
  have f12 := fact121 p; have f13 := fact122 p; have f14 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell138 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact124 n01
  have f8 := fact125 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell139 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact126 n02
  have f8 := fact127 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell140 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact128 n03; have f10 := fact129 n03; have f11 := fact130 n03
  have f12 := fact120 p; have f13 := fact131 p; have f14 := fact132 p; have f15 := fact123 p
  have f16 := fact133 p; have f17 := fact134 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell141 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact135 n90
  have f8 := fact136 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell142 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact137 n91; have f9 := fact138 n91; have f10 := fact139 n91; have f11 := fact140 p
  have f12 := fact141 p; have f13 := fact142 p; have f14 := fact143 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell143 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact29 h; have f9 := fact144 n92; have f10 := fact145 n92; have f11 := fact146 n92
  have f12 := fact147 p; have f13 := fact148 p; have f14 := fact140 p; have f15 := fact142 p
  have f16 := fact149 p; have f17 := fact150 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell144 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact151 n93
  have f8 := fact152 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell145 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact119 n00; have f5 := fact153 p; have f6 := fact154 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell146 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact124 n01; have f7 := fact155 p
  have f8 := fact154 p; have f9 := fact156 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell147 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact157 n02; have f5 := fact153 p; have f6 := fact154 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell148 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact128 n03; have f7 := fact154 p
  have f8 := fact156 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell149 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact158 n90; have f5 := fact159 p; have f6 := fact160 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell150 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact137 n91; have f7 := fact161 p
  have f8 := fact160 p; have f9 := fact162 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell151 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact146 n92; have f5 := fact159 p; have f6 := fact160 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell152 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact151 n93; have f7 := fact160 p
  have f8 := fact162 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell153 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact117 n00; have f7 := fact163 p
  have f8 := fact164 p; have f9 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell154 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact166 n01; have f5 := fact167 p; have f6 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell155 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact126 n02
  have f8 := fact164 p; have f9 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell156 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact130 n03; have f5 := fact167 p; have f6 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell157 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact135 n90; have f7 := fact168 p
  have f8 := fact169 p; have f9 := fact170 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell158 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact139 n91; have f5 := fact171 p; have f6 := fact170 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell159 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact144 n92
  have f8 := fact169 p; have f9 := fact170 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell160 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact172 n93; have f5 := fact171 p; have f6 := fact170 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell161 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact117 n00
  have f8 := fact173 p; have f9 := fact174 p; have f10 := fact175 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell162 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact124 n01; have f7 := fact176 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell163 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact126 n02; have f7 := fact174 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell164 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact128 n03
  have f8 := fact175 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell165 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 8) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact135 n90; have f7 := fact177 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell166 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 8) : False := by
  have f0 := fact28 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact137 n91
  have f8 := fact178 p; have f9 := fact179 p; have f10 := fact180 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell167 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 8) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact144 n92
  have f8 := fact179 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell168 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 8) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact151 n93; have f7 := fact180 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n40 : Neg r 4 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell0 h n10 n30 p
  · exact cell1 h n31 n40
  · exact cell2 h n32 n40 p
  · exact cell3 h n10 n33 p

private theorem cover1 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n40 : Neg r 4 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell5 h n12 n30 n40 p
  · exact cell1 h n31 n40
  · exact cell2 h n32 n40 p
  · exact cell6 h n12 n33 n40 p

private theorem cover2 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (o1 : Outside r 1) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover0 h n10 n40 o3 p
  · exact cell4 h n11 n40
  · exact cover1 h n12 n40 o3 p
  · exact cell7 h n13 n40 p

private theorem cover3 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n43 : Neg r 4 3) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell10 h n10 n30 n43 p
  · exact cell11 h n10 n31 n43 p
  · exact cell12 h n32 n43
  · exact cell13 h n10 n33 n43 p

private theorem cover4 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n70 : Neg r 7 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell15 h n12 n20 n30 n43 p
  · exact cell16 h n31 n43 n70
  · exact cell12 h n32 n43
  · exact cell17 h n12 n20 n33 n43 p

private theorem cover5 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n70 : Neg r 7 0) (o1 : Outside r 1) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover3 h n10 n43 o3 p
  · exact cell14 h n11 n70
  · exact cover4 h n12 n20 n43 n70 o3 p
  · exact cell18 h n13 n43 n70 p

private theorem cover6 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n73 : Neg r 7 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell22 h n11 n50
  · exact cell23 h n20 n51
  · exact cell24 h n11 n20 n52 n73
  · exact cell25 h n11 n20 n53 p

private theorem cover7 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n73 : Neg r 7 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell27 h n13 n20 n43 n50 p
  · exact cell23 h n20 n51
  · exact cell28 h n52 n73
  · exact cell29 h n13 n20 n43 n53 n73 p

private theorem cover8 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n73 : Neg r 7 3) (o1 : Outside r 1) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell21 h n10 n43 n73 p
  · exact cover6 h n11 n20 n73 o5 p
  · exact cell26 h n12 n20 n43 n73 p
  · exact cover7 h n13 n20 n43 n73 o5 p

private theorem cover9 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover5 h n20 n43 n70 o1 o3 p
  · exact cell19 h n20 n43 n71
  · exact cell20 h n43 n72
  · exact cover8 h n20 n43 n73 o1 o5 p

private theorem cover10 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover2 h n40 o1 o3 p
  · exact cell8 h n20 n41 p
  · exact cell9 h n20 n42 p
  · exact cover9 h n20 n43 o1 o3 o5 o7 p

private theorem cover11 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell32 h n10 n30 p
  · exact cell33 h n10 n31 n80
  · exact cell34 h n10 n32 n60 p
  · exact cell35 h n10 n33 p

private theorem cover12 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n80 : Neg r 8 0) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell16 h n31 n43 n70
  · exact cell40 h n71 n80
  · exact cell20 h n43 n72
  · exact cell41 h n12 n73 p

private theorem cover13 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell1 h n31 n40
  · exact cell38 h n41 n80
  · exact cell39 h n23 n31 n42 n60
  · exact cover12 h n12 n31 n43 n80 o7 p

private theorem cover14 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (o3 : Outside r 3) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell37 h n12 n30 p
  · exact cover13 h n12 n23 n31 n60 n80 o4 o7 p
  · exact cell42 h n32 n60 n80 p
  · exact cell43 h n12 n33 p

private theorem cover15 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover11 h n10 n60 n80 o3 p
  · exact cell36 h n11 n23 n80
  · exact cover14 h n12 n23 n60 n80 o3 o4 o7 p
  · exact cell44 h n13 n60 n80 p

private theorem cover16 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n50 : Neg r 5 0) (n83 : Neg r 8 3) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell47 h n10 n30 n50 p
  · exact cell48 h n10 n31 n50
  · exact cell49 h n32 n50 n83 p
  · exact cell50 h n10 n33 n50 p

private theorem cover17 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n50 : Neg r 5 0) (n83 : Neg r 8 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell52 h n31 n50 n70 n83
  · exact cell53 h n50 n71
  · exact cell54 h n31 n50 n72 n83
  · exact cell41 h n12 n73 p

private theorem cover18 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n50 : Neg r 5 0) (n83 : Neg r 8 3) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell51 h n12 n30 n83 p
  · exact cover17 h n12 n31 n50 n83 o7 p
  · exact cell49 h n32 n50 n83 p
  · exact cell55 h n12 n33 n83 p

private theorem cover19 {r : Register} (h : Hyp r) (n50 : Neg r 5 0) (n60 : Neg r 6 0) (n83 : Neg r 8 3) (o1 : Outside r 1) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover16 h n10 n50 n83 o3 p
  · exact cell22 h n11 n50
  · exact cover18 h n12 n50 n83 o3 o7 p
  · exact cell56 h n13 n50 n60 n83 p

private theorem cover20 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (n60 : Neg r 6 0) (n83 : Neg r 8 3) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell59 h n10 n53 p
  · exact cell60 h n11 n53 n60 n83 p
  · exact cell61 h n12 n53 n83
  · exact cell62 h n13 n53 n60 n83 p

private theorem cover21 {r : Register} (h : Hyp r) (n60 : Neg r 6 0) (n83 : Neg r 8 3) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cover19 h n50 n60 n83 o1 o3 o7 p
  · exact cell57 h n51 n60
  · exact cell58 h n52 n83
  · exact cover20 h n53 n60 n83 o1 p

private theorem cover22 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n60 : Neg r 6 0) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover15 h n23 n60 n80 o1 o3 o4 o7 p
  · exact cell45 h n60 n81 p
  · exact cell46 h n60 n82 p
  · exact cover21 h n60 n83 o1 o3 o5 o7 p

private theorem cover23 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n63 : Neg r 6 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell22 h n11 n50
  · exact cell66 h n51 n63 p
  · exact cell67 h n52 n63
  · exact cell68 h n11 n53 n63 p

private theorem cover24 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n63 : Neg r 6 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell70 h n13 n23 n50 p
  · exact cell66 h n51 n63 p
  · exact cell67 h n52 n63
  · exact cell71 h n13 n53 n63 p

private theorem cover25 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n63 : Neg r 6 3) (o1 : Outside r 1) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell65 h n10 n63 p
  · exact cover23 h n11 n63 o5 p
  · exact cell69 h n12 n63 p
  · exact cover24 h n13 n23 n63 o5 p

private theorem cover26 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover22 h n23 n60 o1 o3 o4 o5 o7 o8 p
  · exact cell63 h n61 p
  · exact cell64 h n62 p
  · exact cover25 h n23 n63 o1 o5 p

private theorem cover27 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover10 h n20 o1 o3 o4 o5 o7 p
  · exact cell30 h n21 p
  · exact cell31 h n22 p
  · exact cover26 h n23 o1 o3 o4 o5 o6 o7 o8 p

private theorem cover28 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (n51 : Neg r 5 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell57 h n51 n60
  · exact cell74 h n11 n21 n51 n61 p
  · exact cell75 h n21 n62 p
  · exact cell76 h n11 n51 n63 p

private theorem cover29 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell57 h n51 n60
  · exact cell78 h n11 n23 n51 n61 p
  · exact cell79 h n23 n51 n62 p
  · exact cell76 h n11 n51 n63 p

private theorem cover30 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n51 : Neg r 5 1) (o2 : Outside r 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell73 h n20 n51
  · exact cover28 h n11 n21 n51 o6 p
  · exact cell77 h n11 n22 n51 p
  · exact cover29 h n11 n23 n51 o6 p

private theorem cover31 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (n52 : Neg r 5 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell81 h n11 n21 n60
  · exact cell82 h n21 n52 n61 p
  · exact cell83 h n21 n62 p
  · exact cell67 h n52 n63

private theorem cover32 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell85 h n71 n80
  · exact cell86 h n52 n60 n81
  · exact cell87 h n23 n82 p
  · exact cell58 h n52 n83

private theorem cover33 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n71 : Neg r 7 1) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover32 h n23 n52 n60 n71 o8 p
  · exact cell88 h n11 n23 n52 n61 n71 p
  · exact cell89 h n11 n23 n52 n62 n71 p
  · exact cell67 h n52 n63

private theorem cover34 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell80 h n11 n20 n52 n71 p
  · exact cover31 h n11 n21 n52 o6 p
  · exact cell84 h n11 n22 n52 n71 p
  · exact cover33 h n11 n23 n52 n71 o6 o8 p

private theorem cover35 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell81 h n11 n21 n60
  · exact cell91 h n21 n41 n52 n61 p
  · exact cell92 h n21 n41 n52 n62 p
  · exact cell93 h n52 n63 n72 p

private theorem cover36 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell95 h n41 n80
  · exact cell86 h n52 n60 n81
  · exact cell87 h n23 n82 p
  · exact cell58 h n52 n83

private theorem cover37 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover36 h n23 n41 n52 n60 o8 p
  · exact cell96 h n23 n61 n72 p
  · exact cell97 h n23 n62 n72 p
  · exact cell98 h n23 n52 n63 n72

private theorem cover38 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (o2 : Outside r 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell90 h n20 n41 n52 n72 p
  · exact cover35 h n11 n21 n41 n52 n72 o6 p
  · exact cell94 h n11 n22 n41 n52 n72 p
  · exact cover37 h n23 n41 n52 n72 o6 o8 p

private theorem cover39 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell99 h n20 n42 n52 n72 p
  · exact cell100 h n21 n42 n52 p
  · exact cell101 h n22 n42 n52 n72 p
  · exact cell102 h n23 n42 n72

private theorem cover40 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell4 h n11 n40
  · exact cover38 h n11 n41 n52 n72 o2 o6 o8 p
  · exact cover39 h n42 n52 n72 o2 p
  · exact cell20 h n43 n72

private theorem cover41 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell14 h n11 n70
  · exact cover34 h n11 n52 n71 o2 o6 o8 p
  · exact cover40 h n11 n52 n72 o2 o4 o6 o8 p
  · exact cell28 h n52 n73

private theorem cover42 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell22 h n11 n50
  · exact cover30 h n11 n51 o2 o6 p
  · exact cover41 h n11 n52 o2 o4 o6 o7 o8 p
  · exact cell103 h n11 n53 p

private theorem cover43 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell107 h n21 n60 n71
  · exact cell108 h n21 n61 n71 p
  · exact cell83 h n21 n62 p
  · exact cell109 h n31 n63 n71 p

private theorem cover44 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell40 h n71 n80
  · exact cell86 h n52 n60 n81
  · exact cell112 h n12 n23 n60 n82
  · exact cell58 h n52 n83

private theorem cover45 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (o5 : Outside r 5) (o8 : Outside r 8) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell111 h n50 n71
  · exact cell57 h n51 n60
  · exact cover44 h n12 n23 n52 n60 n71 o8
  · exact cell113 h n12 n53 n60 n71

private theorem cover46 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o5 : Outside r 5) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover45 h n12 n23 n60 n71 o5 o8
  · exact cell114 h n23 n61 p
  · exact cell115 h n23 n62 p
  · exact cell109 h n31 n63 n71 p

private theorem cover47 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (o5 : Outside r 5) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell106 h n12 n20 n31 n71 p
  · exact cover43 h n21 n31 n71 o6 p
  · exact cell110 h n22 n31 n71 p
  · exact cover46 h n12 n23 n31 n71 o5 o6 o8 p

private theorem cover48 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n72 : Neg r 7 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell117 h n21 n41 n60
  · exact cell118 h n21 n41 n61 p
  · exact cell119 h n21 n41 n62 p
  · exact cell120 h n41 n63 n72 p

private theorem cover49 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n41 : Neg r 4 1) (n60 : Neg r 6 0) (n72 : Neg r 7 2) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell95 h n41 n80
  · exact cell122 h n41 n60 n72 n81
  · exact cell87 h n23 n82 p
  · exact cell123 h n41 n60 n72 n83

private theorem cover50 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n41 : Neg r 4 1) (n72 : Neg r 7 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover49 h n23 n41 n60 n72 o8 p
  · exact cell96 h n23 n61 n72 p
  · exact cell97 h n23 n62 n72 p
  · exact cell120 h n41 n63 n72 p

private theorem cover51 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n72 : Neg r 7 2) (o2 : Outside r 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell116 h n20 n41 n72 p
  · exact cover48 h n21 n41 n72 o6 p
  · exact cell121 h n22 n31 n41 n72 p
  · exact cover50 h n23 n41 n72 o6 o8 p

private theorem cover52 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell124 h n20 n31 n42 n72 p
  · exact cell125 h n21 n42 p
  · exact cell126 h n22 n31 n42 n72 p
  · exact cell102 h n23 n42 n72

private theorem cover53 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell1 h n31 n40
  · exact cover51 h n31 n41 n72 o2 o6 o8 p
  · exact cover52 h n31 n42 n72 o2 p
  · exact cell20 h n43 n72

private theorem cover54 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell105 h n31 n70 p
  · exact cover47 h n12 n31 n71 o2 o5 o6 o8 p
  · exact cover53 h n31 n72 o2 o4 o6 o8 p
  · exact cell127 h n31 n73 p

private theorem cover55 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell128 h n32 n40 p
  · exact cell129 h n20 n41 p
  · exact cell130 h n20 n32 n42 p
  · exact cell12 h n32 n43

private theorem cover56 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell128 h n32 n40 p
  · exact cell132 h n12 n22 n41 p
  · exact cell133 h n22 n32 n42 p
  · exact cell12 h n32 n43

private theorem cover57 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (o2 : Outside r 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover55 h n20 n32 o4 p
  · exact cell131 h n21 n32 p
  · exact cover56 h n12 n22 n32 o4 p
  · exact cell134 h n23 n32 p

private theorem cover58 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell104 h n30 p
  · exact cover54 h n12 n31 o2 o4 o5 o6 o7 o8 p
  · exact cover57 h n12 n32 o2 o4 p
  · exact cell135 h n12 n33 p

private theorem cover59 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell72 h n10 p
  · exact cover42 h n11 o2 o4 o5 o6 o7 o8 p
  · exact cover58 h n12 o2 o3 o4 o5 o6 o7 o8 p
  · exact cell136 h n13 p

private theorem cover60 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell137 h n00 p
  · exact cell138 h n01 p
  · exact cell139 h n02 p
  · exact cell140 h n03 p

private theorem cover61 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell141 h n90 p
  · exact cell142 h n91 p
  · exact cell143 h n92 p
  · exact cell144 h n93 p

private theorem cover62 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell145 h n00 p
  · exact cell146 h n01 p
  · exact cell147 h n02 p
  · exact cell148 h n03 p

private theorem cover63 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell149 h n90 p
  · exact cell150 h n91 p
  · exact cell151 h n92 p
  · exact cell152 h n93 p

private theorem cover64 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell153 h n00 p
  · exact cell154 h n01 p
  · exact cell155 h n02 p
  · exact cell156 h n03 p

private theorem cover65 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell157 h n90 p
  · exact cell158 h n91 p
  · exact cell159 h n92 p
  · exact cell160 h n93 p

private theorem cover66 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell161 h n00 p
  · exact cell162 h n01 p
  · exact cell163 h n02 p
  · exact cell164 h n03 p

private theorem cover67 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell165 h n90 p
  · exact cell166 h n91 p
  · exact cell167 h n92 p
  · exact cell168 h n93 p

private theorem valid {r : Register} (h : Regular r true 1) (i : Fin 10) (j : Fin 4) :
    ((Piece r i.val).line r true 1 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,mixed,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk,Fin.ext_iff] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r true 1) :
    (Piece r 1).contains r true 1 ∨ (Piece r 2).contains r true 1 ∨ (Piece r 3).contains r true 1 ∨ (Piece r 4).contains r true 1 ∨ (Piece r 5).contains r true 1 ∨ (Piece r 6).contains r true 1 ∨ (Piece r 7).contains r true 1 ∨ (Piece r 8).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r true 1 (valid h.regular 0) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r true 1 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover60 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r true 1 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover61 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r true 1 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover62 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r true 1 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover63 h (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r true 1 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover64 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r true 1 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover65 h (outside 9 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r true 1 (valid h.regular 7) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover66 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r true 1 (valid h.regular 8) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover67 h (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r true 1) :
    (Piece r 1).contains r true 1 ∨ (Piece r 2).contains r true 1 ∨ (Piece r 3).contains r true 1 ∨ (Piece r 4).contains r true 1 ∨ (Piece r 5).contains r true 1 ∨ (Piece r 6).contains r true 1 ∨ (Piece r 7).contains r true 1 ∨ (Piece r 8).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r true 1 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover59 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r true 1) (multiple : r.M ∣ r.S) (scaleRun : r.S=r.M)
    (lattice : ∀ i : Fin 10, (mixed r true 1 false i.val).lattice r (-1) true 1) :
    ((mixed r true 1 false 0).contains r true 1 ∨ (mixed r true 1 false 9).contains r true 1) ↔ ∃ i : Fin 8, (mixed r true 1 false (i.val+1)).contains r true 1 := by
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

end FLatticePaper.Tiles.MixedRegisterOddOneReverseMidOdd
