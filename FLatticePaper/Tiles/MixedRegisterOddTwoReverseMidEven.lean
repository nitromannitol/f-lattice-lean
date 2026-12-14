import FLatticePaper.Tiles.CorrectedMixedDiagram
import Mathlib.Tactic.ClearExcept

/-! The odd mixed alternate diagram, with prefix letter 2, previous sign 1,
sector 1, and even physical parity. -/

namespace FLatticePaper.Tiles.MixedRegisterOddTwoReverseMidEven

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram CorrectedMixedDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := mixed r false 1 false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r false 1 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r false 1 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r false 1
  multiple : r.M ∣ r.S
  scaleRun : r.S=r.M
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r 1 false 1

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 10) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,mixed,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Hyp r) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Hyp r) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact2 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact3 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact4 {r : Register} (b0 : Hyp r) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact5 {r : Register} (b0 : Hyp r) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact6 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact7 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.X + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact8 {r : Register} (b0 : Neg r 3 0) :
    r.Y - 1 + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact12 {r : Register} (b0 : Neg r 1 1) :
    2 * r.T ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact13 {r : Register} (b0 : Hyp r) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact14 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact15 {r : Register} (b0 : Neg r 1 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact16 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (1 + (r.M + 1)) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact17 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact18 {r : Register} (b0 : Pos r 0) :
    -1 < r.X ∨ r.Y + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact19 {r : Register} (b0 : Neg r 1 3) :
    r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact20 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact21 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 2 * r.n < 1 ∨ r.T < r.X + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact22 {r : Register} (b0 : Neg r 3 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact23 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact24 {r : Register} (b0 : Neg r 1 1) :
    2 * r.T < r.Y + (r.d - r.n) ∨ r.X + r.d < 1 := by
  normalize_fact b0 5

private theorem fact25 {r : Register} (b0 : Neg r 5 0) :
    r.Y - 2 * r.T + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact26 {r : Register} (b0 : Pos r 0) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact27 {r : Register} (b0 : Neg r 5 1) :
    r.M < r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact28 {r : Register} (b0 : Neg r 5 2) :
    r.X < 1 := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Neg r 5 3) :
    r.M + r.n < r.X - 1 := by
  normalize_fact b0 0

private theorem fact30 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact31 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact32 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact33 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact34 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact35 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact36 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact37 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact38 {r : Register} (b0 : Hyp r) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact39 {r : Register} (b0 : Hyp r) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact40 {r : Register} (b0 : Hyp r) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact41 {r : Register} (b0 : Neg r 1 2) :
    r.X < 1 ∨ 2 * r.T < r.Y := by
  normalize_fact b0 6

private theorem fact42 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -(4 * (r.M + r.T)) := by
  normalize_fact b0 0 1

private theorem fact43 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -(3 * (r.M + r.T)) := by
  normalize_fact b0 0 2

private theorem fact44 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -(2 * (r.M + r.T)) := by
  normalize_fact b0 0 3

private theorem fact45 {r : Register} (b0 : Pos r 0) :
    -2 < r.X ∨ r.Y ≤ -(2 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    r.X ≤ r.M + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact47 {r : Register} (b0 : Neg r 1 3) :
    r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact48 {r : Register} (b0 : Neg r 3 3) :
    r.M + r.n < r.X - r.T := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : Pos r 0) :
    r.X < 1 + (r.M + r.T) + r.n ∨ 1 - (r.Y + (r.d + r.n)) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact50 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (1 + (r.M + 1)) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Neg r 4 2) :
    r.X < r.T + r.T := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Pos r 0) :
    -4 < r.X ∨ r.Y ≤ -(4 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact53 {r : Register} (b0 : Pos r 0) :
    -3 < r.X ∨ r.Y ≤ -(3 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact54 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < 1 + (r.M + 2 * r.T) ∨ 1 - (r.X + r.d) + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact55 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < 4 + (r.M + 2 * r.T) ∨ 4 * (r.M + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 1

private theorem fact56 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < 3 + (r.M + 2 * r.T) ∨ 3 * (r.M + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact57 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < 2 + (r.M + 2 * r.T) ∨ 2 * (r.M + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 3

private theorem fact58 {r : Register} (b0 : Neg r 4 3) :
    r.M + r.n < r.X - (r.T + r.T) := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact60 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact61 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (2 * r.T + (r.M + 1)) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + r.M + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Neg r 6 1) :
    r.M < r.Y - (2 * r.T + (r.M + 1)) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T - (r.Y - (r.M + r.M + 1) + (r.d - r.n)) < -1 ∨ r.X - (r.M + r.T) + r.d < r.T + 1 := by
  normalize_fact b0 4

private theorem fact65 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) + (r.d - r.n) < 4 + (r.M + 2 * r.T) ∨ 4 * (r.M + r.T) + 1 ≤ r.X - r.T + r.d := by
  normalize_fact b0 1 1

private theorem fact66 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) + (r.d - r.n) < 3 + (r.M + 2 * r.T) ∨ 3 * (r.M + r.T) + 1 ≤ r.X - r.T + r.d := by
  normalize_fact b0 1 2

private theorem fact67 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) + (r.d - r.n) < 2 + (r.M + 2 * r.T) ∨ 2 * (r.M + r.T) + 1 ≤ r.X - r.T + r.d := by
  normalize_fact b0 1 3

private theorem fact68 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) + (r.d - r.n) < 1 + (r.M + 2 * r.T) ∨ 1 - (r.X - r.T + r.d) + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact69 {r : Register} (b0 : Pos r 9) :
    r.X ≤ r.M + r.T + 4 + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact70 {r : Register} (b0 : Neg r 2 2) :
    r.X ≤ 4 + (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact71 {r : Register} (b0 : Neg r 2 3) :
    r.T - (r.X - (r.M + r.T) + -r.n) < -1 ∨ r.Y - (r.M + r.M + 1) + (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact72 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 2 + (r.M + r.T) + r.n ∨ 2 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + 1) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact73 {r : Register} (b0 : Neg r 6 2) :
    r.X < 1 + r.T := by
  normalize_fact b0 0

private theorem fact74 {r : Register} (b0 : Pos r 9) :
    r.T < r.X ∨ r.Y ≤ r.M + 1 := by
  normalize_fact b0 2 5

private theorem fact75 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + r.M + 1) + 2 * r.n < 1 ∨ r.T < r.X - (r.M + r.T) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact76 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 1 + (r.M + r.T) + r.n ∨ 1 - (r.Y - (r.M + 1) + (r.d + r.n)) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact77 {r : Register} (b0 : Neg r 6 3) :
    r.M + r.n < r.X - (1 + r.T) := by
  normalize_fact b0 0

private theorem fact78 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T < r.Y - (r.M + r.M + 1) + (r.d - r.n) ∨ r.X - (r.M + r.T) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact79 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) < 1 ∨ 2 * r.T < r.Y - (r.M + r.M + 1) := by
  normalize_fact b0 6

private theorem fact80 {r : Register} (b0 : Neg r 2 3) :
    r.T + r.n < r.X - (r.M + r.T) ∨ r.Y - (r.M + r.M + 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact81 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 3 + (r.M + r.T) + r.n ∨ 3 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + 1) + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact82 {r : Register} (b0 : Pos r 9) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact83 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 4 + (r.M + r.T) + r.n ∨ 4 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + 1) + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact84 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact85 {r : Register} (b0 : Pos r 9) :
    r.T < 4 + r.X ∨ 4 * (r.M + 2 * r.T) + r.Y ≤ r.M + 1 := by
  normalize_fact b0 2 1

private theorem fact86 {r : Register} (b0 : Pos r 9) :
    r.T < 3 + r.X ∨ 3 * (r.M + 2 * r.T) + r.Y ≤ r.M + 1 := by
  normalize_fact b0 2 2

private theorem fact87 {r : Register} (b0 : Pos r 9) :
    r.T < 2 + r.X ∨ 2 * (r.M + 2 * r.T) + r.Y ≤ r.M + 1 := by
  normalize_fact b0 2 3

private theorem fact88 {r : Register} (b0 : Pos r 9) :
    r.T < 1 + r.X ∨ r.Y - (r.M + 1) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact89 {r : Register} (b0 : Pos r 9) :
    0 < r.Y - (r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact90 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact91 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.X + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact92 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n < 1 ∨ r.M + r.T < r.X + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact93 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact94 {r : Register} (b0 : Pos r 1) :
    0 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact95 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact96 {r : Register} (b0 : Pos r 1) :
    r.X < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact97 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact99 {r : Register} (b0 : Pos r 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact100 {r : Register} (b0 : Neg r 0 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Neg r 0 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact102 {r : Register} (b0 : Neg r 0 2) :
    r.X < 1 ∨ r.M + 2 * r.T < r.Y := by
  normalize_fact b0 6

private theorem fact103 {r : Register} (b0 : Pos r 1) :
    r.Y + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact104 {r : Register} (b0 : Pos r 1) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact105 {r : Register} (b0 : Pos r 1) :
    -1 < r.X ∨ r.Y ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact106 {r : Register} (b0 : Pos r 1) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact107 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact108 {r : Register} (b0 : Pos r 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact109 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact110 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.Y - (r.M + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact111 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact112 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y - (r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact113 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T - (r.Y - (r.M + 1) + (r.d - r.n)) < -1 ∨ -r.T < 1 - (r.X - r.T + r.d) + r.M := by
  normalize_fact b0 4

private theorem fact114 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d < 1 := by
  normalize_fact b0 5

private theorem fact115 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + r.T) + r.d := by
  normalize_fact b0 1 3

private theorem fact116 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + r.T) + r.d := by
  normalize_fact b0 1 4

private theorem fact117 {r : Register} (b0 : Pos r 2) :
    r.M + r.T < r.X ∨ r.Y ≤ r.M + r.M + 1 := by
  normalize_fact b0 2 5

private theorem fact118 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.T + 4 + r.n + (r.M + r.T) := by
  normalize_fact b0 3 0

private theorem fact119 {r : Register} (b0 : Neg r 9 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact120 {r : Register} (b0 : Pos r 2) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact121 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact122 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T - (r.X - r.T + -r.n) < -1 ∨ -(2 * r.T) < 1 - (r.Y - (r.M + 1) + (r.d + r.n)) + r.M := by
  normalize_fact b0 4

private theorem fact123 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T + r.n < r.X - r.T ∨ r.Y - (r.M + 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact124 {r : Register} (b0 : Pos r 2) :
    0 < r.Y - (r.M + r.M + 1) + 2 * r.n ∨ r.X - (r.M + r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact125 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + r.T) + r.d := by
  normalize_fact b0 1 2

private theorem fact126 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + r.M + 1) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact127 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + r.M + 1) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact128 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact129 {r : Register} (b0 : Pos r 3) :
    r.X ≤ r.M + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact130 {r : Register} (b0 : Pos r 3) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact131 {r : Register} (b0 : Pos r 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact132 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact133 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + 2 * r.n < 1 ∨ r.M + r.T < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact134 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (1 + (r.M + 1)) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact135 {r : Register} (b0 : Pos r 4) :
    r.X ≤ r.M + r.n + (r.T + r.T) := by
  normalize_fact b0 3 0

private theorem fact136 {r : Register} (b0 : Pos r 4) :
    r.Y - (1 + (r.M + 1)) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact137 {r : Register} (b0 : Pos r 4) :
    r.T + r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact138 {r : Register} (b0 : Pos r 5) :
    0 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact139 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T < r.Y + (r.d - r.n) ∨ r.X + r.d < 1 := by
  normalize_fact b0 5

private theorem fact140 {r : Register} (b0 : Pos r 5) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact141 {r : Register} (b0 : Pos r 5) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact142 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.M + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact143 {r : Register} (b0 : Pos r 6) :
    0 ≤ r.Y - (2 * r.T + (r.M + 1)) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact144 {r : Register} (b0 : Pos r 6) :
    r.Y - (2 * r.T + (r.M + 1)) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact145 {r : Register} (b0 : Pos r 6) :
    1 + r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact146 {r : Register} (b0 : Neg r 9 2) :
    r.X - r.T < 1 ∨ r.M + 2 * r.T < r.Y - (r.M + 1) := by
  normalize_fact b0 6

private theorem fact147 {r : Register} (b0 : Pos r 6) :
    r.X ≤ r.M + r.n + (1 + r.T) := by
  normalize_fact b0 3 0

private theorem cell0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10; have f8 := fact8 n30
  have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n30 : Neg r 3 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact12 n11; have f7 := fact8 n30; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact14 h; have f9 := fact15 n12; have f10 := fact8 n30; have f11 := fact16 n40
  have f12 := fact9 p; have f13 := fact17 p; have f14 := fact11 p; have f15 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 n13
  have f8 := fact8 n30; have f9 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact4 h; have f2 := fact20 n31; have f3 := fact16 n40
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10; have f8 := fact21 n10
  have f9 := fact22 n32; have f10 := fact9 p; have f11 := fact10 p; have f12 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 n11; have f7 := fact24 n11
  have f8 := fact25 n50; have f9 := fact26 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact16 n40; have f7 := fact27 n51
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 n11; have f7 := fact28 n52
  have f8 := fact26 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 n11; have f7 := fact22 n32
  have f8 := fact16 n40; have f9 := fact29 n53; have f10 := fact30 p; have f11 := fact31 h
  have f12 := fact32 h; have f13 := fact33 h; have f14 := fact34 h; have f15 := fact35 h
  have f16 := fact36 h; have f17 := fact37 h; have f18 := fact38 h; have f19 := fact39 h
  have f20 := fact40 h; have f21 := fact6 h; have f22 := fact2 h; have f23 := fact23 h
  have f24 := fact14 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact15 n12; have f9 := fact41 n12; have f10 := fact16 n40; have f11 := fact25 n50
  have f12 := fact30 p; have f13 := fact42 p; have f14 := fact43 p; have f15 := fact44 p
  have f16 := fact9 p; have f17 := fact11 p; have f18 := fact18 p; have f19 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact23 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact15 n12; have f9 := fact22 n32; have f10 := fact16 n40; have f11 := fact28 n52
  have f12 := fact30 p; have f13 := fact9 p; have f14 := fact11 p; have f15 := fact45 p
  have f16 := fact18 p; have f17 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact22 n32; have f6 := fact29 n53; have f7 := fact46 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 n13
  have f8 := fact47 n13; have f9 := fact22 n32; have f10 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact48 n33; have f7 := fact16 n40
  have f8 := fact49 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact50 n41; have f7 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (n42 : Neg r 4 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10
  have f8 := fact8 n30; have f9 := fact51 n42; have f10 := fact25 n50; have f11 := fact44 p
  have f12 := fact9 p; have f13 := fact10 p; have f14 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact20 n31; have f6 := fact25 n50; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10
  have f8 := fact21 n10; have f9 := fact22 n32; have f10 := fact51 n42; have f11 := fact25 n50
  have f12 := fact44 p; have f13 := fact9 p; have f14 := fact10 p; have f15 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact48 n33; have f6 := fact51 n42; have f7 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n42 : Neg r 4 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact15 n12; have f9 := fact41 n12; have f10 := fact51 n42; have f11 := fact25 n50
  have f12 := fact44 p; have f13 := fact9 p; have f14 := fact11 p; have f15 := fact52 p
  have f16 := fact53 p; have f17 := fact45 p; have f18 := fact18 p; have f19 := fact26 p
  have f20 := fact46 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact51 n42; have f6 := fact27 n51; have f7 := fact54 p; have f8 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10
  have f8 := fact51 n42; have f9 := fact28 n52; have f10 := fact9 p; have f11 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact13 h; have f1 := fact40 h; have f2 := fact23 h; have f3 := fact0 h
  have f4 := fact1 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact4 h; have f8 := fact5 h
  have f9 := fact6 h; have f10 := fact14 h; have f11 := fact15 n12; have f12 := fact51 n42
  have f13 := fact28 n52; have f14 := fact9 p; have f15 := fact55 p; have f16 := fact56 p
  have f17 := fact57 p; have f18 := fact54 p; have f19 := fact11 p; have f20 := fact52 p
  have f21 := fact53 p; have f22 := fact45 p; have f23 := fact18 p; have f24 := fact26 p
  have f25 := fact46 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n52 : Neg r 5 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 n13; have f7 := fact28 n52
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n53 : Neg r 5 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact51 n42; have f6 := fact29 n53; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact58 n43; have f7 := fact46 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact8 n30
  have f8 := fact59 p; have f9 := fact60 p; have f10 := fact31 h; have f11 := fact32 h
  have f12 := fact33 h; have f13 := fact34 h; have f14 := fact35 h; have f15 := fact36 h
  have f16 := fact37 h; have f17 := fact38 h; have f18 := fact39 h; have f19 := fact40 h
  have f20 := fact2 h; have f21 := fact23 h; have f22 := fact14 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n51 : Neg r 5 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact4 h; have f2 := fact27 n51; have f3 := fact61 n60
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n61 : Neg r 6 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact62 n20; have f7 := fact63 n61
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact14 h
  have f8 := fact64 n21; have f9 := fact27 n51; have f10 := fact63 n61; have f11 := fact60 p
  have f12 := fact65 p; have f13 := fact66 p; have f14 := fact67 p; have f15 := fact68 p
  have f16 := fact69 p; have f17 := fact31 h; have f18 := fact32 h; have f19 := fact33 h
  have f20 := fact34 h; have f21 := fact35 h; have f22 := fact36 h; have f23 := fact37 h
  have f24 := fact38 h; have f25 := fact39 h; have f26 := fact40 h; have f27 := fact6 h
  have f28 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact70 n22; have f7 := fact63 n61
  have f8 := fact68 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact14 h
  have f8 := fact71 n23; have f9 := fact20 n31; have f10 := fact27 n51; have f11 := fact63 n61
  have f12 := fact60 p; have f13 := fact65 p; have f14 := fact66 p; have f15 := fact67 p
  have f16 := fact69 p; have f17 := fact72 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact20 n31
  have f4 := fact27 n51; have f5 := fact73 n62; have f6 := fact74 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact62 n20; have f7 := fact75 n20
  have f8 := fact50 n41; have f9 := fact76 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (n63 : Neg r 6 3) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact62 n20; have f6 := fact20 n31; have f7 := fact51 n42
  have f8 := fact27 n51; have f9 := fact77 n63; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact62 n20; have f7 := fact58 n43
  have f8 := fact76 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact14 h
  have f8 := fact64 n21; have f9 := fact78 n21; have f10 := fact27 n51; have f11 := fact77 n63
  have f12 := fact60 p; have f13 := fact65 p; have f14 := fact66 p; have f15 := fact67 p
  have f16 := fact68 p; have f17 := fact69 p; have f18 := fact31 h; have f19 := fact32 h
  have f20 := fact33 h; have f21 := fact34 h; have f22 := fact35 h; have f23 := fact36 h
  have f24 := fact37 h; have f25 := fact38 h; have f26 := fact39 h; have f27 := fact40 h
  have f28 := fact6 h; have f29 := fact23 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact40 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact70 n22
  have f8 := fact79 n22; have f9 := fact77 n63; have f10 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n41 : Neg r 4 1) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact14 h
  have f8 := fact71 n23; have f9 := fact80 n23; have f10 := fact50 n41; have f11 := fact27 n51
  have f12 := fact60 p; have f13 := fact65 p; have f14 := fact66 p; have f15 := fact67 p
  have f16 := fact69 p; have f17 := fact72 p; have f18 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact51 n42; have f6 := fact77 n63; have f7 := fact69 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact14 h
  have f8 := fact71 n23; have f9 := fact20 n31; have f10 := fact58 n43; have f11 := fact27 n51
  have f12 := fact77 n63; have f13 := fact60 p; have f14 := fact65 p; have f15 := fact66 p
  have f16 := fact67 p; have f17 := fact69 p; have f18 := fact81 p; have f19 := fact72 p
  have f20 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact28 n52; have f7 := fact82 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact50 n41; have f6 := fact61 n60; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n53 : Neg r 5 3) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact64 n21
  have f8 := fact50 n41; have f9 := fact29 n53; have f10 := fact63 n61; have f11 := fact66 p
  have f12 := fact67 p; have f13 := fact68 p; have f14 := fact69 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact29 n53; have f6 := fact73 n62; have f7 := fact69 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n53 : Neg r 5 3) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact64 n21
  have f8 := fact78 n21; have f9 := fact50 n41; have f10 := fact29 n53; have f11 := fact77 n63
  have f12 := fact66 p; have f13 := fact67 p; have f14 := fact68 p; have f15 := fact69 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact70 n22; have f7 := fact79 n22
  have f8 := fact77 n63; have f9 := fact68 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact14 h; have f9 := fact71 n23; have f10 := fact80 n23; have f11 := fact20 n31
  have f12 := fact50 n41; have f13 := fact29 n53; have f14 := fact66 p; have f15 := fact67 p
  have f16 := fact82 p; have f17 := fact69 p; have f18 := fact83 p; have f19 := fact81 p
  have f20 := fact72 p; have f21 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact64 n21
  have f8 := fact58 n43; have f9 := fact29 n53; have f10 := fact67 p; have f11 := fact69 p
  have f12 := fact76 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact70 n22; have f7 := fact58 n43
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact14 h; have f9 := fact71 n23; have f10 := fact20 n31; have f11 := fact58 n43
  have f12 := fact29 n53; have f13 := fact67 p; have f14 := fact82 p; have f15 := fact69 p
  have f16 := fact83 p; have f17 := fact81 p; have f18 := fact72 p; have f19 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact14 h; have f9 := fact22 n32; have f10 := fact84 p; have f11 := fact60 p
  have f12 := fact65 p; have f13 := fact66 p; have f14 := fact67 p; have f15 := fact68 p
  have f16 := fact82 p; have f17 := fact85 p; have f18 := fact86 p; have f19 := fact87 p
  have f20 := fact88 p; have f21 := fact69 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact48 n33; have f7 := fact16 n40
  have f8 := fact89 p; have f9 := fact69 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact62 n20; have f7 := fact75 n20; have f8 := fact50 n41
  have f9 := fact76 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact48 n33; have f7 := fact51 n42; have f8 := fact69 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n33 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact64 n21; have f8 := fact78 n21
  have f9 := fact48 n33; have f10 := fact67 p; have f11 := fact68 p; have f12 := fact69 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact70 n22; have f7 := fact79 n22
  have f8 := fact48 n33; have f9 := fact68 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact14 h; have f9 := fact71 n23; have f10 := fact80 n23; have f11 := fact50 n41
  have f12 := fact60 p; have f13 := fact65 p; have f14 := fact66 p; have f15 := fact67 p
  have f16 := fact82 p; have f17 := fact69 p; have f18 := fact83 p; have f19 := fact81 p
  have f20 := fact72 p; have f21 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact13 h; have f1 := fact40 h; have f2 := fact23 h; have f3 := fact0 h
  have f4 := fact1 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact4 h; have f8 := fact5 h
  have f9 := fact6 h; have f10 := fact14 h; have f11 := fact71 n23; have f12 := fact48 n33
  have f13 := fact58 n43; have f14 := fact89 p; have f15 := fact67 p; have f16 := fact82 p
  have f17 := fact69 p; have f18 := fact83 p; have f19 := fact81 p; have f20 := fact72 p
  have f21 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact13 h; have f1 := fact23 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact90 n00; have f10 := fact91 n00; have f11 := fact92 n00; have f12 := fact93 p
  have f13 := fact94 p; have f14 := fact95 p; have f15 := fact96 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact97 n01
  have f8 := fact98 p; have f9 := fact99 p; have f10 := fact31 h; have f11 := fact32 h
  have f12 := fact33 h; have f13 := fact34 h; have f14 := fact35 h; have f15 := fact36 h
  have f16 := fact37 h; have f17 := fact38 h; have f18 := fact39 h; have f19 := fact40 h
  have f20 := fact2 h; have f21 := fact23 h; have f22 := fact14 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact100 n02; have f9 := fact101 n02; have f10 := fact102 n02; have f11 := fact93 p
  have f12 := fact103 p; have f13 := fact104 p; have f14 := fact95 p; have f15 := fact105 p
  have f16 := fact106 p; have f17 := fact31 h; have f18 := fact32 h; have f19 := fact33 h
  have f20 := fact34 h; have f21 := fact35 h; have f22 := fact36 h; have f23 := fact37 h
  have f24 := fact38 h; have f25 := fact39 h; have f26 := fact40 h; have f27 := fact23 h
  have f28 := fact14 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact107 n03
  have f8 := fact98 p; have f9 := fact99 p; have f10 := fact108 p; have f11 := fact31 h
  have f12 := fact32 h; have f13 := fact33 h; have f14 := fact34 h; have f15 := fact35 h
  have f16 := fact36 h; have f17 := fact37 h; have f18 := fact38 h; have f19 := fact39 h
  have f20 := fact40 h; have f21 := fact2 h; have f22 := fact23 h; have f23 := fact14 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact109 n90
  have f8 := fact110 p; have f9 := fact111 p; have f10 := fact31 h; have f11 := fact32 h
  have f12 := fact33 h; have f13 := fact34 h; have f14 := fact35 h; have f15 := fact36 h
  have f16 := fact37 h; have f17 := fact38 h; have f18 := fact39 h; have f19 := fact40 h
  have f20 := fact2 h; have f21 := fact23 h; have f22 := fact14 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact13 h; have f1 := fact23 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact112 n91; have f10 := fact113 n91; have f11 := fact114 n91; have f12 := fact115 p
  have f13 := fact116 p; have f14 := fact117 p; have f15 := fact118 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact119 n92
  have f8 := fact110 p; have f9 := fact111 p; have f10 := fact120 p; have f11 := fact31 h
  have f12 := fact32 h; have f13 := fact33 h; have f14 := fact34 h; have f15 := fact35 h
  have f16 := fact36 h; have f17 := fact37 h; have f18 := fact38 h; have f19 := fact39 h
  have f20 := fact40 h; have f21 := fact2 h; have f22 := fact23 h; have f23 := fact14 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact13 h; have f1 := fact23 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact121 n93; have f10 := fact122 n93; have f11 := fact123 n93; have f12 := fact124 p
  have f13 := fact125 p; have f14 := fact115 p; have f15 := fact118 p; have f16 := fact126 p
  have f17 := fact127 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact92 n00; have f5 := fact128 p; have f6 := fact129 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact97 n01; have f7 := fact130 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact100 n02; have f7 := fact131 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact132 n03; have f5 := fact128 p; have f6 := fact129 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact133 n90; have f5 := fact134 p; have f6 := fact135 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact112 n91; have f7 := fact136 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact119 n92; have f7 := fact137 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact123 n93; have f5 := fact134 p; have f6 := fact135 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact90 n00; have f7 := fact138 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact139 n01; have f5 := fact140 p; have f6 := fact141 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact102 n02; have f5 := fact140 p; have f6 := fact141 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact107 n03; have f7 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact23 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact109 n90; have f7 := fact143 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact114 n91; have f5 := fact144 p; have f6 := fact145 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact146 n92; have f5 := fact144 p; have f6 := fact145 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact13 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact121 n93; have f7 := fact147 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell0 h n10 n30 p
  · exact cell1 h n11 n30
  · exact cell2 h n12 n30 n40 p
  · exact cell3 h n13 n30 p

private theorem cover1 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell6 h n11 n50 p
  · exact cell7 h n40 n51
  · exact cell8 h n11 n52 p
  · exact cell9 h n11 n32 n40 n53 p

private theorem cover2 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell10 h n12 n40 n50 p
  · exact cell7 h n40 n51
  · exact cell11 h n12 n32 n40 n52 p
  · exact cell12 h n32 n53 p

private theorem cover3 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (o1 : Outside r 1) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell5 h n10 n32 p
  · exact cover1 h n11 n32 n40 o5 p
  · exact cover2 h n12 n32 n40 o5 p
  · exact cell13 h n13 n32 p

private theorem cover4 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover0 h n30 n40 o1 p
  · exact cell4 h n31 n40
  · exact cover3 h n32 n40 o1 o5 p
  · exact cell14 h n33 n40 p

private theorem cover5 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n42 : Neg r 4 2) (n50 : Neg r 5 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell16 h n10 n30 n42 n50 p
  · exact cell17 h n31 n50
  · exact cell18 h n10 n32 n42 n50 p
  · exact cell19 h n33 n42 p

private theorem cover6 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n50 : Neg r 5 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell3 h n13 n30 p
  · exact cell17 h n31 n50
  · exact cell13 h n13 n32 p
  · exact cell19 h n33 n42 p

private theorem cover7 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n50 : Neg r 5 0) (o1 : Outside r 1) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover5 h n10 n42 n50 o3 p
  · exact cell6 h n11 n50 p
  · exact cell20 h n12 n42 n50 p
  · exact cover6 h n13 n42 n50 o3 p

private theorem cover8 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell22 h n10 n42 n52 p
  · exact cell8 h n11 n52 p
  · exact cell23 h n12 n42 n52 p
  · exact cell24 h n13 n52

private theorem cover9 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cover7 h n42 n50 o1 o3 p
  · exact cell21 h n42 n51 p
  · exact cover8 h n42 n52 o1 p
  · exact cell25 h n42 n53

private theorem cover10 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover4 h n40 o1 o3 o5 p
  · exact cell15 h n41 p
  · exact cover9 h n42 o1 o3 o5 p
  · exact cell26 h n43 p

private theorem cover11 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell29 h n20 n61
  · exact cell30 h n21 n51 n61 p
  · exact cell31 h n22 n61 p
  · exact cell32 h n23 n31 n51 n61 p

private theorem cover12 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell4 h n31 n40
  · exact cell34 h n20 n41 p
  · exact cell35 h n20 n31 n42 n51 n63
  · exact cell36 h n20 n43 p

private theorem cover13 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell4 h n31 n40
  · exact cell39 h n23 n41 n51 p
  · exact cell40 h n42 n63 p
  · exact cell41 h n23 n31 n43 n51 n63 p

private theorem cover14 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (o2 : Outside r 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover12 h n20 n31 n51 n63 o4 p
  · exact cell37 h n21 n51 n63 p
  · exact cell38 h n22 n63 p
  · exact cover13 h n23 n31 n51 n63 o4 p

private theorem cover15 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell28 h n51 n60
  · exact cover11 h n31 n51 n61 o2 p
  · exact cell33 h n31 n51 n62 p
  · exact cover14 h n31 n51 n63 o2 o4 p

private theorem cover16 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n53 : Neg r 5 3) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell43 h n41 n60
  · exact cell44 h n21 n41 n53 n61 p
  · exact cell45 h n53 n62 p
  · exact cell46 h n21 n41 n53 n63 p

private theorem cover17 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (n53 : Neg r 5 3) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell43 h n41 n60
  · exact cell31 h n22 n61 p
  · exact cell45 h n53 n62 p
  · exact cell47 h n22 n63 p

private theorem cover18 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n53 : Neg r 5 3) (o2 : Outside r 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell34 h n20 n41 p
  · exact cover16 h n21 n41 n53 o6 p
  · exact cover17 h n22 n41 n53 o6 p
  · exact cell48 h n23 n31 n41 n53 p

private theorem cover19 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell36 h n20 n43 p
  · exact cell49 h n21 n43 n53 p
  · exact cell50 h n22 n43
  · exact cell51 h n23 n31 n43 n53 p

private theorem cover20 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n53 : Neg r 5 3) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell4 h n31 n40
  · exact cover18 h n31 n41 n53 o2 o6 p
  · exact cell25 h n42 n53
  · exact cover19 h n31 n43 n53 o2 p

private theorem cover21 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell17 h n31 n50
  · exact cover15 h n31 n51 o2 o4 o6 p
  · exact cell42 h n52 p
  · exact cover20 h n31 n53 o2 o4 o6 p

private theorem cover22 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell53 h n33 n40 p
  · exact cell54 h n20 n41 p
  · exact cell55 h n33 n42 p
  · exact cell36 h n20 n43 p

private theorem cover23 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell53 h n33 n40 p
  · exact cell58 h n23 n41 p
  · exact cell55 h n33 n42 p
  · exact cell59 h n23 n33 n43 p

private theorem cover24 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (o2 : Outside r 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover22 h n20 n33 o4 p
  · exact cell56 h n21 n33 p
  · exact cell57 h n22 n33 p
  · exact cover23 h n23 n33 o4 p

private theorem cover25 {r : Register} (h : Hyp r) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell27 h n30 p
  · exact cover21 h n31 o2 o4 o5 o6 p
  · exact cell52 h n32 p
  · exact cover24 h n33 o2 o4 p

private theorem cover26 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell60 h n00 p
  · exact cell61 h n01 p
  · exact cell62 h n02 p
  · exact cell63 h n03 p

private theorem cover27 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell64 h n90 p
  · exact cell65 h n91 p
  · exact cell66 h n92 p
  · exact cell67 h n93 p

private theorem cover28 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell68 h n00 p
  · exact cell69 h n01 p
  · exact cell70 h n02 p
  · exact cell71 h n03 p

private theorem cover29 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell72 h n90 p
  · exact cell73 h n91 p
  · exact cell74 h n92 p
  · exact cell75 h n93 p

private theorem cover30 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell76 h n00 p
  · exact cell77 h n01 p
  · exact cell78 h n02 p
  · exact cell79 h n03 p

private theorem cover31 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell80 h n90 p
  · exact cell81 h n91 p
  · exact cell82 h n92 p
  · exact cell83 h n93 p

private theorem valid {r : Register} (h : Regular r false 1) (i : Fin 10) (j : Fin 4) :
    ((Piece r i.val).line r false 1 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,mixed,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk,Fin.ext_iff] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r false 1) :
    (Piece r 1).contains r false 1 ∨ (Piece r 2).contains r false 1 ∨ (Piece r 3).contains r false 1 ∨ (Piece r 4).contains r false 1 ∨ (Piece r 5).contains r false 1 ∨ (Piece r 6).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r false 1 (valid h.regular 0) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover10 h (outside 1 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r false 1 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover26 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r false 1 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r false 1 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover28 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r false 1 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover29 h (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r false 1 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover30 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r false 1 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover31 h (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r false 1) :
    (Piece r 1).contains r false 1 ∨ (Piece r 2).contains r false 1 ∨ (Piece r 3).contains r false 1 ∨ (Piece r 4).contains r false 1 ∨ (Piece r 5).contains r false 1 ∨ (Piece r 6).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r false 1 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover25 h (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 1) (multiple : r.M ∣ r.S) (scaleRun : r.S=r.M)
    (lattice : ∀ i : Fin 10, (mixed r false 1 false i.val).lattice r 1 false 1) :
    ((mixed r false 1 false 0).contains r false 1 ∨ (mixed r false 1 false 9).contains r false 1) ↔ ∃ i : Fin 6, (mixed r false 1 false (i.val+1)).contains r false 1 := by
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

end FLatticePaper.Tiles.MixedRegisterOddTwoReverseMidEven
