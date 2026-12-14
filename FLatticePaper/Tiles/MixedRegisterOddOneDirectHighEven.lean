import FLatticePaper.Tiles.CorrectedMixedDiagram
import Mathlib.Tactic.ClearExcept

/-! The odd mixed alternate diagram, with prefix letter 1, previous sign -1,
sector 2, and even physical parity. -/

namespace FLatticePaper.Tiles.MixedRegisterOddOneDirectHighEven

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram CorrectedMixedDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := mixed r true (-1) false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r false 2 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r false 2 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r true 2
  multiple : r.M ∣ r.S
  scaleRun : r.S=r.M
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r 1 false 2

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 10) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,mixed,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact1 {r : Register} (b0 : Hyp r) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact2 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact3 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact4 {r : Register} (b0 : Hyp r) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact5 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact6 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.X + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact7 {r : Register} (b0 : Neg r 3 0) :
    r.Y - 1 + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact11 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact12 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (1 + (r.M + 1)) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact13 {r : Register} (b0 : Hyp r) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact14 {r : Register} (b0 : Hyp r) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact15 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact16 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 2 * r.n < 1 ∨ r.T < r.X + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact17 {r : Register} (b0 : Neg r 3 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact18 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact19 {r : Register} (b0 : Neg r 3 3) :
    r.M + r.n < r.X - r.T := by
  normalize_fact b0 0

private theorem fact20 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact21 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -(4 * (r.M + r.T)) := by
  normalize_fact b0 0 1

private theorem fact22 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -(3 * (r.M + r.T)) := by
  normalize_fact b0 0 2

private theorem fact23 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -(2 * (r.M + r.T)) := by
  normalize_fact b0 0 3

private theorem fact24 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    r.X < 1 + (r.M + r.T) + r.n ∨ 1 - (r.Y + (r.d + r.n)) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact26 {r : Register} (b0 : Neg r 1 1) :
    2 * r.T ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact27 {r : Register} (b0 : Neg r 1 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact28 {r : Register} (b0 : Neg r 1 2) :
    r.X < 1 ∨ 2 * r.T < r.Y := by
  normalize_fact b0 6

private theorem fact29 {r : Register} (b0 : Pos r 0) :
    -2 < r.X ∨ r.Y ≤ -(2 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact30 {r : Register} (b0 : Pos r 0) :
    -1 < r.X ∨ r.Y + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact31 {r : Register} (b0 : Pos r 0) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact32 {r : Register} (b0 : Pos r 0) :
    r.X ≤ r.M + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact33 {r : Register} (b0 : Hyp r) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact34 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact35 {r : Register} (b0 : Neg r 1 3) :
    r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact37 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + r.M + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact38 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (1 + (r.M + 1)) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Neg r 4 2) :
    r.X < r.T + r.T := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact42 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact43 {r : Register} (b0 : Neg r 1 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M + 1) + 2 * r.n < -1 ∨ -r.T < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 4

private theorem fact45 {r : Register} (b0 : Pos r 0) :
    -4 < r.X ∨ r.Y ≤ -(4 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    -3 < r.X ∨ r.Y ≤ -(3 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact47 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + r.M + 1) + 2 * r.n < 0 ∨ 0 < r.X - (r.M + r.T) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact48 {r : Register} (b0 : Neg r 7 1) :
    r.M ≤ 4 + (r.Y - (r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : Neg r 7 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact50 {r : Register} (b0 : Neg r 5 0) :
    r.Y - 2 * r.T + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Neg r 5 1) :
    r.M < r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Neg r 5 2) :
    r.X < 1 := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : Neg r 5 3) :
    r.M + r.n < r.X - 1 := by
  normalize_fact b0 0

private theorem fact54 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact55 {r : Register} (b0 : Neg r 7 3) :
    r.T + r.n < r.X - r.T := by
  normalize_fact b0 0

private theorem fact56 {r : Register} (b0 : Neg r 4 3) :
    r.M + r.n < r.X - (r.T + r.T) := by
  normalize_fact b0 0

private theorem fact57 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1 + (2 * r.T - r.M) - 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Neg r 2 2) :
    r.X ≤ 4 + (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact60 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1 + (2 * r.T - r.M) - 1) + 2 * r.n < 1 ∨ r.T < r.X - (1 + r.M) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact61 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + 1 + (2 * r.T - r.M) - 1) + 2 * r.n < -1 ∨ -r.T < r.X - (1 + r.M) + (-r.d + -r.n) := by
  normalize_fact b0 4

private theorem fact62 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (2 * r.T + (r.M + 1)) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Neg r 8 1) :
    r.M ≤ 4 + (r.Y - (r.M + 1 + (2 * r.T - r.M) - 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Neg r 8 2) :
    r.X < 1 + r.M := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Neg r 8 3) :
    r.T + r.n < r.X - (1 + r.M) := by
  normalize_fact b0 0

private theorem fact66 {r : Register} (b0 : Neg r 6 1) :
    r.M < r.Y - (2 * r.T + (r.M + 1)) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact67 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact68 {r : Register} (b0 : Neg r 6 2) :
    r.X < 1 + r.T := by
  normalize_fact b0 0

private theorem fact69 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < 4 + (r.M + 2 * r.T) ∨ 4 * (r.M + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 1

private theorem fact70 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < 3 + (r.M + 2 * r.T) ∨ 3 * (r.M + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact71 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < 2 + (r.M + 2 * r.T) ∨ 2 * (r.M + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 3

private theorem fact72 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < 1 + (r.M + 2 * r.T) ∨ 1 - (r.X + r.d) + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact73 {r : Register} (b0 : Neg r 1 3) :
    r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact74 {r : Register} (b0 : Neg r 6 3) :
    r.M + r.n < r.X - (1 + r.T) := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : Neg r 2 3) :
    r.T ≤ 4 + (r.X - (r.M + r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact77 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact78 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T - (r.Y - (r.M + r.M + 1) + (r.d - r.n)) < -1 ∨ r.X - (r.M + r.T) + r.d < r.T + 1 := by
  normalize_fact b0 4

private theorem fact79 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) + (r.d - r.n) < 2 + (r.M + 2 * r.T) ∨ 2 * (r.M + r.T) + 1 ≤ r.X - r.T + r.d := by
  normalize_fact b0 1 3

private theorem fact80 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) + (r.d - r.n) < 1 + (r.M + 2 * r.T) ∨ 1 - (r.X - r.T + r.d) + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact81 {r : Register} (b0 : Pos r 9) :
    r.X ≤ r.M + r.T + 4 + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact82 {r : Register} (b0 : Pos r 9) :
    r.T < r.X ∨ r.Y ≤ r.M + 1 := by
  normalize_fact b0 2 5

private theorem fact83 {r : Register} (b0 : Neg r 2 1) :
    2 * r.T < r.Y - (r.M + r.M + 1) + (r.d - r.n) ∨ r.X - (r.M + r.T) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact84 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact85 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact86 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) + (r.d - r.n) < 4 + (r.M + 2 * r.T) ∨ 4 * (r.M + r.T) + 1 ≤ r.X - r.T + r.d := by
  normalize_fact b0 1 1

private theorem fact87 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + 1) + (r.d - r.n) < 3 + (r.M + 2 * r.T) ∨ 3 * (r.M + r.T) + 1 ≤ r.X - r.T + r.d := by
  normalize_fact b0 1 2

private theorem fact88 {r : Register} (b0 : Neg r 2 3) :
    r.T - (r.X - (r.M + r.T) + -r.n) < -1 ∨ r.Y - (r.M + r.M + 1) + (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact89 {r : Register} (b0 : Neg r 2 3) :
    r.T + r.n < r.X - (r.M + r.T) ∨ r.Y - (r.M + r.M + 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact90 {r : Register} (b0 : Pos r 9) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact91 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 3 + (r.M + r.T) + r.n ∨ 3 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + 1) + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact92 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 2 + (r.M + r.T) + r.n ∨ 2 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + 1) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact93 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 1 + (r.M + r.T) + r.n ∨ 1 - (r.Y - (r.M + 1) + (r.d + r.n)) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact94 {r : Register} (b0 : Neg r 7 1) :
    r.M < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact95 {r : Register} (b0 : Neg r 7 1) :
    r.M - (r.Y - (r.M + 1) + (r.d - r.n)) < -2 ∨ r.d < r.T - r.X + 2 * r.T := by
  normalize_fact b0 3

private theorem fact96 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 4 + (r.M + r.T) + r.n ∨ 4 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + 1) + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact97 {r : Register} (b0 : Pos r 9) :
    -4 < r.Y - (r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ -(4 * (r.M + r.T)) := by
  normalize_fact b0 0 1

private theorem fact98 {r : Register} (b0 : Pos r 9) :
    -3 < r.Y - (r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ -(3 * (r.M + r.T)) := by
  normalize_fact b0 0 2

private theorem fact99 {r : Register} (b0 : Pos r 9) :
    -2 < r.Y - (r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ -(2 * (r.M + r.T)) := by
  normalize_fact b0 0 3

private theorem fact100 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact101 {r : Register} (b0 : Pos r 9) :
    0 < r.Y - (r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact102 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact103 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.X + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact104 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n < 1 ∨ r.M + r.T < r.X + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact105 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact106 {r : Register} (b0 : Pos r 1) :
    0 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact107 {r : Register} (b0 : Pos r 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact108 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact109 {r : Register} (b0 : Pos r 1) :
    r.X < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact110 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact111 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact112 {r : Register} (b0 : Neg r 0 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact113 {r : Register} (b0 : Neg r 0 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact114 {r : Register} (b0 : Neg r 0 2) :
    r.X < 1 ∨ r.M + 2 * r.T < r.Y := by
  normalize_fact b0 6

private theorem fact115 {r : Register} (b0 : Pos r 1) :
    r.Y + (r.d - r.n) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 1

private theorem fact116 {r : Register} (b0 : Pos r 1) :
    r.Y + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact117 {r : Register} (b0 : Pos r 1) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact118 {r : Register} (b0 : Pos r 1) :
    -1 < r.X ∨ r.Y ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact119 {r : Register} (b0 : Pos r 1) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact120 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact121 {r : Register} (b0 : Pos r 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact122 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact123 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.Y - (r.M + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact124 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact125 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y - (r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact126 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T - (r.Y - (r.M + 1) + (r.d - r.n)) < -1 ∨ -r.T < 1 - (r.X - r.T + r.d) + r.M := by
  normalize_fact b0 4

private theorem fact127 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d < 1 := by
  normalize_fact b0 5

private theorem fact128 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + r.T) + r.d := by
  normalize_fact b0 1 3

private theorem fact129 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + r.T) + r.d := by
  normalize_fact b0 1 4

private theorem fact130 {r : Register} (b0 : Pos r 2) :
    r.M + r.T < r.X ∨ r.Y ≤ r.M + r.M + 1 := by
  normalize_fact b0 2 5

private theorem fact131 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.T + 4 + r.n + (r.M + r.T) := by
  normalize_fact b0 3 0

private theorem fact132 {r : Register} (b0 : Neg r 9 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact133 {r : Register} (b0 : Pos r 2) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact134 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact135 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T - (r.X - r.T + -r.n) < -1 ∨ -(2 * r.T) < 1 - (r.Y - (r.M + 1) + (r.d + r.n)) + r.M := by
  normalize_fact b0 4

private theorem fact136 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T + r.n < r.X - r.T ∨ r.Y - (r.M + 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact137 {r : Register} (b0 : Pos r 2) :
    -4 < r.Y - (r.M + r.M + 1) + 2 * r.n ∨ r.X - (r.M + r.T) + (-r.d + -r.n) ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact138 {r : Register} (b0 : Pos r 2) :
    0 < r.Y - (r.M + r.M + 1) + 2 * r.n ∨ r.X - (r.M + r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact139 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - (r.M + r.T) + r.d := by
  normalize_fact b0 1 1

private theorem fact140 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + r.M + 1) + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + r.T) + r.d := by
  normalize_fact b0 1 2

private theorem fact141 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + r.M + 1) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact142 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + r.M + 1) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact143 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact144 {r : Register} (b0 : Pos r 3) :
    r.X ≤ r.M + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact145 {r : Register} (b0 : Pos r 3) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact146 {r : Register} (b0 : Pos r 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact147 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact148 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + 1) + 2 * r.n < 1 ∨ r.M + r.T < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact149 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (1 + (r.M + 1)) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact150 {r : Register} (b0 : Pos r 4) :
    r.X ≤ r.M + r.n + (r.T + r.T) := by
  normalize_fact b0 3 0

private theorem fact151 {r : Register} (b0 : Pos r 4) :
    r.Y - (1 + (r.M + 1)) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact152 {r : Register} (b0 : Pos r 4) :
    r.T + r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact153 {r : Register} (b0 : Pos r 5) :
    0 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact154 {r : Register} (b0 : Pos r 5) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact155 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.M + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact156 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T < r.Y + (r.d - r.n) ∨ r.X + r.d < 1 := by
  normalize_fact b0 5

private theorem fact157 {r : Register} (b0 : Pos r 5) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact158 {r : Register} (b0 : Pos r 6) :
    0 ≤ r.Y - (2 * r.T + (r.M + 1)) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact159 {r : Register} (b0 : Pos r 6) :
    1 + r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact160 {r : Register} (b0 : Pos r 6) :
    r.X ≤ r.M + r.n + (1 + r.T) := by
  normalize_fact b0 3 0

private theorem fact161 {r : Register} (b0 : Pos r 6) :
    r.Y - (2 * r.T + (r.M + 1)) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact162 {r : Register} (b0 : Neg r 9 2) :
    r.X - r.T < 1 ∨ r.M + 2 * r.T < r.Y - (r.M + 1) := by
  normalize_fact b0 6

private theorem fact163 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact164 {r : Register} (b0 : Pos r 7) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact165 {r : Register} (b0 : Pos r 7) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact166 {r : Register} (b0 : Pos r 7) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact167 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - (r.M + 1 + (2 * r.T - r.M) - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact168 {r : Register} (b0 : Pos r 8) :
    r.Y - (r.M + 1 + (2 * r.T - r.M) - 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact169 {r : Register} (b0 : Pos r 8) :
    1 + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact170 {r : Register} (b0 : Pos r 8) :
    r.X ≤ r.T + r.n + (1 + r.M) := by
  normalize_fact b0 3 0

private theorem cell0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 n10; have f7 := fact7 n30; have f8 := fact8 p
  have f9 := fact9 p; have f10 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact11 n31; have f5 := fact12 n40; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact14 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact15 h; have f9 := fact6 n10; have f10 := fact16 n10; have f11 := fact17 n32
  have f12 := fact8 p; have f13 := fact9 p; have f14 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact18 h; have f7 := fact19 n33; have f8 := fact12 n40
  have f9 := fact20 p; have f10 := fact21 p; have f11 := fact22 p; have f12 := fact23 p
  have f13 := fact8 p; have f14 := fact9 p; have f15 := fact24 p; have f16 := fact25 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact26 n11; have f6 := fact12 n40; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact27 n12; have f7 := fact28 n12; have f8 := fact12 n40
  have f9 := fact8 p; have f10 := fact24 p; have f11 := fact10 p; have f12 := fact29 p
  have f13 := fact30 p; have f14 := fact31 p; have f15 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact34 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact35 n13; have f9 := fact7 n30; have f10 := fact12 n40; have f11 := fact21 p
  have f12 := fact22 p; have f13 := fact23 p; have f14 := fact8 p; have f15 := fact9 p
  have f16 := fact24 p; have f17 := fact10 p; have f18 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact35 n13; have f6 := fact17 n32; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact18 h
  have f8 := fact35 n13; have f9 := fact19 n33; have f10 := fact12 n40; have f11 := fact21 p
  have f12 := fact22 p; have f13 := fact23 p; have f14 := fact8 p; have f15 := fact9 p
  have f16 := fact24 p; have f17 := fact32 p; have f18 := fact25 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) : False := by
  have f0 := fact1 h; have f1 := fact14 h; have f2 := fact3 h; have f3 := fact36 h
  have f4 := fact4 h; have f5 := fact37 n20; have f6 := fact38 n41; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact18 h; have f6 := fact6 n10; have f7 := fact7 n30; have f8 := fact39 n42
  have f9 := fact8 p; have f10 := fact9 p; have f11 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact40 n10; have f5 := fact37 n20; have f6 := fact11 n31
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact14 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact15 h
  have f8 := fact18 h; have f9 := fact6 n10; have f10 := fact16 n10; have f11 := fact17 n32
  have f12 := fact39 n42; have f13 := fact8 p; have f14 := fact9 p; have f15 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact19 n33; have f6 := fact39 n42; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact26 n11; have f6 := fact41 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact42 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact15 h; have f9 := fact18 h; have f10 := fact43 n12; have f11 := fact27 n12
  have f12 := fact28 n12; have f13 := fact37 n20; have f14 := fact39 n42; have f15 := fact41 n70
  have f16 := fact44 n70; have f17 := fact8 p; have f18 := fact24 p; have f19 := fact10 p
  have f20 := fact45 p; have f21 := fact46 p; have f22 := fact29 p; have f23 := fact30 p
  have f24 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact35 n13
  have f8 := fact37 n20; have f9 := fact7 n30; have f10 := fact39 n42; have f11 := fact8 p
  have f12 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact11 n31; have f6 := fact41 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact35 n13; have f6 := fact17 n32; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact15 h; have f7 := fact47 n20
  have f8 := fact48 n71; have f9 := fact32 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact14 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact15 h
  have f8 := fact18 h; have f9 := fact6 n10; have f10 := fact16 n10; have f11 := fact39 n42
  have f12 := fact49 n72; have f13 := fact8 p; have f14 := fact9 p; have f15 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact26 n11; have f6 := fact50 n50; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact37 n20; have f6 := fact51 n51; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact26 n11; have f6 := fact37 n20; have f7 := fact52 n52; have f8 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n53 : Neg r 5 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact26 n11; have f5 := fact37 n20; have f6 := fact53 n53; have f7 := fact49 n72
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n50 : Neg r 5 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact14 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact15 h
  have f8 := fact27 n12; have f9 := fact28 n12; have f10 := fact37 n20; have f11 := fact50 n50
  have f12 := fact49 n72; have f13 := fact21 p; have f14 := fact22 p; have f15 := fact24 p
  have f16 := fact10 p; have f17 := fact30 p; have f18 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact18 h; have f6 := fact27 n12; have f7 := fact37 n20; have f8 := fact39 n42
  have f9 := fact52 n52; have f10 := fact49 n72; have f11 := fact8 p; have f12 := fact24 p
  have f13 := fact10 p; have f14 := fact45 p; have f15 := fact46 p; have f16 := fact29 p
  have f17 := fact30 p; have f18 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n53 : Neg r 5 3) : False := by
  have f0 := fact42 h; have f1 := fact54 h; have f2 := fact43 n12; have f3 := fact53 n53
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact35 n13; have f6 := fact49 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact39 n42; have f5 := fact55 n73; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact56 n43; have f6 := fact10 p; have f7 := fact32 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact57 n21; have f7 := fact20 p
  have f8 := fact24 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact40 n10; have f6 := fact11 n31; have f7 := fact58 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact59 n22; have f6 := fact19 n33; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact15 h; have f7 := fact26 n11
  have f8 := fact60 n80; have f9 := fact32 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact14 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact15 h
  have f8 := fact18 h; have f9 := fact43 n12; have f10 := fact27 n12; have f11 := fact28 n12
  have f12 := fact58 n80; have f13 := fact61 n80; have f14 := fact8 p; have f15 := fact24 p
  have f16 := fact10 p; have f17 := fact30 p; have f18 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact35 n13; have f7 := fact7 n30; have f8 := fact9 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact38 n41; have f6 := fact58 n80; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact48 n71; have f6 := fact58 n80; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact35 n13; have f6 := fact49 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact42 h; have f1 := fact39 n42; have f2 := fact55 n73; clear * - f0 f1 f2
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact59 n22; have f5 := fact11 n31; have f6 := fact56 n43; have f7 := fact62 n60
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n60 : Neg r 6 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact62 n60; have f6 := fact63 n81; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact6 n10; have f6 := fact7 n30; have f7 := fact50 n50; have f8 := fact20 p
  have f9 := fact21 p; have f10 := fact22 p; have f11 := fact23 p; have f12 := fact8 p
  have f13 := fact9 p; have f14 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact40 n10; have f6 := fact11 n31; have f7 := fact50 n50
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n32 : Neg r 3 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact14 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact15 h
  have f8 := fact6 n10; have f9 := fact16 n10; have f10 := fact17 n32; have f11 := fact50 n50
  have f12 := fact23 p; have f13 := fact8 p; have f14 := fact9 p; have f15 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact42 h; have f1 := fact19 n33; have f2 := fact50 n50; have f3 := fact64 n82
  have f4 := fact20 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n50 : Neg r 5 0) (n60 : Neg r 6 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact14 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact15 h
  have f8 := fact27 n12; have f9 := fact28 n12; have f10 := fact50 n50; have f11 := fact62 n60
  have f12 := fact64 n82; have f13 := fact20 p; have f14 := fact21 p; have f15 := fact22 p
  have f16 := fact23 p; have f17 := fact8 p; have f18 := fact24 p; have f19 := fact10 p
  have f20 := fact45 p; have f21 := fact46 p; have f22 := fact29 p; have f23 := fact30 p
  have f24 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact35 n13; have f6 := fact7 n30; have f7 := fact64 n82; have f8 := fact9 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n50 : Neg r 5 0) (n71 : Neg r 7 1) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact35 n13; have f6 := fact50 n50; have f7 := fact48 n71
  have f8 := fact64 n82; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n50 : Neg r 5 0) (n73 : Neg r 7 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact11 n31; have f5 := fact50 n50; have f6 := fact55 n73; have f7 := fact64 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n51 : Neg r 5 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact51 n51; have f5 := fact62 n60; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact14 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact15 h; have f9 := fact6 n10; have f10 := fact52 n52; have f11 := fact8 p
  have f12 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact26 n11; have f6 := fact52 n52; have f7 := fact62 n60; have f8 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact27 n12; have f7 := fact52 n52; have f8 := fact62 n60
  have f9 := fact64 n82; have f10 := fact8 p; have f11 := fact10 p; have f12 := fact45 p
  have f13 := fact46 p; have f14 := fact29 p; have f15 := fact30 p; have f16 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n52 : Neg r 5 2) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact35 n13; have f6 := fact52 n52; have f7 := fact64 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact53 n53; have f5 := fact64 n82; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact59 n22; have f5 := fact65 n83; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact59 n22; have f6 := fact66 n61; have f7 := fact24 p; have f8 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact67 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact42 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact6 n10; have f9 := fact16 n10; have f10 := fact68 n62; have f11 := fact8 p
  have f12 := fact9 p; have f13 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact26 n11; have f6 := fact50 n50; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact18 h; have f6 := fact51 n51; have f7 := fact68 n62; have f8 := fact20 p
  have f9 := fact69 p; have f10 := fact70 p; have f11 := fact71 p; have f12 := fact72 p
  have f13 := fact10 p; have f14 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact26 n11; have f6 := fact59 n22; have f7 := fact52 n52; have f8 := fact10 p
  have f9 := fact31 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (n62 : Neg r 6 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact53 n53; have f6 := fact68 n62; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n50 : Neg r 5 0) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact14 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact15 h
  have f8 := fact27 n12; have f9 := fact28 n12; have f10 := fact59 n22; have f11 := fact50 n50
  have f12 := fact68 n62; have f13 := fact21 p; have f14 := fact22 p; have f15 := fact23 p
  have f16 := fact8 p; have f17 := fact24 p; have f18 := fact10 p; have f19 := fact45 p
  have f20 := fact46 p; have f21 := fact29 p; have f22 := fact30 p; have f23 := fact31 p
  have f24 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n52 : Neg r 5 2) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact27 n12; have f7 := fact52 n52; have f8 := fact68 n62
  have f9 := fact8 p; have f10 := fact24 p; have f11 := fact69 p; have f12 := fact70 p
  have f13 := fact71 p; have f14 := fact72 p; have f15 := fact10 p; have f16 := fact45 p
  have f17 := fact46 p; have f18 := fact29 p; have f19 := fact30 p; have f20 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact14 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact15 h; have f9 := fact35 n13; have f10 := fact73 n13; have f11 := fact68 n62
  have f12 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact1 h; have f1 := fact13 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact59 n22; have f5 := fact74 n63; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact75 n23; have f7 := fact32 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact40 n10; have f7 := fact76 p
  have f8 := fact77 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact34 h; have f1 := fact1 h; have f2 := fact13 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact26 n11; have f6 := fact50 n50; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact78 n21; have f7 := fact66 n61; have f8 := fact79 p
  have f9 := fact80 p; have f10 := fact81 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact26 n11; have f6 := fact68 n62; have f7 := fact82 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact67 h; have f1 := fact0 h; have f2 := fact34 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact42 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact18 h; have f9 := fact78 n21; have f10 := fact83 n21; have f11 := fact74 n63
  have f12 := fact79 p; have f13 := fact80 p; have f14 := fact81 p; have f15 := fact54 h
  have f16 := fact84 h; have f17 := fact85 h; have f18 := fact15 h; have f19 := fact13 h
  have f20 := fact14 h; have f21 := fact5 h; have f22 := fact36 h; have f23 := fact33 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact59 n22; have f7 := fact51 n51; have f8 := fact66 n61
  have f9 := fact76 p; have f10 := fact77 p; have f11 := fact86 p; have f12 := fact87 p
  have f13 := fact79 p; have f14 := fact80 p; have f15 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact59 n22; have f5 := fact74 n63; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact88 n23; have f7 := fact89 n23; have f8 := fact51 n51
  have f9 := fact76 p; have f10 := fact79 p; have f11 := fact90 p; have f12 := fact81 p
  have f13 := fact91 p; have f14 := fact92 p; have f15 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact26 n11; have f6 := fact52 n52; have f7 := fact77 p; have f8 := fact90 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact15 h; have f7 := fact37 n20
  have f8 := fact94 n71; have f9 := fact90 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact26 n11; have f6 := fact57 n21; have f7 := fact62 n60
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n53 : Neg r 5 3) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact78 n21; have f6 := fact53 n53; have f7 := fact66 n61; have f8 := fact79 p
  have f9 := fact80 p; have f10 := fact81 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n53 : Neg r 5 3) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact67 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact42 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact78 n21
  have f8 := fact83 n21; have f9 := fact53 n53; have f10 := fact74 n63; have f11 := fact79 p
  have f12 := fact80 p; have f13 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact42 h; have f1 := fact53 n53; have f2 := fact64 n82; clear * - f0 f1 f2
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n53 : Neg r 5 3) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact26 n11
  have f8 := fact59 n22; have f9 := fact53 n53; have f10 := fact66 n61; have f11 := fact79 p
  have f12 := fact80 p; have f13 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n53 : Neg r 5 3) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact42 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact26 n11
  have f8 := fact75 n23; have f9 := fact88 n23; have f10 := fact89 n23; have f11 := fact53 n53
  have f12 := fact95 n71; have f13 := fact76 p; have f14 := fact79 p; have f15 := fact81 p
  have f16 := fact91 p; have f17 := fact92 p; have f18 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact53 n53; have f6 := fact49 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact37 n20; have f5 := fact38 n41; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (n62 : Neg r 6 2) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact42 h; have f1 := fact53 n53; have f2 := fact68 n62; have f3 := fact55 n73
  have f4 := fact81 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n53 : Neg r 5 3) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact14 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact15 h
  have f8 := fact78 n21; have f9 := fact83 n21; have f10 := fact53 n53; have f11 := fact74 n63
  have f12 := fact79 p; have f13 := fact80 p; have f14 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (n73 : Neg r 7 3) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact59 n22; have f5 := fact38 n41; have f6 := fact55 n73; have f7 := fact58 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n61 : Neg r 6 1) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact59 n22; have f6 := fact66 n61; have f7 := fact55 n73; have f8 := fact80 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n53 : Neg r 5 3) (n62 : Neg r 6 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact42 h; have f1 := fact59 n22; have f2 := fact53 n53; have f3 := fact68 n62
  have f4 := fact55 n73; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n41 : Neg r 4 1) (n53 : Neg r 5 3) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact42 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact26 n11
  have f8 := fact88 n23; have f9 := fact89 n23; have f10 := fact38 n41; have f11 := fact53 n53
  have f12 := fact55 n73; have f13 := fact76 p; have f14 := fact79 p; have f15 := fact81 p
  have f16 := fact96 p; have f17 := fact91 p; have f18 := fact92 p; have f19 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h
  have f4 := fact37 n20; have f5 := fact56 n43; have f6 := fact77 p; have f7 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact67 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact42 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact78 n21
  have f8 := fact56 n43; have f9 := fact53 n53; have f10 := fact79 p; have f11 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (n53 : Neg r 5 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact59 n22; have f5 := fact56 n43; have f6 := fact53 n53
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact26 n11; have f7 := fact88 n23; have f8 := fact56 n43
  have f9 := fact53 n53; have f10 := fact55 n73; have f11 := fact76 p; have f12 := fact79 p
  have f13 := fact81 p; have f14 := fact96 p; have f15 := fact91 p; have f16 := fact92 p
  have f17 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact43 n12; have f7 := fact90 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact35 n13; have f6 := fact7 n30; have f7 := fact76 p; have f8 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact11 n31; have f6 := fact41 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact15 h; have f9 := fact37 n20; have f10 := fact11 n31; have f11 := fact48 n71
  have f12 := fact94 n71; have f13 := fact82 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact57 n21; have f6 := fact62 n60; have f7 := fact48 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact18 h
  have f8 := fact11 n31; have f9 := fact68 n62; have f10 := fact48 n71; have f11 := fact76 p
  have f12 := fact77 p; have f13 := fact86 p; have f14 := fact87 p; have f15 := fact79 p
  have f16 := fact80 p; have f17 := fact82 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n50 : Neg r 5 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact50 n50; have f6 := fact48 n71; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell104 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n52 : Neg r 5 2) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact35 n13; have f5 := fact11 n31; have f6 := fact52 n52; have f7 := fact62 n60
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell105 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact35 n13; have f7 := fact59 n22
  have f8 := fact66 n61; have f9 := fact80 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell106 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact42 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact18 h
  have f8 := fact75 n23; have f9 := fact88 n23; have f10 := fact89 n23; have f11 := fact11 n31
  have f12 := fact48 n71; have f13 := fact95 n71; have f14 := fact79 p; have f15 := fact81 p
  have f16 := fact92 p; have f17 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell107 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact57 n21; have f6 := fact38 n41; have f7 := fact62 n60
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell108 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact78 n21; have f6 := fact38 n41; have f7 := fact66 n61; have f8 := fact77 p
  have f9 := fact86 p; have f10 := fact87 p; have f11 := fact79 p; have f12 := fact80 p
  have f13 := fact81 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell109 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact42 h; have f1 := fact38 n41; have f2 := fact68 n62; have f3 := fact55 n73
  have f4 := fact77 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell110 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact13 h
  have f4 := fact14 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact15 h
  have f8 := fact78 n21; have f9 := fact83 n21; have f10 := fact38 n41; have f11 := fact74 n63
  have f12 := fact87 p; have f13 := fact79 p; have f14 := fact80 p; have f15 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell111 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n60 : Neg r 6 0) (n73 : Neg r 7 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact38 n41; have f5 := fact62 n60; have f6 := fact55 n73; have f7 := fact64 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell112 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact42 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact88 n23
  have f8 := fact89 n23; have f9 := fact11 n31; have f10 := fact38 n41; have f11 := fact55 n73
  have f12 := fact76 p; have f13 := fact77 p; have f14 := fact86 p; have f15 := fact87 p
  have f16 := fact79 p; have f17 := fact81 p; have f18 := fact96 p; have f19 := fact91 p
  have f20 := fact92 p; have f21 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell113 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact67 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact42 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact78 n21; have f9 := fact56 n43; have f10 := fact79 p; have f11 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell114 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (n73 : Neg r 7 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact59 n22; have f6 := fact56 n43; have f7 := fact55 n73
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell115 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact88 n23; have f7 := fact11 n31; have f8 := fact56 n43
  have f9 := fact55 n73; have f10 := fact79 p; have f11 := fact81 p; have f12 := fact96 p
  have f13 := fact91 p; have f14 := fact92 p; have f15 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell116 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) : False := by
  have f0 := fact34 h; have f1 := fact1 h; have f2 := fact13 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact35 n13; have f6 := fact17 n32; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell117 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact18 h; have f6 := fact19 n33; have f7 := fact12 n40; have f8 := fact97 p
  have f9 := fact98 p; have f10 := fact99 p; have f11 := fact100 p; have f12 := fact101 p
  have f13 := fact77 p; have f14 := fact90 p; have f15 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell118 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n33 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact67 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact42 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact78 n21; have f9 := fact83 n21; have f10 := fact19 n33; have f11 := fact79 p
  have f12 := fact80 p; have f13 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell119 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) : False := by
  have f0 := fact33 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact59 n22; have f6 := fact19 n33; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell120 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact18 h; have f6 := fact75 n23; have f7 := fact19 n33; have f8 := fact12 n40
  have f9 := fact97 p; have f10 := fact98 p; have f11 := fact99 p; have f12 := fact100 p
  have f13 := fact101 p; have f14 := fact77 p; have f15 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell121 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact42 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact35 n13
  have f8 := fact88 n23; have f9 := fact89 n23; have f10 := fact19 n33; have f11 := fact38 n41
  have f12 := fact76 p; have f13 := fact86 p; have f14 := fact87 p; have f15 := fact79 p
  have f16 := fact90 p; have f17 := fact81 p; have f18 := fact96 p; have f19 := fact91 p
  have f20 := fact92 p; have f21 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell122 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact18 h; have f7 := fact88 n23; have f8 := fact19 n33
  have f9 := fact56 n43; have f10 := fact97 p; have f11 := fact98 p; have f12 := fact99 p
  have f13 := fact100 p; have f14 := fact101 p; have f15 := fact77 p; have f16 := fact86 p
  have f17 := fact87 p; have f18 := fact79 p; have f19 := fact81 p; have f20 := fact96 p
  have f21 := fact91 p; have f22 := fact92 p; have f23 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell123 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact67 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact42 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact54 h; have f9 := fact102 n00; have f10 := fact103 n00; have f11 := fact104 n00
  have f12 := fact105 p; have f13 := fact106 p; have f14 := fact107 p; have f15 := fact108 p
  have f16 := fact109 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell124 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact110 n01; have f6 := fact111 p; have f7 := fact107 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell125 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact67 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact54 h
  have f8 := fact112 n02; have f9 := fact113 n02; have f10 := fact114 n02; have f11 := fact105 p
  have f12 := fact107 p; have f13 := fact115 p; have f14 := fact116 p; have f15 := fact117 p
  have f16 := fact108 p; have f17 := fact118 p; have f18 := fact119 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell126 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact120 n03; have f6 := fact111 p; have f7 := fact107 p; have f8 := fact121 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell127 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact122 n90; have f6 := fact123 p; have f7 := fact124 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell128 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact67 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact42 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact54 h; have f9 := fact125 n91; have f10 := fact126 n91; have f11 := fact127 n91
  have f12 := fact128 p; have f13 := fact129 p; have f14 := fact130 p; have f15 := fact131 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell129 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact132 n92; have f6 := fact123 p; have f7 := fact124 p; have f8 := fact133 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell130 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact67 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact54 h
  have f8 := fact134 n93; have f9 := fact135 n93; have f10 := fact136 n93; have f11 := fact123 p
  have f12 := fact137 p; have f13 := fact138 p; have f14 := fact124 p; have f15 := fact139 p
  have f16 := fact140 p; have f17 := fact128 p; have f18 := fact133 p; have f19 := fact131 p
  have f20 := fact141 p; have f21 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell131 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact13 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact104 n00
  have f4 := fact143 p; have f5 := fact144 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell132 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact110 n01; have f6 := fact145 p; have f7 := fact146 p; have f8 := fact144 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell133 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact112 n02; have f6 := fact146 p; have f7 := fact144 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell134 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact147 n03; have f3 := fact143 p
  have f4 := fact144 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell135 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact13 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact148 n90
  have f4 := fact149 p; have f5 := fact150 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell136 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact125 n91; have f6 := fact151 p; have f7 := fact152 p; have f8 := fact150 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell137 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact132 n92; have f6 := fact152 p; have f7 := fact150 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell138 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact136 n93; have f3 := fact149 p
  have f4 := fact150 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell139 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact102 n00; have f6 := fact153 p; have f7 := fact154 p; have f8 := fact155 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell140 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact13 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact156 n01
  have f4 := fact157 p; have f5 := fact154 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell141 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact114 n02; have f3 := fact157 p
  have f4 := fact154 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell142 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact120 n03; have f6 := fact154 p; have f7 := fact155 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell143 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact122 n90; have f6 := fact158 p; have f7 := fact159 p; have f8 := fact160 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell144 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact13 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact127 n91
  have f4 := fact161 p; have f5 := fact159 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell145 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact162 n92; have f3 := fact161 p
  have f4 := fact159 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell146 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact134 n93; have f6 := fact159 p; have f7 := fact160 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell147 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact102 n00; have f6 := fact163 p; have f7 := fact164 p; have f8 := fact165 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell148 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact110 n01; have f6 := fact166 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell149 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact112 n02; have f6 := fact163 p; have f7 := fact166 p; have f8 := fact164 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell150 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact120 n03; have f6 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell151 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact122 n90; have f6 := fact167 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell152 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact125 n91; have f6 := fact168 p; have f7 := fact169 p; have f8 := fact170 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell153 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact132 n92; have f6 := fact169 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell154 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact34 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact134 n93; have f7 := fact167 p
  have f8 := fact168 p; have f9 := fact170 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n40 : Neg r 4 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell0 h n10 n30 p
  · exact cell1 h n31 n40
  · exact cell2 h n10 n32 p
  · exact cell3 h n33 n40 p

private theorem cover1 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n40 : Neg r 4 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell6 h n13 n30 n40 p
  · exact cell1 h n31 n40
  · exact cell7 h n13 n32
  · exact cell8 h n13 n33 n40 p

private theorem cover2 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (o1 : Outside r 1) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover0 h n10 n40 o3 p
  · exact cell4 h n11 n40
  · exact cell5 h n12 n40 p
  · exact cover1 h n13 n40 o3 p

private theorem cover3 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell10 h n10 n30 n42 p
  · exact cell11 h n10 n20 n31
  · exact cell12 h n10 n32 n42 p
  · exact cell13 h n33 n42

private theorem cover4 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n70 : Neg r 7 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell16 h n13 n20 n30 n42 p
  · exact cell17 h n31 n70
  · exact cell18 h n13 n32
  · exact cell13 h n33 n42

private theorem cover5 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n70 : Neg r 7 0) (o1 : Outside r 1) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover3 h n10 n20 n42 o3 p
  · exact cell14 h n11 n70
  · exact cell15 h n12 n20 n42 n70 p
  · exact cover4 h n13 n20 n42 n70 o3 p

private theorem cover6 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n72 : Neg r 7 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell21 h n11 n50
  · exact cell22 h n20 n51
  · exact cell23 h n11 n20 n52 p
  · exact cell24 h n11 n20 n53 n72

private theorem cover7 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell25 h n12 n20 n50 n72 p
  · exact cell22 h n20 n51
  · exact cell26 h n12 n20 n42 n52 n72 p
  · exact cell27 h n12 n53

private theorem cover8 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (o1 : Outside r 1) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell20 h n10 n42 n72 p
  · exact cover6 h n11 n20 n72 o5 p
  · exact cover7 h n12 n20 n42 n72 o5 p
  · exact cell28 h n13 n72

private theorem cover9 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover5 h n20 n42 n70 o1 o3 p
  · exact cell19 h n20 n71 p
  · exact cover8 h n20 n42 n72 o1 o5 p
  · exact cell29 h n42 n73

private theorem cover10 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover2 h n40 o1 o3 p
  · exact cell9 h n20 n41
  · exact cover9 h n20 n42 o1 o3 o5 o7 p
  · exact cell30 h n43 p

private theorem cover11 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (n80 : Neg r 8 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell0 h n10 n30 p
  · exact cell32 h n10 n31 n80
  · exact cell2 h n10 n32 p
  · exact cell33 h n22 n33

private theorem cover12 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n80 : Neg r 8 0) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell17 h n31 n70
  · exact cell38 h n71 n80
  · exact cell39 h n13 n72
  · exact cell40 h n42 n73

private theorem cover13 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (o4 : Outside r 4) (o7 : Outside r 7) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell1 h n31 n40
  · exact cell37 h n41 n80
  · exact cover12 h n13 n31 n42 n80 o7
  · exact cell41 h n22 n31 n43 n60

private theorem cover14 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (o3 : Outside r 3) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell36 h n13 n30 p
  · exact cover13 h n13 n22 n31 n60 n80 o4 o7
  · exact cell18 h n13 n32
  · exact cell33 h n22 n33

private theorem cover15 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover11 h n10 n22 n80 o3 p
  · exact cell34 h n11 n80 p
  · exact cell35 h n12 n80 p
  · exact cover14 h n13 n22 n60 n80 o3 o4 o7 p

private theorem cover16 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n50 : Neg r 5 0) (n82 : Neg r 8 2) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell43 h n10 n30 n50 p
  · exact cell44 h n10 n31 n50
  · exact cell45 h n10 n32 n50 p
  · exact cell46 h n33 n50 n82 p

private theorem cover17 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n50 : Neg r 5 0) (n82 : Neg r 8 2) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell17 h n31 n70
  · exact cell49 h n13 n50 n71 n82
  · exact cell39 h n13 n72
  · exact cell50 h n31 n50 n73 n82

private theorem cover18 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n50 : Neg r 5 0) (n82 : Neg r 8 2) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell48 h n13 n30 n82 p
  · exact cover17 h n13 n31 n50 n82 o7
  · exact cell18 h n13 n32
  · exact cell46 h n33 n50 n82 p

private theorem cover19 {r : Register} (h : Hyp r) (n50 : Neg r 5 0) (n60 : Neg r 6 0) (n82 : Neg r 8 2) (o1 : Outside r 1) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover16 h n10 n50 n82 o3 p
  · exact cell21 h n11 n50
  · exact cell47 h n12 n50 n60 n82 p
  · exact cover18 h n13 n50 n82 o3 o7 p

private theorem cover20 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (n82 : Neg r 8 2) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell52 h n10 n52 p
  · exact cell53 h n11 n52 n60 p
  · exact cell54 h n12 n52 n60 n82 p
  · exact cell55 h n13 n52 n82

private theorem cover21 {r : Register} (h : Hyp r) (n60 : Neg r 6 0) (n82 : Neg r 8 2) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cover19 h n50 n60 n82 o1 o3 o7 p
  · exact cell51 h n51 n60
  · exact cover20 h n52 n60 n82 o1 p
  · exact cell56 h n53 n82

private theorem cover22 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n60 : Neg r 6 0) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover15 h n22 n60 n80 o1 o3 o4 o7 p
  · exact cell42 h n60 n81
  · exact cover21 h n60 n82 o1 o3 o5 o7 p
  · exact cell57 h n22 n83

private theorem cover23 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n62 : Neg r 6 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell60 h n11 n50
  · exact cell61 h n51 n62 p
  · exact cell62 h n11 n22 n52 p
  · exact cell63 h n53 n62

private theorem cover24 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n62 : Neg r 6 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell64 h n12 n22 n50 n62 p
  · exact cell61 h n51 n62 p
  · exact cell65 h n12 n52 n62 p
  · exact cell63 h n53 n62

private theorem cover25 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n62 : Neg r 6 2) (o1 : Outside r 1) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell59 h n10 n62 p
  · exact cover23 h n11 n22 n62 o5 p
  · exact cover24 h n12 n22 n62 o5 p
  · exact cell66 h n13 n62 p

private theorem cover26 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover22 h n22 n60 o1 o3 o4 o5 o7 o8 p
  · exact cell58 h n22 n61 p
  · exact cover25 h n22 n62 o1 o5 p
  · exact cell67 h n22 n63

private theorem cover27 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover10 h n20 o1 o3 o4 o5 o7 p
  · exact cell31 h n21 p
  · exact cover26 h n22 o1 o3 o4 o5 o6 o7 o8 p
  · exact cell68 h n23 p

private theorem cover28 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (n51 : Neg r 5 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell51 h n51 n60
  · exact cell71 h n21 n61 p
  · exact cell72 h n11 n62 p
  · exact cell73 h n21 n63 p

private theorem cover29 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n51 : Neg r 5 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell51 h n51 n60
  · exact cell74 h n22 n51 n61 p
  · exact cell72 h n11 n62 p
  · exact cell75 h n22 n63

private theorem cover30 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n51 : Neg r 5 1) (o2 : Outside r 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell22 h n20 n51
  · exact cover28 h n11 n21 n51 o6 p
  · exact cover29 h n11 n22 n51 o6 p
  · exact cell76 h n23 n51 p

private theorem cover31 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (n53 : Neg r 5 3) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell79 h n11 n21 n60
  · exact cell80 h n21 n53 n61 p
  · exact cell63 h n53 n62
  · exact cell81 h n21 n53 n63 p

private theorem cover32 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n53 : Neg r 5 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell38 h n71 n80
  · exact cell42 h n60 n81
  · exact cell82 h n53 n82
  · exact cell57 h n22 n83

private theorem cover33 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n53 : Neg r 5 3) (n71 : Neg r 7 1) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover32 h n22 n53 n60 n71 o8
  · exact cell83 h n11 n22 n53 n61 p
  · exact cell63 h n53 n62
  · exact cell75 h n22 n63

private theorem cover34 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n53 : Neg r 5 3) (n71 : Neg r 7 1) (o2 : Outside r 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell78 h n20 n71 p
  · exact cover31 h n11 n21 n53 o6 p
  · exact cover33 h n11 n22 n53 n71 o6 o8 p
  · exact cell84 h n11 n23 n53 n71 p

private theorem cover35 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (n53 : Neg r 5 3) (n73 : Neg r 7 3) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell79 h n11 n21 n60
  · exact cell80 h n21 n53 n61 p
  · exact cell87 h n53 n62 n73 p
  · exact cell88 h n21 n53 n63 p

private theorem cover36 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (n53 : Neg r 5 3) (n60 : Neg r 6 0) (n73 : Neg r 7 3) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell89 h n22 n41 n73 n80
  · exact cell42 h n60 n81
  · exact cell82 h n53 n82
  · exact cell57 h n22 n83

private theorem cover37 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (n53 : Neg r 5 3) (n73 : Neg r 7 3) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover36 h n22 n41 n53 n60 n73 o8
  · exact cell90 h n22 n61 n73 p
  · exact cell91 h n22 n53 n62 n73
  · exact cell75 h n22 n63

private theorem cover38 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n41 : Neg r 4 1) (n53 : Neg r 5 3) (n73 : Neg r 7 3) (o2 : Outside r 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell86 h n20 n41
  · exact cover35 h n11 n21 n53 n73 o6 p
  · exact cover37 h n22 n41 n53 n73 o6 o8 p
  · exact cell92 h n11 n23 n41 n53 n73 p

private theorem cover39 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (n73 : Neg r 7 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell93 h n20 n43 p
  · exact cell94 h n21 n43 n53 p
  · exact cell95 h n22 n43 n53
  · exact cell96 h n11 n23 n43 n53 n73 p

private theorem cover40 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n53 : Neg r 5 3) (n73 : Neg r 7 3) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell4 h n11 n40
  · exact cover38 h n11 n41 n53 n73 o2 o6 o8 p
  · exact cell29 h n42 n73
  · exact cover39 h n11 n43 n53 n73 o2 p

private theorem cover41 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n53 : Neg r 5 3) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell14 h n11 n70
  · exact cover34 h n11 n53 n71 o2 o6 o8 p
  · exact cell85 h n53 n72
  · exact cover40 h n11 n53 n73 o2 o4 o6 o8 p

private theorem cover42 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell70 h n11 n50
  · exact cover30 h n11 n51 o2 o6 p
  · exact cell77 h n11 n52 p
  · exact cover41 h n11 n53 o2 o4 o6 o7 o8 p

private theorem cover43 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell101 h n21 n60 n71
  · exact cell71 h n21 n61 p
  · exact cell102 h n31 n62 n71 p
  · exact cell73 h n21 n63 p

private theorem cover44 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n53 : Neg r 5 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell38 h n71 n80
  · exact cell42 h n60 n81
  · exact cell82 h n53 n82
  · exact cell57 h n22 n83

private theorem cover45 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (o5 : Outside r 5) (o8 : Outside r 8) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell103 h n50 n71
  · exact cell51 h n51 n60
  · exact cell104 h n13 n31 n52 n60
  · exact cover44 h n22 n53 n60 n71 o8

private theorem cover46 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o5 : Outside r 5) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover45 h n13 n22 n31 n60 n71 o5 o8
  · exact cell105 h n13 n22 n61 p
  · exact cell102 h n31 n62 n71 p
  · exact cell75 h n22 n63

private theorem cover47 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (o5 : Outside r 5) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell100 h n20 n31 n71 p
  · exact cover43 h n21 n31 n71 o6 p
  · exact cover46 h n13 n22 n31 n71 o5 o6 o8 p
  · exact cell106 h n23 n31 n71 p

private theorem cover48 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n41 : Neg r 4 1) (n73 : Neg r 7 3) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell107 h n21 n41 n60
  · exact cell108 h n21 n41 n61 p
  · exact cell109 h n41 n62 n73 p
  · exact cell110 h n21 n41 n63 p

private theorem cover49 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (n60 : Neg r 6 0) (n73 : Neg r 7 3) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell89 h n22 n41 n73 n80
  · exact cell42 h n60 n81
  · exact cell111 h n41 n60 n73 n82
  · exact cell57 h n22 n83

private theorem cover50 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (n73 : Neg r 7 3) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover49 h n22 n41 n60 n73 o8
  · exact cell90 h n22 n61 n73 p
  · exact cell109 h n41 n62 n73 p
  · exact cell75 h n22 n63

private theorem cover51 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n73 : Neg r 7 3) (o2 : Outside r 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell86 h n20 n41
  · exact cover48 h n21 n41 n73 o6 p
  · exact cover50 h n22 n41 n73 o6 o8 p
  · exact cell112 h n23 n31 n41 n73 p

private theorem cover52 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n73 : Neg r 7 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell93 h n20 n43 p
  · exact cell113 h n21 n43 p
  · exact cell114 h n22 n43 n73
  · exact cell115 h n23 n31 n43 n73 p

private theorem cover53 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell1 h n31 n40
  · exact cover51 h n31 n41 n73 o2 o6 o8 p
  · exact cell29 h n42 n73
  · exact cover52 h n31 n43 n73 o2 p

private theorem cover54 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell99 h n31 n70
  · exact cover47 h n13 n31 n71 o2 o5 o6 o8 p
  · exact cell28 h n13 n72
  · exact cover53 h n31 n73 o2 o4 o6 o8 p

private theorem cover55 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell117 h n33 n40 p
  · exact cell86 h n20 n41
  · exact cell13 h n33 n42
  · exact cell93 h n20 n43 p

private theorem cover56 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell120 h n23 n33 n40 p
  · exact cell121 h n13 n23 n33 n41 p
  · exact cell13 h n33 n42
  · exact cell122 h n23 n33 n43 p

private theorem cover57 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (o2 : Outside r 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover55 h n20 n33 o4 p
  · exact cell118 h n21 n33 p
  · exact cell119 h n22 n33
  · exact cover56 h n13 n23 n33 o4 p

private theorem cover58 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell98 h n13 n30 p
  · exact cover54 h n13 n31 o2 o4 o5 o6 o7 o8 p
  · exact cell116 h n13 n32
  · exact cover57 h n13 n33 o2 o4 p

private theorem cover59 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell69 h n10 p
  · exact cover42 h n11 o2 o4 o5 o6 o7 o8 p
  · exact cell97 h n12 p
  · exact cover58 h n13 o2 o3 o4 o5 o6 o7 o8 p

private theorem cover60 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell123 h n00 p
  · exact cell124 h n01 p
  · exact cell125 h n02 p
  · exact cell126 h n03 p

private theorem cover61 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell127 h n90 p
  · exact cell128 h n91 p
  · exact cell129 h n92 p
  · exact cell130 h n93 p

private theorem cover62 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell131 h n00 p
  · exact cell132 h n01 p
  · exact cell133 h n02 p
  · exact cell134 h n03 p

private theorem cover63 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell135 h n90 p
  · exact cell136 h n91 p
  · exact cell137 h n92 p
  · exact cell138 h n93 p

private theorem cover64 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell139 h n00 p
  · exact cell140 h n01 p
  · exact cell141 h n02 p
  · exact cell142 h n03 p

private theorem cover65 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell143 h n90 p
  · exact cell144 h n91 p
  · exact cell145 h n92 p
  · exact cell146 h n93 p

private theorem cover66 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell147 h n00 p
  · exact cell148 h n01 p
  · exact cell149 h n02 p
  · exact cell150 h n03 p

private theorem cover67 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell151 h n90 p
  · exact cell152 h n91 p
  · exact cell153 h n92 p
  · exact cell154 h n93 p

private theorem valid {r : Register} (h : Regular r true 2) (i : Fin 10) (j : Fin 4) :
    ((Piece r i.val).line r false 2 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,mixed,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk,Fin.ext_iff] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r false 2) :
    (Piece r 1).contains r false 2 ∨ (Piece r 2).contains r false 2 ∨ (Piece r 3).contains r false 2 ∨ (Piece r 4).contains r false 2 ∨ (Piece r 5).contains r false 2 ∨ (Piece r 6).contains r false 2 ∨ (Piece r 7).contains r false 2 ∨ (Piece r 8).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r false 2 (valid h.regular 0) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r false 2 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover60 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r false 2 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover61 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r false 2 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover62 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r false 2 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover63 h (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r false 2 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover64 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r false 2 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover65 h (outside 9 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r false 2 (valid h.regular 7) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover66 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r false 2 (valid h.regular 8) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover67 h (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r false 2) :
    (Piece r 1).contains r false 2 ∨ (Piece r 2).contains r false 2 ∨ (Piece r 3).contains r false 2 ∨ (Piece r 4).contains r false 2 ∨ (Piece r 5).contains r false 2 ∨ (Piece r 6).contains r false 2 ∨ (Piece r 7).contains r false 2 ∨ (Piece r 8).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r false 2 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover59 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r true 2) (multiple : r.M ∣ r.S) (scaleRun : r.S=r.M)
    (lattice : ∀ i : Fin 10, (mixed r true (-1) false i.val).lattice r 1 false 2) :
    ((mixed r true (-1) false 0).contains r false 2 ∨ (mixed r true (-1) false 9).contains r false 2) ↔ ∃ i : Fin 8, (mixed r true (-1) false (i.val+1)).contains r false 2 := by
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

end FLatticePaper.Tiles.MixedRegisterOddOneDirectHighEven
