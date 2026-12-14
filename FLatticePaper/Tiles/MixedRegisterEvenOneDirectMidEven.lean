import FLatticePaper.Tiles.CorrectedMixedDiagram
import Mathlib.Tactic.ClearExcept

/-! The even mixed alternate diagram, with prefix letter 1, previous sign -1,
sector 1, and even physical parity. -/

namespace FLatticePaper.Tiles.MixedRegisterEvenOneDirectMidEven

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram CorrectedMixedDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := mixed r true (-1) true i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r false 1 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r false 1 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r true 1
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
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact1 {r : Register} (b0 : Hyp r) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact2 {r : Register} (b0 : Hyp r) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact3 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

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
    r.Y - 1 + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact8 {r : Register} (b0 : Neg r 3 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.X + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact12 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact13 {r : Register} (b0 : Neg r 3 1) :
    2 * r.T ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact14 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact15 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + 2 * r.T - 1) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact16 {r : Register} (b0 : Neg r 3 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact17 {r : Register} (b0 : Pos r 0) :
    -1 < r.X ∨ r.Y + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact18 {r : Register} (b0 : Neg r 3 3) :
    r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact19 {r : Register} (b0 : Neg r 1 1) :
    r.M < r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact20 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M - 1) + 2 * r.n < 4 ∨ 4 * r.T < r.X + r.T + (-r.d + -r.n) := by
  normalize_fact b0 9

private theorem fact21 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact22 {r : Register} (b0 : Pos r 0) :
    r.X < 1 + (r.M + r.T) + r.n ∨ 1 - (r.Y + (r.d + r.n)) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact23 {r : Register} (b0 : Neg r 1 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Neg r 3 0) :
    r.Y + 2 * r.n < 1 ∨ r.T < r.X + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact25 {r : Register} (b0 : Hyp r) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact26 {r : Register} (b0 : Neg r 3 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact27 {r : Register} (b0 : Neg r 3 2) :
    r.X < 1 ∨ 2 * r.T < r.Y := by
  normalize_fact b0 6

private theorem fact28 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M - 1) + 2 * r.n < 1 ∨ r.T < r.X + r.T + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact29 {r : Register} (b0 : Pos r 0) :
    -4 < r.X ∨ r.Y ≤ -(4 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact30 {r : Register} (b0 : Pos r 0) :
    -3 < r.X ∨ r.Y ≤ -(3 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact31 {r : Register} (b0 : Pos r 0) :
    -2 < r.X ∨ r.Y ≤ -(2 * (r.M + 2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact32 {r : Register} (b0 : Pos r 0) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact33 {r : Register} (b0 : Neg r 3 3) :
    r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact34 {r : Register} (b0 : Neg r 1 3) :
    r.M + r.n < r.X - r.T := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T - (r.Y - (r.M - 1) + (r.d - r.n)) < -1 ∨ r.X + r.T + r.d < r.T + 1 := by
  normalize_fact b0 4

private theorem fact37 {r : Register} (b0 : Neg r 4 2) :
    r.X + r.T ≤ 4 := by
  normalize_fact b0 0

private theorem fact38 {r : Register} (b0 : Neg r 3 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Neg r 4 3) :
    r.T ≤ 4 + (r.X + r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Neg r 3 1) :
    2 * r.T - (r.Y + (r.d - r.n)) < -1 ∨ r.X + r.d < r.T + 1 := by
  normalize_fact b0 4

private theorem fact42 {r : Register} (b0 : Neg r 3 1) :
    2 * r.T < r.Y + (r.d - r.n) ∨ r.X + r.d < 1 := by
  normalize_fact b0 5

private theorem fact43 {r : Register} (b0 : Neg r 4 3) :
    r.T + r.n < r.X + r.T ∨ r.Y - (r.M - 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact44 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + 2 * r.n < 1 ∨ r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact45 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + 2 * r.n < 3 ∨ 3 * r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) := by
  normalize_fact b0 8

private theorem fact46 {r : Register} (b0 : Neg r 4 3) :
    r.T - (r.X + r.T + -r.n) < 1 ∨ 2 * r.T < 1 - (r.Y - (r.M - 1) + (r.d + r.n)) := by
  normalize_fact b0 6

private theorem fact47 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + 2 * r.n < 0 ∨ 0 < r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact48 {r : Register} (b0 : Neg r 5 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.T < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact49 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + (r.Y - r.M + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact50 {r : Register} (b0 : Neg r 5 2) :
    r.X < r.M ∨ r.M < r.Y := by
  normalize_fact b0 5

private theorem fact51 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M - 1) + 2 * r.n < 1 ∨ r.T < r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact53 {r : Register} (b0 : Neg r 7 1) :
    r.M ≤ 4 + (r.Y - (r.M - 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact54 {r : Register} (b0 : Neg r 7 2) :
    r.X < r.M - r.T := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M < 1 ∨ 2 * r.T < r.Y - r.M := by
  normalize_fact b0 6

private theorem fact56 {r : Register} (b0 : Neg r 7 3) :
    r.T + r.n < r.X - (r.M - r.T) := by
  normalize_fact b0 0

private theorem fact57 {r : Register} (b0 : Neg r 5 3) :
    r.T + r.n < r.X - r.M ∨ r.Y - r.M + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact58 {r : Register} (b0 : Neg r 4 3) :
    r.T - (r.X + r.T + -r.n) < -1 ∨ r.Y - (r.M - 1) + (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact59 {r : Register} (b0 : Neg r 8 1) :
    r.M ≤ 4 + (r.Y - 2 * r.T + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact60 {r : Register} (b0 : Neg r 8 1) :
    r.M < r.Y - 2 * r.T + (r.d - r.n) ∨ r.d < r.M - r.T + 1 + (r.T - r.M) - r.X := by
  normalize_fact b0 5

private theorem fact61 {r : Register} (b0 : Neg r 8 2) :
    r.X < r.M - r.T + 1 + (r.T - r.M) := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact63 {r : Register} (b0 : Neg r 8 3) :
    r.T + r.n < r.X - (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact65 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -(4 * (r.M + r.T)) := by
  normalize_fact b0 0 1

private theorem fact66 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -(3 * (r.M + r.T)) := by
  normalize_fact b0 0 2

private theorem fact67 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -(2 * (r.M + r.T)) := by
  normalize_fact b0 0 3

private theorem fact68 {r : Register} (b0 : Pos r 0) :
    r.X ≤ r.M + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact69 {r : Register} (b0 : Neg r 5 0) :
    r.Y - r.M + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y - r.M + (r.d - r.n)) < 1 ∨ r.T < 1 - (r.X - r.M + r.d) := by
  normalize_fact b0 6

private theorem fact71 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + (r.M - 1)) + 2 * r.n < 1 ∨ r.T < r.X - (r.M + -r.T) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact72 {r : Register} (b0 : Neg r 7 1) :
    r.M < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.d < r.M - r.T - r.X := by
  normalize_fact b0 5

private theorem fact73 {r : Register} (b0 : Neg r 5 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact74 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + (r.M - 1)) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : Neg r 6 2) :
    r.X ≤ 4 + (r.M + -r.T) := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -r.T) + -r.n) < 1 ∨ 2 * r.T < 1 - (r.Y - (r.M + (r.M - 1)) + (r.d + r.n)) := by
  normalize_fact b0 6

private theorem fact77 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + -r.n) < -1 ∨ r.Y - r.M + (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact78 {r : Register} (b0 : Pos r 0) :
    r.X < 4 + (r.M + r.T) + r.n ∨ 4 * (r.M + 2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact79 {r : Register} (b0 : Pos r 0) :
    r.X < 3 + (r.M + r.T) + r.n ∨ 3 * (r.M + 2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact80 {r : Register} (b0 : Pos r 0) :
    r.X < 2 + (r.M + r.T) + r.n ∨ 2 * (r.M + 2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact81 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y - r.M + (r.d - r.n)) < -1 ∨ r.X - r.M + r.d < r.T + 1 := by
  normalize_fact b0 4

private theorem fact82 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X - r.M + -r.n) := by
  normalize_fact b0 0

private theorem fact83 {r : Register} (b0 : Neg r 2 1) :
    r.M < r.Y - (r.M + 2 * r.T - 1) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact84 {r : Register} (b0 : Neg r 2 2) :
    r.X < 1 - r.T := by
  normalize_fact b0 0

private theorem fact85 {r : Register} (b0 : Neg r 2 3) :
    r.M + r.n < r.X - (1 - r.T) := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + (r.M - 1)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact87 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact88 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -r.T) < 1 ∨ 2 * r.T < r.Y - (r.M + (r.M - 1)) := by
  normalize_fact b0 6

private theorem fact89 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < 1 + (r.M + 2 * r.T) ∨ 1 - (r.X + r.d) + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact90 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d < 1 := by
  normalize_fact b0 5

private theorem fact91 {r : Register} (b0 : Neg r 6 3) :
    r.T + r.n < r.X - (r.M + -r.T) ∨ r.Y - (r.M + (r.M - 1)) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact92 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < 3 + (r.M + 2 * r.T) ∨ 3 * (r.M + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact93 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < 2 + (r.M + 2 * r.T) ∨ 2 * (r.M + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 3

private theorem fact94 {r : Register} (b0 : Neg r 6 3) :
    r.T ≤ 4 + (r.X - (r.M + -r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact95 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact96 {r : Register} (b0 : Neg r 5 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 0 < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact97 {r : Register} (b0 : Pos r 9) :
    r.X + r.T < 1 + (r.M + r.T) + r.n ∨ 1 - (r.Y - (r.M + -1) + (r.d + r.n)) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact98 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y - r.M + (r.d - r.n)) < 3 ∨ 3 * r.T < 1 - (r.X - r.M + r.d) := by
  normalize_fact b0 8

private theorem fact99 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact100 {r : Register} (b0 : Pos r 9) :
    -4 < r.X + r.T ∨ 4 * (r.M + 2 * r.T) + r.Y + 1 ≤ r.M := by
  normalize_fact b0 2 1

private theorem fact101 {r : Register} (b0 : Pos r 9) :
    -1 < r.X + r.T ∨ r.Y - (r.M + -1) + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact102 {r : Register} (b0 : Pos r 9) :
    0 < r.X + r.T ∨ r.Y + 1 ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact103 {r : Register} (b0 : Pos r 9) :
    r.X + r.T ≤ r.M + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact104 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + (r.M - 1)) + (r.d - r.n)) < -1 ∨ r.X - (r.M + -r.T) + r.d < r.T + 1 := by
  normalize_fact b0 4

private theorem fact105 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) + (r.d - r.n) < 2 + (r.M + 2 * r.T) ∨ 2 * (r.M + r.T) + 1 ≤ r.X + r.T + r.d := by
  normalize_fact b0 1 3

private theorem fact106 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) + (r.d - r.n) < 1 + (r.M + 2 * r.T) ∨ 1 - (r.X + r.T + r.d) + r.M ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact107 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -r.T) + -r.n) < -1 ∨ r.Y - (r.M + (r.M - 1)) + (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact108 {r : Register} (b0 : Pos r 9) :
    r.X + r.T < 2 + (r.M + r.T) + r.n ∨ 2 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + -1) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact109 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + (r.M - 1)) + (r.d - r.n) ∨ r.X - (r.M + -r.T) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact110 {r : Register} (b0 : Pos r 9) :
    r.X + r.T < 4 + (r.M + r.T) + r.n ∨ 4 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + -1) + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact111 {r : Register} (b0 : Pos r 9) :
    r.X + r.T < 3 + (r.M + r.T) + r.n ∨ 3 * (r.M + 2 * r.T) + 1 ≤ r.Y - (r.M + -1) + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact112 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + (r.M - 1)) + 2 * r.n < 0 ∨ 0 < r.X - (r.M + -r.T) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact113 {r : Register} (b0 : Neg r 7 1) :
    r.M - (r.Y - (r.M - 1) + (r.d - r.n)) < 2 ∨ r.d + 2 * r.T < r.M - r.T - r.X := by
  normalize_fact b0 7

private theorem fact114 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact115 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact116 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact117 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact118 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact119 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact120 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact121 {r : Register} (b0 : Hyp r) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact122 {r : Register} (b0 : Hyp r) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact123 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X + r.T + r.d < 1 := by
  normalize_fact b0 5

private theorem fact124 {r : Register} (b0 : Neg r 4 2) :
    r.X + r.T < 1 ∨ 2 * r.T < r.Y - (r.M - 1) := by
  normalize_fact b0 6

private theorem fact125 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M < 2 ∨ 2 * (2 * r.T) < r.Y - r.M := by
  normalize_fact b0 7

private theorem fact126 {r : Register} (b0 : Neg r 7 1) :
    r.M - (r.Y - (r.M - 1) + (r.d - r.n)) < -1 ∨ r.d < r.M - r.T - r.X + r.T := by
  normalize_fact b0 4

private theorem fact127 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M - 1) + 2 * r.n < 2 ∨ 2 * r.T < r.X + r.T + (-r.d + -r.n) := by
  normalize_fact b0 7

private theorem fact128 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact129 {r : Register} (b0 : Neg r 4 2) :
    r.X + r.T < 0 ∨ r.M - 1 < r.Y := by
  normalize_fact b0 5

private theorem fact130 {r : Register} (b0 : Pos r 9) :
    -3 < r.X + r.T ∨ 3 * (r.M + 2 * r.T) + r.Y + 1 ≤ r.M := by
  normalize_fact b0 2 2

private theorem fact131 {r : Register} (b0 : Pos r 9) :
    -2 < r.X + r.T ∨ 2 * (r.M + 2 * r.T) + r.Y + 1 ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact132 {r : Register} (b0 : Neg r 3 2) :
    r.X < 2 ∨ 2 * (2 * r.T) < r.Y := by
  normalize_fact b0 7

private theorem fact133 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) + (r.d - r.n) < 4 + (r.M + 2 * r.T) ∨ 4 * (r.M + r.T) + 1 ≤ r.X + r.T + r.d := by
  normalize_fact b0 1 1

private theorem fact134 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) + (r.d - r.n) < 3 + (r.M + 2 * r.T) ∨ 3 * (r.M + r.T) + 1 ≤ r.X + r.T + r.d := by
  normalize_fact b0 1 2

private theorem fact135 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M - 1) + 2 * r.n < 0 ∨ 0 < r.X + r.T + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact136 {r : Register} (b0 : Pos r 9) :
    -3 < r.Y - (r.M + -1) + 2 * r.n ∨ r.X + r.T + (-r.d + -r.n) ≤ -(3 * (r.M + r.T)) := by
  normalize_fact b0 0 2

private theorem fact137 {r : Register} (b0 : Pos r 9) :
    -2 < r.Y - (r.M + -1) + 2 * r.n ∨ r.X + r.T + (-r.d + -r.n) ≤ -(2 * (r.M + r.T)) := by
  normalize_fact b0 0 3

private theorem fact138 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M + -1) + 2 * r.n ∨ r.X + r.T + (-r.d + -r.n) + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact139 {r : Register} (b0 : Pos r 9) :
    0 < r.Y - (r.M + -1) + 2 * r.n ∨ r.X + r.T + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact140 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n < 1 ∨ r.M + r.T < r.X + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact141 {r : Register} (b0 : Pos r 1) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact142 {r : Register} (b0 : Pos r 1) :
    r.X ≤ r.M + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact143 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact144 {r : Register} (b0 : Pos r 1) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact145 {r : Register} (b0 : Pos r 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact146 {r : Register} (b0 : Neg r 0 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact147 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact148 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + -1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact149 {r : Register} (b0 : Pos r 2) :
    0 ≤ r.Y - (r.M + 2 * r.T - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact150 {r : Register} (b0 : Pos r 2) :
    1 ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact151 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.M + r.n + (1 - r.T) := by
  normalize_fact b0 3 0

private theorem fact152 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X + r.T + r.d < 1 := by
  normalize_fact b0 5

private theorem fact153 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + 2 * r.T - 1) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact154 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T < 1 ∨ r.M + 2 * r.T < r.Y - (r.M + -1) := by
  normalize_fact b0 6

private theorem fact155 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T ≤ 4 + (r.X + r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact156 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact157 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.X + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact158 {r : Register} (b0 : Pos r 3) :
    -1 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact159 {r : Register} (b0 : Pos r 3) :
    0 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact160 {r : Register} (b0 : Pos r 3) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact161 {r : Register} (b0 : Pos r 3) :
    r.X < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact162 {r : Register} (b0 : Pos r 3) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact163 {r : Register} (b0 : Pos r 3) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact164 {r : Register} (b0 : Neg r 0 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact165 {r : Register} (b0 : Neg r 0 2) :
    r.X < 1 ∨ r.M + 2 * r.T < r.Y := by
  normalize_fact b0 6

private theorem fact166 {r : Register} (b0 : Pos r 3) :
    r.Y + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact167 {r : Register} (b0 : Pos r 3) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact168 {r : Register} (b0 : Pos r 3) :
    -1 < r.X ∨ r.Y ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact169 {r : Register} (b0 : Pos r 3) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact170 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact171 {r : Register} (b0 : Pos r 3) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact172 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + -1) + 2 * r.n < 0 ∨ 0 < r.X + r.T + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact173 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + -1) + 2 * r.n < 1 ∨ r.M + r.T < r.X + r.T + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact174 {r : Register} (b0 : Pos r 4) :
    -1 < r.Y - (r.M - 1) + 2 * r.n ∨ r.X + r.T + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact175 {r : Register} (b0 : Pos r 4) :
    0 < r.Y - (r.M - 1) + 2 * r.n ∨ r.X + r.T + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact176 {r : Register} (b0 : Pos r 4) :
    -4 ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact177 {r : Register} (b0 : Pos r 4) :
    r.X + r.T < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M - 1) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact178 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y - (r.M + -1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact179 {r : Register} (b0 : Pos r 4) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact180 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact181 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T ≤ 4 := by
  normalize_fact b0 0

private theorem fact182 {r : Register} (b0 : Neg r 9 2) :
    r.X + r.T < 0 ∨ r.M < r.Y + 1 := by
  normalize_fact b0 5

private theorem fact183 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M - 1) + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + r.T + r.d := by
  normalize_fact b0 1 2

private theorem fact184 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.T + r.d := by
  normalize_fact b0 1 4

private theorem fact185 {r : Register} (b0 : Pos r 4) :
    -1 < r.X + r.T ∨ 2 * r.T + r.Y ≤ r.M - 1 := by
  normalize_fact b0 2 4

private theorem fact186 {r : Register} (b0 : Pos r 4) :
    0 < r.X + r.T ∨ r.Y ≤ r.M - 1 := by
  normalize_fact b0 2 5

private theorem fact187 {r : Register} (b0 : Pos r 4) :
    r.X + r.T ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact188 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact189 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact190 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T - (r.Y + (r.d - r.n)) < -1 ∨ -r.T < 1 - (r.X + r.d) + r.M := by
  normalize_fact b0 4

private theorem fact191 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T < r.Y + (r.d - r.n) ∨ r.X + r.d < 1 := by
  normalize_fact b0 5

private theorem fact192 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - r.M + r.d := by
  normalize_fact b0 1 3

private theorem fact193 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - r.M + r.d := by
  normalize_fact b0 1 4

private theorem fact194 {r : Register} (b0 : Pos r 5) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact195 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact196 {r : Register} (b0 : Pos r 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact197 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - (r.X + -r.n) < -1 ∨ -(2 * r.T) < 1 - (r.Y + (r.d + r.n)) + r.M := by
  normalize_fact b0 4

private theorem fact198 {r : Register} (b0 : Pos r 5) :
    0 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact199 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - r.M + r.d := by
  normalize_fact b0 1 2

private theorem fact200 {r : Register} (b0 : Pos r 5) :
    r.X - r.M < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - r.M + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact201 {r : Register} (b0 : Pos r 5) :
    r.X - r.M < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - r.M + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact202 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + (r.M - 1)) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact203 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M - 1)) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact204 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T - (r.Y - (r.M + -1) + (r.d - r.n)) < -1 ∨ -r.T < 1 - (r.X + r.T + r.d) + r.M := by
  normalize_fact b0 4

private theorem fact205 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M - 1)) + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + -r.T) + r.d := by
  normalize_fact b0 1 3

private theorem fact206 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M - 1)) + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + -r.T) + r.d := by
  normalize_fact b0 1 4

private theorem fact207 {r : Register} (b0 : Pos r 6) :
    r.M < r.X + r.T ∨ r.Y ≤ r.M + (r.M - 1) := by
  normalize_fact b0 2 5

private theorem fact208 {r : Register} (b0 : Pos r 6) :
    r.X ≤ r.T + 4 + r.n + (r.M + -r.T) := by
  normalize_fact b0 3 0

private theorem fact209 {r : Register} (b0 : Pos r 6) :
    r.M ≤ r.X + 4 + r.T := by
  normalize_fact b0 2 0

private theorem fact210 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T - (r.X + r.T + -r.n) < -1 ∨ -(2 * r.T) < 1 - (r.Y - (r.M + -1) + (r.d + r.n)) + r.M := by
  normalize_fact b0 4

private theorem fact211 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T + r.n < r.X + r.T ∨ r.Y - (r.M + -1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact212 {r : Register} (b0 : Pos r 6) :
    0 < r.Y - (r.M + (r.M - 1)) + 2 * r.n ∨ r.X - (r.M + -r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact213 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M - 1)) + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + -r.T) + r.d := by
  normalize_fact b0 1 2

private theorem fact214 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -r.T) < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + (r.M - 1)) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact215 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -r.T) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + (r.M - 1)) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact216 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact217 {r : Register} (b0 : Pos r 7) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact218 {r : Register} (b0 : Pos r 7) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact219 {r : Register} (b0 : Pos r 7) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact220 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact221 {r : Register} (b0 : Pos r 8) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact222 {r : Register} (b0 : Pos r 8) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact223 {r : Register} (b0 : Pos r 8) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem cell0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10; have f8 := fact8 n30
  have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact12 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact13 n31; have f7 := fact14 n40
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10; have f8 := fact15 n20
  have f9 := fact16 n32; have f10 := fact14 n40; have f11 := fact9 p; have f12 := fact11 p
  have f13 := fact17 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10; have f8 := fact18 n33
  have f9 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact19 n11
  have f8 := fact15 n20; have f9 := fact14 n40; have f10 := fact20 n40; have f11 := fact21 p
  have f12 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact23 n12; have f8 := fact8 n30
  have f9 := fact24 n30; have f10 := fact9 p; have f11 := fact10 p; have f12 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact23 n12; have f9 := fact15 n20; have f10 := fact26 n32; have f11 := fact16 n32
  have f12 := fact27 n32; have f13 := fact28 n40; have f14 := fact9 p; have f15 := fact11 p
  have f16 := fact29 p; have f17 := fact30 p; have f18 := fact31 p; have f19 := fact17 p
  have f20 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact23 n12; have f8 := fact18 n33
  have f9 := fact33 n33; have f10 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact3 h; have f1 := fact6 h; have f2 := fact34 n13; have f3 := fact15 n20
  have f4 := fact14 n40; have f5 := fact21 p; have f6 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact15 n20
  have f8 := fact35 n41; have f9 := fact36 n41; have f10 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact37 n42; have f8 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n30 : Neg r 3 0) (n80 : Neg r 8 0) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 n11; have f7 := fact38 n30
  have f8 := fact39 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact23 n12
  have f8 := fact8 n30; have f9 := fact24 n30; have f10 := fact40 n43; have f11 := fact9 p
  have f12 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact3 h; have f1 := fact6 h; have f2 := fact34 n13; have f3 := fact15 n20
  have f4 := fact39 n80; have f5 := fact21 p; have f6 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact15 n20; have f9 := fact13 n31; have f10 := fact41 n31; have f11 := fact42 n31
  have f12 := fact43 n43; have f13 := fact39 n80; have f14 := fact44 n80; have f15 := fact45 n80
  have f16 := fact21 p; have f17 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact26 n32; have f8 := fact27 n32
  have f9 := fact46 n43; have f10 := fact47 n80; have f11 := fact9 p; have f12 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n50 : Neg r 5 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact19 n11; have f7 := fact15 n20; have f8 := fact48 n50
  have f9 := fact39 n80; have f10 := fact21 p; have f11 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n51 : Neg r 5 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 n11; have f7 := fact49 n51
  have f8 := fact39 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (n70 : Neg r 7 0) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 n11; have f7 := fact50 n52
  have f8 := fact51 n70; have f9 := fact52 n70; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact53 n71; have f7 := fact39 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact18 n33; have f7 := fact54 n72
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact15 n20; have f5 := fact55 n52; have f6 := fact56 n73
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n53 : Neg r 5 3) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact19 n11; have f7 := fact15 n20; have f8 := fact57 n53
  have f9 := fact39 n80; have f10 := fact21 p; have f11 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n81 : Neg r 8 1) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact15 n20; have f7 := fact58 n43
  have f8 := fact59 n81; have f9 := fact60 n81; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact40 n43; have f9 := fact46 n43; have f10 := fact61 n82; have f11 := fact9 p
  have f12 := fact32 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n20 : Neg r 2 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact62 h
  have f8 := fact7 n10; have f9 := fact15 n20; have f10 := fact63 n83; have f11 := fact64 p
  have f12 := fact65 p; have f13 := fact66 p; have f14 := fact67 p; have f15 := fact9 p
  have f16 := fact10 p; have f17 := fact21 p; have f18 := fact11 p; have f19 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact19 n11; have f7 := fact15 n20; have f8 := fact69 n50
  have f9 := fact48 n50; have f10 := fact21 p; have f11 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact15 n20; have f6 := fact70 n51; have f7 := fact63 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact15 n20; have f6 := fact55 n52; have f7 := fact71 n60; have f8 := fact53 n71
  have f9 := fact72 n71; have f10 := fact63 n83; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact54 n72; have f6 := fact63 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n61 : Neg r 6 1) (n83 : Neg r 8 3) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 n11; have f7 := fact15 n20
  have f8 := fact73 n52; have f9 := fact74 n61; have f10 := fact63 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n62 : Neg r 6 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact12 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact75 n62; have f7 := fact63 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact19 n11; have f7 := fact15 n20; have f8 := fact55 n52
  have f9 := fact76 n63; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n53 : Neg r 5 3) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact62 h; have f7 := fact19 n11; have f8 := fact15 n20
  have f9 := fact77 n53; have f10 := fact57 n53; have f11 := fact63 n83; have f12 := fact21 p
  have f13 := fact68 p; have f14 := fact78 p; have f15 := fact79 p; have f16 := fact80 p
  have f17 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact23 n12; have f5 := fact63 n83; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact3 h; have f1 := fact6 h; have f2 := fact34 n13; have f3 := fact15 n20
  have f4 := fact69 n50; have f5 := fact21 p; have f6 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact4 h; have f2 := fact34 n13; have f3 := fact15 n20
  have f4 := fact81 n51; have f5 := fact21 p; have f6 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n52 : Neg r 5 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact34 n13; have f7 := fact73 n52
  have f8 := fact63 n83; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n53 : Neg r 5 3) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact62 h; have f7 := fact34 n13; have f8 := fact15 n20
  have f9 := fact82 n53; have f10 := fact77 n53; have f11 := fact63 n83; have f12 := fact64 p
  have f13 := fact65 p; have f14 := fact66 p; have f15 := fact67 p; have f16 := fact9 p
  have f17 := fact10 p; have f18 := fact21 p; have f19 := fact68 p; have f20 := fact78 p
  have f21 := fact79 p; have f22 := fact80 p; have f23 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact83 n21
  have f8 := fact64 p; have f9 := fact21 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact84 n22; have f8 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact7 n10; have f6 := fact85 n23; have f7 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact19 n11; have f7 := fact48 n50; have f8 := fact86 n60
  have f9 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n51 : Neg r 5 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact12 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact49 n51; have f7 := fact86 n60
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact85 n23; have f6 := fact73 n52; have f7 := fact71 n60
  have f8 := fact72 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact85 n23; have f5 := fact54 n72; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (n73 : Neg r 7 3) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact73 n52; have f7 := fact55 n52
  have f8 := fact71 n60; have f9 := fact56 n73; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n53 : Neg r 5 3) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact19 n11; have f7 := fact57 n53; have f8 := fact86 n60
  have f9 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact23 n12; have f6 := fact85 n23; have f7 := fact24 n30; have f8 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact13 n31; have f7 := fact51 n70
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact23 n12; have f6 := fact85 n23; have f7 := fact13 n31
  have f8 := fact86 n60; have f9 := fact71 n60; have f10 := fact72 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n60 : Neg r 6 0) (n73 : Neg r 7 3) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact23 n12; have f7 := fact13 n31
  have f8 := fact86 n60; have f9 := fact56 n73; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact85 n23; have f7 := fact26 n32
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact62 h; have f7 := fact23 n12
  have f8 := fact85 n23; have f9 := fact18 n33; have f10 := fact33 n33; have f11 := fact86 n60
  have f12 := fact66 p; have f13 := fact67 p; have f14 := fact9 p; have f15 := fact10 p
  have f16 := fact21 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact34 n13; have f7 := fact86 n60; have f8 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact85 n23
  have f8 := fact74 n61; have f9 := fact21 p; have f10 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact87 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact12 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact85 n23; have f10 := fact75 n62; have f11 := fact88 n62
  have f12 := fact10 p; have f13 := fact89 p; have f14 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact19 n11; have f9 := fact85 n23; have f10 := fact69 n50; have f11 := fact48 n50
  have f12 := fact21 p; have f13 := fact11 p; have f14 := fact68 p; have f15 := fact79 p
  have f16 := fact80 p; have f17 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact12 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact19 n11; have f10 := fact85 n23; have f11 := fact49 n51
  have f12 := fact81 n51; have f13 := fact90 n51; have f14 := fact91 n63; have f15 := fact92 p
  have f16 := fact93 p; have f17 := fact89 p; have f18 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact19 n11; have f8 := fact73 n52
  have f9 := fact55 n52; have f10 := fact76 n63; have f11 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact62 h
  have f8 := fact19 n11; have f9 := fact85 n23; have f10 := fact77 n53; have f11 := fact57 n53
  have f12 := fact64 p; have f13 := fact92 p; have f14 := fact93 p; have f15 := fact11 p
  have f16 := fact68 p; have f17 := fact79 p; have f18 := fact80 p; have f19 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact23 n12; have f7 := fact94 n63
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact34 n13; have f9 := fact85 n23; have f10 := fact69 n50; have f11 := fact67 p
  have f12 := fact68 p; have f13 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact34 n13
  have f8 := fact81 n51; have f9 := fact93 p; have f10 := fact68 p; have f11 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact34 n13
  have f8 := fact73 n52; have f9 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact87 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact62 h; have f9 := fact34 n13; have f10 := fact85 n23; have f11 := fact77 n53
  have f12 := fact9 p; have f13 := fact10 p; have f14 := fact21 p; have f15 := fact93 p
  have f16 := fact68 p; have f17 := fact78 p; have f18 := fact79 p; have f19 := fact80 p
  have f20 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 n10; have f8 := fact95 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n50 : Neg r 5 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact19 n11; have f8 := fact69 n50
  have f9 := fact96 n50; have f10 := fact97 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact19 n11
  have f8 := fact15 n20; have f9 := fact49 n51; have f10 := fact98 n51; have f11 := fact99 p
  have f12 := fact100 p; have f13 := fact101 p; have f14 := fact102 p; have f15 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact83 n21
  have f8 := fact104 n61; have f9 := fact105 p; have f10 := fact106 p; have f11 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact83 n21; have f8 := fact75 n62
  have f9 := fact106 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact62 h
  have f8 := fact19 n11; have f9 := fact83 n21; have f10 := fact49 n51; have f11 := fact107 n63
  have f12 := fact105 p; have f13 := fact103 p; have f14 := fact108 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact4 h; have f2 := fact6 h; have f3 := fact19 n11
  have f4 := fact84 n22; have f5 := fact49 n51; have f6 := fact99 p; have f7 := fact102 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact85 n23
  have f8 := fact104 n61; have f9 := fact109 n61; have f10 := fact105 p; have f11 := fact106 p
  have f12 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact85 n23; have f8 := fact75 n62
  have f9 := fact88 n62; have f10 := fact106 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact19 n11; have f9 := fact85 n23; have f10 := fact90 n51; have f11 := fact94 n63
  have f12 := fact107 n63; have f13 := fact91 n63; have f14 := fact105 p; have f15 := fact103 p
  have f16 := fact110 p; have f17 := fact111 p; have f18 := fact108 p; have f19 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact19 n11; have f9 := fact55 n52; have f10 := fact86 n60; have f11 := fact112 n60
  have f12 := fact71 n60; have f13 := fact53 n71; have f14 := fact72 n71; have f15 := fact113 n71
  have f16 := fact99 p; have f17 := fact102 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n61 : Neg r 6 1) (n71 : Neg r 7 1) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact15 n20; have f7 := fact74 n61
  have f8 := fact53 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n52 : Neg r 5 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact83 n21; have f8 := fact73 n52
  have f9 := fact104 n61; have f10 := fact105 p; have f11 := fact106 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact19 n11
  have f4 := fact84 n22; have f5 := fact53 n71; have f6 := fact99 p; have f7 := fact102 p
  have f8 := fact114 h; have f9 := fact115 h; have f10 := fact116 h; have f11 := fact117 h
  have f12 := fact118 h; have f13 := fact119 h; have f14 := fact120 h; have f15 := fact121 h
  have f16 := fact122 h; have f17 := fact87 h; have f18 := fact6 h; have f19 := fact12 h
  have f20 := fact25 h; have f21 := fact0 h; have f22 := fact62 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact85 n23
  have f8 := fact73 n52; have f9 := fact104 n61; have f10 := fact109 n61; have f11 := fact105 p
  have f12 := fact106 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact15 n20; have f7 := fact14 n40
  have f8 := fact53 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 n11; have f6 := fact15 n20; have f7 := fact123 n41; have f8 := fact53 n71
  have f9 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 n11; have f6 := fact15 n20; have f7 := fact124 n42; have f8 := fact53 n71
  have f9 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 n11; have f5 := fact43 n43; have f6 := fact61 n82
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n62 : Neg r 6 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact75 n62; have f7 := fact63 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact12 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact73 n52; have f10 := fact125 n52; have f11 := fact94 n63
  have f12 := fact91 n63; have f13 := fact126 n71; have f14 := fact105 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact19 n11; have f6 := fact127 n40; have f7 := fact54 n72
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact19 n11; have f7 := fact15 n20; have f8 := fact35 n41
  have f9 := fact123 n41; have f10 := fact73 n52; have f11 := fact54 n72; have f12 := fact128 p
  have f13 := fact100 p; have f14 := fact102 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact19 n11; have f7 := fact15 n20; have f8 := fact129 n42
  have f9 := fact124 n42; have f10 := fact54 n72; have f11 := fact95 p; have f12 := fact99 p
  have f13 := fact128 p; have f14 := fact100 p; have f15 := fact130 p; have f16 := fact131 p
  have f17 := fact101 p; have f18 := fact102 p; have f19 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (n43 : Neg r 4 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 n11; have f7 := fact15 n20
  have f8 := fact38 n30; have f9 := fact40 n43; have f10 := fact54 n72
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 n11; have f5 := fact42 n31; have f6 := fact43 n43; have f7 := fact54 n72
  have f8 := fact39 n80; have f9 := fact44 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n43 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact19 n11; have f7 := fact15 n20; have f8 := fact132 n32
  have f9 := fact43 n43; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact12 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact18 n33; have f7 := fact54 n72
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact62 h; have f7 := fact19 n11; have f8 := fact83 n21
  have f9 := fact54 n72; have f10 := fact95 p; have f11 := fact99 p; have f12 := fact133 p
  have f13 := fact134 p; have f14 := fact105 p; have f15 := fact106 p; have f16 := fact128 p
  have f17 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n40 : Neg r 4 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 n11; have f5 := fact84 n22; have f6 := fact135 n40
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact19 n11; have f7 := fact84 n22; have f8 := fact35 n41
  have f9 := fact54 n72; have f10 := fact95 p; have f11 := fact99 p; have f12 := fact133 p
  have f13 := fact134 p; have f14 := fact105 p; have f15 := fact102 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact19 n11; have f7 := fact84 n22; have f8 := fact37 n42
  have f9 := fact129 n42; have f10 := fact54 n72; have f11 := fact95 p; have f12 := fact99 p
  have f13 := fact133 p; have f14 := fact134 p; have f15 := fact105 p; have f16 := fact106 p
  have f17 := fact128 p; have f18 := fact100 p; have f19 := fact130 p; have f20 := fact131 p
  have f21 := fact101 p; have f22 := fact102 p; have f23 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact84 n22; have f7 := fact40 n43
  have f8 := fact54 n72; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact73 n52; have f9 := fact125 n52; have f10 := fact56 n73; have f11 := fact105 p
  have f12 := fact97 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact82 n53; have f8 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact23 n12
  have f8 := fact38 n30; have f9 := fact95 p; have f10 := fact128 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact15 n20; have f7 := fact13 n31; have f8 := fact123 n41
  have f9 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact15 n20; have f7 := fact13 n31; have f8 := fact124 n42
  have f9 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell104 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n80 : Neg r 8 0) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact23 n12; have f7 := fact42 n31
  have f8 := fact40 n43; have f9 := fact44 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell105 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact42 n31
  have f8 := fact40 n43; have f9 := fact43 n43; have f10 := fact61 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell106 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact23 n12; have f6 := fact83 n21; have f7 := fact106 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell107 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact84 n22; have f7 := fact13 n31; have f8 := fact102 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell108 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact23 n12; have f6 := fact85 n23; have f7 := fact109 n61; have f8 := fact106 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell109 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact62 h; have f7 := fact23 n12
  have f8 := fact85 n23; have f9 := fact13 n31; have f10 := fact75 n62; have f11 := fact88 n62
  have f12 := fact95 p; have f13 := fact134 p; have f14 := fact105 p; have f15 := fact106 p
  have f16 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell110 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact12 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact23 n12; have f10 := fact15 n20; have f11 := fact27 n32
  have f12 := fact14 n40; have f13 := fact135 n40; have f14 := fact28 n40; have f15 := fact136 p
  have f16 := fact137 p; have f17 := fact138 p; have f18 := fact139 p; have f19 := fact128 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell111 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact23 n12; have f9 := fact15 n20; have f10 := fact35 n41; have f11 := fact123 n41
  have f12 := fact128 p; have f13 := fact100 p; have f14 := fact130 p; have f15 := fact131 p
  have f16 := fact101 p; have f17 := fact102 p; have f18 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell112 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact62 h
  have f8 := fact23 n12; have f9 := fact15 n20; have f10 := fact129 n42; have f11 := fact124 n42
  have f12 := fact136 p; have f13 := fact137 p; have f14 := fact138 p; have f15 := fact99 p
  have f16 := fact128 p; have f17 := fact131 p; have f18 := fact101 p; have f19 := fact102 p
  have f20 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell113 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact15 n20; have f8 := fact132 n32
  have f9 := fact40 n43; have f10 := fact43 n43; have f11 := fact139 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell114 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact84 n22; have f8 := fact135 n40
  have f9 := fact138 p; have f10 := fact128 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell115 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact62 h; have f9 := fact23 n12; have f10 := fact84 n22; have f11 := fact35 n41
  have f12 := fact95 p; have f13 := fact105 p; have f14 := fact106 p; have f15 := fact128 p
  have f16 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell116 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (p : Pos r 9) : False := by
  have f0 := fact87 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact12 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact62 h; have f10 := fact23 n12; have f11 := fact84 n22
  have f12 := fact129 n42; have f13 := fact138 p; have f14 := fact105 p; have f15 := fact106 p
  have f16 := fact128 p; have f17 := fact100 p; have f18 := fact130 p; have f19 := fact131 p
  have f20 := fact101 p; have f21 := fact102 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell117 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact84 n22
  have f8 := fact40 n43; have f9 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell118 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (p : Pos r 9) : False := by
  have f0 := fact25 h; have f1 := fact87 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact12 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact23 n12; have f10 := fact18 n33; have f11 := fact33 n33
  have f12 := fact139 p; have f13 := fact106 p; have f14 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell119 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact34 n13; have f8 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell120 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact140 n00; have f5 := fact141 p; have f6 := fact142 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell121 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact143 n01; have f7 := fact144 p; have f8 := fact145 p
  have f9 := fact142 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell122 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact146 n02; have f7 := fact145 p
  have f8 := fact142 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell123 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact147 n03; have f5 := fact141 p; have f6 := fact142 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell124 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact148 n90; have f7 := fact149 p; have f8 := fact150 p
  have f9 := fact151 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell125 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact152 n91; have f5 := fact153 p; have f6 := fact150 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell126 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact154 n92; have f5 := fact153 p; have f6 := fact150 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell127 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact62 h; have f7 := fact155 n93
  have f8 := fact149 p; have f9 := fact153 p; have f10 := fact151 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell128 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact156 n00; have f9 := fact157 n00; have f10 := fact140 n00; have f11 := fact158 p
  have f12 := fact159 p; have f13 := fact160 p; have f14 := fact161 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell129 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact62 h
  have f8 := fact143 n01; have f9 := fact162 p; have f10 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell130 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact62 h; have f9 := fact146 n02; have f10 := fact164 n02; have f11 := fact165 n02
  have f12 := fact158 p; have f13 := fact166 p; have f14 := fact167 p; have f15 := fact160 p
  have f16 := fact168 p; have f17 := fact169 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell131 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact62 h
  have f8 := fact170 n03; have f9 := fact162 p; have f10 := fact163 p; have f11 := fact171 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell132 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact148 n90; have f9 := fact172 n90; have f10 := fact173 n90; have f11 := fact174 p
  have f12 := fact175 p; have f13 := fact176 p; have f14 := fact177 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell133 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact62 h
  have f8 := fact178 n91; have f9 := fact179 p; have f10 := fact180 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell134 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact62 h; have f9 := fact181 n92; have f10 := fact182 n92; have f11 := fact154 n92
  have f12 := fact174 p; have f13 := fact183 p; have f14 := fact184 p; have f15 := fact176 p
  have f16 := fact185 p; have f17 := fact186 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell135 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact62 h
  have f8 := fact155 n93; have f9 := fact179 p; have f10 := fact180 p; have f11 := fact187 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell136 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact62 h
  have f8 := fact156 n00; have f9 := fact188 p; have f10 := fact189 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell137 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact143 n01; have f9 := fact190 n01; have f10 := fact191 n01; have f11 := fact192 p
  have f12 := fact193 p; have f13 := fact194 p; have f14 := fact195 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell138 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact62 h
  have f8 := fact146 n02; have f9 := fact188 p; have f10 := fact189 p; have f11 := fact196 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell139 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact62 h; have f9 := fact170 n03; have f10 := fact197 n03; have f11 := fact147 n03
  have f12 := fact198 p; have f13 := fact199 p; have f14 := fact192 p; have f15 := fact195 p
  have f16 := fact200 p; have f17 := fact201 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell140 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact62 h
  have f8 := fact148 n90; have f9 := fact202 p; have f10 := fact203 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell141 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact178 n91; have f9 := fact204 n91; have f10 := fact152 n91; have f11 := fact205 p
  have f12 := fact206 p; have f13 := fact207 p; have f14 := fact208 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell142 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact62 h
  have f8 := fact181 n92; have f9 := fact202 p; have f10 := fact203 p; have f11 := fact209 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell143 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact62 h; have f9 := fact155 n93; have f10 := fact210 n93; have f11 := fact211 n93
  have f12 := fact212 p; have f13 := fact213 p; have f14 := fact205 p; have f15 := fact208 p
  have f16 := fact214 p; have f17 := fact215 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell144 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact156 n00
  have f8 := fact216 p; have f9 := fact217 p; have f10 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell145 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact143 n01; have f7 := fact219 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell146 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact146 n02; have f7 := fact217 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell147 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact170 n03; have f8 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell148 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 8) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact148 n90; have f7 := fact220 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell149 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 8) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact178 n91
  have f8 := fact221 p; have f9 := fact222 p; have f10 := fact223 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell150 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 8) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact181 n92
  have f8 := fact220 p; have f9 := fact221 p; have f10 := fact222 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell151 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 8) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact155 n93; have f7 := fact223 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell0 h n10 n30 p
  · exact cell1 h n31 n40
  · exact cell2 h n10 n20 n32 n40 p
  · exact cell3 h n10 n33 p

private theorem cover1 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell5 h n12 n30 p
  · exact cell1 h n31 n40
  · exact cell6 h n12 n20 n32 n40 p
  · exact cell7 h n12 n33 p

private theorem cover2 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n40 : Neg r 4 0) (o1 : Outside r 1) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover0 h n10 n20 n40 o3 p
  · exact cell4 h n11 n20 n40 p
  · exact cover1 h n12 n20 n40 o3 p
  · exact cell8 h n13 n20 n40 p

private theorem cover3 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (n43 : Neg r 4 3) (n80 : Neg r 8 0) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell0 h n10 n30 p
  · exact cell11 h n11 n30 n80
  · exact cell12 h n12 n30 n43 p
  · exact cell13 h n13 n20 n80 p

private theorem cover4 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n52 : Neg r 5 2) (n80 : Neg r 8 0) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell18 h n11 n52 n70
  · exact cell19 h n71 n80
  · exact cell20 h n33 n72
  · exact cell21 h n20 n52 n73

private theorem cover5 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n80 : Neg r 8 0) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell16 h n11 n20 n50 n80 p
  · exact cell17 h n11 n51 n80
  · exact cover4 h n11 n20 n33 n52 n80 o7
  · exact cell22 h n11 n20 n53 n80 p

private theorem cover6 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n80 : Neg r 8 0) (o1 : Outside r 1) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell3 h n10 n33 p
  · exact cover5 h n11 n20 n33 n80 o5 o7 p
  · exact cell7 h n12 n33 p
  · exact cell13 h n13 n20 n80 p

private theorem cover7 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n80 : Neg r 8 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover3 h n20 n30 n43 n80 o1 p
  · exact cell14 h n20 n31 n43 n80 p
  · exact cell15 h n32 n43 n80 p
  · exact cover6 h n20 n33 n80 o1 o5 o7 p

private theorem cover8 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (n83 : Neg r 8 3) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell18 h n11 n52 n70
  · exact cell28 h n20 n52 n60 n71 n83
  · exact cell29 h n72 n83
  · exact cell21 h n20 n52 n73

private theorem cover9 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n83 : Neg r 8 3) (o6 : Outside r 6) (o7 : Outside r 7) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover8 h n11 n20 n52 n60 n83 o7
  · exact cell30 h n11 n20 n52 n61 n83
  · exact cell31 h n62 n83
  · exact cell32 h n11 n20 n52 n63

private theorem cover10 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n83 : Neg r 8 3) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell26 h n11 n20 n50 p
  · exact cell27 h n20 n51 n83
  · exact cover9 h n11 n20 n52 n83 o6 o7
  · exact cell33 h n11 n20 n53 n83 p

private theorem cover11 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n83 : Neg r 8 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell35 h n13 n20 n50 p
  · exact cell36 h n13 n20 n51 p
  · exact cell37 h n13 n52 n83
  · exact cell38 h n13 n20 n53 n83 p

private theorem cover12 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n83 : Neg r 8 3) (o1 : Outside r 1) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell25 h n10 n20 n83 p
  · exact cover10 h n11 n20 n83 o5 o6 o7 p
  · exact cell34 h n12 n83
  · exact cover11 h n13 n20 n83 o5 p

private theorem cover13 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover7 h n20 n43 n80 o1 o3 o5 o7 p
  · exact cell23 h n20 n43 n81
  · exact cell24 h n43 n82 p
  · exact cover12 h n20 n83 o1 o5 o6 o7 p

private theorem cover14 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover2 h n20 n40 o1 o3 p
  · exact cell9 h n20 n41 p
  · exact cell10 h n42 p
  · exact cover13 h n20 n43 o1 o3 o5 o6 o7 o8 p

private theorem cover15 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell18 h n11 n52 n70
  · exact cell44 h n23 n52 n60 n71
  · exact cell45 h n23 n72
  · exact cell46 h n52 n60 n73

private theorem cover16 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n60 : Neg r 6 0) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell42 h n11 n50 n60 p
  · exact cell43 h n51 n60
  · exact cover15 h n11 n23 n52 n60 o7
  · exact cell47 h n11 n53 n60 p

private theorem cover17 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n60 : Neg r 6 0) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell49 h n31 n70
  · exact cell50 h n12 n23 n31 n60 n71
  · exact cell45 h n23 n72
  · exact cell51 h n12 n31 n60 n73

private theorem cover18 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n60 : Neg r 6 0) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell48 h n12 n23 n30 p
  · exact cover17 h n12 n23 n31 n60 o7
  · exact cell52 h n23 n32
  · exact cell53 h n12 n23 n33 n60 p

private theorem cover19 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n60 : Neg r 6 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell41 h n10 n23 p
  · exact cover16 h n11 n23 n60 o5 o7 p
  · exact cover18 h n12 n23 n60 o3 o7 p
  · exact cell54 h n13 n60 p

private theorem cover20 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n63 : Neg r 6 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell57 h n11 n23 n50 p
  · exact cell58 h n11 n23 n51 n63 p
  · exact cell59 h n11 n52 n63 p
  · exact cell60 h n11 n23 n53 p

private theorem cover21 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell62 h n13 n23 n50 p
  · exact cell63 h n13 n51 p
  · exact cell64 h n13 n52 p
  · exact cell65 h n13 n23 n53 p

private theorem cover22 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n63 : Neg r 6 3) (o1 : Outside r 1) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell41 h n10 n23 p
  · exact cover20 h n11 n23 n63 o5 p
  · exact cell61 h n12 n63
  · exact cover21 h n13 n23 o5 p

private theorem cover23 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover19 h n23 n60 o1 o3 o5 o7 p
  · exact cell55 h n23 n61 p
  · exact cell56 h n23 n62 p
  · exact cover22 h n23 n63 o1 o5 p

private theorem cover24 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover14 h n20 o1 o3 o4 o5 o6 o7 o8 p
  · exact cell39 h n21 p
  · exact cell40 h n22 p
  · exact cover23 h n23 o1 o3 o5 o6 o7 p

private theorem cover25 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (n51 : Neg r 5 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell43 h n51 n60
  · exact cell69 h n21 n61 p
  · exact cell70 h n21 n62 p
  · exact cell71 h n11 n21 n51 n63 p

private theorem cover26 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell43 h n51 n60
  · exact cell73 h n23 n61 p
  · exact cell74 h n23 n62 p
  · exact cell75 h n11 n23 n51 n63 p

private theorem cover27 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n51 : Neg r 5 1) (o2 : Outside r 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell68 h n11 n20 n51 p
  · exact cover25 h n11 n21 n51 o6 p
  · exact cell72 h n11 n22 n51 p
  · exact cover26 h n11 n23 n51 o6 p

private theorem cover28 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell77 h n20 n61 n71
  · exact cell78 h n21 n52 n61 p
  · exact cell79 h n11 n22 n71 p
  · exact cell80 h n23 n52 n61 p

private theorem cover29 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell19 h n71 n80
  · exact cell23 h n20 n43 n81
  · exact cell84 h n11 n43 n82
  · exact cell85 h n62 n83

private theorem cover30 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell81 h n20 n40 n71
  · exact cell82 h n11 n20 n41 n71 p
  · exact cell83 h n11 n20 n42 n71 p
  · exact cover29 h n11 n20 n43 n62 n71 o8

private theorem cover31 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover30 h n11 n20 n62 n71 o4 o8 p
  · exact cell70 h n21 n62 p
  · exact cell79 h n11 n22 n71 p
  · exact cell74 h n23 n62 p

private theorem cover32 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell76 h n11 n52 n60 n71 p
  · exact cover28 h n11 n52 n61 n71 o2 p
  · exact cover31 h n11 n62 n71 o2 o4 o8 p
  · exact cell86 h n52 n63 n71 p

private theorem cover33 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n72 : Neg r 7 2) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell91 h n11 n31 n43 n72 n80
  · exact cell23 h n20 n43 n81
  · exact cell84 h n11 n43 n82
  · exact cell29 h n72 n83

private theorem cover34 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n72 : Neg r 7 2) (o3 : Outside r 3) (o8 : Outside r 8) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell90 h n11 n20 n30 n43 n72
  · exact cover33 h n11 n20 n31 n43 n72 o8
  · exact cell92 h n11 n20 n32 n43
  · exact cell93 h n33 n72

private theorem cover35 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (o3 : Outside r 3) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell87 h n11 n40 n72
  · exact cell88 h n11 n20 n41 n52 n72 p
  · exact cell89 h n11 n20 n42 n72 p
  · exact cover34 h n11 n20 n43 n72 o3 o8

private theorem cover36 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n72 : Neg r 7 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell95 h n11 n22 n40
  · exact cell96 h n11 n22 n41 n72 p
  · exact cell97 h n11 n22 n42 n72 p
  · exact cell98 h n22 n43 n72

private theorem cover37 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover35 h n11 n20 n52 n72 o3 o4 o8 p
  · exact cell94 h n11 n21 n72 p
  · exact cover36 h n11 n22 n72 o4 p
  · exact cell45 h n23 n72

private theorem cover38 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n52 : Neg r 5 2) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell18 h n11 n52 n70
  · exact cover32 h n11 n52 n71 o2 o4 o6 o8 p
  · exact cover37 h n11 n52 n72 o2 o3 o4 o8 p
  · exact cell99 h n52 n73 p

private theorem cover39 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell67 h n11 n50 p
  · exact cover27 h n11 n51 o2 o6 p
  · exact cover38 h n11 n52 o2 o3 o4 o6 o7 o8 p
  · exact cell100 h n53 p

private theorem cover40 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell104 h n12 n31 n43 n80
  · exact cell23 h n20 n43 n81
  · exact cell105 h n31 n43 n82
  · exact cell34 h n12 n83

private theorem cover41 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell1 h n31 n40
  · exact cell102 h n20 n31 n41 p
  · exact cell103 h n20 n31 n42 p
  · exact cover40 h n12 n20 n31 n43 o8

private theorem cover42 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n60 : Neg r 6 0) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell49 h n31 n70
  · exact cell50 h n12 n23 n31 n60 n71
  · exact cell45 h n23 n72
  · exact cell51 h n12 n31 n60 n73

private theorem cover43 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover42 h n12 n23 n31 n60 o7
  · exact cell108 h n12 n23 n61 p
  · exact cell109 h n12 n23 n31 n62 p
  · exact cell61 h n12 n63

private theorem cover44 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover41 h n12 n20 n31 o4 o8 p
  · exact cell106 h n12 n21 p
  · exact cell107 h n22 n31 p
  · exact cover43 h n12 n23 n31 o6 o7 p

private theorem cover45 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell110 h n12 n20 n32 n40 p
  · exact cell111 h n12 n20 n41 p
  · exact cell112 h n12 n20 n42 p
  · exact cell113 h n20 n32 n43 p

private theorem cover46 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell114 h n22 n40 p
  · exact cell115 h n12 n22 n41 p
  · exact cell116 h n12 n22 n42 p
  · exact cell117 h n22 n43 p

private theorem cover47 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (o2 : Outside r 2) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover45 h n12 n20 n32 o4 p
  · exact cell106 h n12 n21 p
  · exact cover46 h n12 n22 o4 p
  · exact cell52 h n23 n32

private theorem cover48 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell101 h n12 n30 p
  · exact cover44 h n12 n31 o2 o4 o6 o7 o8 p
  · exact cover47 h n12 n32 o2 o4 p
  · exact cell118 h n12 n33 p

private theorem cover49 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell66 h n10 p
  · exact cover39 h n11 o2 o3 o4 o5 o6 o7 o8 p
  · exact cover48 h n12 o2 o3 o4 o6 o7 o8 p
  · exact cell119 h n13 p

private theorem cover50 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell120 h n00 p
  · exact cell121 h n01 p
  · exact cell122 h n02 p
  · exact cell123 h n03 p

private theorem cover51 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell124 h n90 p
  · exact cell125 h n91 p
  · exact cell126 h n92 p
  · exact cell127 h n93 p

private theorem cover52 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell128 h n00 p
  · exact cell129 h n01 p
  · exact cell130 h n02 p
  · exact cell131 h n03 p

private theorem cover53 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell132 h n90 p
  · exact cell133 h n91 p
  · exact cell134 h n92 p
  · exact cell135 h n93 p

private theorem cover54 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell136 h n00 p
  · exact cell137 h n01 p
  · exact cell138 h n02 p
  · exact cell139 h n03 p

private theorem cover55 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell140 h n90 p
  · exact cell141 h n91 p
  · exact cell142 h n92 p
  · exact cell143 h n93 p

private theorem cover56 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell144 h n00 p
  · exact cell145 h n01 p
  · exact cell146 h n02 p
  · exact cell147 h n03 p

private theorem cover57 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell148 h n90 p
  · exact cell149 h n91 p
  · exact cell150 h n92 p
  · exact cell151 h n93 p

private theorem valid {r : Register} (h : Regular r true 1) (i : Fin 10) (j : Fin 4) :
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
    (Piece r 1).contains r false 1 ∨ (Piece r 2).contains r false 1 ∨ (Piece r 3).contains r false 1 ∨ (Piece r 4).contains r false 1 ∨ (Piece r 5).contains r false 1 ∨ (Piece r 6).contains r false 1 ∨ (Piece r 7).contains r false 1 ∨ (Piece r 8).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r false 1 (valid h.regular 0) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover24 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r false 1 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover50 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r false 1 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover51 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r false 1 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover52 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r false 1 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover53 h (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r false 1 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover54 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r false 1 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover55 h (outside 9 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r false 1 (valid h.regular 7) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover56 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r false 1 (valid h.regular 8) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover57 h (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r false 1) :
    (Piece r 1).contains r false 1 ∨ (Piece r 2).contains r false 1 ∨ (Piece r 3).contains r false 1 ∨ (Piece r 4).contains r false 1 ∨ (Piece r 5).contains r false 1 ∨ (Piece r 6).contains r false 1 ∨ (Piece r 7).contains r false 1 ∨ (Piece r 8).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r false 1 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover49 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r true 1) (multiple : r.M ∣ r.S) (scaleRun : r.S=r.M)
    (lattice : ∀ i : Fin 10, (mixed r true (-1) true i.val).lattice r 1 false 1) :
    ((mixed r true (-1) true 0).contains r false 1 ∨ (mixed r true (-1) true 9).contains r false 1) ↔ ∃ i : Fin 8, (mixed r true (-1) true (i.val+1)).contains r false 1 := by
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

end FLatticePaper.Tiles.MixedRegisterEvenOneDirectMidEven
