import FLatticePaper.Tiles.CorrectedMixedDiagram
import Mathlib.Tactic.ClearExcept

/-! The even mixed alternate diagram, with prefix letter 2, previous sign -1,
sector 1, and even physical parity. -/

namespace FLatticePaper.Tiles.MixedRegisterEvenTwoDirectMidEven

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram CorrectedMixedDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := mixed r false (-1) true i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r false 1 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r false 1 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r false 1
  multiple : r.M ∣ r.S
  scaleRun : r.S=r.M
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r (-1) false 1

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 10) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,mixed,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Hyp r) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact1 {r : Register} (b0 : Hyp r) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact2 {r : Register} (b0 : Hyp r) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact3 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact4 {r : Register} (b0 : Hyp r) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact5 {r : Register} (b0 : Hyp r) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact6 {r : Register} (b0 : Neg r 1 0) :
    r.Y + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact7 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + 2 * r.n ∨ r.n + r.d + -r.X + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    r.X ≤ r.M + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact9 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact10 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact11 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact12 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact13 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact14 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact15 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact16 {r : Register} (b0 : Hyp r) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact17 {r : Register} (b0 : Hyp r) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact18 {r : Register} (b0 : Hyp r) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact19 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact20 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact21 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact22 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact23 {r : Register} (b0 : Neg r 1 1) :
    r.M < r.Y + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact25 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (r.M + 2 * r.T + -1 + -1) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact26 {r : Register} (b0 : Neg r 7 1) :
    r.M - (r.Y - (-2 + 2 * r.T) + (r.d - r.n)) < 2 ∨ r.d + 2 * (r.M - r.T) < r.T + r.T + -1 - r.X := by
  normalize_fact b0 7

private theorem fact27 {r : Register} (b0 : Pos r 0) :
    -1 < r.X ∨ r.M + 2 * r.T ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact28 {r : Register} (b0 : Neg r 7 2) :
    r.X + 1 < r.T + r.T := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (-2 + r.M + 1) + 2 * r.n < 1 ∨ r.M - r.T < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact30 {r : Register} (b0 : Neg r 8 1) :
    r.M ≤ 4 + (r.Y - (-2 + r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : Neg r 5 0) :
    r.Y - r.M + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Neg r 5 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ r.X < r.n + r.d := by
  normalize_fact b0 5

private theorem fact33 {r : Register} (b0 : Neg r 5 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.T + r.X < r.n + r.d := by
  normalize_fact b0 6

private theorem fact34 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y - r.M + (r.d - r.n)) < 2 ∨ 2 * r.T < r.X + r.d + 1 := by
  normalize_fact b0 7

private theorem fact35 {r : Register} (b0 : Neg r 8 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : Hyp r) :
    0 < r.X ∨ r.X < 0 ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 1 2 0 0 0

private theorem fact37 {r : Register} (b0 : Neg r 5 2) :
    r.X < 0 ∨ r.Y < r.M := by
  normalize_fact b0 5

private theorem fact38 {r : Register} (b0 : Neg r 5 2) :
    r.X < 1 ∨ 2 * r.T < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact39 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact40 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact41 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact42 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X + -r.n) < 1 ∨ 2 * r.T < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact43 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact44 {r : Register} (b0 : Neg r 8 3) :
    r.M - r.T + r.n < r.X - r.T := by
  normalize_fact b0 0

private theorem fact45 {r : Register} (b0 : Neg r 7 3) :
    r.M - r.T + r.n < r.X - (r.T + r.T + -1) := by
  normalize_fact b0 0

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    r.X < r.M + r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact47 {r : Register} (b0 : Neg r 2 1) :
    r.M < r.Y - (r.M + 2 * r.T + -1 + -1) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact48 {r : Register} (b0 : Neg r 2 2) :
    r.X < -1 + r.T + r.T := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : Pos r 0) :
    -4 < r.X ∨ 4 * (r.M + 2 * r.T) ≤ r.Y := by
  normalize_fact b0 2 1

private theorem fact50 {r : Register} (b0 : Pos r 0) :
    -3 < r.X ∨ 3 * (r.M + 2 * r.T) ≤ r.Y := by
  normalize_fact b0 2 2

private theorem fact51 {r : Register} (b0 : Pos r 0) :
    -2 < r.X ∨ 2 * (r.M + 2 * r.T) ≤ r.Y := by
  normalize_fact b0 2 3

private theorem fact52 {r : Register} (b0 : Hyp r) :
    r.S = r.M := by
  normalize_fact b0.scaleRun

private theorem fact53 {r : Register} (b0 : Hyp r) :
    2 * r.T < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 2 * r.T ∨ r.X - (r.M + r.T) + r.d + 1 ≤ -r.S ∨ r.M ≤ r.S + (r.X - (r.M + r.T) + r.d + 1) := by
  normalize_fact gap b0 4 1 0 0 (-1)

private theorem fact54 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y - r.M + (r.d - r.n)) < 1 ∨ r.T < r.X + r.d + 1 := by
  normalize_fact b0 6

private theorem fact55 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < r.M + 2 * r.T ∨ r.X + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact56 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact57 {r : Register} (b0 : Neg r 2 3) :
    r.M + r.n < r.X - (-1 + r.T + r.T) := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Neg r 1 2) :
    r.X < 0 := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Hyp r) :
    0 < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < 0 ∨ r.X + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X + (-r.d + -r.n) := by
  normalize_fact gap b0 1 0 0 0 0

private theorem fact60 {r : Register} (b0 : Neg r 1 3) :
    r.M + r.n < r.X := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : Neg r 3 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M - r.X) := by
  normalize_fact b0 5

private theorem fact62 {r : Register} (b0 : Neg r 3 0) :
    r.Y + 2 * r.n < 1 ∨ r.T < r.n + r.d + (r.M - r.X) := by
  normalize_fact b0 6

private theorem fact63 {r : Register} (b0 : Neg r 3 1) :
    2 * r.T ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Neg r 3 1) :
    2 * r.T - (r.Y + (r.d - r.n)) < 1 ∨ r.T < r.X - r.M + r.d + 1 := by
  normalize_fact b0 6

private theorem fact65 {r : Register} (b0 : Neg r 3 1) :
    2 * r.T - (r.Y + (r.d - r.n)) < 2 ∨ 2 * r.T < r.X - r.M + r.d + 1 := by
  normalize_fact b0 7

private theorem fact66 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n < 1 ∨ r.M - r.T < r.X - (r.T + r.T + -1) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact67 {r : Register} (b0 : Pos r 0) :
    r.X < 2 + (r.M + r.T) + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ -(2 * (r.M + 2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact68 {r : Register} (b0 : Pos r 0) :
    r.X < 1 + (r.M + r.T) + r.n ∨ r.Y + (r.d + r.n) + 1 + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact69 {r : Register} (b0 : Neg r 3 2) :
    r.X < r.M ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact70 {r : Register} (b0 : Neg r 3 2) :
    r.X - r.M < 1 ∨ 2 * r.T < -r.Y := by
  normalize_fact b0 6

private theorem fact71 {r : Register} (b0 : Hyp r) :
    r.M - r.T + r.n < r.X - (r.T + r.T + -1) ∨ r.X - (r.T + r.T + -1) < r.M - r.T + r.n ∨ r.Y - (-2 + 2 * r.T) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y - (-2 + 2 * r.T) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 7 3 0 0 0

private theorem fact72 {r : Register} (b0 : Neg r 3 3) :
    r.T - (r.X - r.M + -r.n) < 1 ∨ 2 * r.T < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact73 {r : Register} (b0 : Neg r 3 3) :
    r.T - (r.X - r.M + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact74 {r : Register} (b0 : Neg r 7 1) :
    r.M < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.d < r.T + r.T + -1 - r.X := by
  normalize_fact b0 5

private theorem fact75 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact76 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ r.M + 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact77 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (-2 + r.M + 1) + 2 * r.n < 3 ∨ 3 * (r.M - r.T) < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 8

private theorem fact78 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < r.M + r.T + r.n ∨ r.Y - (r.M + -1) + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact79 {r : Register} (b0 : Pos r 9) :
    r.T < 1 + r.X ∨ r.M + -1 - r.Y + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact80 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M + -1) + 2 * r.n < 1 ∨ r.T < r.n + r.d + (r.M + r.T - r.X) := by
  normalize_fact b0 6

private theorem fact81 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + -1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact82 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T - (r.Y - (r.M + -1) + (r.d - r.n)) < 1 ∨ r.T < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact83 {r : Register} (b0 : Neg r 4 1) :
    2 * r.T - (r.Y - (r.M + -1) + (r.d - r.n)) < 2 ∨ 2 * r.T < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact84 {r : Register} (b0 : Neg r 4 2) :
    r.X < r.M + r.T ∨ r.Y + 1 < r.M := by
  normalize_fact b0 5

private theorem fact85 {r : Register} (b0 : Neg r 4 2) :
    r.X - (r.M + r.T) < 1 ∨ 2 * r.T < r.M + -1 - r.Y := by
  normalize_fact b0 6

private theorem fact86 {r : Register} (b0 : Hyp r) :
    r.M + r.n < r.X - (-1 + r.T + r.T) ∨ r.X - (-1 + r.T + r.T) < r.M + r.n ∨ r.Y - (r.M + 2 * r.T + -1 + -1) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * r.T + -1 + -1) + (r.d + r.n) := by
  normalize_fact gap b0 2 3 0 0 0

private theorem fact87 {r : Register} (b0 : Neg r 4 3) :
    r.T - (r.X - (r.M + r.T) + -r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact88 {r : Register} (b0 : Neg r 4 3) :
    r.T - (r.X - (r.M + r.T) + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact89 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M + -1) + (r.d - r.n) < r.M + 2 * r.T ∨ r.X - r.T + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact90 {r : Register} (b0 : Pos r 9) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact91 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + (r.M + -1)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact92 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + (r.M + -1)) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.T - r.X) := by
  normalize_fact b0 5

private theorem fact93 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + (r.M + -1)) + 2 * r.n < 1 ∨ r.T < r.n + r.d + (r.T - r.X) := by
  normalize_fact b0 6

private theorem fact94 {r : Register} (b0 : Neg r 8 1) :
    r.M < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact95 {r : Register} (b0 : Pos r 9) :
    r.T < 2 + r.X ∨ 2 * (r.M + 2 * r.T) + (r.M + -1) ≤ r.Y := by
  normalize_fact b0 2 3

private theorem fact96 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (r.M + 2 * r.T + -1 + -1) + (r.d - r.n) ∨ r.Y - (r.M + 2 * r.T + -1 + -1) + (r.d - r.n) < r.M ∨ r.X - (-1 + r.T + r.T) + r.d ≤ 0 ∨ r.M ≤ r.X - (-1 + r.T + r.T) + r.d := by
  normalize_fact gap b0 2 1 0 0 0

private theorem fact97 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + (r.M + -1)) + (r.d - r.n)) < 1 ∨ r.T < r.X - r.T + r.d + 1 := by
  normalize_fact b0 6

private theorem fact98 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + (r.M + -1)) + (r.d - r.n)) < 2 ∨ 2 * r.T < r.X - r.T + r.d + 1 := by
  normalize_fact b0 7

private theorem fact99 {r : Register} (b0 : Pos r 9) :
    r.X ≤ r.M + r.T + 4 + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact100 {r : Register} (b0 : Hyp r) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y ≤ -2 + r.M + 1 ∨ r.M ≤ r.Y - (-2 + r.M + 1) := by
  normalize_fact gap b0 8 2 0 0 0

private theorem fact101 {r : Register} (b0 : Neg r 6 2) :
    r.X < r.T ∨ r.Y < r.M + (r.M + -1) := by
  normalize_fact b0 5

private theorem fact102 {r : Register} (b0 : Neg r 6 2) :
    r.X - r.T < 1 ∨ 2 * r.T < r.M + (r.M + -1) - r.Y := by
  normalize_fact b0 6

private theorem fact103 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - r.T + -r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + (r.M + -1)) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact104 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - r.T + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M + (r.M + -1)) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact105 {r : Register} (b0 : Hyp r) :
    0 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.Y - (-2 + r.M + 1) + 2 * r.n < 0 ∨ r.X - r.T + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X - r.T + (-r.d + -r.n) := by
  normalize_fact gap b0 8 0 0 0 0

private theorem fact106 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M + -1) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M + r.T - r.X) := by
  normalize_fact b0 5

private theorem fact107 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M + -1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) + r.M ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact108 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 4 + (r.M + r.T) + r.n ∨ r.Y - (r.M + -1) + (r.d + r.n) + 1 ≤ -(4 * (r.M + 2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact109 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 1 + (r.M + r.T) + r.n ∨ r.Y - (r.M + -1) + (r.d + r.n) + 1 + r.M ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact110 {r : Register} (b0 : Neg r 4 2) :
    r.X ≤ 4 + (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact111 {r : Register} (b0 : Pos r 9) :
    -2 < r.Y - (r.M + -1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(2 * (r.M + r.T)) := by
  normalize_fact b0 0 3

private theorem fact112 {r : Register} (b0 : Hyp r) :
    0 < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < 0 ∨ r.X + (-r.d + -r.n) ≤ -r.S ∨ r.M ≤ r.S + (r.X + (-r.d + -r.n)) := by
  normalize_fact gap b0 1 0 0 0 (-1)

private theorem fact113 {r : Register} (b0 : Hyp r) :
    0 < r.X ∨ r.X < 0 ∨ r.Y ≤ -r.S ∨ r.M ≤ r.S + r.Y := by
  normalize_fact gap b0 1 2 0 0 (-1)

private theorem fact114 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n < 0 ∨ r.X < r.n + r.d := by
  normalize_fact b0 5

private theorem fact115 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n < 1 ∨ r.M + r.T + r.X < r.n + r.d := by
  normalize_fact b0 6

private theorem fact116 {r : Register} (b0 : Pos r 1) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact117 {r : Register} (b0 : Pos r 1) :
    0 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact118 {r : Register} (b0 : Pos r 1) :
    r.X ≤ r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact119 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact120 {r : Register} (b0 : Pos r 1) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact121 {r : Register} (b0 : Neg r 0 2) :
    r.X < 0 ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact122 {r : Register} (b0 : Neg r 0 2) :
    r.X < 1 ∨ r.M + 2 * r.T < -r.Y := by
  normalize_fact b0 6

private theorem fact123 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact124 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact125 {r : Register} (b0 : Pos r 2) :
    0 ≤ r.Y - (r.M + 2 * r.T + -1 + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact126 {r : Register} (b0 : Pos r 2) :
    -1 + r.T + r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact127 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.M + r.n + (-1 + r.T + r.T) := by
  normalize_fact b0 3 0

private theorem fact128 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + -1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact129 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (r.M + 2 * r.T + -1 + -1) + (r.d - r.n) ∨ r.Y - (r.M + 2 * r.T + -1 + -1) + (r.d - r.n) < r.M ∨ r.X - (-1 + r.T + r.T) + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - (-1 + r.T + r.T) + r.d := by
  normalize_fact gap b0 2 1 0 0 1

private theorem fact130 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T - (r.Y - (r.M + -1) + (r.d - r.n)) < 1 ∨ r.M + r.T < r.X - r.T + r.d + 1 := by
  normalize_fact b0 6

private theorem fact131 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T - (r.Y - (r.M + -1) + (r.d - r.n)) < 2 ∨ 2 * (r.M + r.T) < r.X - r.T + r.d + 1 := by
  normalize_fact b0 7

private theorem fact132 {r : Register} (b0 : Pos r 2) :
    r.Y - (r.M + 2 * r.T + -1 + -1) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact133 {r : Register} (b0 : Neg r 9 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact134 {r : Register} (b0 : Hyp r) :
    r.M + r.n < r.X - (-1 + r.T + r.T) ∨ r.X - (-1 + r.T + r.T) < r.M + r.n ∨ r.Y - (r.M + 2 * r.T + -1 + -1) + (r.d + r.n) ≤ r.S ∨ r.S + r.M ≤ r.Y - (r.M + 2 * r.T + -1 + -1) + (r.d + r.n) := by
  normalize_fact gap b0 2 3 0 0 1

private theorem fact135 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T - (r.Y + (r.d - r.n)) < 2 ∨ 2 * (r.M + r.T) < r.X + r.d + 1 := by
  normalize_fact b0 7

private theorem fact136 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T - (r.X - r.T + -r.n) < 1 ∨ r.M + 2 * r.T < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact137 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T - (r.X - r.T + -r.n) < 2 ∨ 2 * (r.M + 2 * r.T) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact138 {r : Register} (b0 : Neg r 0 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact139 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - (r.X + -r.n) < 2 ∨ 2 * (r.M + 2 * r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact140 {r : Register} (b0 : Pos r 3) :
    -1 < r.Y + 2 * r.n ∨ r.n + r.d + (r.M - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact141 {r : Register} (b0 : Pos r 3) :
    r.M < 1 + r.X ∨ 2 * r.T ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact142 {r : Register} (b0 : Pos r 3) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact143 {r : Register} (b0 : Pos r 3) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact144 {r : Register} (b0 : Pos r 3) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact145 {r : Register} (b0 : Pos r 3) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact146 {r : Register} (b0 : Pos r 3) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact147 {r : Register} (b0 : Neg r 0 3) :
    r.M + r.T - (r.X + -r.n) < 1 ∨ r.M + 2 * r.T < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact148 {r : Register} (b0 : Pos r 3) :
    1 < 2 * r.T - (r.Y + (r.d - r.n)) ∨ r.X - r.M + r.d + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact149 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M + -1) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.T - r.X) := by
  normalize_fact b0 5

private theorem fact150 {r : Register} (b0 : Pos r 4) :
    -1 < r.Y - (r.M + -1) + 2 * r.n ∨ r.n + r.d + (r.M + r.T - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact151 {r : Register} (b0 : Pos r 4) :
    r.M + r.T < 1 + r.X ∨ 2 * r.T + (r.M + -1) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact152 {r : Register} (b0 : Pos r 4) :
    r.X ≤ r.T + 4 + r.n + (r.M + r.T) := by
  normalize_fact b0 3 0

private theorem fact153 {r : Register} (b0 : Pos r 4) :
    r.X - (r.M + r.T) < r.T + r.n ∨ r.Y - (r.M + -1) + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact154 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * r.T ≤ 4 + (r.Y - (r.M + -1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact155 {r : Register} (b0 : Pos r 4) :
    -4 ≤ r.Y - (r.M + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact156 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact157 {r : Register} (b0 : Pos r 4) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact158 {r : Register} (b0 : Neg r 9 3) :
    r.M + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact159 {r : Register} (b0 : Pos r 4) :
    1 < 2 * r.T - (r.Y - (r.M + -1) + (r.d - r.n)) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact160 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact161 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact162 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * r.T - (r.Y + (r.d - r.n)) < 1 ∨ r.M + r.T < r.X + r.d + 1 := by
  normalize_fact b0 6

private theorem fact163 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M + (r.d - r.n) < 2 * r.T ∨ r.X + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact164 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact165 {r : Register} (b0 : Pos r 5) :
    -1 < r.X ∨ 2 * r.T + r.M ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact166 {r : Register} (b0 : Pos r 5) :
    1 < r.T - (r.X + -r.n) ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact167 {r : Register} (b0 : Pos r 5) :
    0 < r.Y - r.M + 2 * r.n ∨ r.n + r.d ≤ r.X := by
  normalize_fact b0 0 5

private theorem fact168 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M + (r.d - r.n) < 2 + 2 * r.T ∨ r.X + r.d + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact169 {r : Register} (b0 : Pos r 5) :
    r.Y - r.M + (r.d - r.n) < 1 + 2 * r.T ∨ r.X + r.d + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact170 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact171 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + (r.M + -1)) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact172 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M + -1)) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact173 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M + -1)) + (r.d - r.n) < 2 * r.T ∨ r.X - r.T + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact174 {r : Register} (b0 : Pos r 6) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact175 {r : Register} (b0 : Pos r 6) :
    r.T < 1 + r.X ∨ 2 * r.T + (r.M + (r.M + -1)) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact176 {r : Register} (b0 : Pos r 6) :
    1 < r.T - (r.X - r.T + -r.n) ∨ r.Y - (r.M + (r.M + -1)) + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact177 {r : Register} (b0 : Neg r 9 2) :
    r.X < r.T ∨ r.Y + 1 < r.M := by
  normalize_fact b0 5

private theorem fact178 {r : Register} (b0 : Pos r 6) :
    0 < r.Y - (r.M + (r.M + -1)) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact179 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M + -1)) + (r.d - r.n) < 2 + 2 * r.T ∨ r.X - r.T + r.d + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact180 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + (r.M + -1)) + (r.d - r.n) < 1 + 2 * r.T ∨ r.X - r.T + r.d + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact181 {r : Register} (b0 : Pos r 6) :
    r.X ≤ r.T + 4 + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact182 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact183 {r : Register} (b0 : Pos r 7) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact184 {r : Register} (b0 : Pos r 7) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact185 {r : Register} (b0 : Pos r 7) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact186 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact187 {r : Register} (b0 : Pos r 8) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact188 {r : Register} (b0 : Pos r 8) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact189 {r : Register} (b0 : Pos r 8) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem cell0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 n10; have f7 := fact7 p; have f8 := fact8 p
  have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h; have f12 := fact12 h
  have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h; have f16 := fact16 h
  have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h; have f20 := fact20 h
  have f21 := fact21 h; have f22 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact23 n11; have f7 := fact24 n70
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact25 n20; have f7 := fact26 n71; have f8 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact23 n11; have f6 := fact28 n72; have f7 := fact29 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact25 n20; have f7 := fact30 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact23 n11; have f6 := fact25 n20; have f7 := fact31 n50
  have f8 := fact32 n50; have f9 := fact33 n50; have f10 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (n82 : Neg r 8 2) : False := by
  have f0 := fact1 h; have f1 := fact20 h; have f2 := fact4 h; have f3 := fact25 n20
  have f4 := fact34 n51; have f5 := fact28 n72; have f6 := fact35 n82
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n52 : Neg r 5 2) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact36 h
  have f8 := fact23 n11; have f9 := fact25 n20; have f10 := fact37 n52; have f11 := fact38 n52
  have f12 := fact35 n82; have f13 := fact39 p; have f14 := fact40 p; have f15 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n53 : Neg r 5 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact23 n11; have f5 := fact25 n20; have f6 := fact41 n53; have f7 := fact42 n53
  have f8 := fact43 n53; have f9 := fact35 n82; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact28 n72; have f6 := fact44 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact23 n11; have f6 := fact25 n20; have f7 := fact45 n73
  have f8 := fact46 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact23 n11; have f7 := fact47 n21; have f8 := fact40 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact23 n11; have f6 := fact48 n22; have f7 := fact29 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact30 n81; have f7 := fact40 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact23 n11
  have f8 := fact48 n22; have f9 := fact31 n50; have f10 := fact32 n50; have f11 := fact33 n50
  have f12 := fact39 p; have f13 := fact49 p; have f14 := fact50 p; have f15 := fact51 p
  have f16 := fact27 p; have f17 := fact8 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n51 : Neg r 5 1) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact52 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact20 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact12 h; have f10 := fact53 h; have f11 := fact48 n22
  have f12 := fact54 n51; have f13 := fact34 n51; have f14 := fact35 n82; have f15 := fact39 p
  have f16 := fact55 p; have f17 := fact56 p; have f18 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact36 h; have f9 := fact23 n11; have f10 := fact48 n22; have f11 := fact37 n52
  have f12 := fact38 n52; have f13 := fact55 p; have f14 := fact56 p; have f15 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact42 n53
  have f8 := fact43 n53; have f9 := fact35 n82; have f10 := fact55 p; have f11 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact48 n22; have f6 := fact44 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact57 n23; have f7 := fact8 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact58 n12
  have f8 := fact55 p; have f9 := fact56 p; have f10 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact59 h; have f9 := fact60 n13; have f10 := fact61 n30; have f11 := fact62 n30
  have f12 := fact7 p; have f13 := fact56 p; have f14 := fact8 p; have f15 := fact46 p
  have f16 := fact9 h; have f17 := fact10 h; have f18 := fact11 h; have f19 := fact12 h
  have f20 := fact13 h; have f21 := fact14 h; have f22 := fact15 h; have f23 := fact16 h
  have f24 := fact17 h; have f25 := fact18 h; have f26 := fact21 h; have f27 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact21 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact20 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact60 n13; have f9 := fact25 n20; have f10 := fact63 n31; have f11 := fact64 n31
  have f12 := fact65 n31; have f13 := fact66 n70; have f14 := fact67 p; have f15 := fact68 p
  have f16 := fact46 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact60 n13
  have f8 := fact69 n32; have f9 := fact70 n32; have f10 := fact7 p; have f11 := fact8 p
  have f12 := fact9 h; have f13 := fact10 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h; have f19 := fact16 h
  have f20 := fact17 h; have f21 := fact18 h; have f22 := fact19 h; have f23 := fact21 h
  have f24 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact71 h; have f9 := fact60 n13; have f10 := fact72 n33; have f11 := fact73 n33
  have f12 := fact66 n70; have f13 := fact7 p; have f14 := fact40 p; have f15 := fact8 p
  have f16 := fact46 p; have f17 := fact9 h; have f18 := fact10 h; have f19 := fact11 h
  have f20 := fact12 h; have f21 := fact13 h; have f22 := fact14 h; have f23 := fact15 h
  have f24 := fact16 h; have f25 := fact17 h; have f26 := fact18 h; have f27 := fact21 h
  have f28 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact60 n13; have f6 := fact25 n20; have f7 := fact74 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact60 n13; have f6 := fact28 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact45 n73; have f7 := fact7 p; have f8 := fact8 p
  have f9 := fact46 p; have f10 := fact9 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h; have f16 := fact15 h
  have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h; have f20 := fact19 h
  have f21 := fact20 h; have f22 := fact21 h; have f23 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact60 n13; have f8 := fact47 n21
  have f9 := fact40 p; have f10 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact60 n13; have f6 := fact48 n22; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact6 n10; have f8 := fact75 p
  have f9 := fact76 p; have f10 := fact9 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h; have f16 := fact15 h
  have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h; have f20 := fact20 h
  have f21 := fact21 h; have f22 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n80 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact23 n11; have f7 := fact77 n80; have f8 := fact78 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n82 : Neg r 8 2) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact23 n11; have f6 := fact25 n20; have f7 := fact35 n82
  have f8 := fact79 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n71 : Neg r 7 1) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact25 n20; have f6 := fact74 n71; have f7 := fact44 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact20 h; have f2 := fact4 h; have f3 := fact23 n11
  have f4 := fact80 n40; have f5 := fact45 n73; have f6 := fact44 n83
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact23 n11; have f6 := fact25 n20; have f7 := fact81 n41
  have f8 := fact82 n41; have f9 := fact83 n41; have f10 := fact78 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact23 n11; have f6 := fact84 n42; have f7 := fact85 n42
  have f8 := fact45 n73; have f9 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact86 h
  have f8 := fact23 n11; have f9 := fact25 n20; have f10 := fact87 n43; have f11 := fact88 n43
  have f12 := fact45 n73; have f13 := fact76 p; have f14 := fact78 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact47 n21; have f7 := fact89 p; have f8 := fact90 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n60 : Neg r 6 0) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact23 n11
  have f8 := fact48 n22; have f9 := fact91 n60; have f10 := fact92 n60; have f11 := fact93 n60
  have f12 := fact94 n81; have f13 := fact95 p; have f14 := fact79 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact96 h; have f9 := fact48 n22; have f10 := fact97 n61; have f11 := fact98 n61
  have f12 := fact89 p; have f13 := fact90 p; have f14 := fact79 p; have f15 := fact99 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact100 h; have f9 := fact48 n22; have f10 := fact101 n62; have f11 := fact102 n62
  have f12 := fact94 n81; have f13 := fact75 p; have f14 := fact89 p; have f15 := fact90 p
  have f16 := fact79 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact48 n22
  have f8 := fact103 n63; have f9 := fact104 n63; have f10 := fact89 p; have f11 := fact90 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n82 : Neg r 8 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact35 n82; have f7 := fact89 p; have f8 := fact90 p
  have f9 := fact79 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n23 : Neg r 2 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact23 n11; have f5 := fact57 n23; have f6 := fact78 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact58 n12; have f7 := fact90 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n70 : Neg r 7 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact24 n70; have f7 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact105 h; have f9 := fact60 n13; have f10 := fact106 n40; have f11 := fact80 n40
  have f12 := fact45 n73; have f13 := fact107 p; have f14 := fact76 p; have f15 := fact99 p
  have f16 := fact78 p; have f17 := fact9 h; have f18 := fact10 h; have f19 := fact11 h
  have f20 := fact12 h; have f21 := fact13 h; have f22 := fact14 h; have f23 := fact15 h
  have f24 := fact16 h; have f25 := fact17 h; have f26 := fact18 h; have f27 := fact21 h
  have f28 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact60 n13
  have f8 := fact25 n20; have f9 := fact81 n41; have f10 := fact82 n41; have f11 := fact83 n41
  have f12 := fact76 p; have f13 := fact90 p; have f14 := fact108 p; have f15 := fact109 p
  have f16 := fact78 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n42 : Neg r 4 2) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact25 n20
  have f8 := fact110 n42; have f9 := fact84 n42; have f10 := fact85 n42; have f11 := fact45 n73
  have f12 := fact111 p; have f13 := fact107 p; have f14 := fact90 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact86 h; have f9 := fact60 n13; have f10 := fact25 n20; have f11 := fact87 n43
  have f12 := fact88 n43; have f13 := fact107 p; have f14 := fact99 p; have f15 := fact78 p
  have f16 := fact9 h; have f17 := fact10 h; have f18 := fact11 h; have f19 := fact12 h
  have f20 := fact13 h; have f21 := fact14 h; have f22 := fact15 h; have f23 := fact16 h
  have f24 := fact17 h; have f25 := fact18 h; have f26 := fact21 h; have f27 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact57 n23; have f7 := fact107 p; have f8 := fact99 p
  have f9 := fact78 p; have f10 := fact9 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h; have f16 := fact15 h
  have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h; have f20 := fact19 h
  have f21 := fact20 h; have f22 := fact21 h; have f23 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact52 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact12 h
  have f8 := fact112 h; have f9 := fact113 h; have f10 := fact114 n00; have f11 := fact115 n00
  have f12 := fact116 p; have f13 := fact117 p; have f14 := fact118 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact119 n01; have f7 := fact120 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact52 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact12 h; have f6 := fact113 h; have f7 := fact121 n02
  have f8 := fact122 n02; have f9 := fact116 p; have f10 := fact117 p; have f11 := fact118 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact123 n03; have f7 := fact118 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 2) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact124 n00; have f7 := fact125 p
  have f8 := fact126 p; have f9 := fact127 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n90 : Neg r 9 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact119 n01; have f7 := fact128 n90
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact52 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact12 h; have f6 := fact129 h; have f7 := fact130 n91
  have f8 := fact131 n91; have f9 := fact132 p; have f10 := fact126 p; have f11 := fact127 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact133 n92; have f7 := fact126 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact52 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact12 h; have f6 := fact22 h; have f7 := fact134 h
  have f8 := fact135 n01; have f9 := fact136 n93; have f10 := fact137 n93; have f11 := fact125 p
  have f12 := fact132 p; have f13 := fact126 p; have f14 := fact127 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 2) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact138 n02; have f7 := fact126 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact128 n90; have f7 := fact125 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact52 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact12 h
  have f8 := fact129 h; have f9 := fact139 n03; have f10 := fact130 n91; have f11 := fact131 n91
  have f12 := fact132 p; have f13 := fact126 p; have f14 := fact127 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact52 h; have f1 := fact0 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact5 h; have f5 := fact19 h; have f6 := fact12 h; have f7 := fact22 h
  have f8 := fact129 h; have f9 := fact134 h; have f10 := fact123 n03; have f11 := fact136 n93
  have f12 := fact137 n93; have f13 := fact132 p; have f14 := fact126 p; have f15 := fact127 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact21 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact20 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact19 h; have f10 := fact124 n00; have f11 := fact114 n00
  have f12 := fact140 p; have f13 := fact141 p; have f14 := fact142 p; have f15 := fact143 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact119 n01; have f8 := fact144 p
  have f9 := fact145 p; have f10 := fact9 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h; have f16 := fact15 h
  have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h; have f20 := fact20 h
  have f21 := fact21 h; have f22 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact138 n02; have f8 := fact144 p
  have f9 := fact145 p; have f10 := fact146 p; have f11 := fact9 h; have f12 := fact10 h
  have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h; have f16 := fact14 h
  have f17 := fact15 h; have f18 := fact16 h; have f19 := fact17 h; have f20 := fact18 h
  have f21 := fact20 h; have f22 := fact21 h; have f23 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact123 n03; have f8 := fact147 n03
  have f9 := fact140 p; have f10 := fact148 p; have f11 := fact142 p; have f12 := fact143 p
  have f13 := fact9 h; have f14 := fact10 h; have f15 := fact11 h; have f16 := fact12 h
  have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h; have f20 := fact16 h
  have f21 := fact17 h; have f22 := fact18 h; have f23 := fact20 h; have f24 := fact21 h
  have f25 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact21 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact20 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact19 h; have f10 := fact128 n90; have f11 := fact149 n90
  have f12 := fact150 p; have f13 := fact151 p; have f14 := fact152 p; have f15 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact154 n91; have f8 := fact155 p
  have f9 := fact156 p; have f10 := fact9 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h; have f16 := fact15 h
  have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h; have f20 := fact20 h
  have f21 := fact21 h; have f22 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact133 n92; have f8 := fact155 p
  have f9 := fact156 p; have f10 := fact157 p; have f11 := fact9 h; have f12 := fact10 h
  have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h; have f16 := fact14 h
  have f17 := fact15 h; have f18 := fact16 h; have f19 := fact17 h; have f20 := fact18 h
  have f21 := fact20 h; have f22 := fact21 h; have f23 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact158 n93; have f8 := fact136 n93
  have f9 := fact150 p; have f10 := fact159 p; have f11 := fact152 p; have f12 := fact153 p
  have f13 := fact9 h; have f14 := fact10 h; have f15 := fact11 h; have f16 := fact12 h
  have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h; have f20 := fact16 h
  have f21 := fact17 h; have f22 := fact18 h; have f23 := fact20 h; have f24 := fact21 h
  have f25 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact124 n00; have f8 := fact160 p
  have f9 := fact161 p; have f10 := fact9 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h; have f16 := fact15 h
  have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h; have f20 := fact20 h
  have f21 := fact21 h; have f22 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact119 n01; have f8 := fact162 n01
  have f9 := fact163 p; have f10 := fact164 p; have f11 := fact165 p; have f12 := fact166 p
  have f13 := fact9 h; have f14 := fact10 h; have f15 := fact11 h; have f16 := fact12 h
  have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h; have f20 := fact16 h
  have f21 := fact17 h; have f22 := fact18 h; have f23 := fact20 h; have f24 := fact21 h
  have f25 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact21 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact20 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact19 h; have f10 := fact138 n02; have f11 := fact121 n02
  have f12 := fact167 p; have f13 := fact168 p; have f14 := fact169 p; have f15 := fact163 p
  have f16 := fact164 p; have f17 := fact165 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact123 n03; have f8 := fact160 p
  have f9 := fact161 p; have f10 := fact170 p; have f11 := fact9 h; have f12 := fact10 h
  have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h; have f16 := fact14 h
  have f17 := fact15 h; have f18 := fact16 h; have f19 := fact17 h; have f20 := fact18 h
  have f21 := fact20 h; have f22 := fact21 h; have f23 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact128 n90; have f8 := fact171 p
  have f9 := fact172 p; have f10 := fact9 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h; have f16 := fact15 h
  have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h; have f20 := fact20 h
  have f21 := fact21 h; have f22 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact154 n91; have f8 := fact130 n91
  have f9 := fact173 p; have f10 := fact174 p; have f11 := fact175 p; have f12 := fact176 p
  have f13 := fact9 h; have f14 := fact10 h; have f15 := fact11 h; have f16 := fact12 h
  have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h; have f20 := fact16 h
  have f21 := fact17 h; have f22 := fact18 h; have f23 := fact20 h; have f24 := fact21 h
  have f25 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact21 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact20 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact19 h; have f10 := fact133 n92; have f11 := fact177 n92
  have f12 := fact178 p; have f13 := fact179 p; have f14 := fact180 p; have f15 := fact173 p
  have f16 := fact174 p; have f17 := fact175 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact158 n93; have f8 := fact171 p
  have f9 := fact172 p; have f10 := fact181 p; have f11 := fact9 h; have f12 := fact10 h
  have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h; have f16 := fact14 h
  have f17 := fact15 h; have f18 := fact16 h; have f19 := fact17 h; have f20 := fact18 h
  have f21 := fact20 h; have f22 := fact21 h; have f23 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact124 n00; have f7 := fact182 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact138 n02; have f7 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (n90 : Neg r 9 0) (p : Pos r 7) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact147 n03; have f7 := fact149 n90
  have f8 := fact183 p; have f9 := fact184 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact154 n91
  have f8 := fact185 p; have f9 := fact183 p; have f10 := fact184 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact133 n92; have f7 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 7) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact158 n93; have f7 := fact184 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact124 n00
  have f8 := fact186 p; have f9 := fact187 p; have f10 := fact188 p; have f11 := fact9 h
  have f12 := fact10 h; have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact15 h; have f18 := fact16 h; have f19 := fact17 h
  have f20 := fact18 h; have f21 := fact19 h; have f22 := fact21 h; have f23 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 8) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact154 n91; have f7 := fact189 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n92 : Neg r 9 2) (p : Pos r 8) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact162 n01; have f7 := fact177 n92
  have f8 := fact187 p; have f9 := fact188 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 8) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact158 n93; have f7 := fact188 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact138 n02; have f7 := fact187 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact123 n03; have f7 := fact188 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n72 : Neg r 7 2) (n82 : Neg r 8 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell5 h n11 n20 n50 p
  · exact cell6 h n20 n51 n72 n82
  · exact cell7 h n11 n20 n52 n82 p
  · exact cell8 h n11 n20 n53 n82

private theorem cover1 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n72 : Neg r 7 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell3 h n11 n72 n80
  · exact cell4 h n20 n81
  · exact cover0 h n11 n20 n72 n82 o5 p
  · exact cell9 h n72 n83

private theorem cover2 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell1 h n11 n70
  · exact cell2 h n20 n71 p
  · exact cover1 h n11 n20 n72 o5 o8 p
  · exact cell10 h n11 n20 n73 p

private theorem cover3 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n82 : Neg r 8 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell14 h n11 n22 n50 p
  · exact cell15 h n22 n51 n82 p
  · exact cell16 h n11 n22 n52 p
  · exact cell17 h n53 n82 p

private theorem cover4 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell12 h n11 n22 n80
  · exact cell13 h n81 p
  · exact cover3 h n11 n22 n82 o5 p
  · exact cell18 h n22 n83

private theorem cover5 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o2 : Outside r 2) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover2 h n11 n20 o5 o7 o8 p
  · exact cell11 h n11 n21 p
  · exact cover4 h n11 n22 o5 o8 p
  · exact cell19 h n23 p

private theorem cover6 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n70 : Neg r 7 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell21 h n13 n30 p
  · exact cell22 h n13 n20 n31 n70 p
  · exact cell23 h n13 n32 p
  · exact cell24 h n13 n33 n70 p

private theorem cover7 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover6 h n13 n20 n70 o3 p
  · exact cell25 h n13 n20 n71
  · exact cell26 h n13 n72
  · exact cell27 h n73 p

private theorem cover8 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (o2 : Outside r 2) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover7 h n13 n20 o3 o7 p
  · exact cell28 h n13 n21 p
  · exact cell29 h n13 n22
  · exact cell19 h n23 p

private theorem cover9 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell0 h n10 p
  · exact cover5 h n11 o2 o5 o7 o8 p
  · exact cell20 h n12 p
  · exact cover8 h n13 o2 o3 o7 p

private theorem cover10 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n73 : Neg r 7 3) (n83 : Neg r 8 3) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell34 h n11 n40 n73 n83
  · exact cell35 h n11 n20 n41 p
  · exact cell36 h n11 n42 n73 p
  · exact cell37 h n11 n20 n43 n73 p

private theorem cover11 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (n83 : Neg r 8 3) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell1 h n11 n70
  · exact cell33 h n20 n71 n83
  · exact cell9 h n72 n83
  · exact cover10 h n11 n20 n73 n83 o4 p

private theorem cover12 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n20 : Neg r 2 0) (o4 : Outside r 4) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell31 h n11 n80 p
  · exact cell4 h n20 n81
  · exact cell32 h n11 n20 n82 p
  · exact cover11 h n11 n20 n83 o4 o7 p

private theorem cover13 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell39 h n11 n22 n60 n81 p
  · exact cell40 h n22 n61 p
  · exact cell41 h n22 n62 n81 p
  · exact cell42 h n22 n63 p

private theorem cover14 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell12 h n11 n22 n80
  · exact cover13 h n11 n22 n81 o6 p
  · exact cell43 h n82 p
  · exact cell18 h n22 n83

private theorem cover15 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover12 h n11 n20 o4 o7 o8 p
  · exact cell38 h n21 p
  · exact cover14 h n11 n22 o6 o8 p
  · exact cell44 h n11 n23 p

private theorem cover16 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n73 : Neg r 7 3) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell47 h n13 n40 n73 p
  · exact cell48 h n13 n20 n41 p
  · exact cell49 h n20 n42 n73 p
  · exact cell50 h n13 n20 n43 p

private theorem cover17 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell46 h n70 p
  · exact cell25 h n13 n20 n71
  · exact cell26 h n13 n72
  · exact cover16 h n13 n20 n73 o4 p

private theorem cover18 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (o2 : Outside r 2) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover17 h n13 n20 o4 o7 p
  · exact cell38 h n21 p
  · exact cell29 h n13 n22
  · exact cell51 h n23 p

private theorem cover19 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell30 h n10 p
  · exact cover15 h n11 o2 o4 o6 o7 o8 p
  · exact cell45 h n12 p
  · exact cover18 h n13 o2 o4 o7 p

private theorem cover20 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell52 h n00 p
  · exact cell53 h n01 p
  · exact cell54 h n02 p
  · exact cell55 h n03 p

private theorem cover21 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell57 h n01 n90
  · exact cell58 h n91 p
  · exact cell59 h n92 p
  · exact cell60 h n01 n93 p

private theorem cover22 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell62 h n90 p
  · exact cell63 h n03 n91 p
  · exact cell59 h n92 p
  · exact cell64 h n03 n93 p

private theorem cover23 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell56 h n00 p
  · exact cover21 h n01 o9 p
  · exact cell61 h n02 p
  · exact cover22 h n03 o9 p

private theorem cover24 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell65 h n00 p
  · exact cell66 h n01 p
  · exact cell67 h n02 p
  · exact cell68 h n03 p

private theorem cover25 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell69 h n90 p
  · exact cell70 h n91 p
  · exact cell71 h n92 p
  · exact cell72 h n93 p

private theorem cover26 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell73 h n00 p
  · exact cell74 h n01 p
  · exact cell75 h n02 p
  · exact cell76 h n03 p

private theorem cover27 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell77 h n90 p
  · exact cell78 h n91 p
  · exact cell79 h n92 p
  · exact cell80 h n93 p

private theorem cover28 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell81 h n00 p
  · exact cell57 h n01 n90
  · exact cell82 h n02 p
  · exact cell83 h n03 n90 p

private theorem cover29 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 7) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cover28 h n90 o0 p
  · exact cell84 h n91 p
  · exact cell85 h n92 p
  · exact cell86 h n93 p

private theorem cover30 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell57 h n01 n90
  · exact cell88 h n91 p
  · exact cell89 h n01 n92 p
  · exact cell90 h n93 p

private theorem cover31 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell87 h n00 p
  · exact cover30 h n01 o9 p
  · exact cell91 h n02 p
  · exact cell92 h n03 p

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
    (Piece r 1).contains r false 1 ∨ (Piece r 2).contains r false 1 ∨ (Piece r 3).contains r false 1 ∨ (Piece r 4).contains r false 1 ∨ (Piece r 5).contains r false 1 ∨ (Piece r 6).contains r false 1 ∨ (Piece r 7).contains r false 1 ∨ (Piece r 8).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r false 1 (valid h.regular 0) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover9 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 5 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r false 1 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover20 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r false 1 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover23 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r false 1 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover24 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r false 1 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover25 h (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r false 1 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover26 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r false 1 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 9 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r false 1 (valid h.regular 7) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover29 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r false 1 (valid h.regular 8) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover31 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r false 1) :
    (Piece r 1).contains r false 1 ∨ (Piece r 2).contains r false 1 ∨ (Piece r 3).contains r false 1 ∨ (Piece r 4).contains r false 1 ∨ (Piece r 5).contains r false 1 ∨ (Piece r 6).contains r false 1 ∨ (Piece r 7).contains r false 1 ∨ (Piece r 8).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r false 1 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover19 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 4 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 1) (multiple : r.M ∣ r.S) (scaleRun : r.S=r.M)
    (lattice : ∀ i : Fin 10, (mixed r false (-1) true i.val).lattice r (-1) false 1) :
    ((mixed r false (-1) true 0).contains r false 1 ∨ (mixed r false (-1) true 9).contains r false 1) ↔ ∃ i : Fin 8, (mixed r false (-1) true (i.val+1)).contains r false 1 := by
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

end FLatticePaper.Tiles.MixedRegisterEvenTwoDirectMidEven
