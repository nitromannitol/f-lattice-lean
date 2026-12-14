import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The elongated corrected diagram, with prefix letter 2, previous sign -1,
sector 2, and even physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterLongTwoDirectHighEven

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r false (-1) true i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r false 2 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r false 2 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r false 2
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r (-1) false 2

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 10) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,corrected,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Hyp r) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact1 {r : Register} (b0 : Hyp r) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact2 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact3 {r : Register} (b0 : Hyp r) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact4 {r : Register} (b0 : Neg r 3 0) :
    r.Y + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact5 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) + r.M + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact6 {r : Register} (b0 : Pos r 0) :
    r.X + r.S ≤ r.M + (r.S + r.T) + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact7 {r : Register} (b0 : Hyp r) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact8 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact9 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact10 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact11 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact12 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact13 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact14 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact15 {r : Register} (b0 : Neg r 3 2) :
    r.X + r.S < 0 := by
  normalize_fact b0 0

private theorem fact16 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact17 {r : Register} (b0 : Pos r 0) :
    -1 < r.X + r.S ∨ r.M + 2 * (r.S + r.T) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact18 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact19 {r : Register} (b0 : Hyp r) :
    0 < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < 0 ∨ r.X + r.S + (-r.d + -r.n) ≤ r.S ∨ r.S + r.M ≤ r.X + r.S + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 0 1

private theorem fact20 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X + r.S + -r.n - r.M := by
  normalize_fact b0 0

private theorem fact21 {r : Register} (b0 : Neg r 5 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M - r.X) := by
  normalize_fact b0 5

private theorem fact22 {r : Register} (b0 : Neg r 5 0) :
    r.Y + 2 * r.n < 1 ∨ r.T < r.n + r.d + (r.M - r.X) := by
  normalize_fact b0 6

private theorem fact23 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) ≤ -(4 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 0 1

private theorem fact26 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact27 {r : Register} (b0 : Pos r 0) :
    r.X + r.S < r.M + (r.S + r.T) + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact28 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact29 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact30 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n < 1 ∨ r.M - r.T < r.X - (r.T + r.T + -1) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact31 {r : Register} (b0 : Pos r 0) :
    r.X + r.S < 1 + (r.M + (r.S + r.T)) + r.n ∨ r.Y + (r.d + r.n) + 1 + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact32 {r : Register} (b0 : Hyp r) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact33 {r : Register} (b0 : Neg r 5 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact34 {r : Register} (b0 : Hyp r) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact35 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact36 {r : Register} (b0 : Hyp r) :
    r.M - r.T + r.n < r.X - (r.T + r.T + -1) ∨ r.X - (r.T + r.T + -1) < r.M - r.T + r.n ∨ r.Y - (-2 + 2 * r.T) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y - (-2 + 2 * r.T) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 7 3 0 0 0

private theorem fact37 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + -r.n) < 1 ∨ 2 * r.T < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact38 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact39 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - (-2 + 2 * r.T) + (r.d - r.n) - r.M) := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Neg r 7 2) :
    r.X + 1 < r.T + r.T := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Neg r 7 3) :
    r.M - r.T + r.n < r.X - (r.T + r.T + -1) := by
  normalize_fact b0 0

private theorem fact42 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + r.M) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact43 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) < r.Y - (-1 + r.M) + (r.d - r.n) ∨ 0 < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 5

private theorem fact44 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y - (-1 + r.M) + (r.d - r.n)) < 1 ∨ r.S + r.T < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact45 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < r.M + 2 * (r.S + r.T) ∨ r.X + r.S + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    1 < r.M + 2 * (r.S + r.T) - (r.Y + (r.d - r.n)) ∨ r.X + r.S + r.d + 1 ≤ r.M + (r.S + r.T) := by
  normalize_fact b0 1 6

private theorem fact47 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact48 {r : Register} (b0 : Pos r 0) :
    1 < r.M + (r.S + r.T) - (r.X + r.S + -r.n) ∨ r.Y + (r.d + r.n) + 1 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 3 6

private theorem fact49 {r : Register} (b0 : Neg r 2 2) :
    r.X ≤ 4 + (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact50 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (-2 + r.M + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - (-2 + r.M + 1) + (r.d - r.n) - r.M) := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact54 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact56 {r : Register} (b0 : Hyp r) :
    0 < r.X + r.S ∨ r.X + r.S < 0 ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 3 2 0 0 0

private theorem fact57 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S < 0 ∨ r.Y < r.M := by
  normalize_fact b0 5

private theorem fact58 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S < 1 ∨ 2 * (r.S + r.T) < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact59 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T ≤ 4 + (r.X + r.S + -r.n) := by
  normalize_fact b0 0

private theorem fact60 {r : Register} (b0 : Neg r 8 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : Neg r 8 3) :
    r.M - r.T + r.n < r.X - r.T := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Hyp r) :
    2 * (r.S + r.T) < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.Y - (-1 + r.M) + (r.d - r.n) < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ -r.M ∨ 0 ≤ r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact gap b0 2 1 0 (-1) 0

private theorem fact64 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M + (r.d - r.n)) < 1 ∨ r.S + r.T < r.X + r.S + r.d + 1 := by
  normalize_fact b0 6

private theorem fact65 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T) < r.X + r.S + r.d + 1 := by
  normalize_fact b0 7

private theorem fact66 {r : Register} (b0 : Neg r 4 2) :
    r.X < r.M + -1 + (r.T + r.T) - r.M := by
  normalize_fact b0 0

private theorem fact67 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) < 1 ∨ 2 * (r.S + r.T) < -1 + r.M - r.Y := by
  normalize_fact b0 6

private theorem fact69 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + 2 * r.n < -1 ∨ -r.T < r.n + r.d + (-r.S + -r.X) + r.S := by
  normalize_fact b0 4

private theorem fact71 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 0 < r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 5

private theorem fact72 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) + r.M + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact73 {r : Register} (b0 : Pos r 9) :
    0 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact74 {r : Register} (b0 : Pos r 9) :
    r.T < r.X ∨ r.M ≤ r.Y + 1 := by
  normalize_fact b0 2 5

private theorem fact75 {r : Register} (b0 : Pos r 9) :
    r.X ≤ r.M + (r.S + r.T) + 4 + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact76 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 3 + (r.M + (r.S + r.T)) + r.n ∨ r.Y - (r.M - 1) + (r.d + r.n) + 1 ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact77 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) + (r.d - r.n) < r.M + 2 * (r.S + r.T) ∨ r.X - r.T + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact78 {r : Register} (b0 : Pos r 9) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact79 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S < r.Y - (-2 + r.M + 1) + (r.d - r.n) - r.M ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact81 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact82 {r : Register} (b0 : Pos r 9) :
    r.T < 2 + r.X ∨ 2 * (r.M + 2 * (r.S + r.T)) + (r.M - 1) ≤ r.Y := by
  normalize_fact b0 2 3

private theorem fact83 {r : Register} (b0 : Pos r 9) :
    r.T < 1 + r.X ∨ r.M - 1 - r.Y + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact84 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) < r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d ≤ 0 ∨ r.M ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d := by
  normalize_fact gap b0 4 1 0 0 0

private theorem fact85 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n)) < 1 ∨ r.T < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact86 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n)) < 2 ∨ 2 * r.T < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact87 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact88 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) + (r.d - r.n) < 4 + (r.M + 2 * (r.S + r.T)) ∨ r.X - r.T + r.d + 1 ≤ -(4 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 1

private theorem fact89 {r : Register} (b0 : Hyp r) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y ≤ 2 * r.S + (-2 + r.M + 1) ∨ 2 * r.S + r.M ≤ r.Y - (-2 + r.M + 1) := by
  normalize_fact gap b0 8 2 0 0 2

private theorem fact90 {r : Register} (b0 : Neg r 6 2) :
    r.X < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M ∨ r.Y < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M := by
  normalize_fact b0 5

private theorem fact91 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) < 1 ∨ 2 * r.T < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y := by
  normalize_fact b0 6

private theorem fact92 {r : Register} (b0 : Neg r 6 3) :
    r.T ≤ 4 + (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) := by
  normalize_fact b0 0

private theorem fact93 {r : Register} (b0 : Pos r 9) :
    1 < r.M + 2 * (r.S + r.T) - (r.Y - (r.M - 1) + (r.d - r.n)) ∨ r.X - r.T + r.d + 1 ≤ r.M + (r.S + r.T) := by
  normalize_fact b0 1 6

private theorem fact94 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < r.M + (r.S + r.T) + r.n ∨ r.Y - (r.M - 1) + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact95 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S ≤ 4 := by
  normalize_fact b0 0

private theorem fact96 {r : Register} (b0 : Neg r 2 2) :
    r.X < r.M + r.T ∨ 1 + r.Y < r.M := by
  normalize_fact b0 5

private theorem fact97 {r : Register} (b0 : Hyp r) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M < r.S ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d + r.n) := by
  normalize_fact gap b0 4 3 0 0 0

private theorem fact98 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (r.M + r.T) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (-1 + r.M) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact99 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (r.M + r.T) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (-1 + r.M) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact100 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact101 {r : Register} (b0 : Hyp r) :
    0 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.Y - (-2 + r.M + 1) + 2 * r.n < 0 ∨ r.X - r.T + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X - r.T + (-r.d + -r.n) := by
  normalize_fact gap b0 8 0 0 0 0

private theorem fact102 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M + r.T - r.X) := by
  normalize_fact b0 5

private theorem fact103 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + 2 * r.n < 1 ∨ r.S + r.T < r.n + r.d + (r.M + r.T - r.X) := by
  normalize_fact b0 6

private theorem fact104 {r : Register} (b0 : Pos r 9) :
    -4 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(4 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 0 1

private theorem fact105 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 4 + (r.M + (r.S + r.T)) + r.n ∨ r.Y - (r.M - 1) + (r.d + r.n) + 1 ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 1

private theorem fact106 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact107 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact108 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact109 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + (r.d - r.n)) < 1 ∨ r.M + (r.S + r.T) < r.X + r.S + r.d + 1 := by
  normalize_fact b0 6

private theorem fact110 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M + (r.d - r.n) < 2 * (r.S + r.T) ∨ r.X + r.S + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact111 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact112 {r : Register} (b0 : Pos r 1) :
    1 < r.S + r.T - (r.X + r.S + -r.n) ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 3 6

private theorem fact113 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S ≤ 4 := by
  normalize_fact b0 0

private theorem fact114 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S < 0 ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact115 {r : Register} (b0 : Pos r 1) :
    0 < r.Y - r.M + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact116 {r : Register} (b0 : Pos r 1) :
    -1 < r.X + r.S ∨ 2 * (r.S + r.T) + r.M ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact117 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) ≤ 4 + (r.X + r.S + -r.n) := by
  normalize_fact b0 0

private theorem fact118 {r : Register} (b0 : Pos r 1) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact119 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact120 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M - 1) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.T - r.X) := by
  normalize_fact b0 5

private theorem fact121 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.M + r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact122 {r : Register} (b0 : Pos r 2) :
    r.M + r.T < r.X ∨ r.M ≤ 1 + r.Y := by
  normalize_fact b0 2 5

private theorem fact123 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M + r.T) := by
  normalize_fact b0 3 0

private theorem fact124 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact125 {r : Register} (b0 : Pos r 2) :
    r.Y - (-1 + r.M) + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact126 {r : Register} (b0 : Neg r 9 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact127 {r : Register} (b0 : Pos r 2) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact128 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact129 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) - (r.X - r.T + -r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y - (r.M - 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact130 {r : Register} (b0 : Pos r 2) :
    1 < 2 * (r.S + r.T) - (r.Y - (-1 + r.M) + (r.d - r.n)) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ r.S + r.T := by
  normalize_fact b0 1 6

private theorem fact131 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) < r.S + r.T + r.n ∨ r.Y - (-1 + r.M) + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact132 {r : Register} (b0 : Hyp r) :
    0 < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < 0 ∨ r.X + r.S + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X + r.S + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 (-1) 0

private theorem fact133 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 5

private theorem fact134 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n < 1 ∨ r.M + (r.S + r.T) < r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 6

private theorem fact135 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact136 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact137 {r : Register} (b0 : Pos r 3) :
    r.X + r.S ≤ r.S + r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact138 {r : Register} (b0 : Pos r 3) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact139 {r : Register} (b0 : Hyp r) :
    0 < r.X + r.S ∨ r.X + r.S < 0 ∨ r.Y ≤ -r.M ∨ 0 ≤ r.Y := by
  normalize_fact gap b0 3 2 0 (-1) 0

private theorem fact140 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S < 1 ∨ r.M + 2 * (r.S + r.T) < -r.Y := by
  normalize_fact b0 6

private theorem fact141 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact142 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact143 {r : Register} (b0 : Pos r 4) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact144 {r : Register} (b0 : Pos r 4) :
    r.X ≤ r.S + r.M + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact145 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) < r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d ≤ r.S + r.M ∨ r.S + 2 * r.M ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d := by
  normalize_fact gap b0 4 1 0 1 1

private theorem fact146 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) - (r.Y - (r.M - 1) + (r.d - r.n)) < 1 ∨ r.M + (r.S + r.T) < r.X - r.T + r.d + 1 := by
  normalize_fact b0 6

private theorem fact147 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) - (r.Y - (r.M - 1) + (r.d - r.n)) < 2 ∨ 2 * (r.M + (r.S + r.T)) < r.X - r.T + r.d + 1 := by
  normalize_fact b0 7

private theorem fact148 {r : Register} (b0 : Hyp r) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M < r.S ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d + r.n) ≤ r.M ∨ 2 * r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d + r.n) := by
  normalize_fact gap b0 4 3 0 1 0

private theorem fact149 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + (r.d - r.n)) < 2 ∨ 2 * (r.M + (r.S + r.T)) < r.X + r.S + r.d + 1 := by
  normalize_fact b0 7

private theorem fact150 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) - (r.X - r.T + -r.n) < 2 ∨ 2 * (r.M + 2 * (r.S + r.T)) < r.Y - (r.M - 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact151 {r : Register} (b0 : Pos r 5) :
    -1 < r.Y + 2 * r.n ∨ r.n + r.d + (r.M - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact152 {r : Register} (b0 : Pos r 5) :
    r.M < r.X ∨ 0 ≤ r.Y := by
  normalize_fact b0 2 5

private theorem fact153 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact154 {r : Register} (b0 : Pos r 5) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact155 {r : Register} (b0 : Pos r 5) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact156 {r : Register} (b0 : Pos r 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact157 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) - (r.X + r.S + -r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact158 {r : Register} (b0 : Pos r 5) :
    r.Y + (r.d - r.n) < 4 + 2 * r.T ∨ r.X - r.M + r.d + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact159 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact160 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact161 {r : Register} (b0 : Pos r 6) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact162 {r : Register} (b0 : Pos r 6) :
    r.M + -1 + (r.T + r.T) - r.T + 1 - r.M < 1 + r.X ∨ 2 * r.T + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact163 {r : Register} (b0 : Pos r 6) :
    1 < r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact164 {r : Register} (b0 : Neg r 9 2) :
    r.X < r.T ∨ r.Y < r.M - 1 := by
  normalize_fact b0 5

private theorem fact165 {r : Register} (b0 : Pos r 6) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n ∨ r.n + r.d + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact166 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact167 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) < 4 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact168 {r : Register} (b0 : Pos r 6) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact169 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact170 {r : Register} (b0 : Pos r 7) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact171 {r : Register} (b0 : Pos r 7) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact172 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact173 {r : Register} (b0 : Pos r 7) :
    -4 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact174 {r : Register} (b0 : Pos r 7) :
    0 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact175 {r : Register} (b0 : Pos r 7) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 2 * r.S + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact176 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact177 {r : Register} (b0 : Pos r 8) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact178 {r : Register} (b0 : Pos r 8) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact179 {r : Register} (b0 : Pos r 8) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ 2 * r.S + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact180 {r : Register} (b0 : Pos r 8) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) - r.M < 4 + 2 * r.S ∨ r.T - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 1 1

private theorem fact181 {r : Register} (b0 : Pos r 8) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) - r.M < 3 + 2 * r.S ∨ r.T - r.X + 3 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 1 2

private theorem fact182 {r : Register} (b0 : Pos r 8) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) - r.M < 2 + 2 * r.S ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 1 3

private theorem fact183 {r : Register} (b0 : Pos r 8) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) - r.M < 1 + 2 * r.S ∨ r.T ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 1 4

private theorem cell0 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 n30; have f5 := fact5 p; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact1 h; have f1 := fact7 h; have f2 := fact2 h; have f3 := fact8 h; have f4 := fact3 h
  have f5 := fact9 n20; have f6 := fact10 n31; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact9 n20; have f7 := fact15 n32
  have f8 := fact16 p; have f9 := fact17 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact19 h
  have f8 := fact20 n33; have f9 := fact21 n50; have f10 := fact22 n50; have f11 := fact23 n70
  have f12 := fact24 p; have f13 := fact25 p; have f14 := fact5 p; have f15 := fact26 p
  have f16 := fact6 p; have f17 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n51 : Neg r 5 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact13 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact14 h; have f7 := fact28 h
  have f8 := fact20 n33; have f9 := fact29 n51; have f10 := fact23 n70; have f11 := fact30 n70
  have f12 := fact24 p; have f13 := fact31 p; have f14 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n52 : Neg r 5 2) : False := by
  have f0 := fact32 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact20 n33; have f6 := fact33 n52; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n53 : Neg r 5 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact34 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact35 h
  have f8 := fact36 h; have f9 := fact9 n20; have f10 := fact37 n53; have f11 := fact38 n53
  have f12 := fact30 n70; have f13 := fact5 p; have f14 := fact6 p; have f15 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact32 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact14 h; have f5 := fact28 h; have f6 := fact9 n20; have f7 := fact20 n33
  have f8 := fact39 n71; have f9 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact18 h; have f5 := fact20 n33; have f6 := fact40 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact41 n73; have f6 := fact5 p; have f7 := fact6 p
  have f8 := fact27 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact14 h
  have f8 := fact42 n21; have f9 := fact43 n21; have f10 := fact44 n21; have f11 := fact45 p
  have f12 := fact46 p; have f13 := fact47 p; have f14 := fact48 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact49 n22; have f5 := fact4 n30; have f6 := fact5 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact18 h; have f5 := fact10 n31; have f6 := fact23 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact32 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact50 n40; have f6 := fact39 n71; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact10 n31; have f5 := fact51 n80; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact18 h; have f5 := fact50 n40; have f6 := fact52 n81; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact53 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact54 n10; have f6 := fact10 n31; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact55 n11; have f5 := fact50 n40; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact12 h; have f2 := fact13 h; have f3 := fact3 h
  have f4 := fact18 h; have f5 := fact56 h; have f6 := fact57 n12; have f7 := fact58 n12
  have f8 := fact10 n31; have f9 := fact50 n40; have f10 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact0 h; have f1 := fact53 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact59 n13; have f6 := fact60 n82; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact18 h; have f5 := fact40 n72; have f6 := fact61 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact10 n31; have f7 := fact41 n73
  have f8 := fact27 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact62 n41; have f7 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact18 h; have f5 := fact52 n81; have f6 := fact26 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact32 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact54 n10; have f6 := fact10 n31; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact18 h; have f5 := fact14 h; have f6 := fact63 h; have f7 := fact64 n11
  have f8 := fact65 n11; have f9 := fact10 n31; have f10 := fact66 n42; have f11 := fact60 n82
  have f12 := fact24 p; have f13 := fact26 p; have f14 := fact45 p; have f15 := fact47 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact14 h
  have f8 := fact56 h; have f9 := fact57 n12; have f10 := fact58 n12; have f11 := fact10 n31
  have f12 := fact66 n42; have f13 := fact24 p; have f14 := fact45 p; have f15 := fact47 p
  have f16 := fact17 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact32 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact59 n13; have f6 := fact60 n82; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact18 h; have f5 := fact66 n42; have f6 := fact61 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact49 n22; have f7 := fact67 n43
  have f8 := fact47 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact34 h; have f2 := fact2 h; have f3 := fact35 h
  have f4 := fact15 n32; have f5 := fact45 p; have f6 := fact47 p; have f7 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact14 h; have f7 := fact28 h
  have f8 := fact19 h; have f9 := fact49 n22; have f10 := fact68 n22; have f11 := fact20 n33
  have f12 := fact21 n50; have f13 := fact22 n50; have f14 := fact5 p; have f15 := fact6 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact13 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact14 h; have f7 := fact49 n22
  have f8 := fact68 n22; have f9 := fact20 n33; have f10 := fact50 n40; have f11 := fact29 n51
  have f12 := fact23 n70; have f13 := fact30 n70; have f14 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n53 : Neg r 5 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact34 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact35 h; have f7 := fact14 h
  have f8 := fact28 h; have f9 := fact49 n22; have f10 := fact68 n22; have f11 := fact20 n33
  have f12 := fact37 n53; have f13 := fact38 n53; have f14 := fact30 n70; have f15 := fact5 p
  have f16 := fact27 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact49 n22; have f6 := fact41 n73; have f7 := fact5 p
  have f8 := fact27 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact18 h; have f5 := fact49 n22; have f6 := fact20 n33; have f7 := fact62 n41
  have f8 := fact26 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact18 h; have f5 := fact20 n33; have f6 := fact66 n42; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n43 : Neg r 4 3) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact14 h
  have f4 := fact28 h; have f5 := fact49 n22; have f6 := fact20 n33; have f7 := fact67 n43
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (p : Pos r 0) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact3 h
  have f4 := fact14 h; have f5 := fact28 h; have f6 := fact69 n23; have f7 := fact6 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact14 h
  have f8 := fact54 n10; have f9 := fact70 n10; have f10 := fact71 n10; have f11 := fact72 p
  have f12 := fact73 p; have f13 := fact74 p; have f14 := fact75 p; have f15 := fact76 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact1 h; have f1 := fact7 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact55 n11; have f5 := fact50 n40; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact62 n41; have f5 := fact77 p; have f6 := fact78 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n80 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact14 h
  have f4 := fact28 h; have f5 := fact55 n11; have f6 := fact66 n42; have f7 := fact51 n80
  have f8 := fact78 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact53 h; have f3 := fact1 h
  have f4 := fact13 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact14 h
  have f8 := fact28 h; have f9 := fact66 n42; have f10 := fact79 n60; have f11 := fact52 n81
  have f12 := fact80 n81; have f13 := fact81 p; have f14 := fact82 p; have f15 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact84 h
  have f8 := fact66 n42; have f9 := fact85 n61; have f10 := fact86 n61; have f11 := fact52 n81
  have f12 := fact87 p; have f13 := fact81 p; have f14 := fact88 p; have f15 := fact77 p
  have f16 := fact78 p; have f17 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact34 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact35 h
  have f8 := fact89 h; have f9 := fact55 n11; have f10 := fact90 n62; have f11 := fact91 n62
  have f12 := fact80 n81; have f13 := fact77 p; have f14 := fact78 p; have f15 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact66 n42; have f5 := fact92 n63; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n82 : Neg r 8 2) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact60 n82; have f6 := fact77 p; have f7 := fact78 p
  have f8 := fact83 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact13 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact55 n11; have f7 := fact67 n43
  have f8 := fact93 p; have f9 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact3 h
  have f4 := fact14 h; have f5 := fact28 h; have f6 := fact95 n12; have f7 := fact78 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact4 n30; have f7 := fact87 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact9 n20; have f5 := fact10 n31; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact42 n21; have f5 := fact50 n40; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n73 : Neg r 7 3) : False := by
  have f0 := fact1 h; have f1 := fact13 h; have f2 := fact3 h; have f3 := fact96 n22
  have f4 := fact68 n22; have f5 := fact10 n31; have f6 := fact50 n40; have f7 := fact41 n73
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact12 h; have f2 := fact34 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact35 h; have f7 := fact97 h
  have f8 := fact98 n23; have f9 := fact99 n23; have f10 := fact10 n31; have f11 := fact50 n40
  have f12 := fact87 p; have f13 := fact94 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact59 n13; have f5 := fact62 n41; have f6 := fact77 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact11 h; have f1 := fact32 h; have f2 := fact0 h; have f3 := fact53 h
  have f4 := fact1 h; have f5 := fact13 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact14 h; have f9 := fact59 n13; have f10 := fact100 n13; have f11 := fact10 n31
  have f12 := fact66 n42; have f13 := fact79 n60; have f14 := fact80 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact14 h; have f7 := fact28 h
  have f8 := fact84 h; have f9 := fact59 n13; have f10 := fact100 n13; have f11 := fact10 n31
  have f12 := fact66 n42; have f13 := fact85 n61; have f14 := fact86 n61; have f15 := fact81 p
  have f16 := fact88 p; have f17 := fact77 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact34 h; have f3 := fact13 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact35 h
  have f8 := fact14 h; have f9 := fact28 h; have f10 := fact59 n13; have f11 := fact100 n13
  have f12 := fact10 n31; have f13 := fact66 n42; have f14 := fact90 n62; have f15 := fact91 n62
  have f16 := fact80 n81; have f17 := fact81 p; have f18 := fact88 p; have f19 := fact78 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact34 h; have f1 := fact2 h; have f2 := fact35 h; have f3 := fact10 n31
  have f4 := fact67 n43; have f5 := fact87 p; have f6 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact59 n13; have f7 := fact15 n32
  have f8 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n70 : Neg r 7 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact18 h; have f5 := fact23 n70; have f6 := fact87 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact18 h; have f5 := fact14 h; have f6 := fact101 h; have f7 := fact102 n20
  have f8 := fact103 n20; have f9 := fact20 n33; have f10 := fact50 n40; have f11 := fact41 n73
  have f12 := fact87 p; have f13 := fact72 p; have f14 := fact81 p; have f15 := fact75 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact13 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact14 h
  have f8 := fact28 h; have f9 := fact49 n22; have f10 := fact96 n22; have f11 := fact68 n22
  have f12 := fact20 n33; have f13 := fact41 n73; have f14 := fact104 p; have f15 := fact72 p
  have f16 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact14 h
  have f8 := fact28 h; have f9 := fact97 h; have f10 := fact98 n23; have f11 := fact99 n23
  have f12 := fact20 n33; have f13 := fact50 n40; have f14 := fact72 p; have f15 := fact81 p
  have f16 := fact75 p; have f17 := fact105 p; have f18 := fact94 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact67 n43; have f6 := fact72 p; have f7 := fact75 p
  have f8 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact106 n00; have f7 := fact107 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact7 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact35 h
  have f8 := fact108 n01; have f9 := fact109 n01; have f10 := fact110 p; have f11 := fact111 p
  have f12 := fact112 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact34 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact18 h
  have f8 := fact35 h; have f9 := fact113 n02; have f10 := fact114 n02; have f11 := fact115 p
  have f12 := fact110 p; have f13 := fact111 p; have f14 := fact116 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact117 n03; have f7 := fact118 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact119 n90; have f7 := fact120 n90
  have f8 := fact121 p; have f9 := fact122 p; have f10 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact124 n91; have f7 := fact125 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact126 n92; have f7 := fact127 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact34 h; have f5 := fact13 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact18 h; have f9 := fact35 h; have f10 := fact128 n93; have f11 := fact129 n93
  have f12 := fact121 p; have f13 := fact130 p; have f14 := fact123 p; have f15 := fact131 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact12 h; have f2 := fact2 h; have f3 := fact18 h
  have f4 := fact132 h; have f5 := fact133 n00; have f6 := fact134 n00; have f7 := fact135 p
  have f8 := fact136 p; have f9 := fact137 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact3 h
  have f4 := fact14 h; have f5 := fact108 n01; have f6 := fact138 p; have f7 := fact136 p
  have f8 := fact137 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact12 h; have f2 := fact2 h; have f3 := fact18 h
  have f4 := fact14 h; have f5 := fact132 h; have f6 := fact139 h; have f7 := fact113 n02
  have f8 := fact114 n02; have f9 := fact140 n02; have f10 := fact135 p; have f11 := fact138 p
  have f12 := fact136 p; have f13 := fact137 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact12 h; have f2 := fact34 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact117 n03; have f6 := fact137 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact11 h; have f1 := fact12 h; have f2 := fact14 h; have f3 := fact106 n00
  have f4 := fact141 p; have f5 := fact142 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact108 n01; have f7 := fact119 n90
  have f8 := fact143 p; have f9 := fact144 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact12 h; have f2 := fact2 h; have f3 := fact18 h
  have f4 := fact145 h; have f5 := fact146 n91; have f6 := fact147 n91; have f7 := fact142 p
  have f8 := fact143 p; have f9 := fact144 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact126 n92; have f6 := fact143 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact12 h; have f2 := fact2 h; have f3 := fact18 h
  have f4 := fact14 h; have f5 := fact145 h; have f6 := fact148 h; have f7 := fact108 n01
  have f8 := fact149 n01; have f9 := fact129 n93; have f10 := fact150 n93; have f11 := fact142 p
  have f12 := fact144 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact3 h
  have f4 := fact14 h; have f5 := fact113 n02; have f6 := fact143 p; have f7 := fact144 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact119 n90; have f7 := fact141 p
  have f8 := fact143 p; have f9 := fact144 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact12 h; have f2 := fact2 h; have f3 := fact18 h
  have f4 := fact145 h; have f5 := fact148 h; have f6 := fact117 n03; have f7 := fact129 n93
  have f8 := fact150 n93; have f9 := fact142 p; have f10 := fact143 p; have f11 := fact144 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact14 h; have f7 := fact106 n00
  have f8 := fact133 n00; have f9 := fact151 p; have f10 := fact152 p; have f11 := fact153 p
  have f12 := fact154 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact14 h; have f1 := fact28 h; have f2 := fact108 n01; have f3 := fact155 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact14 h; have f1 := fact28 h; have f2 := fact113 n02; have f3 := fact156 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact14 h
  have f8 := fact117 n03; have f9 := fact157 n03; have f10 := fact151 p; have f11 := fact155 p
  have f12 := fact158 p; have f13 := fact153 p; have f14 := fact154 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact14 h; have f1 := fact28 h; have f2 := fact119 n90; have f3 := fact159 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact7 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact18 h; have f7 := fact35 h
  have f8 := fact14 h; have f9 := fact124 n91; have f10 := fact146 n91; have f11 := fact160 p
  have f12 := fact161 p; have f13 := fact162 p; have f14 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact11 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact12 h
  have f4 := fact34 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact18 h
  have f8 := fact35 h; have f9 := fact14 h; have f10 := fact126 n92; have f11 := fact164 n92
  have f12 := fact165 p; have f13 := fact166 p; have f14 := fact167 p; have f15 := fact160 p
  have f16 := fact161 p; have f17 := fact162 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact14 h; have f1 := fact28 h; have f2 := fact128 n93; have f3 := fact168 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact106 n00; have f6 := fact169 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n90 : Neg r 9 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact108 n01; have f7 := fact119 n90
  have f8 := fact170 p; have f9 := fact171 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact113 n02; have f7 := fact170 p
  have f8 := fact171 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (n90 : Neg r 9 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact18 h; have f6 := fact172 h; have f7 := fact14 h
  have f8 := fact117 n03; have f9 := fact157 n03; have f10 := fact119 n90; have f11 := fact120 n90
  have f12 := fact169 p; have f13 := fact173 p; have f14 := fact174 p; have f15 := fact175 p
  have f16 := fact170 p; have f17 := fact171 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 7) : False := by
  have f0 := fact12 h; have f1 := fact34 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact124 n91; have f5 := fact175 p; have f6 := fact170 p; have f7 := fact171 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 7) : False := by
  have f0 := fact1 h; have f1 := fact12 h; have f2 := fact34 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact126 n92; have f6 := fact170 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 7) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact3 h
  have f4 := fact14 h; have f5 := fact128 n93; have f6 := fact170 p; have f7 := fact171 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact12 h; have f1 := fact34 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact106 n00; have f5 := fact176 p; have f6 := fact177 p; have f7 := fact178 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n90 : Neg r 9 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact108 n01; have f7 := fact119 n90
  have f8 := fact177 p; have f9 := fact178 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact124 n91; have f6 := fact179 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell104 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n92 : Neg r 9 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact172 h; have f6 := fact14 h; have f7 := fact108 n01
  have f8 := fact109 n01; have f9 := fact126 n92; have f10 := fact164 n92; have f11 := fact176 p
  have f12 := fact179 p; have f13 := fact180 p; have f14 := fact181 p; have f15 := fact182 p
  have f16 := fact183 p; have f17 := fact177 p; have f18 := fact178 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell105 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact14 h; have f6 := fact128 n93; have f7 := fact177 p
  have f8 := fact178 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell106 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact11 h; have f1 := fact1 h; have f2 := fact12 h; have f3 := fact3 h
  have f4 := fact14 h; have f5 := fact113 n02; have f6 := fact177 p; have f7 := fact178 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell107 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact1 h; have f1 := fact12 h; have f2 := fact34 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact117 n03; have f6 := fact178 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n70 : Neg r 7 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell3 h n33 n50 n70 p
  · exact cell4 h n33 n51 n70 p
  · exact cell5 h n33 n52
  · exact cell6 h n20 n53 n70 p

private theorem cover1 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover0 h n20 n33 n70 o5 p
  · exact cell7 h n20 n33 n71 p
  · exact cell8 h n33 n72
  · exact cell9 h n73 p

private theorem cover2 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell0 h n30 p
  · exact cell1 h n20 n31
  · exact cell2 h n20 n32 p
  · exact cover1 h n20 n33 o5 o7 p

private theorem cover3 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell16 h n10 n31
  · exact cell17 h n11 n40
  · exact cell18 h n12 n31 n40 p
  · exact cell19 h n13 n82

private theorem cover4 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o1 : Outside r 1) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell14 h n31 n80
  · exact cell15 h n40 n81
  · exact cover3 h n31 n40 n82 o1 p
  · exact cell20 h n72 n83

private theorem cover5 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (o1 : Outside r 1) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell12 h n31 n70
  · exact cell13 h n40 n71
  · exact cover4 h n31 n40 n72 o1 o8 p
  · exact cell21 h n31 n73 p

private theorem cover6 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n82 : Neg r 8 2) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell24 h n10 n31
  · exact cell25 h n11 n31 n42 n82 p
  · exact cell26 h n12 n31 n42 p
  · exact cell27 h n13 n82

private theorem cover7 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (o1 : Outside r 1) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell14 h n31 n80
  · exact cell23 h n81 p
  · exact cover6 h n31 n42 n82 o1 p
  · exact cell28 h n42 n83

private theorem cover8 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (o1 : Outside r 1) (o4 : Outside r 4) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover5 h n31 n40 o1 o7 o8 p
  · exact cell22 h n41 p
  · exact cover7 h n31 n42 o1 o8 p
  · exact cell29 h n22 n43 p

private theorem cover9 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell31 h n22 n33 n50 p
  · exact cell32 h n22 n33 n40 n51 n70 p
  · exact cell5 h n33 n52
  · exact cell33 h n22 n33 n53 n70 p

private theorem cover10 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover9 h n22 n33 n40 n70 o5 p
  · exact cell13 h n40 n71
  · exact cell8 h n33 n72
  · exact cell34 h n22 n73 p

private theorem cover11 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover10 h n22 n33 n40 o5 o7 p
  · exact cell35 h n22 n33 n41 p
  · exact cell36 h n33 n42
  · exact cell37 h n22 n33 n43

private theorem cover12 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell11 h n22 n30 p
  · exact cover8 h n22 n31 o1 o4 o7 o8 p
  · exact cell30 h n32 p
  · exact cover11 h n22 n33 o4 o5 o7 p

private theorem cover13 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover2 h n20 o3 o5 o7 p
  · exact cell10 h n21 p
  · exact cover12 h n22 o1 o3 o4 o5 o7 o8 p
  · exact cell38 h n23 p

private theorem cover14 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell43 h n42 n60 n81 p
  · exact cell44 h n42 n61 n81 p
  · exact cell45 h n11 n62 n81 p
  · exact cell46 h n42 n63

private theorem cover15 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell42 h n11 n42 n80 p
  · exact cover14 h n11 n42 n81 o6 p
  · exact cell47 h n82 p
  · exact cell28 h n42 n83

private theorem cover16 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell40 h n11 n40
  · exact cell41 h n41 p
  · exact cover15 h n11 n42 o6 o8 p
  · exact cell48 h n11 n43 p

private theorem cover17 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell51 h n20 n31
  · exact cell52 h n21 n40
  · exact cell53 h n22 n31 n40 n73
  · exact cell54 h n23 n31 n40 p

private theorem cover18 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (o2 : Outside r 2) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell12 h n31 n70
  · exact cell13 h n40 n71
  · exact cell20 h n72 n83
  · exact cover17 h n31 n40 n73 o2 p

private theorem cover19 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (o2 : Outside r 2) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell14 h n31 n80
  · exact cell15 h n40 n81
  · exact cell27 h n13 n82
  · exact cover18 h n31 n40 n83 o2 o7 p

private theorem cover20 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell56 h n13 n31 n42 n60 n81
  · exact cell57 h n13 n31 n42 n61 p
  · exact cell58 h n13 n31 n42 n62 n81 p
  · exact cell46 h n42 n63

private theorem cover21 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell14 h n31 n80
  · exact cover20 h n13 n31 n42 n81 o6 p
  · exact cell27 h n13 n82
  · exact cell28 h n42 n83

private theorem cover22 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover19 h n13 n31 n40 o2 o7 o8 p
  · exact cell55 h n13 n41 p
  · exact cover21 h n13 n31 n42 o6 o8 p
  · exact cell59 h n31 n43 p

private theorem cover23 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell62 h n20 n33 n40 n73 p
  · exact cell52 h n21 n40
  · exact cell63 h n22 n33 n73 p
  · exact cell64 h n23 n33 n40 p

private theorem cover24 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o2 : Outside r 2) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell61 h n70 p
  · exact cell13 h n40 n71
  · exact cell8 h n33 n72
  · exact cover23 h n33 n40 n73 o2 p

private theorem cover25 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (o2 : Outside r 2) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover24 h n33 n40 o2 o7 p
  · exact cell55 h n13 n41 p
  · exact cell36 h n33 n42
  · exact cell65 h n43 p

private theorem cover26 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell50 h n30 p
  · exact cover22 h n13 n31 o2 o4 o6 o7 o8 p
  · exact cell60 h n13 n32 p
  · exact cover25 h n13 n33 o2 o4 o7 p

private theorem cover27 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell39 h n10 p
  · exact cover16 h n11 o4 o6 o8 p
  · exact cell49 h n12 p
  · exact cover26 h n13 o2 o3 o4 o6 o7 o8 p

private theorem cover28 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell66 h n00 p
  · exact cell67 h n01 p
  · exact cell68 h n02 p
  · exact cell69 h n03 p

private theorem cover29 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell70 h n90 p
  · exact cell71 h n91 p
  · exact cell72 h n92 p
  · exact cell73 h n93 p

private theorem cover30 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell74 h n00 p
  · exact cell75 h n01 p
  · exact cell76 h n02 p
  · exact cell77 h n03 p

private theorem cover31 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell79 h n01 n90 p
  · exact cell80 h n91 p
  · exact cell81 h n92 p
  · exact cell82 h n01 n93 p

private theorem cover32 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell84 h n90 p
  · exact cell80 h n91 p
  · exact cell81 h n92 p
  · exact cell85 h n03 n93 p

private theorem cover33 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell78 h n00 p
  · exact cover31 h n01 o9 p
  · exact cell83 h n02 p
  · exact cover32 h n03 o9 p

private theorem cover34 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell86 h n00 p
  · exact cell87 h n01 p
  · exact cell88 h n02 p
  · exact cell89 h n03 p

private theorem cover35 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell90 h n90 p
  · exact cell91 h n91 p
  · exact cell92 h n92 p
  · exact cell93 h n93 p

private theorem cover36 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell94 h n00 p
  · exact cell95 h n01 n90 p
  · exact cell96 h n02 p
  · exact cell97 h n03 n90 p

private theorem cover37 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 7) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cover36 h n90 o0 p
  · exact cell98 h n91 p
  · exact cell99 h n92 p
  · exact cell100 h n93 p

private theorem cover38 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell102 h n01 n90 p
  · exact cell103 h n91 p
  · exact cell104 h n01 n92 p
  · exact cell105 h n93 p

private theorem cover39 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell101 h n00 p
  · exact cover38 h n01 o9 p
  · exact cell106 h n02 p
  · exact cell107 h n03 p

private theorem valid {r : Register} (h : Regular r false 2) (i : Fin 10) (j : Fin 4) :
    ((Piece r i.val).line r false 2 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,corrected,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r false 2) :
    (Piece r 1).contains r false 2 ∨ (Piece r 2).contains r false 2 ∨ (Piece r 3).contains r false 2 ∨ (Piece r 4).contains r false 2 ∨ (Piece r 5).contains r false 2 ∨ (Piece r 6).contains r false 2 ∨ (Piece r 7).contains r false 2 ∨ (Piece r 8).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r false 2 (valid h.regular 0) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover13 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r false 2 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover28 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r false 2 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover29 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r false 2 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover30 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r false 2 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover33 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r false 2 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover34 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r false 2 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover35 h (outside 9 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r false 2 (valid h.regular 7) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover37 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r false 2) :
    (Piece r 0).contains r false 2 ∨ (Piece r 9).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r false 2 (valid h.regular 8) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover39 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r false 2) :
    (Piece r 1).contains r false 2 ∨ (Piece r 2).contains r false 2 ∨ (Piece r 3).contains r false 2 ∨ (Piece r 4).contains r false 2 ∨ (Piece r 5).contains r false 2 ∨ (Piece r 6).contains r false 2 ∨ (Piece r 7).contains r false 2 ∨ (Piece r 8).contains r false 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r false 2 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

/-- At an admissible register the target and the union of the eight pieces contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 2) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 10, (corrected r false (-1) true i.val).lattice r (-1) false 2) :
    ((corrected r false (-1) true 0).contains r false 2 ∨ (corrected r false (-1) true 9).contains r false 2) ↔ ∃ i : Fin 8, (corrected r false (-1) true (i.val+1)).contains r false 2 := by
  let h : Hyp r := ⟨regular,multiple,lattice⟩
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

end FLatticePaper.Tiles.CorrectedRegisterLongTwoDirectHighEven
