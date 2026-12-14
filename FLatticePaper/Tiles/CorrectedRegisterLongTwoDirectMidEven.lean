import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The elongated corrected diagram, with prefix letter 2, previous sign -1,
sector 1, and even physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterLongTwoDirectMidEven

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r false (-1) true i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r false 1 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r false 1 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r false 1
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r (-1) false 1

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 10) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,corrected,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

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

private theorem fact6 {r : Register} (b0 : Neg r 3 0) :
    r.Y + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact7 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) + r.M + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    r.X + r.S ≤ r.M + (r.S + r.T) + 4 + r.n := by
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

private theorem fact23 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + 2 * r.n < 2 ∨ 2 * (r.S + r.T) < r.n + r.d + (r.M + r.T - r.X) := by
  normalize_fact b0 7

private theorem fact25 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact26 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact27 {r : Register} (b0 : Pos r 0) :
    -2 < r.X + r.S ∨ 2 * (r.M + 2 * (r.S + r.T)) ≤ r.Y := by
  normalize_fact b0 2 3

private theorem fact28 {r : Register} (b0 : Pos r 0) :
    -1 < r.X + r.S ∨ r.M + 2 * (r.S + r.T) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact29 {r : Register} (b0 : Neg r 3 2) :
    r.X + r.S < 0 := by
  normalize_fact b0 0

private theorem fact30 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact31 {r : Register} (b0 : Hyp r) :
    0 < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < 0 ∨ r.X + r.S + (-r.d + -r.n) ≤ r.S ∨ r.S + r.M ≤ r.X + r.S + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 0 1

private theorem fact32 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X + r.S + -r.n - r.M := by
  normalize_fact b0 0

private theorem fact33 {r : Register} (b0 : Neg r 5 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M - r.X) := by
  normalize_fact b0 5

private theorem fact34 {r : Register} (b0 : Neg r 5 0) :
    r.Y + 2 * r.n < 1 ∨ r.T < r.n + r.d + (r.M - r.X) := by
  normalize_fact b0 6

private theorem fact35 {r : Register} (b0 : Pos r 0) :
    r.X + r.S < r.M + (r.S + r.T) + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact36 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact37 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y + (r.d - r.n)) < 1 ∨ r.T < r.X - r.M + r.d + 1 := by
  normalize_fact b0 6

private theorem fact38 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - (r.Y + (r.d - r.n)) < 2 ∨ 2 * r.T < r.X - r.M + r.d + 1 := by
  normalize_fact b0 7

private theorem fact39 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n < 1 ∨ r.M - r.T < r.X - (r.T + r.T + -1) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact40 {r : Register} (b0 : Pos r 0) :
    r.X + r.S < 1 + (r.M + (r.S + r.T)) + r.n ∨ r.Y + (r.d + r.n) + 1 + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact41 {r : Register} (b0 : Neg r 5 2) :
    r.X < r.M ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact42 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M < 1 ∨ 2 * r.T < -r.Y := by
  normalize_fact b0 6

private theorem fact43 {r : Register} (b0 : Hyp r) :
    r.M - r.T + r.n < r.X - (r.T + r.T + -1) ∨ r.X - (r.T + r.T + -1) < r.M - r.T + r.n ∨ r.Y - (-2 + 2 * r.T) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y - (-2 + 2 * r.T) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 7 3 0 0 0

private theorem fact44 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + -r.n) < 1 ∨ 2 * r.T < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact45 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact46 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - (-2 + 2 * r.T) + (r.d - r.n) - r.M) := by
  normalize_fact b0 0

private theorem fact47 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact48 {r : Register} (b0 : Neg r 7 2) :
    r.X + 1 < r.T + r.T := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : Neg r 7 3) :
    r.M - r.T + r.n < r.X - (r.T + r.T + -1) := by
  normalize_fact b0 0

private theorem fact50 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + r.M) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) < r.Y - (-1 + r.M) + (r.d - r.n) ∨ 0 < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 5

private theorem fact52 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y - (-1 + r.M) + (r.d - r.n)) < 1 ∨ r.S + r.T < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact53 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < r.M + 2 * (r.S + r.T) ∨ r.X + r.S + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact54 {r : Register} (b0 : Pos r 0) :
    1 < r.M + 2 * (r.S + r.T) - (r.Y + (r.d - r.n)) ∨ r.X + r.S + r.d + 1 ≤ r.M + (r.S + r.T) := by
  normalize_fact b0 1 6

private theorem fact55 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact56 {r : Register} (b0 : Pos r 0) :
    r.X + r.S < 3 + (r.M + (r.S + r.T)) + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact57 {r : Register} (b0 : Pos r 0) :
    r.X + r.S < 2 + (r.M + (r.S + r.T)) + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact58 {r : Register} (b0 : Neg r 2 2) :
    r.X ≤ 4 + (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact60 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.S + r.T < r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 6

private theorem fact61 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T) < r.X + r.S + r.d + 1 := by
  normalize_fact b0 7

private theorem fact64 {r : Register} (b0 : Neg r 2 2) :
    r.X < r.M + r.T ∨ 1 + r.Y < r.M := by
  normalize_fact b0 5

private theorem fact65 {r : Register} (b0 : Hyp r) :
    0 < r.X + r.S ∨ r.X + r.S < 0 ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 3 2 0 0 0

private theorem fact66 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S < 0 ∨ r.Y < r.M := by
  normalize_fact b0 5

private theorem fact67 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S < 1 ∨ 2 * (r.S + r.T) < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact68 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact69 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T ≤ 4 + (r.X + r.S + -r.n) := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact71 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (-2 + 2 * r.T) + (r.d - r.n) - r.M) < 1 ∨ r.d + (r.M - r.T) < r.T + r.T + -1 - r.X := by
  normalize_fact b0 6

private theorem fact72 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (-2 + r.M + 1) + 2 * r.n < 1 ∨ r.M - r.T < r.X - r.T + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact73 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - (-2 + r.M + 1) + (r.d - r.n) - r.M) := by
  normalize_fact b0 0

private theorem fact74 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - r.M + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact75 {r : Register} (b0 : Neg r 8 2) :
    r.X < r.T := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Neg r 8 3) :
    r.M - r.T + r.n < r.X - r.T := by
  normalize_fact b0 0

private theorem fact77 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact78 {r : Register} (b0 : Neg r 4 2) :
    r.X < r.M + -1 + (r.T + r.T) - r.M := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 0 < r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 5

private theorem fact80 {r : Register} (b0 : Pos r 0) :
    -4 < r.X + r.S ∨ 4 * (r.M + 2 * (r.S + r.T)) ≤ r.Y := by
  normalize_fact b0 2 1

private theorem fact81 {r : Register} (b0 : Hyp r) :
    2 * (r.S + r.T) < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.Y - (-1 + r.M) + (r.d - r.n) < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ -r.M ∨ 0 ≤ r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact gap b0 2 1 0 (-1) 0

private theorem fact82 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M + (r.d - r.n)) < 1 ∨ r.S + r.T < r.X + r.S + r.d + 1 := by
  normalize_fact b0 6

private theorem fact83 {r : Register} (b0 : Pos r 0) :
    r.Y + (r.d - r.n) < 4 + (r.M + 2 * (r.S + r.T)) ∨ r.X + r.S + r.d + 1 ≤ -(4 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 1

private theorem fact84 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M := by
  normalize_fact b0 0

private theorem fact85 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) < 1 ∨ 2 * (r.S + r.T) < -1 + r.M - r.Y := by
  normalize_fact b0 6

private theorem fact86 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S < r.Y - (-2 + 2 * r.T) + (r.d - r.n) - r.M ∨ r.d < r.T + r.T + -1 - r.X := by
  normalize_fact b0 5

private theorem fact87 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact88 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + 2 * r.n < -1 ∨ -r.T < r.n + r.d + (-r.S + -r.X) + r.S := by
  normalize_fact b0 4

private theorem fact89 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) + r.M + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact90 {r : Register} (b0 : Pos r 9) :
    0 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact91 {r : Register} (b0 : Pos r 9) :
    r.T < 1 + r.X ∨ r.M - 1 - r.Y + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact92 {r : Register} (b0 : Pos r 9) :
    r.X ≤ r.M + (r.S + r.T) + 4 + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact93 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 4 + (r.M + (r.S + r.T)) + r.n ∨ r.Y - (r.M - 1) + (r.d + r.n) + 1 ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 1

private theorem fact94 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 3 + (r.M + (r.S + r.T)) + r.n ∨ r.Y - (r.M - 1) + (r.d + r.n) + 1 ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact95 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M + (r.d - r.n)) < 3 ∨ 3 * (r.S + r.T) < r.X + r.S + r.d + 1 := by
  normalize_fact b0 8

private theorem fact96 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact97 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < r.M + (r.S + r.T) + r.n ∨ r.Y - (r.M - 1) + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact98 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) + (r.d - r.n) < r.M + 2 * (r.S + r.T) ∨ r.X - r.T + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact99 {r : Register} (b0 : Pos r 9) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact100 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (-2 + r.M + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact102 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact103 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X) := by
  normalize_fact b0 5

private theorem fact104 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n < 1 ∨ r.T < r.n + r.d + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X) := by
  normalize_fact b0 6

private theorem fact105 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S < r.Y - (-2 + r.M + 1) + (r.d - r.n) - r.M ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact106 {r : Register} (b0 : Pos r 9) :
    r.T < 2 + r.X ∨ 2 * (r.M + 2 * (r.S + r.T)) + (r.M - 1) ≤ r.Y := by
  normalize_fact b0 2 3

private theorem fact107 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) < r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d ≤ 0 ∨ r.M ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d := by
  normalize_fact gap b0 4 1 0 0 0

private theorem fact108 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n)) < 1 ∨ r.T < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact109 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n)) < 2 ∨ 2 * r.T < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact110 {r : Register} (b0 : Hyp r) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y ≤ 2 * r.S + (-2 + r.M + 1) ∨ 2 * r.S + r.M ≤ r.Y - (-2 + r.M + 1) := by
  normalize_fact gap b0 8 2 0 0 2

private theorem fact111 {r : Register} (b0 : Neg r 6 2) :
    r.X < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M ∨ r.Y < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M := by
  normalize_fact b0 5

private theorem fact112 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) < 1 ∨ 2 * r.T < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y := by
  normalize_fact b0 6

private theorem fact113 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact114 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact115 {r : Register} (b0 : Pos r 9) :
    1 < r.M + 2 * (r.S + r.T) - (r.Y - (r.M - 1) + (r.d - r.n)) ∨ r.X - r.T + r.d + 1 ≤ r.M + (r.S + r.T) := by
  normalize_fact b0 1 6

private theorem fact116 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S ≤ 4 := by
  normalize_fact b0 0

private theorem fact117 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + 2 * r.n < 1 ∨ r.S + r.T < r.n + r.d + (r.M + r.T - r.X) := by
  normalize_fact b0 6

private theorem fact118 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y - (-1 + r.M) + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact119 {r : Register} (b0 : Hyp r) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M < r.S ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d + r.n) := by
  normalize_fact gap b0 4 3 0 0 0

private theorem fact120 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (r.M + r.T) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (-1 + r.M) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact121 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (r.M + r.T) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (-1 + r.M) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact122 {r : Register} (b0 : Hyp r) :
    0 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.Y - (-2 + r.M + 1) + 2 * r.n < 0 ∨ r.X - r.T + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X - r.T + (-r.d + -r.n) := by
  normalize_fact gap b0 8 0 0 0 0

private theorem fact123 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M + r.T - r.X) := by
  normalize_fact b0 5

private theorem fact124 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 2 + (r.M + (r.S + r.T)) + r.n ∨ r.Y - (r.M - 1) + (r.d + r.n) + 1 ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact125 {r : Register} (b0 : Pos r 9) :
    r.X - r.T < 1 + (r.M + (r.S + r.T)) + r.n ∨ r.Y - (r.M - 1) + (r.d + r.n) + 1 + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact126 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact127 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact128 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact129 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + (r.d - r.n)) < 1 ∨ r.M + (r.S + r.T) < r.X + r.S + r.d + 1 := by
  normalize_fact b0 6

private theorem fact130 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M + (r.d - r.n) < 2 * (r.S + r.T) ∨ r.X + r.S + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact131 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact132 {r : Register} (b0 : Pos r 1) :
    1 < r.S + r.T - (r.X + r.S + -r.n) ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 3 6

private theorem fact133 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S ≤ 4 := by
  normalize_fact b0 0

private theorem fact134 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S < 0 ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact135 {r : Register} (b0 : Pos r 1) :
    0 < r.Y - r.M + 2 * r.n ∨ r.n + r.d + (-r.S + -r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact136 {r : Register} (b0 : Pos r 1) :
    -1 < r.X + r.S ∨ 2 * (r.S + r.T) + r.M ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact137 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) ≤ 4 + (r.X + r.S + -r.n) := by
  normalize_fact b0 0

private theorem fact138 {r : Register} (b0 : Pos r 1) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact139 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact140 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M - 1) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.T - r.X) := by
  normalize_fact b0 5

private theorem fact141 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.M + r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact142 {r : Register} (b0 : Pos r 2) :
    r.M + r.T < 1 + r.X ∨ 2 * (r.S + r.T) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact143 {r : Register} (b0 : Pos r 2) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M + r.T) := by
  normalize_fact b0 3 0

private theorem fact144 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact145 {r : Register} (b0 : Pos r 2) :
    r.Y - (-1 + r.M) + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact146 {r : Register} (b0 : Neg r 9 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact147 {r : Register} (b0 : Pos r 2) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact148 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact149 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) - (r.X - r.T + -r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y - (r.M - 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact150 {r : Register} (b0 : Pos r 2) :
    1 < 2 * (r.S + r.T) - (r.Y - (-1 + r.M) + (r.d - r.n)) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ r.S + r.T := by
  normalize_fact b0 1 6

private theorem fact151 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) < r.S + r.T + r.n ∨ r.Y - (-1 + r.M) + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact152 {r : Register} (b0 : Hyp r) :
    0 < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < 0 ∨ r.X + r.S + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X + r.S + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 (-1) 0

private theorem fact153 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 5

private theorem fact154 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 2 * r.n < 1 ∨ r.M + (r.S + r.T) < r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 6

private theorem fact155 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact156 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X + r.S := by
  normalize_fact b0 2 0

private theorem fact157 {r : Register} (b0 : Pos r 3) :
    r.X + r.S ≤ r.S + r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact158 {r : Register} (b0 : Pos r 3) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact159 {r : Register} (b0 : Hyp r) :
    0 < r.X + r.S ∨ r.X + r.S < 0 ∨ r.Y ≤ -r.M ∨ 0 ≤ r.Y := by
  normalize_fact gap b0 3 2 0 (-1) 0

private theorem fact160 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S < 1 ∨ r.M + 2 * (r.S + r.T) < -r.Y := by
  normalize_fact b0 6

private theorem fact161 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact162 {r : Register} (b0 : Pos r 4) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact163 {r : Register} (b0 : Pos r 4) :
    r.X ≤ r.S + r.M + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact164 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) < r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d ≤ r.S + r.M ∨ r.S + 2 * r.M ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d := by
  normalize_fact gap b0 4 1 0 1 1

private theorem fact165 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) - (r.Y - (r.M - 1) + (r.d - r.n)) < 1 ∨ r.M + (r.S + r.T) < r.X - r.T + r.d + 1 := by
  normalize_fact b0 6

private theorem fact166 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) - (r.Y - (r.M - 1) + (r.d - r.n)) < 2 ∨ 2 * (r.M + (r.S + r.T)) < r.X - r.T + r.d + 1 := by
  normalize_fact b0 7

private theorem fact167 {r : Register} (b0 : Pos r 4) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact168 {r : Register} (b0 : Hyp r) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.M < r.S ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d + r.n) ≤ r.M ∨ 2 * r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d + r.n) := by
  normalize_fact gap b0 4 3 0 1 0

private theorem fact169 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + (r.d - r.n)) < 2 ∨ 2 * (r.M + (r.S + r.T)) < r.X + r.S + r.d + 1 := by
  normalize_fact b0 7

private theorem fact170 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) - (r.X - r.T + -r.n) < 2 ∨ 2 * (r.M + 2 * (r.S + r.T)) < r.Y - (r.M - 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact171 {r : Register} (b0 : Pos r 5) :
    -1 < r.Y + 2 * r.n ∨ r.n + r.d + (r.M - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact172 {r : Register} (b0 : Pos r 5) :
    r.M < 1 + r.X ∨ 2 * r.T ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact173 {r : Register} (b0 : Pos r 5) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact174 {r : Register} (b0 : Pos r 5) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact175 {r : Register} (b0 : Pos r 5) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact176 {r : Register} (b0 : Pos r 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact177 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) - (r.X + r.S + -r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact178 {r : Register} (b0 : Pos r 5) :
    1 < 2 * r.T - (r.Y + (r.d - r.n)) ∨ r.X - r.M + r.d + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact179 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact180 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact181 {r : Register} (b0 : Pos r 6) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact182 {r : Register} (b0 : Pos r 6) :
    r.M + -1 + (r.T + r.T) - r.T + 1 - r.M < 1 + r.X ∨ 2 * r.T + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact183 {r : Register} (b0 : Pos r 6) :
    1 < r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact184 {r : Register} (b0 : Neg r 9 2) :
    r.X < r.T ∨ r.Y < r.M - 1 := by
  normalize_fact b0 5

private theorem fact185 {r : Register} (b0 : Pos r 6) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n ∨ r.n + r.d + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact186 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) < 2 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact187 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact188 {r : Register} (b0 : Pos r 6) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact189 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact190 {r : Register} (b0 : Pos r 7) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact191 {r : Register} (b0 : Pos r 7) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact192 {r : Register} (b0 : Pos r 7) :
    0 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact193 {r : Register} (b0 : Pos r 7) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 2 * r.S + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact194 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact195 {r : Register} (b0 : Pos r 8) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact196 {r : Register} (b0 : Pos r 8) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact197 {r : Register} (b0 : Pos r 8) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ 2 * r.S + 4 + r.M := by
  normalize_fact b0 1 0

private theorem cell0 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 n30; have f7 := fact7 p; have f8 := fact8 p
  have f9 := fact9 h; have f10 := fact10 h; have f11 := fact11 h; have f12 := fact12 h
  have f13 := fact13 h; have f14 := fact14 h; have f15 := fact15 h; have f16 := fact16 h
  have f17 := fact17 h; have f18 := fact18 h; have f19 := fact19 h; have f20 := fact20 h
  have f21 := fact21 h; have f22 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact12 h; have f9 := fact23 n20; have f10 := fact24 n20; have f11 := fact25 n31
  have f12 := fact26 p; have f13 := fact27 p; have f14 := fact28 p; have f15 := fact8 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact23 n20
  have f8 := fact29 n32; have f9 := fact30 p; have f10 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact31 h; have f9 := fact32 n33; have f10 := fact33 n50; have f11 := fact34 n50
  have f12 := fact7 p; have f13 := fact8 p; have f14 := fact35 p; have f15 := fact9 h
  have f16 := fact10 h; have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h
  have f20 := fact14 h; have f21 := fact15 h; have f22 := fact16 h; have f23 := fact17 h
  have f24 := fact18 h; have f25 := fact21 h; have f26 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n51 : Neg r 5 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact32 n33
  have f8 := fact36 n51; have f9 := fact37 n51; have f10 := fact38 n51; have f11 := fact39 n70
  have f12 := fact26 p; have f13 := fact40 p; have f14 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact32 n33
  have f8 := fact41 n52; have f9 := fact42 n52; have f10 := fact7 p; have f11 := fact8 p
  have f12 := fact9 h; have f13 := fact10 h; have f14 := fact11 h; have f15 := fact12 h
  have f16 := fact13 h; have f17 := fact14 h; have f18 := fact15 h; have f19 := fact16 h
  have f20 := fact17 h; have f21 := fact18 h; have f22 := fact19 h; have f23 := fact21 h
  have f24 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n53 : Neg r 5 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact43 h
  have f8 := fact23 n20; have f9 := fact44 n53; have f10 := fact45 n53; have f11 := fact39 n70
  have f12 := fact7 p; have f13 := fact8 p; have f14 := fact35 p; have f15 := fact9 h
  have f16 := fact10 h; have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h
  have f20 := fact14 h; have f21 := fact15 h; have f22 := fact16 h; have f23 := fact17 h
  have f24 := fact18 h; have f25 := fact19 h; have f26 := fact21 h; have f27 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact12 h
  have f8 := fact23 n20; have f9 := fact46 n71; have f10 := fact47 p; have f11 := fact9 h
  have f12 := fact10 h; have f13 := fact11 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact21 h; have f22 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact32 n33; have f6 := fact48 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact49 n73; have f7 := fact7 p; have f8 := fact8 p
  have f9 := fact35 p; have f10 := fact9 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h; have f16 := fact15 h
  have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h; have f20 := fact19 h
  have f21 := fact20 h; have f22 := fact21 h; have f23 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact12 h; have f9 := fact22 h; have f10 := fact50 n21; have f11 := fact51 n21
  have f12 := fact52 n21; have f13 := fact47 p; have f14 := fact53 p; have f15 := fact54 p
  have f16 := fact55 p; have f17 := fact28 p; have f18 := fact56 p; have f19 := fact57 p
  have f20 := fact40 p; have f21 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact58 n22; have f7 := fact6 n30; have f8 := fact7 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact19 h; have f6 := fact12 h; have f7 := fact59 n10
  have f8 := fact60 n10; have f9 := fact25 n31; have f10 := fact61 n40; have f11 := fact28 p
  have f12 := fact57 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact19 h; have f6 := fact12 h; have f7 := fact62 n11
  have f8 := fact63 n11; have f9 := fact64 n22; have f10 := fact25 n31; have f11 := fact61 n40
  have f12 := fact28 p; have f13 := fact57 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact19 h; have f6 := fact12 h; have f7 := fact65 h
  have f8 := fact66 n12; have f9 := fact67 n12; have f10 := fact58 n22; have f11 := fact25 n31
  have f12 := fact61 n40; have f13 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact25 n31; have f7 := fact68 n70
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact19 h; have f6 := fact12 h; have f7 := fact69 n13
  have f8 := fact70 n13; have f9 := fact58 n22; have f10 := fact25 n31; have f11 := fact61 n40
  have f12 := fact71 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact25 n31; have f6 := fact48 n72; have f7 := fact72 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact61 n40; have f7 := fact73 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n82 : Neg r 8 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact69 n13; have f5 := fact74 n13; have f6 := fact70 n13; have f7 := fact25 n31
  have f8 := fact61 n40; have f9 := fact75 n82; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact48 n72; have f6 := fact76 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact22 h; have f7 := fact69 n13; have f8 := fact58 n22
  have f9 := fact25 n31; have f10 := fact61 n40; have f11 := fact49 n73; have f12 := fact57 p
  have f13 := fact40 p; have f14 := fact35 p; have f15 := fact9 h; have f16 := fact10 h
  have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h; have f20 := fact14 h
  have f21 := fact15 h; have f22 := fact16 h; have f23 := fact17 h; have f24 := fact18 h
  have f25 := fact19 h; have f26 := fact20 h; have f27 := fact21 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact77 n41
  have f8 := fact26 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact25 n31; have f6 := fact78 n42; have f7 := fact72 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact73 n81; have f7 := fact26 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact9 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact12 h; have f9 := fact11 h; have f10 := fact59 n10; have f11 := fact79 n10
  have f12 := fact60 n10; have f13 := fact25 n31; have f14 := fact78 n42; have f15 := fact75 n82
  have f16 := fact55 p; have f17 := fact80 p; have f18 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact12 h; have f8 := fact81 h
  have f9 := fact82 n11; have f10 := fact63 n11; have f11 := fact25 n31; have f12 := fact78 n42
  have f13 := fact75 n82; have f14 := fact47 p; have f15 := fact26 p; have f16 := fact53 p
  have f17 := fact55 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact12 h; have f9 := fact65 h; have f10 := fact66 n12; have f11 := fact67 n12
  have f12 := fact25 n31; have f13 := fact78 n42; have f14 := fact47 p; have f15 := fact53 p
  have f16 := fact55 p; have f17 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact12 h; have f8 := fact11 h
  have f9 := fact69 n13; have f10 := fact74 n13; have f11 := fact70 n13; have f12 := fact78 n42
  have f13 := fact75 n82; have f14 := fact83 p; have f15 := fact53 p; have f16 := fact55 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact78 n42; have f6 := fact76 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact12 h
  have f8 := fact22 h; have f9 := fact58 n22; have f10 := fact84 n43; have f11 := fact55 p
  have f12 := fact9 h; have f13 := fact10 h; have f14 := fact11 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact15 h; have f18 := fact16 h; have f19 := fact17 h
  have f20 := fact18 h; have f21 := fact19 h; have f22 := fact21 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact29 n32
  have f8 := fact53 p; have f9 := fact55 p; have f10 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact12 h; have f9 := fact11 h; have f10 := fact31 h; have f11 := fact58 n22
  have f12 := fact85 n22; have f13 := fact32 n33; have f14 := fact33 n50; have f15 := fact34 n50
  have f16 := fact7 p; have f17 := fact8 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact12 h
  have f8 := fact85 n22; have f9 := fact32 n33; have f10 := fact61 n40; have f11 := fact36 n51
  have f12 := fact37 n51; have f13 := fact38 n51; have f14 := fact39 n70; have f15 := fact47 p
  have f16 := fact57 p; have f17 := fact40 p; have f18 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n53 : Neg r 5 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact12 h; have f7 := fact11 h; have f8 := fact58 n22
  have f9 := fact85 n22; have f10 := fact32 n33; have f11 := fact44 n53; have f12 := fact45 n53
  have f13 := fact39 n70; have f14 := fact7 p; have f15 := fact8 p; have f16 := fact35 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact32 n33; have f6 := fact61 n40; have f7 := fact86 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact58 n22; have f7 := fact49 n73; have f8 := fact7 p
  have f9 := fact35 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact58 n22; have f7 := fact32 n33; have f8 := fact77 n41
  have f9 := fact26 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact32 n33; have f6 := fact78 n42; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n43 : Neg r 4 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact14 h; have f3 := fact12 h
  have f4 := fact11 h; have f5 := fact58 n22; have f6 := fact32 n33; have f7 := fact84 n43
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact12 h
  have f8 := fact87 n23; have f9 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact21 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact20 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact12 h; have f10 := fact59 n10; have f11 := fact88 n10
  have f12 := fact79 n10; have f13 := fact89 p; have f14 := fact90 p; have f15 := fact91 p
  have f16 := fact92 p; have f17 := fact93 p; have f18 := fact94 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact12 h
  have f8 := fact62 n11; have f9 := fact95 n11; have f10 := fact61 n40; have f11 := fact96 p
  have f12 := fact91 p; have f13 := fact93 p; have f14 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact77 n41; have f7 := fact98 p; have f8 := fact99 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n80 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact12 h
  have f8 := fact62 n11; have f9 := fact100 n80; have f10 := fact101 p; have f11 := fact9 h
  have f12 := fact10 h; have f13 := fact11 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact21 h; have f22 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact21 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact20 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact78 n42; have f9 := fact102 n60; have f10 := fact103 n60; have f11 := fact104 n60
  have f12 := fact105 n81; have f13 := fact96 p; have f14 := fact106 p; have f15 := fact91 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact107 h; have f9 := fact78 n42; have f10 := fact108 n61; have f11 := fact109 n61
  have f12 := fact98 p; have f13 := fact99 p; have f14 := fact91 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact110 h
  have f8 := fact62 n11; have f9 := fact111 n62; have f10 := fact112 n62; have f11 := fact105 n81
  have f12 := fact98 p; have f13 := fact99 p; have f14 := fact91 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact78 n42
  have f8 := fact113 n63; have f9 := fact114 n63; have f10 := fact98 p; have f11 := fact99 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n82 : Neg r 8 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact75 n82; have f7 := fact98 p; have f8 := fact99 p
  have f9 := fact91 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact62 n11
  have f8 := fact84 n43; have f9 := fact115 p; have f10 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact12 h
  have f8 := fact116 n12; have f9 := fact99 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact6 n30
  have f8 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact19 h; have f6 := fact12 h; have f7 := fact74 n13
  have f8 := fact23 n20; have f9 := fact117 n20; have f10 := fact25 n31; have f11 := fact61 n40
  have f12 := fact91 p; have f13 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact19 h; have f6 := fact12 h; have f7 := fact50 n21
  have f8 := fact52 n21; have f9 := fact118 n21; have f10 := fact25 n31; have f11 := fact61 n40
  have f12 := fact97 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact19 h; have f6 := fact12 h; have f7 := fact69 n13
  have f8 := fact70 n13; have f9 := fact25 n31; have f10 := fact61 n40; have f11 := fact71 n71
  have f12 := fact92 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact22 h; have f7 := fact69 n13; have f8 := fact58 n22
  have f9 := fact25 n31; have f10 := fact61 n40; have f11 := fact75 n82; have f12 := fact106 p
  have f13 := fact91 p; have f14 := fact9 h; have f15 := fact10 h; have f16 := fact11 h
  have f17 := fact12 h; have f18 := fact13 h; have f19 := fact14 h; have f20 := fact15 h
  have f21 := fact16 h; have f22 := fact17 h; have f23 := fact18 h; have f24 := fact19 h
  have f25 := fact20 h; have f26 := fact21 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n73 : Neg r 7 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact58 n22; have f6 := fact64 n22; have f7 := fact85 n22; have f8 := fact25 n31
  have f9 := fact61 n40; have f10 := fact49 n73; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact12 h
  have f8 := fact22 h; have f9 := fact119 h; have f10 := fact69 n13; have f11 := fact120 n23
  have f12 := fact121 n23; have f13 := fact25 n31; have f14 := fact61 n40; have f15 := fact101 p
  have f16 := fact93 p; have f17 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact12 h
  have f8 := fact70 n13; have f9 := fact25 n31; have f10 := fact78 n42; have f11 := fact102 n60
  have f12 := fact103 n60; have f13 := fact104 n60; have f14 := fact105 n81; have f15 := fact101 p
  have f16 := fact106 p; have f17 := fact91 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact12 h; have f9 := fact11 h; have f10 := fact107 h; have f11 := fact69 n13
  have f12 := fact70 n13; have f13 := fact78 n42; have f14 := fact108 n61; have f15 := fact109 n61
  have f16 := fact98 p; have f17 := fact99 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact12 h; have f7 := fact11 h; have f8 := fact69 n13
  have f9 := fact70 n13; have f10 := fact78 n42; have f11 := fact111 n62; have f12 := fact112 n62
  have f13 := fact105 n81; have f14 := fact98 p; have f15 := fact99 p; have f16 := fact91 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact25 n31; have f5 := fact84 n43; have f6 := fact97 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact12 h
  have f8 := fact69 n13; have f9 := fact29 n32; have f10 := fact92 p; have f11 := fact9 h
  have f12 := fact10 h; have f13 := fact11 h; have f14 := fact13 h; have f15 := fact14 h
  have f16 := fact15 h; have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h
  have f20 := fact19 h; have f21 := fact21 h; have f22 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n70 : Neg r 7 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact68 n70; have f7 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact12 h; have f8 := fact122 h
  have f9 := fact123 n20; have f10 := fact117 n20; have f11 := fact32 n33; have f12 := fact61 n40
  have f13 := fact49 n73; have f14 := fact96 p; have f15 := fact89 p; have f16 := fact101 p
  have f17 := fact92 p; have f18 := fact9 h; have f19 := fact10 h; have f20 := fact11 h
  have f21 := fact13 h; have f22 := fact14 h; have f23 := fact15 h; have f24 := fact16 h
  have f25 := fact17 h; have f26 := fact18 h; have f27 := fact20 h; have f28 := fact21 h
  have f29 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact21 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact20 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact12 h; have f10 := fact50 n21; have f11 := fact52 n21
  have f12 := fact118 n21; have f13 := fact32 n33; have f14 := fact61 n40; have f15 := fact49 n73
  have f16 := fact92 p; have f17 := fact93 p; have f18 := fact94 p; have f19 := fact124 p
  have f20 := fact125 p; have f21 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact12 h; have f7 := fact11 h; have f8 := fact58 n22
  have f9 := fact64 n22; have f10 := fact85 n22; have f11 := fact32 n33; have f12 := fact49 n73
  have f13 := fact89 p; have f14 := fact92 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact21 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact20 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact12 h; have f10 := fact119 h; have f11 := fact120 n23
  have f12 := fact121 n23; have f13 := fact32 n33; have f14 := fact61 n40; have f15 := fact89 p
  have f16 := fact101 p; have f17 := fact92 p; have f18 := fact93 p; have f19 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact84 n43; have f7 := fact89 p; have f8 := fact92 p
  have f9 := fact97 p; have f10 := fact9 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 h; have f14 := fact13 h; have f15 := fact14 h; have f16 := fact15 h
  have f17 := fact16 h; have f18 := fact17 h; have f19 := fact18 h; have f20 := fact19 h
  have f21 := fact20 h; have f22 := fact21 h; have f23 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact126 n00
  have f8 := fact127 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact128 n01; have f9 := fact129 n01; have f10 := fact130 p; have f11 := fact131 p
  have f12 := fact132 p; have f13 := fact9 h; have f14 := fact10 h; have f15 := fact11 h
  have f16 := fact12 h; have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h
  have f20 := fact16 h; have f21 := fact17 h; have f22 := fact18 h; have f23 := fact21 h
  have f24 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact20 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact133 n02; have f10 := fact134 n02; have f11 := fact135 p
  have f12 := fact130 p; have f13 := fact131 p; have f14 := fact136 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact137 n03
  have f8 := fact138 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact21 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact20 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact12 h; have f10 := fact139 n90; have f11 := fact140 n90
  have f12 := fact141 p; have f13 := fact142 p; have f14 := fact143 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact144 n91
  have f8 := fact145 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact146 n92
  have f8 := fact147 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact20 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact148 n93; have f10 := fact149 n93; have f11 := fact141 p
  have f12 := fact150 p; have f13 := fact143 p; have f14 := fact151 p; have f15 := fact9 h
  have f16 := fact10 h; have f17 := fact11 h; have f18 := fact12 h; have f19 := fact13 h
  have f20 := fact14 h; have f21 := fact15 h; have f22 := fact16 h; have f23 := fact17 h
  have f24 := fact21 h; have f25 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact2 h; have f1 := fact20 h; have f2 := fact5 h; have f3 := fact19 h
  have f4 := fact152 h; have f5 := fact153 n00; have f6 := fact154 n00; have f7 := fact155 p
  have f8 := fact156 p; have f9 := fact157 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact128 n01
  have f8 := fact158 p; have f9 := fact156 p; have f10 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact2 h; have f1 := fact20 h; have f2 := fact5 h; have f3 := fact19 h
  have f4 := fact12 h; have f5 := fact152 h; have f6 := fact159 h; have f7 := fact134 n02
  have f8 := fact160 n02; have f9 := fact155 p; have f10 := fact156 p; have f11 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact137 n03; have f7 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact126 n00
  have f8 := fact161 p; have f9 := fact162 p; have f10 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact128 n01
  have f8 := fact139 n90; have f9 := fact162 p; have f10 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact2 h; have f1 := fact20 h; have f2 := fact5 h; have f3 := fact19 h
  have f4 := fact164 h; have f5 := fact165 n91; have f6 := fact166 n91; have f7 := fact167 p
  have f8 := fact162 p; have f9 := fact163 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact146 n92; have f7 := fact162 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact2 h; have f1 := fact20 h; have f2 := fact5 h; have f3 := fact19 h
  have f4 := fact12 h; have f5 := fact22 h; have f6 := fact168 h; have f7 := fact169 n01
  have f8 := fact149 n93; have f9 := fact170 n93; have f10 := fact161 p; have f11 := fact167 p
  have f12 := fact163 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact133 n02
  have f8 := fact162 p; have f9 := fact163 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact139 n90
  have f8 := fact161 p; have f9 := fact162 p; have f10 := fact163 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact20 h; have f3 := fact5 h
  have f4 := fact19 h; have f5 := fact164 h; have f6 := fact168 h; have f7 := fact137 n03
  have f8 := fact149 n93; have f9 := fact170 n93; have f10 := fact167 p; have f11 := fact162 p
  have f12 := fact163 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact21 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact20 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact12 h; have f10 := fact126 n00; have f11 := fact153 n00
  have f12 := fact171 p; have f13 := fact172 p; have f14 := fact173 p; have f15 := fact174 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact12 h; have f1 := fact11 h; have f2 := fact128 n01; have f3 := fact175 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact12 h; have f1 := fact11 h; have f2 := fact133 n02; have f3 := fact176 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact12 h; have f9 := fact137 n03; have f10 := fact177 n03; have f11 := fact171 p
  have f12 := fact178 p; have f13 := fact173 p; have f14 := fact174 p; have f15 := fact9 h
  have f16 := fact10 h; have f17 := fact11 h; have f18 := fact13 h; have f19 := fact14 h
  have f20 := fact15 h; have f21 := fact16 h; have f22 := fact17 h; have f23 := fact20 h
  have f24 := fact21 h; have f25 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact12 h; have f1 := fact11 h; have f2 := fact139 n90; have f3 := fact179 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact12 h; have f8 := fact144 n91
  have f9 := fact165 n91; have f10 := fact180 p; have f11 := fact181 p; have f12 := fact182 p
  have f13 := fact183 p; have f14 := fact9 h; have f15 := fact10 h; have f16 := fact11 h
  have f17 := fact13 h; have f18 := fact14 h; have f19 := fact15 h; have f20 := fact16 h
  have f21 := fact17 h; have f22 := fact18 h; have f23 := fact20 h; have f24 := fact21 h
  have f25 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact21 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact20 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact19 h; have f10 := fact12 h; have f11 := fact146 n92
  have f12 := fact184 n92; have f13 := fact185 p; have f14 := fact186 p; have f15 := fact187 p
  have f16 := fact180 p; have f17 := fact181 p; have f18 := fact182 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact12 h; have f1 := fact11 h; have f2 := fact148 n93; have f3 := fact188 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact126 n00; have f7 := fact189 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n90 : Neg r 9 0) (p : Pos r 7) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact128 n01
  have f8 := fact139 n90; have f9 := fact190 p; have f10 := fact191 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact133 n02
  have f8 := fact190 p; have f9 := fact191 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (n90 : Neg r 9 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact12 h; have f9 := fact22 h; have f10 := fact137 n03; have f11 := fact177 n03
  have f12 := fact140 n90; have f13 := fact192 p; have f14 := fact193 p; have f15 := fact190 p
  have f16 := fact191 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact144 n91
  have f8 := fact193 p; have f9 := fact190 p; have f10 := fact191 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact146 n92; have f7 := fact190 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell104 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 7) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact148 n93
  have f8 := fact190 p; have f9 := fact191 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell105 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact126 n00
  have f8 := fact194 p; have f9 := fact195 p; have f10 := fact196 p; have f11 := fact9 h
  have f12 := fact10 h; have f13 := fact11 h; have f14 := fact12 h; have f15 := fact13 h
  have f16 := fact14 h; have f17 := fact15 h; have f18 := fact16 h; have f19 := fact17 h
  have f20 := fact18 h; have f21 := fact19 h; have f22 := fact21 h; have f23 := fact22 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell106 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n90 : Neg r 9 0) (p : Pos r 8) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact128 n01
  have f8 := fact139 n90; have f9 := fact195 p; have f10 := fact196 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell107 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 8) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact144 n91; have f7 := fact197 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell108 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (n92 : Neg r 9 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact12 h
  have f8 := fact22 h; have f9 := fact129 n01; have f10 := fact184 n92; have f11 := fact194 p
  have f12 := fact195 p; have f13 := fact196 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell109 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 8) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact148 n93
  have f8 := fact195 p; have f9 := fact196 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell110 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact12 h; have f7 := fact133 n02
  have f8 := fact195 p; have f9 := fact196 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell111 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact20 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact137 n03; have f7 := fact196 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n70 : Neg r 7 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell3 h n33 n50 p
  · exact cell4 h n33 n51 n70 p
  · exact cell5 h n33 n52 p
  · exact cell6 h n20 n53 n70 p

private theorem cover1 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover0 h n20 n33 n70 o5 p
  · exact cell7 h n20 n71 p
  · exact cell8 h n33 n72
  · exact cell9 h n73 p

private theorem cover2 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell0 h n30 p
  · exact cell1 h n20 n31 p
  · exact cell2 h n20 n32 p
  · exact cover1 h n20 n33 o5 o7 p

private theorem cover3 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell17 h n31 n72 n80
  · exact cell18 h n40 n81
  · exact cell19 h n13 n31 n40 n82
  · exact cell20 h n72 n83

private theorem cover4 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell15 h n31 n70
  · exact cell16 h n13 n22 n31 n40 n71
  · exact cover3 h n13 n31 n40 n72 o8
  · exact cell21 h n13 n22 n31 n40 n73 p

private theorem cover5 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (o1 : Outside r 1) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell12 h n10 n31 n40 p
  · exact cell13 h n11 n22 n31 n40 p
  · exact cell14 h n12 n22 n31 n40 p
  · exact cover4 h n13 n22 n31 n40 o7 o8 p

private theorem cover6 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n82 : Neg r 8 2) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell25 h n10 n31 n42 n82 p
  · exact cell26 h n11 n31 n42 n82 p
  · exact cell27 h n12 n31 n42 p
  · exact cell28 h n13 n42 n82 p

private theorem cover7 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (o1 : Outside r 1) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell23 h n31 n42 n80
  · exact cell24 h n81 p
  · exact cover6 h n31 n42 n82 o1 p
  · exact cell29 h n42 n83

private theorem cover8 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (o1 : Outside r 1) (o4 : Outside r 4) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover5 h n22 n31 n40 o1 o7 o8 p
  · exact cell22 h n41 p
  · exact cover7 h n31 n42 o1 o8 p
  · exact cell30 h n22 n43 p

private theorem cover9 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell32 h n22 n33 n50 p
  · exact cell33 h n22 n33 n40 n51 n70 p
  · exact cell5 h n33 n52 p
  · exact cell34 h n22 n33 n53 n70 p

private theorem cover10 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover9 h n22 n33 n40 n70 o5 p
  · exact cell35 h n33 n40 n71
  · exact cell8 h n33 n72
  · exact cell36 h n22 n73 p

private theorem cover11 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover10 h n22 n33 n40 o5 o7 p
  · exact cell37 h n22 n33 n41 p
  · exact cell38 h n33 n42
  · exact cell39 h n22 n33 n43

private theorem cover12 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell11 h n22 n30 p
  · exact cover8 h n22 n31 o1 o4 o7 o8 p
  · exact cell31 h n32 p
  · exact cover11 h n22 n33 o4 o5 o7 p

private theorem cover13 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover2 h n20 o3 o5 o7 p
  · exact cell10 h n21 p
  · exact cover12 h n22 o1 o3 o4 o5 o7 o8 p
  · exact cell40 h n23 p

private theorem cover14 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell45 h n42 n60 n81 p
  · exact cell46 h n42 n61 p
  · exact cell47 h n11 n62 n81 p
  · exact cell48 h n42 n63 p

private theorem cover15 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell44 h n11 n80 p
  · exact cover14 h n11 n42 n81 o6 p
  · exact cell49 h n82 p
  · exact cell29 h n42 n83

private theorem cover16 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell42 h n11 n40 p
  · exact cell43 h n41 p
  · exact cover15 h n11 n42 o6 o8 p
  · exact cell50 h n11 n43 p

private theorem cover17 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell17 h n31 n72 n80
  · exact cell18 h n40 n81
  · exact cell56 h n13 n22 n31 n40 n82 p
  · exact cell20 h n72 n83

private theorem cover18 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell15 h n31 n70
  · exact cell55 h n13 n31 n40 n71 p
  · exact cover17 h n13 n22 n31 n40 n72 o8 p
  · exact cell57 h n22 n31 n40 n73

private theorem cover19 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (o2 : Outside r 2) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell53 h n13 n20 n31 n40 p
  · exact cell54 h n21 n31 n40 p
  · exact cover18 h n13 n22 n31 n40 o7 o8 p
  · exact cell58 h n13 n23 n31 n40 p

private theorem cover20 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell59 h n13 n31 n42 n60 n81 p
  · exact cell60 h n13 n42 n61 p
  · exact cell61 h n13 n42 n62 n81 p
  · exact cell48 h n42 n63 p

private theorem cover21 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell23 h n31 n42 n80
  · exact cover20 h n13 n31 n42 n81 o6 p
  · exact cell49 h n82 p
  · exact cell29 h n42 n83

private theorem cover22 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover19 h n13 n31 n40 o2 o7 o8 p
  · exact cell43 h n41 p
  · exact cover21 h n13 n31 n42 o6 o8 p
  · exact cell62 h n31 n43 p

private theorem cover23 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell65 h n20 n33 n40 n73 p
  · exact cell66 h n21 n33 n40 n73 p
  · exact cell67 h n22 n33 n73 p
  · exact cell68 h n23 n33 n40 p

private theorem cover24 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o2 : Outside r 2) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell64 h n70 p
  · exact cell35 h n33 n40 n71
  · exact cell8 h n33 n72
  · exact cover23 h n33 n40 n73 o2 p

private theorem cover25 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (o2 : Outside r 2) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover24 h n33 n40 o2 o7 p
  · exact cell43 h n41 p
  · exact cell38 h n33 n42
  · exact cell69 h n43 p

private theorem cover26 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell52 h n30 p
  · exact cover22 h n13 n31 o2 o4 o6 o7 o8 p
  · exact cell63 h n13 n32 p
  · exact cover25 h n33 o2 o4 o7 p

private theorem cover27 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell41 h n10 p
  · exact cover16 h n11 o4 o6 o8 p
  · exact cell51 h n12 p
  · exact cover26 h n13 o2 o3 o4 o6 o7 o8 p

private theorem cover28 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell70 h n00 p
  · exact cell71 h n01 p
  · exact cell72 h n02 p
  · exact cell73 h n03 p

private theorem cover29 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell74 h n90 p
  · exact cell75 h n91 p
  · exact cell76 h n92 p
  · exact cell77 h n93 p

private theorem cover30 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell78 h n00 p
  · exact cell79 h n01 p
  · exact cell80 h n02 p
  · exact cell81 h n03 p

private theorem cover31 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell83 h n01 n90 p
  · exact cell84 h n91 p
  · exact cell85 h n92 p
  · exact cell86 h n01 n93 p

private theorem cover32 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell88 h n90 p
  · exact cell84 h n91 p
  · exact cell85 h n92 p
  · exact cell89 h n03 n93 p

private theorem cover33 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell82 h n00 p
  · exact cover31 h n01 o9 p
  · exact cell87 h n02 p
  · exact cover32 h n03 o9 p

private theorem cover34 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell90 h n00 p
  · exact cell91 h n01 p
  · exact cell92 h n02 p
  · exact cell93 h n03 p

private theorem cover35 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell94 h n90 p
  · exact cell95 h n91 p
  · exact cell96 h n92 p
  · exact cell97 h n93 p

private theorem cover36 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell98 h n00 p
  · exact cell99 h n01 n90 p
  · exact cell100 h n02 p
  · exact cell101 h n03 n90 p

private theorem cover37 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 7) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cover36 h n90 o0 p
  · exact cell102 h n91 p
  · exact cell103 h n92 p
  · exact cell104 h n93 p

private theorem cover38 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell106 h n01 n90 p
  · exact cell107 h n91 p
  · exact cell108 h n01 n92 p
  · exact cell109 h n93 p

private theorem cover39 {r : Register} (h : Hyp r) (o0 : Outside r 0) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell105 h n00 p
  · exact cover38 h n01 o9 p
  · exact cell110 h n02 p
  · exact cell111 h n03 p

private theorem valid {r : Register} (h : Regular r false 1) (i : Fin 10) (j : Fin 4) :
    ((Piece r i.val).line r false 1 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,corrected,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk,Fin.ext_iff] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r false 1) :
    (Piece r 1).contains r false 1 ∨ (Piece r 2).contains r false 1 ∨ (Piece r 3).contains r false 1 ∨ (Piece r 4).contains r false 1 ∨ (Piece r 5).contains r false 1 ∨ (Piece r 6).contains r false 1 ∨ (Piece r 7).contains r false 1 ∨ (Piece r 8).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r false 1 (valid h.regular 0) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover13 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r false 1 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover28 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r false 1 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover29 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r false 1 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover30 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r false 1 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover33 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r false 1 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover34 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r false 1 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover35 h (outside 9 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r false 1 (valid h.regular 7) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover37 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r false 1) :
    (Piece r 0).contains r false 1 ∨ (Piece r 9).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r false 1 (valid h.regular 8) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover39 h (outside 0 (by tauto)) (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r false 1) :
    (Piece r 1).contains r false 1 ∨ (Piece r 2).contains r false 1 ∨ (Piece r 3).contains r false 1 ∨ (Piece r 4).contains r false 1 ∨ (Piece r 5).contains r false 1 ∨ (Piece r 6).contains r false 1 ∨ (Piece r 7).contains r false 1 ∨ (Piece r 8).contains r false 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r false 1 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r false 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 1) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 10, (corrected r false (-1) true i.val).lattice r (-1) false 1) :
    ((corrected r false (-1) true 0).contains r false 1 ∨ (corrected r false (-1) true 9).contains r false 1) ↔ ∃ i : Fin 8, (corrected r false (-1) true (i.val+1)).contains r false 1 := by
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

end FLatticePaper.Tiles.CorrectedRegisterLongTwoDirectMidEven
