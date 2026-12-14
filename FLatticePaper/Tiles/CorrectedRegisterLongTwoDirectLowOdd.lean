import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The elongated corrected diagram, with prefix letter 2, previous sign -1,
sector 0, and odd physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterLongTwoDirectLowOdd

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r false (-1) true i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r true 0 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r true 0 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r false 0
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r (-1) true 0

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 10) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,corrected,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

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
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact5 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact6 {r : Register} (b0 : Neg r 3 0) :
    r.Y + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact7 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d < r.M - r.X + r.T := by
  normalize_fact b0 4

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + (r.d - r.n) ∨ -r.S + -r.X + 4 * (r.M + (r.S + r.T)) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + (r.d - r.n) ∨ -r.S + -r.X + 3 * (r.M + (r.S + r.T)) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + (r.d - r.n) ∨ -r.S + -r.X + 2 * (r.M + (r.S + r.T)) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.M + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    r.Y ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact14 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n ≤ r.M + (r.S + r.T) + 4 := by
  normalize_fact b0 3 0

private theorem fact15 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact16 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact17 {r : Register} (b0 : Hyp r) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact18 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact19 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact20 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact21 {r : Register} (b0 : Neg r 5 3) :
    r.T < r.X - r.M + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact22 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < 1 + (r.M + (r.S + r.T)) ∨ r.Y + (-r.d + -r.n) + 1 + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact23 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Neg r 3 2) :
    r.X + r.S + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    -1 < r.X + r.S + (r.d + -r.n) ∨ -(2 * r.d) + -r.Y + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact26 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact27 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X + r.S + r.n - r.M := by
  normalize_fact b0 0

private theorem fact28 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.X := by
  normalize_fact b0 5

private theorem fact29 {r : Register} (b0 : Hyp r) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact30 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact31 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - r.Y < 1 ∨ r.T < r.X - r.M + 1 := by
  normalize_fact b0 6

private theorem fact32 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact33 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < r.M + (r.S + r.T) ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact34 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - (-2 + 2 * r.T) - r.M) := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Neg r 7 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : Neg r 7 3) :
    r.M - r.T < r.X - (r.T + r.T + -1) + r.n := by
  normalize_fact b0 0

private theorem fact37 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact38 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact39 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact40 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact41 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + r.n) < 1 ∨ 2 * r.T < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact42 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X + r.S + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact43 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact44 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + r.M)) := by
  normalize_fact b0 0

private theorem fact45 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y - (-1 + r.M)) < -1 ∨ -r.T < r.X - (r.M + r.T) + 1 + r.S := by
  normalize_fact b0 4

private theorem fact46 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) < r.Y - (-1 + r.M) ∨ 0 < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 5

private theorem fact47 {r : Register} (b0 : Pos r 0) :
    r.Y < 1 + (r.M + 2 * (r.S + r.T)) ∨ r.X + r.S + 1 + r.M + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact48 {r : Register} (b0 : Pos r 0) :
    r.Y < r.M + 2 * (r.S + r.T) ∨ r.X + r.S + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact49 {r : Register} (b0 : Pos r 0) :
    -3 < r.X + r.S + (r.d + -r.n) ∨ 3 * (r.M + 2 * (r.S + r.T)) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact50 {r : Register} (b0 : Pos r 0) :
    -2 < r.X + r.S + (r.d + -r.n) ∨ 2 * (r.M + 2 * (r.S + r.T)) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact51 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < 4 + (r.M + (r.S + r.T)) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 1

private theorem fact52 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < 3 + (r.M + (r.S + r.T)) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact53 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < 2 + (r.M + (r.S + r.T)) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact54 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact56 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X - r.M + r.n) := by
  normalize_fact b0 0

private theorem fact57 {r : Register} (b0 : Pos r 0) :
    -4 < r.X + r.S + (r.d + -r.n) ∨ 4 * (r.M + 2 * (r.S + r.T)) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 1

private theorem fact58 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < 1 ∨ 2 * r.d + 2 * (r.S + r.T) < -1 + r.M - r.Y := by
  normalize_fact b0 6

private theorem fact59 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.M - r.T < r.X - (r.T + r.T + -1) + r.d := by
  normalize_fact b0 6

private theorem fact60 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 ∨ 2 * (r.M - r.T) < r.X - (r.T + r.T + -1) + r.d := by
  normalize_fact b0 7

private theorem fact61 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M) := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M - r.Y + 2 * (r.S + r.T) := by
  normalize_fact b0 4

private theorem fact64 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M - r.Y := by
  normalize_fact b0 5

private theorem fact65 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact66 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - (-2 + r.M + 1) - r.M) := by
  normalize_fact b0 0

private theorem fact67 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T ≤ 4 + (r.X + r.S + r.n) := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X + r.S + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact69 {r : Register} (b0 : Neg r 8 2) :
    r.X - r.T + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Neg r 8 3) :
    r.M - r.T < r.X - r.T + r.n := by
  normalize_fact b0 0

private theorem fact71 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact72 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2) := by
  normalize_fact b0 0

private theorem fact73 {r : Register} (b0 : Neg r 4 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact74 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) < r.Y - r.M ∨ 0 < r.X + r.S + 1 := by
  normalize_fact b0 5

private theorem fact75 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M) < 1 ∨ r.S + r.T < r.X + r.S + 1 := by
  normalize_fact b0 6

private theorem fact76 {r : Register} (b0 : Pos r 0) :
    r.Y < 4 + (r.M + 2 * (r.S + r.T)) ∨ r.X + r.S + 1 ≤ -(4 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 1

private theorem fact77 {r : Register} (b0 : Pos r 0) :
    r.Y < 2 + (r.M + 2 * (r.S + r.T)) ∨ r.X + r.S + 1 ≤ -(2 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 3

private theorem fact78 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n - r.M := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < -2 ∨ r.d + -(2 * (r.S + r.T)) + r.X < -r.S := by
  normalize_fact b0 3

private theorem fact81 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) + r.X < -r.S := by
  normalize_fact b0 4

private theorem fact82 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact83 {r : Register} (b0 : Pos r 9) :
    -4 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.M + (r.S + r.T)) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact84 {r : Register} (b0 : Pos r 9) :
    -3 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.M + (r.S + r.T)) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact85 {r : Register} (b0 : Pos r 9) :
    -2 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M + (r.S + r.T)) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact86 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ -r.d + (r.T - r.X) + r.M + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact87 {r : Register} (b0 : Pos r 9) :
    r.Y ≤ r.M + 2 * (r.S + r.T) + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact88 {r : Register} (b0 : Pos r 9) :
    -1 < r.X - r.T + (r.d + -r.n) ∨ -(2 * r.d) + (r.M - 1 - r.Y) + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact89 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n ≤ r.M + (r.S + r.T) + 4 := by
  normalize_fact b0 3 0

private theorem fact90 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact91 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) ∨ 0 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 := by
  normalize_fact b0 5

private theorem fact92 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) < 1 + (r.M + 2 * (r.S + r.T)) ∨ r.X - r.T + 1 + r.M + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact93 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) < r.M + 2 * (r.S + r.T) ∨ r.X - r.T + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact94 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact95 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y + 2 * r.T := by
  normalize_fact b0 4

private theorem fact96 {r : Register} (b0 : Pos r 9) :
    -2 < r.X - r.T + (r.d + -r.n) ∨ r.M - 1 - r.Y + 2 * (r.M + 2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact97 {r : Register} (b0 : Neg r 6 3) :
    r.T ≤ 4 + (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n) := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) < 0 ∨ r.d < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X := by
  normalize_fact b0 5

private theorem fact99 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M)) < 1 ∨ r.T < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 := by
  normalize_fact b0 6

private theorem fact100 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y := by
  normalize_fact b0 5

private theorem fact101 {r : Register} (b0 : Pos r 9) :
    -3 < r.X - r.T + (r.d + -r.n) ∨ r.M - 1 - r.Y + 3 * (r.M + 2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact102 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) < 4 + (r.M + 2 * (r.S + r.T)) ∨ r.X - r.T + 1 ≤ -(4 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 1

private theorem fact103 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < r.M + (r.S + r.T) ∨ r.Y - (r.M - 1) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact104 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) < 3 + (r.M + 2 * (r.S + r.T)) ∨ r.X - r.T + 1 ≤ -(3 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 2

private theorem fact105 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) < 2 + (r.M + 2 * (r.S + r.T)) ∨ r.X - r.T + 1 ≤ -(2 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 3

private theorem fact106 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X + r.S + r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 7

private theorem fact107 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact108 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S < r.Y - (-2 + r.M + 1) - r.M ∨ r.X < r.T := by
  normalize_fact b0 5

private theorem fact109 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S - (r.Y - (-2 + r.M + 1) - r.M) < 1 ∨ r.M - r.T < r.T - r.X := by
  normalize_fact b0 6

private theorem fact110 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < 0 ∨ 2 * r.d < -1 + r.M - r.Y := by
  normalize_fact b0 5

private theorem fact111 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T < r.X - (r.M + r.T) + r.n ∨ 0 < r.Y - (-1 + r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact112 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (r.M + r.T) + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (-1 + r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact113 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < 4 + (r.M + (r.S + r.T)) ∨ r.Y - (r.M - 1) + (-r.d + -r.n) + 1 ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 1

private theorem fact114 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < 3 + (r.M + (r.S + r.T)) ∨ r.Y - (r.M - 1) + (-r.d + -r.n) + 1 ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact115 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < 2 + (r.M + (r.S + r.T)) ∨ r.Y - (r.M - 1) + (-r.d + -r.n) + 1 ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact116 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < 1 + (r.M + (r.S + r.T)) ∨ r.Y - (r.M - 1) + (-r.d + -r.n) + 1 + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact117 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) < r.M + r.T - r.X := by
  normalize_fact b0 4

private theorem fact118 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) < 0 ∨ r.d < r.M + r.T - r.X := by
  normalize_fact b0 5

private theorem fact119 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact120 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact121 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact122 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) < r.Y ∨ 0 < r.X + r.S + 1 := by
  normalize_fact b0 5

private theorem fact123 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - r.Y < 1 ∨ r.M + (r.S + r.T) < r.X + r.S + 1 := by
  normalize_fact b0 6

private theorem fact124 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 1 + 2 * (r.S + r.T) ∨ r.X + r.S + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact125 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 2 * (r.S + r.T) ∨ r.X + r.S + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact126 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X + r.S + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact127 {r : Register} (b0 : Pos r 1) :
    -2 < r.X + r.S + (r.d + -r.n) ∨ r.M - r.Y + 2 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact128 {r : Register} (b0 : Pos r 1) :
    r.X + r.S + r.n < 4 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(4 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 1

private theorem fact129 {r : Register} (b0 : Pos r 1) :
    r.X + r.S + r.n < 3 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact130 {r : Register} (b0 : Pos r 1) :
    r.X + r.S + r.n < 2 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact131 {r : Register} (b0 : Pos r 1) :
    r.X + r.S + r.n < 1 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact132 {r : Register} (b0 : Pos r 1) :
    r.X + r.S + r.n < r.S + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact133 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact134 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S + (r.d + -r.n) < -1 ∨ -(2 * (r.S + r.T)) + -r.M + r.Y < -(2 * r.d) := by
  normalize_fact b0 4

private theorem fact135 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact136 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact137 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 3 + 2 * (r.S + r.T) ∨ r.X + r.S + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact138 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 2 + 2 * (r.S + r.T) ∨ r.X + r.S + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact139 {r : Register} (b0 : Pos r 1) :
    -1 < r.X + r.S + (r.d + -r.n) ∨ r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact140 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) ≤ 4 + (r.X + r.S + r.n) := by
  normalize_fact b0 0

private theorem fact141 {r : Register} (b0 : Pos r 1) :
    r.X + r.S + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact142 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact143 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S + -r.M) < r.T - r.X := by
  normalize_fact b0 4

private theorem fact144 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact145 {r : Register} (b0 : Pos r 2) :
    -2 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M + r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact146 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ -r.d + (r.M + r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact147 {r : Register} (b0 : Pos r 2) :
    -1 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact148 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact149 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact150 {r : Register} (b0 : Pos r 2) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (-1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact151 {r : Register} (b0 : Neg r 9 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact152 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.X - (r.M + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact153 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact154 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) ≤ 4 + (r.X - r.T + r.n) := by
  normalize_fact b0 0

private theorem fact155 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) < r.X - r.T + r.n ∨ 0 < r.Y - (r.M - 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact156 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) - (r.X - r.T + r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y - (r.M - 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact157 {r : Register} (b0 : Pos r 2) :
    r.Y - (-1 + r.M) < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact158 {r : Register} (b0 : Pos r 2) :
    r.Y - (-1 + r.M) < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact159 {r : Register} (b0 : Pos r 2) :
    r.Y - (-1 + r.M) < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact160 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) + r.n < 1 + (r.S + r.T) ∨ r.Y - (-1 + r.M) + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact161 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) + r.n < r.S + r.T ∨ r.Y - (-1 + r.M) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact162 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d + r.X < -r.S := by
  normalize_fact b0 5

private theorem fact163 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact164 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X + r.S + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact165 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact166 {r : Register} (b0 : Pos r 3) :
    r.X + r.S + r.n ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact167 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact168 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact169 {r : Register} (b0 : Pos r 4) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact170 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) - (r.Y - (r.M - 1)) < 1 ∨ r.M + (r.S + r.T) < r.X - r.T + 1 := by
  normalize_fact b0 6

private theorem fact171 {r : Register} (b0 : Pos r 4) :
    r.Y ≤ r.M + (r.M + 2 * (r.S + r.T) + -2) := by
  normalize_fact b0 1 0

private theorem fact172 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S + -r.M) + r.X < -r.S := by
  normalize_fact b0 4

private theorem fact173 {r : Register} (b0 : Pos r 5) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact174 {r : Register} (b0 : Pos r 5) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact175 {r : Register} (b0 : Pos r 5) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ 2 * r.T ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact176 {r : Register} (b0 : Pos r 5) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact177 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact178 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact179 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) < r.X + r.S + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact180 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) - (r.X + r.S + r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact181 {r : Register} (b0 : Pos r 5) :
    r.Y < 4 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact182 {r : Register} (b0 : Pos r 5) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact183 {r : Register} (b0 : Pos r 5) :
    r.X - r.M + r.n < 1 + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact184 {r : Register} (b0 : Pos r 5) :
    r.X - r.M + r.n < r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact185 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact186 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ 0 < r.X - r.T + 1 := by
  normalize_fact b0 5

private theorem fact187 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact188 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact189 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact190 {r : Register} (b0 : Pos r 6) :
    -3 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y + 3 * (2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact191 {r : Register} (b0 : Pos r 6) :
    -2 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y + 2 * (2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact192 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact193 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < 4 + r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (-r.d + -r.n) + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact194 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < 3 + r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (-r.d + -r.n) + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact195 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < 2 + r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (-r.d + -r.n) + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact196 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < 1 + r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact197 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact198 {r : Register} (b0 : Neg r 9 2) :
    r.X - r.T + (r.d + -r.n) < -1 ∨ 2 * r.d + (-(2 * (r.S + r.T)) + -r.M) < r.M - 1 - r.Y := by
  normalize_fact b0 4

private theorem fact199 {r : Register} (b0 : Neg r 9 2) :
    r.X - r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M - 1 - r.Y := by
  normalize_fact b0 5

private theorem fact200 {r : Register} (b0 : Pos r 6) :
    -1 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) ∨ r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact201 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) < 3 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -(3 * r.T) := by
  normalize_fact b0 1 2

private theorem fact202 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) < 2 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact203 {r : Register} (b0 : Pos r 6) :
    -1 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y + 2 * r.T ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact204 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact205 {r : Register} (b0 : Pos r 7) :
    r.Y - (-2 + 2 * r.T) - r.M < 1 + 2 * r.S ∨ r.T + r.T ≤ r.T - r.M + r.X + 1 := by
  normalize_fact b0 1 4

private theorem fact206 {r : Register} (b0 : Pos r 7) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact207 {r : Register} (b0 : Pos r 7) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact208 {r : Register} (b0 : Pos r 8) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact209 {r : Register} (b0 : Pos r 8) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact210 {r : Register} (b0 : Pos r 8) :
    r.Y ≤ 2 * r.S + 4 + r.M + (-2 + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact211 {r : Register} (b0 : Pos r 8) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem cell0 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 n30; have f7 := fact7 n50; have f8 := fact8 p
  have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p; have f12 := fact12 p
  have f13 := fact13 p; have f14 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 n30; have f6 := fact15 n51; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 n30; have f6 := fact16 n52; have f7 := fact12 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact18 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact20 n20; have f10 := fact6 n30; have f11 := fact21 n53
  have f12 := fact8 p; have f13 := fact9 p; have f14 := fact10 p; have f15 := fact11 p
  have f16 := fact13 p; have f17 := fact14 p; have f18 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact18 h; have f3 := fact20 n20
  have f4 := fact23 n31; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact20 n20; have f7 := fact24 n32; have f8 := fact8 p
  have f9 := fact25 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact26 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact27 n33
  have f8 := fact7 n50; have f9 := fact28 n50; have f10 := fact8 p; have f11 := fact9 p
  have f12 := fact10 p; have f13 := fact11 p; have f14 := fact12 p; have f15 := fact13 p
  have f16 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n51 : Neg r 5 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact30 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact17 h; have f5 := fact2 h; have f6 := fact18 h; have f7 := fact3 h
  have f8 := fact5 h; have f9 := fact27 n33; have f10 := fact15 n51; have f11 := fact31 n51
  have f12 := fact32 n70; have f13 := fact13 p; have f14 := fact22 p; have f15 := fact33 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact20 n20; have f7 := fact15 n51; have f8 := fact34 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n51 : Neg r 5 1) (n72 : Neg r 7 2) : False := by
  have f0 := fact29 h; have f1 := fact18 h; have f2 := fact4 h; have f3 := fact20 n20
  have f4 := fact27 n33; have f5 := fact15 n51; have f6 := fact35 n72
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n51 : Neg r 5 1) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact30 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact5 h; have f7 := fact27 n33
  have f8 := fact15 n51; have f9 := fact36 n73; have f10 := fact13 p; have f11 := fact22 p
  have f12 := fact33 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact27 n33; have f7 := fact16 n52
  have f8 := fact37 n52; have f9 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n53 : Neg r 5 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact38 h; have f5 := fact18 h; have f6 := fact39 h; have f7 := fact3 h
  have f8 := fact4 h; have f9 := fact5 h; have f10 := fact19 h; have f11 := fact40 h
  have f12 := fact20 n20; have f13 := fact21 n53; have f14 := fact41 n53; have f15 := fact32 n70
  have f16 := fact8 p; have f17 := fact9 p; have f18 := fact10 p; have f19 := fact11 p
  have f20 := fact13 p; have f21 := fact14 p; have f22 := fact22 p; have f23 := fact33 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact39 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact20 n20
  have f8 := fact34 n71; have f9 := fact42 p; have f10 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact27 n33; have f6 := fact35 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n53 : Neg r 5 3) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact38 h
  have f4 := fact39 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact40 h; have f10 := fact20 n20; have f11 := fact21 n53
  have f12 := fact36 n73; have f13 := fact8 p; have f14 := fact9 p; have f15 := fact10 p
  have f16 := fact11 p; have f17 := fact13 p; have f18 := fact14 p; have f19 := fact22 p
  have f20 := fact33 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact38 h
  have f4 := fact39 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact43 h; have f10 := fact40 h; have f11 := fact44 n21
  have f12 := fact45 n21; have f13 := fact46 n21; have f14 := fact8 p; have f15 := fact13 p
  have f16 := fact47 p; have f17 := fact48 p; have f18 := fact42 p; have f19 := fact49 p
  have f20 := fact50 p; have f21 := fact14 p; have f22 := fact51 p; have f23 := fact52 p
  have f24 := fact53 p; have f25 := fact22 p; have f26 := fact33 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact54 n22; have f6 := fact6 n30; have f7 := fact55 n40; have f8 := fact7 n50
  have f9 := fact32 n70; have f10 := fact8 p; have f11 := fact9 p; have f12 := fact10 p
  have f13 := fact11 p; have f14 := fact12 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact30 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact39 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact19 h; have f10 := fact40 h; have f11 := fact54 n22
  have f12 := fact6 n30; have f13 := fact55 n40; have f14 := fact56 n53; have f15 := fact21 n53
  have f16 := fact32 n70; have f17 := fact8 p; have f18 := fact9 p; have f19 := fact10 p
  have f20 := fact11 p; have f21 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact23 n31; have f6 := fact32 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact18 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact54 n22; have f10 := fact24 n32; have f11 := fact55 n40
  have f12 := fact32 n70; have f13 := fact8 p; have f14 := fact9 p; have f15 := fact10 p
  have f16 := fact11 p; have f17 := fact12 p; have f18 := fact42 p; have f19 := fact57 p
  have f20 := fact49 p; have f21 := fact50 p; have f22 := fact25 p; have f23 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact26 h; have f1 := fact29 h; have f2 := fact0 h; have f3 := fact2 h
  have f4 := fact18 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact54 n22; have f9 := fact27 n33; have f10 := fact55 n40; have f11 := fact7 n50
  have f12 := fact28 n50; have f13 := fact32 n70; have f14 := fact8 p; have f15 := fact9 p
  have f16 := fact10 p; have f17 := fact11 p; have f18 := fact12 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact26 h; have f1 := fact29 h; have f2 := fact1 h; have f3 := fact18 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact40 h; have f9 := fact54 n22; have f10 := fact58 n22; have f11 := fact27 n33
  have f12 := fact55 n40; have f13 := fact15 n51; have f14 := fact59 n70; have f15 := fact60 n70
  have f16 := fact33 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact54 n22
  have f8 := fact27 n33; have f9 := fact55 n40; have f10 := fact16 n52; have f11 := fact37 n52
  have f12 := fact8 p; have f13 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact26 h; have f1 := fact29 h; have f2 := fact0 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact43 h; have f10 := fact54 n22; have f11 := fact58 n22
  have f12 := fact27 n33; have f13 := fact55 n40; have f14 := fact56 n53; have f15 := fact41 n53
  have f16 := fact60 n70; have f17 := fact8 p; have f18 := fact9 p; have f19 := fact10 p
  have f20 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact29 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact55 n40
  have f4 := fact34 n71; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact1 h; have f2 := fact39 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact54 n22; have f7 := fact6 n30
  have f8 := fact35 n72; have f9 := fact12 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact29 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact61 n10
  have f4 := fact23 n31; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact18 h; have f3 := fact62 n11
  have f4 := fact55 n40; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact26 h; have f1 := fact1 h; have f2 := fact38 h; have f3 := fact39 h
  have f4 := fact4 h; have f5 := fact63 n12; have f6 := fact64 n12; have f7 := fact54 n22
  have f8 := fact23 n31; have f9 := fact55 n40; have f10 := fact35 n72; have f11 := fact8 p
  have f12 := fact42 p; have f13 := fact57 p; have f14 := fact49 p; have f15 := fact50 p
  have f16 := fact25 p; have f17 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact29 h; have f1 := fact18 h; have f2 := fact23 n31; have f3 := fact65 n80
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact55 n40; have f6 := fact66 n81; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n40 : Neg r 4 0) (n82 : Neg r 8 2) : False := by
  have f0 := fact26 h; have f1 := fact29 h; have f2 := fact0 h; have f3 := fact18 h
  have f4 := fact3 h; have f5 := fact67 n13; have f6 := fact68 n13; have f7 := fact55 n40
  have f8 := fact69 n82; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact35 n72; have f6 := fact70 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact39 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact40 h; have f10 := fact61 n10; have f11 := fact24 n32
  have f12 := fact55 n40; have f13 := fact35 n72; have f14 := fact8 p; have f15 := fact9 p
  have f16 := fact10 p; have f17 := fact11 p; have f18 := fact12 p; have f19 := fact13 p
  have f20 := fact42 p; have f21 := fact57 p; have f22 := fact49 p; have f23 := fact50 p
  have f24 := fact25 p; have f25 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact40 h
  have f8 := fact71 n12; have f9 := fact63 n12; have f10 := fact54 n22; have f11 := fact24 n32
  have f12 := fact55 n40; have f13 := fact35 n72; have f14 := fact9 p; have f15 := fact10 p
  have f16 := fact11 p; have f17 := fact12 p; have f18 := fact13 p; have f19 := fact42 p
  have f20 := fact57 p; have f21 := fact49 p; have f22 := fact50 p; have f23 := fact25 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) (n72 : Neg r 7 2) : False := by
  have f0 := fact29 h; have f1 := fact18 h; have f2 := fact4 h; have f3 := fact19 h
  have f4 := fact67 n13; have f5 := fact24 n32; have f6 := fact35 n72
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact18 h
  have f4 := fact39 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact19 h
  have f8 := fact40 h; have f9 := fact54 n22; have f10 := fact58 n22; have f11 := fact55 n40
  have f12 := fact36 n73; have f13 := fact8 p; have f14 := fact9 p; have f15 := fact10 p
  have f16 := fact11 p; have f17 := fact33 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact43 h; have f1 := fact72 n41; have f2 := fact13 p; clear * - f0 f1 f2
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact1 h; have f2 := fact39 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact54 n22; have f7 := fact6 n30
  have f8 := fact73 n42; have f9 := fact12 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact18 h; have f3 := fact23 n31
  have f4 := fact65 n80; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact66 n81; have f6 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact26 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact74 n11
  have f8 := fact75 n11; have f9 := fact69 n82; have f10 := fact8 p; have f11 := fact13 p
  have f12 := fact47 p; have f13 := fact48 p; have f14 := fact42 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact18 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact63 n12; have f9 := fact64 n12; have f10 := fact23 n31; have f11 := fact73 n42
  have f12 := fact69 n82; have f13 := fact8 p; have f14 := fact13 p; have f15 := fact47 p
  have f16 := fact42 p; have f17 := fact57 p; have f18 := fact49 p; have f19 := fact50 p
  have f20 := fact25 p; have f21 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact67 n13
  have f8 := fact68 n13; have f9 := fact73 n42; have f10 := fact69 n82; have f11 := fact76 p
  have f12 := fact42 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact73 n42; have f6 := fact70 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact19 h; have f7 := fact43 h; have f8 := fact40 h
  have f9 := fact61 n10; have f10 := fact24 n32; have f11 := fact73 n42; have f12 := fact13 p
  have f13 := fact42 p; have f14 := fact50 p; have f15 := fact25 p; have f16 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact26 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact74 n11
  have f8 := fact24 n32; have f9 := fact8 p; have f10 := fact13 p; have f11 := fact47 p
  have f12 := fact42 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact39 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact63 n12; have f9 := fact54 n22; have f10 := fact24 n32; have f11 := fact73 n42
  have f12 := fact12 p; have f13 := fact77 p; have f14 := fact47 p; have f15 := fact42 p
  have f16 := fact57 p; have f17 := fact49 p; have f18 := fact50 p; have f19 := fact25 p
  have f20 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) (n42 : Neg r 4 2) : False := by
  have f0 := fact29 h; have f1 := fact18 h; have f2 := fact4 h; have f3 := fact19 h
  have f4 := fact67 n13; have f5 := fact24 n32; have f6 := fact73 n42
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact27 n33; have f6 := fact73 n42; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact19 h; have f6 := fact54 n22; have f7 := fact78 n43; have f8 := fact42 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact38 h; have f3 := fact3 h
  have f4 := fact19 h; have f5 := fact43 h; have f6 := fact79 n23; have f7 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact38 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact43 h; have f9 := fact61 n10; have f10 := fact80 n10; have f11 := fact81 n10
  have f12 := fact82 p; have f13 := fact83 p; have f14 := fact84 p; have f15 := fact85 p
  have f16 := fact86 p; have f17 := fact87 p; have f18 := fact88 p; have f19 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact72 n41; have f6 := fact90 n60; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact72 n41; have f7 := fact91 n61; have f8 := fact82 p
  have f9 := fact87 p; have f10 := fact92 p; have f11 := fact93 p; have f12 := fact94 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact18 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact62 n11; have f10 := fact72 n41; have f11 := fact95 n62
  have f12 := fact82 p; have f13 := fact87 p; have f14 := fact92 p; have f15 := fact94 p
  have f16 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact72 n41; have f6 := fact97 n63; have f7 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n80 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact26 h; have f1 := fact19 h; have f2 := fact43 h; have f3 := fact62 n11
  have f4 := fact73 n42; have f5 := fact65 n80; have f6 := fact94 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact29 h; have f1 := fact30 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact38 h; have f6 := fact39 h; have f7 := fact3 h
  have f8 := fact5 h; have f9 := fact73 n42; have f10 := fact90 n60; have f11 := fact98 n60
  have f12 := fact66 n81; have f13 := fact82 p; have f14 := fact96 p; have f15 := fact88 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (n82 : Neg r 8 2) (p : Pos r 9) : False := by
  have f0 := fact29 h; have f1 := fact30 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact39 h; have f6 := fact3 h; have f7 := fact5 h
  have f8 := fact73 n42; have f9 := fact90 n60; have f10 := fact69 n82; have f11 := fact82 p
  have f12 := fact96 p; have f13 := fact88 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (n83 : Neg r 8 3) : False := by
  have f0 := fact29 h; have f1 := fact18 h; have f2 := fact4 h; have f3 := fact62 n11
  have f4 := fact73 n42; have f5 := fact90 n60; have f6 := fact70 n83
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact26 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact73 n42
  have f8 := fact91 n61; have f9 := fact99 n61; have f10 := fact82 p; have f11 := fact87 p
  have f12 := fact92 p; have f13 := fact93 p; have f14 := fact94 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact38 h; have f5 := fact18 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact19 h; have f10 := fact40 h; have f11 := fact62 n11
  have f12 := fact73 n42; have f13 := fact95 n62; have f14 := fact100 n62; have f15 := fact66 n81
  have f16 := fact82 p; have f17 := fact87 p; have f18 := fact92 p; have f19 := fact94 p
  have f20 := fact101 p; have f21 := fact96 p; have f22 := fact88 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (n82 : Neg r 8 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact38 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact40 h; have f9 := fact62 n11; have f10 := fact73 n42; have f11 := fact95 n62
  have f12 := fact69 n82; have f13 := fact82 p; have f14 := fact87 p; have f15 := fact92 p
  have f16 := fact94 p; have f17 := fact101 p; have f18 := fact96 p; have f19 := fact88 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact39 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact73 n42; have f6 := fact97 n63; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact38 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact62 n11; have f9 := fact78 n43; have f10 := fact82 p; have f11 := fact87 p
  have f12 := fact102 p; have f13 := fact92 p; have f14 := fact93 p; have f15 := fact94 p
  have f16 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact38 h; have f3 := fact3 h
  have f4 := fact19 h; have f5 := fact43 h; have f6 := fact71 n12; have f7 := fact94 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact43 h; have f1 := fact6 n30; have f2 := fact82 p; clear * - f0 f1 f2
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact67 n13; have f6 := fact23 n31; have f7 := fact72 n41; have f8 := fact91 n61
  have f9 := fact66 n81; have f10 := fact87 p; have f11 := fact102 p; have f12 := fact104 p
  have f13 := fact105 p; have f14 := fact92 p; have f15 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact26 h; have f1 := fact29 h; have f2 := fact30 h; have f3 := fact0 h
  have f4 := fact1 h; have f5 := fact17 h; have f6 := fact38 h; have f7 := fact18 h
  have f8 := fact39 h; have f9 := fact3 h; have f10 := fact4 h; have f11 := fact5 h
  have f12 := fact19 h; have f13 := fact67 n13; have f14 := fact106 n13; have f15 := fact23 n31
  have f16 := fact72 n41; have f17 := fact107 n62; have f18 := fact95 n62; have f19 := fact66 n81
  have f20 := fact87 p; have f21 := fact102 p; have f22 := fact104 p; have f23 := fact105 p
  have f24 := fact92 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact29 h; have f1 := fact30 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact67 n13; have f6 := fact72 n41; have f7 := fact97 n63
  have f8 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact26 h; have f1 := fact29 h; have f2 := fact1 h; have f3 := fact18 h
  have f4 := fact39 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact67 n13; have f10 := fact106 n13; have f11 := fact23 n31
  have f12 := fact73 n42; have f13 := fact90 n60; have f14 := fact108 n81; have f15 := fact109 n81
  have f16 := fact88 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact26 h; have f1 := fact29 h; have f2 := fact30 h; have f3 := fact0 h
  have f4 := fact2 h; have f5 := fact18 h; have f6 := fact39 h; have f7 := fact3 h
  have f8 := fact4 h; have f9 := fact5 h; have f10 := fact67 n13; have f11 := fact23 n31
  have f12 := fact73 n42; have f13 := fact91 n61; have f14 := fact99 n61; have f15 := fact66 n81
  have f16 := fact87 p; have f17 := fact102 p; have f18 := fact104 p; have f19 := fact105 p
  have f20 := fact92 p; have f21 := fact93 p; have f22 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact26 h; have f1 := fact29 h; have f2 := fact0 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact43 h; have f10 := fact67 n13; have f11 := fact106 n13
  have f12 := fact23 n31; have f13 := fact73 n42; have f14 := fact107 n62; have f15 := fact100 n62
  have f16 := fact109 n81; have f17 := fact87 p; have f18 := fact102 p; have f19 := fact104 p
  have f20 := fact105 p; have f21 := fact92 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n81 : Neg r 8 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact4 h; have f2 := fact19 h; have f3 := fact23 n31
  have f4 := fact78 n43; have f5 := fact66 n81; have f6 := fact82 p; have f7 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n82 : Neg r 8 2) (p : Pos r 9) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact18 h
  have f4 := fact39 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact19 h
  have f8 := fact40 h; have f9 := fact67 n13; have f10 := fact106 n13; have f11 := fact23 n31
  have f12 := fact69 n82; have f13 := fact87 p; have f14 := fact102 p; have f15 := fact92 p
  have f16 := fact88 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact18 h; have f3 := fact44 n21
  have f4 := fact55 n40; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n73 : Neg r 7 3) : False := by
  have f0 := fact26 h; have f1 := fact29 h; have f2 := fact0 h; have f3 := fact38 h
  have f4 := fact18 h; have f5 := fact3 h; have f6 := fact110 n22; have f7 := fact23 n31
  have f8 := fact36 n73; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact39 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact40 h; have f9 := fact67 n13; have f10 := fact111 n23; have f11 := fact112 n23
  have f12 := fact23 n31; have f13 := fact55 n40; have f14 := fact70 n83; have f15 := fact87 p
  have f16 := fact94 p; have f17 := fact113 p; have f18 := fact114 p; have f19 := fact115 p
  have f20 := fact116 p; have f21 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n41 : Neg r 4 1) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact29 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact67 n13; have f6 := fact72 n41; have f7 := fact70 n83
  have f8 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact4 h; have f2 := fact19 h; have f3 := fact44 n21
  have f4 := fact23 n31; have f5 := fact78 n43; have f6 := fact82 p; have f7 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (n83 : Neg r 8 3) : False := by
  have f0 := fact29 h; have f1 := fact18 h; have f2 := fact4 h; have f3 := fact19 h
  have f4 := fact54 n22; have f5 := fact78 n43; have f6 := fact70 n83
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact18 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact67 n13; have f9 := fact79 n23; have f10 := fact111 n23; have f11 := fact23 n31
  have f12 := fact78 n43; have f13 := fact70 n83; have f14 := fact82 p; have f15 := fact102 p
  have f16 := fact92 p; have f17 := fact93 p; have f18 := fact89 p; have f19 := fact113 p
  have f20 := fact114 p; have f21 := fact115 p; have f22 := fact116 p; have f23 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) (p : Pos r 9) : False := by
  have f0 := fact29 h; have f1 := fact1 h; have f2 := fact39 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact19 h; have f6 := fact67 n13; have f7 := fact24 n32
  have f8 := fact82 p; have f9 := fact87 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n70 : Neg r 7 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact32 n70; have f6 := fact82 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact26 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact117 n20
  have f8 := fact118 n20; have f9 := fact27 n33; have f10 := fact36 n73; have f11 := fact85 p
  have f12 := fact86 p; have f13 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact17 h; have f3 := fact18 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact54 n22
  have f8 := fact110 n22; have f9 := fact27 n33; have f10 := fact36 n73; have f11 := fact83 p
  have f12 := fact89 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact18 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact40 h; have f9 := fact111 n23; have f10 := fact112 n23; have f11 := fact27 n33
  have f12 := fact55 n40; have f13 := fact36 n73; have f14 := fact85 p; have f15 := fact94 p
  have f16 := fact89 p; have f17 := fact113 p; have f18 := fact114 p; have f19 := fact115 p
  have f20 := fact116 p; have f21 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact29 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact67 n13; have f6 := fact27 n33; have f7 := fact72 n41
  have f8 := fact93 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact26 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact117 n20
  have f8 := fact27 n33; have f9 := fact78 n43; have f10 := fact85 p; have f11 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact19 h; have f2 := fact43 h; have f3 := fact44 n21
  have f4 := fact27 n33; have f5 := fact78 n43; have f6 := fact94 p; have f7 := fact89 p
  have f8 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n43 : Neg r 4 3) : False := by
  have f0 := fact29 h; have f1 := fact18 h; have f2 := fact4 h; have f3 := fact19 h
  have f4 := fact54 n22; have f5 := fact27 n33; have f6 := fact78 n43
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact29 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact67 n13
  have f8 := fact111 n23; have f9 := fact27 n33; have f10 := fact78 n43; have f11 := fact85 p
  have f12 := fact93 p; have f13 := fact89 p; have f14 := fact113 p; have f15 := fact114 p
  have f16 := fact115 p; have f17 := fact116 p; have f18 := fact103 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact119 n00; have f7 := fact120 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact38 h
  have f4 := fact39 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact43 h; have f10 := fact121 n01; have f11 := fact122 n01
  have f12 := fact123 n01; have f13 := fact120 p; have f14 := fact124 p; have f15 := fact125 p
  have f16 := fact126 p; have f17 := fact127 p; have f18 := fact128 p; have f19 := fact129 p
  have f20 := fact130 p; have f21 := fact131 p; have f22 := fact132 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact26 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact38 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact19 h; have f9 := fact43 h; have f10 := fact133 n02; have f11 := fact134 n02
  have f12 := fact135 n02; have f13 := fact136 p; have f14 := fact137 p; have f15 := fact138 p
  have f16 := fact124 p; have f17 := fact126 p; have f18 := fact127 p; have f19 := fact139 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact140 n03; have f7 := fact141 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact38 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact43 h; have f9 := fact142 n90; have f10 := fact143 n90; have f11 := fact144 n90
  have f12 := fact145 p; have f13 := fact146 p; have f14 := fact147 p; have f15 := fact148 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact149 n91; have f7 := fact150 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact151 n92; have f7 := fact152 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact26 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact38 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact153 h
  have f8 := fact5 h; have f9 := fact19 h; have f10 := fact43 h; have f11 := fact154 n93
  have f12 := fact155 n93; have f13 := fact156 n93; have f14 := fact145 p; have f15 := fact157 p
  have f16 := fact158 p; have f17 := fact159 p; have f18 := fact152 p; have f19 := fact148 p
  have f20 := fact160 p; have f21 := fact161 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact2 h; have f1 := fact5 h; have f2 := fact162 n00; have f3 := fact163 p
  have f4 := fact164 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact38 h; have f3 := fact3 h
  have f4 := fact19 h; have f5 := fact121 n01; have f6 := fact165 p; have f7 := fact164 p
  have f8 := fact166 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell104 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h
  have f4 := fact135 n02; have f5 := fact163 p; have f6 := fact164 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell105 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact140 n03; have f6 := fact166 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell106 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact38 h; have f3 := fact3 h
  have f4 := fact19 h; have f5 := fact142 n90; have f6 := fact167 p; have f7 := fact168 p
  have f8 := fact169 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell107 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact2 h; have f1 := fact5 h; have f2 := fact170 n91; have f3 := fact171 p
  have f4 := fact169 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell108 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact151 n92; have f6 := fact168 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell109 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h
  have f4 := fact156 n93; have f5 := fact171 p; have f6 := fact169 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell110 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact38 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact43 h
  have f8 := fact119 n00; have f9 := fact172 n00; have f10 := fact162 n00; have f11 := fact173 p
  have f12 := fact174 p; have f13 := fact175 p; have f14 := fact176 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell111 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact19 h; have f1 := fact43 h; have f2 := fact121 n01; have f3 := fact177 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell112 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact19 h; have f1 := fact43 h; have f2 := fact133 n02; have f3 := fact178 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell113 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact26 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact38 h; have f5 := fact3 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact43 h; have f9 := fact140 n03; have f10 := fact179 n03; have f11 := fact180 n03
  have f12 := fact173 p; have f13 := fact181 p; have f14 := fact182 p; have f15 := fact176 p
  have f16 := fact183 p; have f17 := fact184 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell114 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact19 h; have f1 := fact43 h; have f2 := fact142 n90; have f3 := fact185 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell115 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact38 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact19 h; have f7 := fact43 h
  have f8 := fact149 n91; have f9 := fact186 n91; have f10 := fact170 n91; have f11 := fact185 p
  have f12 := fact187 p; have f13 := fact188 p; have f14 := fact189 p; have f15 := fact190 p
  have f16 := fact191 p; have f17 := fact192 p; have f18 := fact193 p; have f19 := fact194 p
  have f20 := fact195 p; have f21 := fact196 p; have f22 := fact197 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell116 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact26 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact38 h; have f5 := fact3 h; have f6 := fact5 h; have f7 := fact19 h
  have f8 := fact43 h; have f9 := fact151 n92; have f10 := fact198 n92; have f11 := fact199 n92
  have f12 := fact200 p; have f13 := fact201 p; have f14 := fact202 p; have f15 := fact187 p
  have f16 := fact189 p; have f17 := fact191 p; have f18 := fact203 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell117 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact19 h; have f1 := fact43 h; have f2 := fact154 n93; have f3 := fact192 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell118 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact119 n00; have f6 := fact204 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell119 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact38 h; have f1 := fact123 n01; have f2 := fact205 p; have f3 := fact206 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell120 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact38 h; have f3 := fact3 h
  have f4 := fact19 h; have f5 := fact133 n02; have f6 := fact207 p; have f7 := fact206 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell121 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact26 h; have f1 := fact38 h; have f2 := fact180 n03; have f3 := fact205 p
  have f4 := fact206 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell122 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 8) : False := by
  have f0 := fact38 h; have f1 := fact144 n90; have f2 := fact208 p; have f3 := fact209 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell123 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact149 n91; have f6 := fact210 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell124 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 8) : False := by
  have f0 := fact26 h; have f1 := fact38 h; have f2 := fact199 n92; have f3 := fact208 p
  have f4 := fact209 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell125 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact38 h; have f3 := fact3 h
  have f4 := fact19 h; have f5 := fact154 n93; have f6 := fact209 p; have f7 := fact211 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell0 h n30 n50 p
  · exact cell1 h n30 n51
  · exact cell2 h n30 n52 p
  · exact cell3 h n20 n30 n53 p

private theorem cover1 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n51 : Neg r 5 1) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell7 h n33 n51 n70 p
  · exact cell8 h n20 n51 n71
  · exact cell9 h n20 n33 n51 n72
  · exact cell10 h n33 n51 n73 p

private theorem cover2 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n53 : Neg r 5 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell12 h n20 n53 n70 p
  · exact cell13 h n20 n71 p
  · exact cell14 h n33 n72
  · exact cell15 h n20 n53 n73 p

private theorem cover3 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell6 h n33 n50 p
  · exact cover1 h n20 n33 n51 o7 p
  · exact cell11 h n33 n52 p
  · exact cover2 h n20 n33 n53 o7 p

private theorem cover4 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover0 h n20 n30 o5 p
  · exact cell4 h n20 n31
  · exact cell5 h n20 n32 p
  · exact cover3 h n20 n33 o5 o7 p

private theorem cover5 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell17 h n22 n30 n40 n50 n70 p
  · exact cell1 h n30 n51
  · exact cell2 h n30 n52 p
  · exact cell18 h n22 n30 n40 n53 n70 p

private theorem cover6 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell21 h n22 n33 n40 n50 n70 p
  · exact cell22 h n22 n33 n40 n51 n70 p
  · exact cell23 h n22 n33 n40 n52 p
  · exact cell24 h n22 n33 n40 n53 n70 p

private theorem cover7 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n70 : Neg r 7 0) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover5 h n22 n30 n40 n70 o5 p
  · exact cell19 h n31 n70
  · exact cell20 h n22 n32 n40 n70 p
  · exact cover6 h n22 n33 n40 n70 o5 p

private theorem cover8 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell30 h n31 n80
  · exact cell31 h n40 n81
  · exact cell32 h n13 n40 n82
  · exact cell33 h n72 n83

private theorem cover9 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o1 : Outside r 1) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell27 h n10 n31
  · exact cell28 h n11 n40
  · exact cell29 h n12 n22 n31 n40 n72 p
  · exact cover8 h n13 n31 n40 n72 o8

private theorem cover10 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell34 h n10 n32 n40 n72 p
  · exact cell28 h n11 n40
  · exact cell35 h n12 n22 n32 n40 n72 p
  · exact cell36 h n13 n32 n72

private theorem cover11 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o1 : Outside r 1) (o3 : Outside r 3) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell26 h n22 n30 n72 p
  · exact cover9 h n22 n31 n40 n72 o1 o8 p
  · exact cover10 h n22 n32 n40 n72 o1 p
  · exact cell14 h n33 n72

private theorem cover12 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover7 h n22 n40 n70 o3 o5 p
  · exact cell25 h n40 n71
  · exact cover11 h n22 n40 n72 o1 o3 o8 p
  · exact cell37 h n22 n40 n73 p

private theorem cover13 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n82 : Neg r 8 2) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell27 h n10 n31
  · exact cell42 h n11 n82 p
  · exact cell43 h n12 n31 n42 n82 p
  · exact cell44 h n13 n42 n82 p

private theorem cover14 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (o1 : Outside r 1) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell40 h n31 n80
  · exact cell41 h n81 p
  · exact cover13 h n31 n42 n82 o1 p
  · exact cell45 h n42 n83

private theorem cover15 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell46 h n10 n32 n42 p
  · exact cell47 h n11 n32 p
  · exact cell48 h n12 n22 n32 n42 p
  · exact cell49 h n13 n32 n42

private theorem cover16 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (o1 : Outside r 1) (o3 : Outside r 3) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell39 h n22 n30 n42 p
  · exact cover14 h n31 n42 o1 o8 p
  · exact cover15 h n22 n32 n42 o1 p
  · exact cell50 h n33 n42

private theorem cover17 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover12 h n22 n40 o1 o3 o5 o7 o8 p
  · exact cell38 h n41 p
  · exact cover16 h n22 n42 o1 o3 o8 p
  · exact cell51 h n22 n43 p

private theorem cover18 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover4 h n20 o3 o5 o7 p
  · exact cell16 h n21 p
  · exact cover17 h n22 o1 o3 o4 o5 o7 o8 p
  · exact cell52 h n23 p

private theorem cover19 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n41 : Neg r 4 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell54 h n41 n60
  · exact cell55 h n41 n61 p
  · exact cell56 h n11 n41 n62 p
  · exact cell57 h n41 n63 p

private theorem cover20 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell58 h n11 n42 n80 p
  · exact cell59 h n42 n60 n81 p
  · exact cell60 h n42 n60 n82 p
  · exact cell61 h n11 n42 n60 n83

private theorem cover21 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell58 h n11 n42 n80 p
  · exact cell63 h n11 n42 n62 n81 p
  · exact cell64 h n11 n42 n62 n82 p
  · exact cell45 h n42 n83

private theorem cover22 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover20 h n11 n42 n60 o8 p
  · exact cell62 h n42 n61 p
  · exact cover21 h n11 n42 n62 o8 p
  · exact cell65 h n42 n63

private theorem cover23 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell28 h n11 n40
  · exact cover19 h n11 n41 o6 p
  · exact cover22 h n11 n42 o6 o8 p
  · exact cell66 h n11 n43 p

private theorem cover24 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell54 h n41 n60
  · exact cell69 h n13 n31 n41 n61 n81 p
  · exact cell70 h n13 n31 n41 n62 n81 p
  · exact cell71 h n13 n41 n63 p

private theorem cover25 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell72 h n13 n31 n42 n60 n81 p
  · exact cell73 h n13 n31 n42 n61 n81 p
  · exact cell74 h n13 n31 n42 n62 n81 p
  · exact cell65 h n42 n63

private theorem cover26 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n81 : Neg r 8 1) (o4 : Outside r 4) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell31 h n40 n81
  · exact cover24 h n13 n31 n41 n81 o6 p
  · exact cover25 h n13 n31 n42 n81 o6 p
  · exact cell75 h n31 n43 n81 p

private theorem cover27 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell19 h n31 n70
  · exact cell25 h n40 n71
  · exact cell33 h n72 n83
  · exact cell78 h n22 n31 n73

private theorem cover28 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (o2 : Outside r 2) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell4 h n20 n31
  · exact cell77 h n21 n40
  · exact cover27 h n22 n31 n40 n83 o7
  · exact cell79 h n13 n23 n31 n40 n83 p

private theorem cover29 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n83 : Neg r 8 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell4 h n20 n31
  · exact cell81 h n21 n31 n43 p
  · exact cell82 h n22 n43 n83
  · exact cell83 h n13 n23 n31 n43 n83 p

private theorem cover30 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n83 : Neg r 8 3) (o2 : Outside r 2) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover28 h n13 n31 n40 n83 o2 o7 p
  · exact cell80 h n13 n41 n83 p
  · exact cell45 h n42 n83
  · exact cover29 h n13 n31 n43 n83 o2 p

private theorem cover31 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell40 h n31 n80
  · exact cover26 h n13 n31 n81 o4 o6 p
  · exact cell76 h n13 n31 n82 p
  · exact cover30 h n13 n31 n83 o2 o4 o7 p

private theorem cover32 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell86 h n20 n33 n73 p
  · exact cell77 h n21 n40
  · exact cell87 h n22 n33 n73 p
  · exact cell88 h n23 n33 n40 n73 p

private theorem cover33 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o2 : Outside r 2) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell85 h n70 p
  · exact cell25 h n40 n71
  · exact cell14 h n33 n72
  · exact cover32 h n33 n40 n73 o2 p

private theorem cover34 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell90 h n20 n33 n43 p
  · exact cell91 h n21 n33 n43 p
  · exact cell92 h n22 n33 n43
  · exact cell93 h n13 n23 n33 n43 p

private theorem cover35 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (o2 : Outside r 2) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover33 h n33 n40 o2 o7 p
  · exact cell89 h n13 n33 n41 p
  · exact cell50 h n33 n42
  · exact cover34 h n13 n33 n43 o2 p

private theorem cover36 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell68 h n30 p
  · exact cover31 h n13 n31 o2 o4 o6 o7 o8 p
  · exact cell84 h n13 n32 p
  · exact cover35 h n13 n33 o2 o4 o7 p

private theorem cover37 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell53 h n10 p
  · exact cover23 h n11 o4 o6 o8 p
  · exact cell67 h n12 p
  · exact cover36 h n13 o2 o3 o4 o6 o7 o8 p

private theorem cover38 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell94 h n00 p
  · exact cell95 h n01 p
  · exact cell96 h n02 p
  · exact cell97 h n03 p

private theorem cover39 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell98 h n90 p
  · exact cell99 h n91 p
  · exact cell100 h n92 p
  · exact cell101 h n93 p

private theorem cover40 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell102 h n00 p
  · exact cell103 h n01 p
  · exact cell104 h n02 p
  · exact cell105 h n03 p

private theorem cover41 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell106 h n90 p
  · exact cell107 h n91 p
  · exact cell108 h n92 p
  · exact cell109 h n93 p

private theorem cover42 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell110 h n00 p
  · exact cell111 h n01 p
  · exact cell112 h n02 p
  · exact cell113 h n03 p

private theorem cover43 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell114 h n90 p
  · exact cell115 h n91 p
  · exact cell116 h n92 p
  · exact cell117 h n93 p

private theorem cover44 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell118 h n00 p
  · exact cell119 h n01 p
  · exact cell120 h n02 p
  · exact cell121 h n03 p

private theorem cover45 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell122 h n90 p
  · exact cell123 h n91 p
  · exact cell124 h n92 p
  · exact cell125 h n93 p

private theorem valid {r : Register} (h : Regular r false 0) (i : Fin 10) (j : Fin 4) :
    ((Piece r i.val).line r true 0 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,corrected,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk,Fin.ext_iff] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r true 0) :
    (Piece r 1).contains r true 0 ∨ (Piece r 2).contains r true 0 ∨ (Piece r 3).contains r true 0 ∨ (Piece r 4).contains r true 0 ∨ (Piece r 5).contains r true 0 ∨ (Piece r 6).contains r true 0 ∨ (Piece r 7).contains r true 0 ∨ (Piece r 8).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r true 0 (valid h.regular 0) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover18 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r true 0 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover38 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r true 0 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover39 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r true 0 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover40 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r true 0 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover41 h (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r true 0 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover42 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r true 0 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover43 h (outside 9 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r true 0 (valid h.regular 7) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover44 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r true 0) :
    (Piece r 0).contains r true 0 ∨ (Piece r 9).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r true 0 (valid h.regular 8) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover45 h (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r true 0) :
    (Piece r 1).contains r true 0 ∨ (Piece r 2).contains r true 0 ∨ (Piece r 3).contains r true 0 ∨ (Piece r 4).contains r true 0 ∨ (Piece r 5).contains r true 0 ∨ (Piece r 6).contains r true 0 ∨ (Piece r 7).contains r true 0 ∨ (Piece r 8).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r true 0 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover37 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 0) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 10, (corrected r false (-1) true i.val).lattice r (-1) true 0) :
    ((corrected r false (-1) true 0).contains r true 0 ∨ (corrected r false (-1) true 9).contains r true 0) ↔ ∃ i : Fin 8, (corrected r false (-1) true (i.val+1)).contains r true 0 := by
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

end FLatticePaper.Tiles.CorrectedRegisterLongTwoDirectLowOdd
