import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The ordinary corrected diagram, with prefix letter 2, previous sign -1,
sector 1, and odd physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterShortTwoDirectMidOdd

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r false (-1) false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r true 1 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r true 1 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r false 1
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 9, (Piece r i.val).lattice r (-1) true 1

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 9) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,corrected,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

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

private theorem fact7 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact8 {r : Register} (b0 : Hyp r) :
    0 < r.Y + 1 + (r.d - r.n) ∨ r.Y + 1 + (r.d - r.n) < 0 ∨ r.X - (r.M + r.T) + r.d ≤ -r.M ∨ 0 ≤ r.X - (r.M + r.T) + r.d := by
  normalize_fact gap b0 2 0 0 (-1) 0

private theorem fact9 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) < r.M + r.T - r.X := by
  normalize_fact b0 4

private theorem fact10 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 0 ∨ r.d < r.M + r.T - r.X := by
  normalize_fact b0 5

private theorem fact11 {r : Register} (b0 : Neg r 3 0) :
    r.Y + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + (r.d - r.n) ∨ 3 * (r.M + (r.S + r.T) + (r.S + r.T)) ≤ 2 * (r.X + r.S + r.d) := by
  normalize_fact b0 0 2

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + (r.d - r.n) ∨ r.M + (r.S + r.T) + (r.S + r.T) ≤ r.X + r.S + r.d := by
  normalize_fact b0 0 3

private theorem fact14 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + (r.d - r.n) ∨ -(2 * (r.X + r.S + r.d)) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 0 4

private theorem fact15 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n ≤ r.M + (r.S + r.T) + (r.S + r.T) + 4 := by
  normalize_fact b0 3 0

private theorem fact16 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact17 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact18 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y := by
  normalize_fact b0 0

private theorem fact19 {r : Register} (b0 : Hyp r) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact20 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact21 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact22 {r : Register} (b0 : Neg r 3 2) :
    r.X + r.S + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact23 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact24 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + (r.d - r.n) ∨ 4 * (r.M + (r.S + r.T) + (r.S + r.T)) ≤ 2 * (r.X + r.S + r.d) := by
  normalize_fact b0 0 1

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    -1 < r.X + r.S + (r.d + -r.n) ∨ -(2 * r.d) + -r.Y + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact26 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact27 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact28 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact29 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact30 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact31 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact32 {r : Register} (b0 : Hyp r) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact33 {r : Register} (b0 : Hyp r) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact34 {r : Register} (b0 : Hyp r) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact35 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 1 ∨ r.d + (r.S + r.T) < r.M + r.T - r.X := by
  normalize_fact b0 6

private theorem fact36 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X + r.S + r.n - r.M := by
  normalize_fact b0 0

private theorem fact37 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact38 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X + r.S + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact39 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d < r.M - r.X + r.T := by
  normalize_fact b0 4

private theorem fact41 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact42 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact43 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact44 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < 0 ∨ 2 * r.d + r.Y < -1 := by
  normalize_fact b0 5

private theorem fact45 {r : Register} (b0 : Neg r 5 3) :
    r.T < r.X - r.M + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact46 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ r.d + r.X < -r.S := by
  normalize_fact b0 5

private theorem fact47 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.X := by
  normalize_fact b0 5

private theorem fact48 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - r.Y < 1 ∨ r.T < r.X - r.M + 1 := by
  normalize_fact b0 6

private theorem fact49 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.M - r.T < r.X - (r.T + r.T + -1) + r.d := by
  normalize_fact b0 6

private theorem fact50 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 ∨ 2 * (r.M - r.T) < r.X - (r.T + r.T + -1) + r.d := by
  normalize_fact b0 7

private theorem fact51 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X - r.M + r.n) := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + r.n) < 1 ∨ 2 * r.T < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact53 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - (-2 + 2 * r.T)) := by
  normalize_fact b0 0

private theorem fact54 {r : Register} (b0 : Neg r 7 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Neg r 7 3) :
    r.M - r.T < r.X - (r.T + r.T + -1) + r.n := by
  normalize_fact b0 0

private theorem fact56 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < -2 ∨ r.d + -(2 * (r.S + r.T)) + r.X < -r.S := by
  normalize_fact b0 3

private theorem fact57 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T < r.X - (r.M + r.T) + r.n ∨ 0 < r.Y + 1 + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact59 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (r.M + r.T) + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 1 + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact60 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < 1 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ r.Y + (-r.d + -r.n) + 2 + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact61 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < r.M + (r.S + r.T) + (r.S + r.T) ∨ r.Y + (-r.d + -r.n) + 2 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact62 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M) := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Hyp r) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 := by
  normalize_fact gap b0 6 1 0 0 0

private theorem fact65 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) < r.Y - r.M ∨ 0 < r.X + r.S + 1 := by
  normalize_fact b0 5

private theorem fact66 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M) < 1 ∨ r.S + r.T < r.X + r.S + 1 := by
  normalize_fact b0 6

private theorem fact67 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) := by
  normalize_fact b0 0

private theorem fact68 {r : Register} (b0 : Pos r 0) :
    r.Y < 1 + (r.M + 2 * (r.S + r.T)) ∨ -(2 * (-1 + (-r.S + -r.X))) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 1 4

private theorem fact69 {r : Register} (b0 : Pos r 0) :
    r.Y < r.M + 2 * (r.S + r.T) ∨ 1 + r.X ≤ -r.S := by
  normalize_fact b0 1 5

private theorem fact70 {r : Register} (b0 : Pos r 0) :
    1 < r.M + 2 * (r.S + r.T) - r.Y ∨ -(2 * (-1 + (-r.S + -r.X))) ≤ r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 1 6

private theorem fact71 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M) < 2 ∨ 2 * (r.S + r.T) < r.X + r.S + 1 := by
  normalize_fact b0 7

private theorem fact72 {r : Register} (b0 : Neg r 4 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact73 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n - r.M := by
  normalize_fact b0 0

private theorem fact74 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M - r.Y + 2 * (r.S + r.T) := by
  normalize_fact b0 4

private theorem fact76 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M - r.Y := by
  normalize_fact b0 5

private theorem fact77 {r : Register} (b0 : Pos r 0) :
    r.Y ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact78 {r : Register} (b0 : Pos r 0) :
    r.Y < 4 + (r.M + 2 * (r.S + r.T)) ∨ 4 * (r.M + (r.S + r.T) + (r.S + r.T)) ≤ 2 * (-1 + (-r.S + -r.X)) := by
  normalize_fact b0 1 1

private theorem fact79 {r : Register} (b0 : Pos r 0) :
    -2 < r.X + r.S + (r.d + -r.n) ∨ 2 * (r.M + 2 * (r.S + r.T)) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact80 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T ≤ 4 + (r.X + r.S + r.n) := by
  normalize_fact b0 0

private theorem fact81 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact82 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - (-2 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact83 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact84 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) ∨ 0 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 := by
  normalize_fact b0 5

private theorem fact85 {r : Register} (b0 : Pos r 0) :
    r.Y < 3 + (r.M + 2 * (r.S + r.T)) ∨ 3 * (r.M + (r.S + r.T) + (r.S + r.T)) ≤ 2 * (-1 + (-r.S + -r.X)) := by
  normalize_fact b0 1 2

private theorem fact86 {r : Register} (b0 : Pos r 0) :
    r.Y < 2 + (r.M + 2 * (r.S + r.T)) ∨ 1 + (r.M + (r.S + r.T) + (r.S + r.T)) + r.X ≤ -r.S := by
  normalize_fact b0 1 3

private theorem fact87 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X + r.S + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact88 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y + 2 * r.T := by
  normalize_fact b0 4

private theorem fact89 {r : Register} (b0 : Neg r 6 3) :
    r.T ≤ 4 + (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n) := by
  normalize_fact b0 0

private theorem fact90 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact91 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 0 ∨ r.d < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X := by
  normalize_fact b0 5

private theorem fact92 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S - (r.Y - (-2 + r.M + 1)) < 1 ∨ r.M - r.T < r.T - r.X := by
  normalize_fact b0 6

private theorem fact93 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T)) < 1 ∨ r.T < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 := by
  normalize_fact b0 6

private theorem fact94 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y := by
  normalize_fact b0 5

private theorem fact95 {r : Register} (b0 : Neg r 8 2) :
    r.X - r.T + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact96 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact97 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S < r.Y - (-2 + 2 * r.T) ∨ r.X + 1 < r.T + r.T := by
  normalize_fact b0 5

private theorem fact98 {r : Register} (b0 : Neg r 8 3) :
    r.M - r.T < r.X - r.T + r.n := by
  normalize_fact b0 0

private theorem fact99 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < 4 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ r.Y + (-r.d + -r.n) + 2 ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 1

private theorem fact100 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < 3 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ r.Y + (-r.d + -r.n) + 2 ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact101 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < 2 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ r.Y + (-r.d + -r.n) + 2 ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact102 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact103 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact104 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact105 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) < r.Y ∨ 2 * (-1 + (-r.S + -r.X)) < 0 := by
  normalize_fact b0 5

private theorem fact106 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - r.Y < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < -(2 * (-1 + (-r.S + -r.X))) := by
  normalize_fact b0 6

private theorem fact107 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 1 + 2 * (r.S + r.T) ∨ r.X + r.S + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact108 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 2 * (r.S + r.T) ∨ r.X + r.S + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact109 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X + r.S + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact110 {r : Register} (b0 : Pos r 1) :
    r.X + r.S + r.n < r.S + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact111 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact112 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S + (r.d + -r.n) < -1 ∨ -(2 * (r.S + r.T)) + -r.M + r.Y < -(2 * r.d) := by
  normalize_fact b0 4

private theorem fact113 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact114 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact115 {r : Register} (b0 : Pos r 1) :
    -2 < r.X + r.S + (r.d + -r.n) ∨ r.M - r.Y + 2 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact116 {r : Register} (b0 : Pos r 1) :
    -1 < r.X + r.S + (r.d + -r.n) ∨ r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact117 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) ≤ 4 + (r.X + r.S + r.n) := by
  normalize_fact b0 0

private theorem fact118 {r : Register} (b0 : Pos r 1) :
    r.X + r.S + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact119 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < -2 ∨ r.X + r.S + r.d < r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 3

private theorem fact120 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < -1 ∨ -r.T + -r.S + (-r.T + -r.S + -r.M) < -(2 * (r.X + r.S + r.d)) := by
  normalize_fact b0 4

private theorem fact121 {r : Register} (b0 : Pos r 2) :
    -2 < r.Y + 1 + (r.d - r.n) ∨ r.M + r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact122 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y + 1 + (r.d - r.n) ∨ -r.d + (r.M + r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact123 {r : Register} (b0 : Pos r 2) :
    -1 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact124 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact125 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact126 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.X - (r.M + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact127 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) < r.X + r.S + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 2 := by
  normalize_fact b0 5

private theorem fact128 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) - (r.X + r.S + r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y + (-r.d + -r.n) + 2 := by
  normalize_fact b0 6

private theorem fact129 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact130 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact131 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) + r.n < 1 + (r.S + r.T) ∨ r.Y + 1 + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact132 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) + r.n < r.S + r.T ∨ r.Y + 1 + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact133 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 0 ∨ 2 * (r.X + r.S + r.d) < 0 := by
  normalize_fact b0 5

private theorem fact134 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact135 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X + r.S + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact136 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact137 {r : Register} (b0 : Pos r 3) :
    r.X + r.S + r.n ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact138 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact139 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact140 {r : Register} (b0 : Pos r 4) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact141 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - r.Y < 2 ∨ 2 * (r.M + (r.S + r.T) + (r.S + r.T)) < -(2 * (-1 + (-r.S + -r.X))) := by
  normalize_fact b0 7

private theorem fact142 {r : Register} (b0 : Pos r 4) :
    r.Y + 2 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 1 0

private theorem fact143 {r : Register} (b0 : Pos r 5) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact144 {r : Register} (b0 : Pos r 5) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ 2 * r.T ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact145 {r : Register} (b0 : Pos r 5) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact146 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact147 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact148 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact149 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact150 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact151 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact152 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact153 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact154 {r : Register} (b0 : Pos r 7) :
    r.Y ≤ 2 * r.S + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact155 {r : Register} (b0 : Pos r 7) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact156 {r : Register} (b0 : Pos r 7) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact157 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact158 {r : Register} (b0 : Pos r 8) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact159 {r : Register} (b0 : Pos r 8) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact160 {r : Register} (b0 : Pos r 8) :
    r.Y ≤ 2 * r.S + 4 + (-2 + r.M + 1) := by
  normalize_fact b0 1 0

private theorem cell0 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact9 n20; have f10 := fact10 n20; have f11 := fact11 n30; have f12 := fact12 p
  have f13 := fact13 p; have f14 := fact14 p; have f15 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact17 n20
  have f8 := fact18 n31; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact7 h
  have f8 := fact20 h; have f9 := fact21 n10; have f10 := fact22 n32; have f11 := fact23 p
  have f12 := fact24 p; have f13 := fact14 p; have f14 := fact25 p; have f15 := fact26 h
  have f16 := fact27 h; have f17 := fact28 h; have f18 := fact29 h; have f19 := fact30 h
  have f20 := fact31 h; have f21 := fact32 h; have f22 := fact33 h; have f23 := fact34 h
  have f24 := fact6 h; have f25 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact27 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact28 h; have f10 := fact8 h; have f11 := fact9 n20; have f12 := fact10 n20
  have f13 := fact35 n20; have f14 := fact36 n33; have f15 := fact12 p; have f16 := fact13 p
  have f17 := fact15 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact7 h
  have f8 := fact21 n10; have f9 := fact37 n21; have f10 := fact38 p; have f11 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact7 h
  have f8 := fact20 h; have f9 := fact8 h; have f10 := fact21 n10; have f11 := fact39 n22
  have f12 := fact11 n30; have f13 := fact40 n50; have f14 := fact23 p; have f15 := fact24 p
  have f16 := fact12 p; have f17 := fact13 p; have f18 := fact14 p; have f19 := fact26 h
  have f20 := fact27 h; have f21 := fact28 h; have f22 := fact29 h; have f23 := fact30 h
  have f24 := fact31 h; have f25 := fact32 h; have f26 := fact33 h; have f27 := fact34 h
  have f28 := fact6 h; have f29 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact11 n30; have f7 := fact41 n51
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n30 : Neg r 3 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact7 h; have f7 := fact8 h
  have f8 := fact21 n10; have f9 := fact11 n30; have f10 := fact42 n52; have f11 := fact43 n52
  have f12 := fact23 p; have f13 := fact12 p; have f14 := fact13 p; have f15 := fact14 p
  have f16 := fact38 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact44 n22; have f6 := fact11 n30; have f7 := fact45 n53; have f8 := fact23 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact21 n10; have f9 := fact46 n10; have f10 := fact18 n31; have f11 := fact25 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact16 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact7 h; have f10 := fact20 h; have f11 := fact8 h; have f12 := fact21 n10
  have f13 := fact39 n22; have f14 := fact36 n33; have f15 := fact40 n50; have f16 := fact47 n50
  have f17 := fact24 p; have f18 := fact12 p; have f19 := fact13 p; have f20 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (n51 : Neg r 5 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact16 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact21 n10; have f9 := fact44 n22; have f10 := fact41 n51; have f11 := fact48 n51
  have f12 := fact49 n70; have f13 := fact50 n70; have f14 := fact23 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact36 n33; have f6 := fact43 n52; have f7 := fact23 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n53 : Neg r 5 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact20 h; have f10 := fact21 n10; have f11 := fact39 n22; have f12 := fact44 n22
  have f13 := fact36 n33; have f14 := fact51 n53; have f15 := fact52 n53; have f16 := fact50 n70
  have f17 := fact12 p; have f18 := fact13 p; have f19 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact7 h
  have f8 := fact21 n10; have f9 := fact39 n22; have f10 := fact53 n71; have f11 := fact38 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact36 n33; have f6 := fact54 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact20 h; have f10 := fact21 n10; have f11 := fact39 n22; have f12 := fact44 n22
  have f13 := fact55 n73; have f14 := fact12 p; have f15 := fact13 p; have f16 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact20 h; have f9 := fact56 n10; have f10 := fact57 n23; have f11 := fact58 n23
  have f12 := fact59 n23; have f13 := fact23 p; have f14 := fact60 p; have f15 := fact61 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact62 n11
  have f8 := fact63 n40; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact64 h
  have f9 := fact65 n11; have f10 := fact66 n11; have f11 := fact67 n41; have f12 := fact68 p
  have f13 := fact69 p; have f14 := fact70 p; have f15 := fact38 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact27 h; have f1 := fact19 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact28 h; have f10 := fact64 h; have f11 := fact65 n11; have f12 := fact66 n11
  have f13 := fact71 n11; have f14 := fact72 n42; have f15 := fact68 p; have f16 := fact69 p
  have f17 := fact38 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact20 h; have f8 := fact62 n11
  have f9 := fact73 n43; have f10 := fact61 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact74 n12
  have f9 := fact11 n30; have f10 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact75 n12; have f9 := fact76 n12; have f10 := fact18 n31; have f11 := fact77 p
  have f12 := fact78 p; have f13 := fact68 p; have f14 := fact38 p; have f15 := fact79 p
  have f16 := fact25 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact20 h; have f9 := fact75 n12; have f10 := fact22 n32; have f11 := fact14 p
  have f12 := fact68 p; have f13 := fact38 p; have f14 := fact79 p; have f15 := fact25 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact74 n12; have f7 := fact36 n33
  have f8 := fact15 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n21 : Neg r 2 1) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact7 h
  have f8 := fact80 n13; have f9 := fact37 n21; have f10 := fact11 n30; have f11 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact39 n22; have f10 := fact11 n30; have f11 := fact40 n50; have f12 := fact13 p
  have f13 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact7 h; have f7 := fact8 h
  have f8 := fact80 n13; have f9 := fact11 n30; have f10 := fact42 n52; have f11 := fact43 n52
  have f12 := fact23 p; have f13 := fact13 p; have f14 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact20 h; have f9 := fact58 n23; have f10 := fact11 n30; have f11 := fact23 p
  have f12 := fact60 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact18 n31; have f7 := fact81 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact63 n40; have f7 := fact82 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact67 n41; have f7 := fact83 n60
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact64 h; have f9 := fact80 n13; have f10 := fact18 n31; have f11 := fact67 n41
  have f12 := fact84 n61; have f13 := fact82 n81; have f14 := fact77 p; have f15 := fact78 p
  have f16 := fact85 p; have f17 := fact86 p; have f18 := fact68 p; have f19 := fact69 p
  have f20 := fact70 p; have f21 := fact38 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact80 n13; have f9 := fact87 n13; have f10 := fact18 n31; have f11 := fact67 n41
  have f12 := fact88 n62; have f13 := fact82 n81; have f14 := fact77 p; have f15 := fact78 p
  have f16 := fact85 p; have f17 := fact86 p; have f18 := fact68 p; have f19 := fact69 p
  have f20 := fact38 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact16 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact20 h; have f9 := fact64 h; have f10 := fact18 n31; have f11 := fact67 n41
  have f12 := fact89 n63; have f13 := fact90 n63; have f14 := fact82 n81; have f15 := fact77 p
  have f16 := fact78 p; have f17 := fact68 p; have f18 := fact69 p; have f19 := fact70 p
  have f20 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact80 n13; have f7 := fact87 n13
  have f8 := fact72 n42; have f9 := fact83 n60; have f10 := fact91 n60; have f11 := fact92 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact7 h; have f7 := fact64 h
  have f8 := fact80 n13; have f9 := fact72 n42; have f10 := fact84 n61; have f11 := fact93 n61
  have f12 := fact69 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact7 h; have f7 := fact80 n13
  have f8 := fact87 n13; have f9 := fact72 n42; have f10 := fact94 n62; have f11 := fact92 n81
  have f12 := fact69 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact16 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact18 n31; have f9 := fact72 n42; have f10 := fact89 n63; have f11 := fact90 n63
  have f12 := fact77 p; have f13 := fact78 p; have f14 := fact68 p; have f15 := fact69 p
  have f16 := fact15 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n81 : Neg r 8 1) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact34 h; have f2 := fact16 h; have f3 := fact0 h
  have f4 := fact1 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact20 h; have f10 := fact80 n13; have f11 := fact18 n31; have f12 := fact73 n43
  have f13 := fact82 n81; have f14 := fact77 p; have f15 := fact78 p; have f16 := fact85 p
  have f17 := fact86 p; have f18 := fact68 p; have f19 := fact69 p; have f20 := fact70 p
  have f21 := fact60 p; have f22 := fact61 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact80 n13
  have f9 := fact87 n13; have f10 := fact95 n82; have f11 := fact69 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact17 n20; have f8 := fact18 n31
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact37 n21; have f7 := fact63 n40
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact18 n31; have f7 := fact96 n70
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact63 n40; have f6 := fact97 n71; have f7 := fact98 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact54 n72; have f6 := fact98 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact44 n22; have f6 := fact55 n73; have f7 := fact23 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact59 n23; have f7 := fact18 n31; have f8 := fact63 n40
  have f9 := fact61 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact67 n41; have f6 := fact98 n83; have f7 := fact70 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact72 n42; have f6 := fact98 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact18 n31; have f7 := fact73 n43; have f8 := fact61 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact7 h
  have f8 := fact20 h; have f9 := fact80 n13; have f10 := fact22 n32; have f11 := fact15 p
  have f12 := fact26 h; have f13 := fact27 h; have f14 := fact28 h; have f15 := fact29 h
  have f16 := fact30 h; have f17 := fact31 h; have f18 := fact32 h; have f19 := fact33 h
  have f20 := fact34 h; have f21 := fact6 h; have f22 := fact16 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact27 h; have f1 := fact19 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact7 h; have f10 := fact8 h; have f11 := fact80 n13; have f12 := fact9 n20
  have f13 := fact10 n20; have f14 := fact35 n20; have f15 := fact36 n33; have f16 := fact63 n40
  have f17 := fact24 p; have f18 := fact12 p; have f19 := fact13 p; have f20 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact39 n22; have f10 := fact36 n33; have f11 := fact40 n50; have f12 := fact47 n50
  have f13 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n51 : Neg r 5 1) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact16 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact44 n22; have f9 := fact36 n33; have f10 := fact41 n51; have f11 := fact48 n51
  have f12 := fact49 n70; have f13 := fact50 n70; have f14 := fact23 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n53 : Neg r 5 3) (n70 : Neg r 7 0) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact39 n22; have f9 := fact44 n22; have f10 := fact36 n33; have f11 := fact52 n53
  have f12 := fact50 n70; have f13 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact36 n33; have f6 := fact63 n40; have f7 := fact97 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact39 n22; have f9 := fact44 n22; have f10 := fact36 n33; have f11 := fact55 n73
  have f12 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact16 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact20 h; have f10 := fact58 n23; have f11 := fact59 n23; have f12 := fact36 n33
  have f13 := fact63 n40; have f14 := fact24 p; have f15 := fact12 p; have f16 := fact15 p
  have f17 := fact99 p; have f18 := fact100 p; have f19 := fact101 p; have f20 := fact60 p
  have f21 := fact61 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact36 n33; have f6 := fact67 n41; have f7 := fact70 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact36 n33; have f6 := fact72 n42; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact9 n20
  have f9 := fact73 n43; have f10 := fact12 p; have f11 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact20 h; have f10 := fact37 n21; have f11 := fact36 n33; have f12 := fact73 n43
  have f13 := fact23 p; have f14 := fact68 p; have f15 := fact69 p; have f16 := fact70 p
  have f17 := fact15 p; have f18 := fact61 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n43 : Neg r 4 3) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact7 h
  have f8 := fact80 n13; have f9 := fact39 n22; have f10 := fact73 n43; have f11 := fact26 h
  have f12 := fact27 h; have f13 := fact28 h; have f14 := fact29 h; have f15 := fact30 h
  have f16 := fact31 h; have f17 := fact32 h; have f18 := fact33 h; have f19 := fact34 h
  have f20 := fact6 h; have f21 := fact16 h; have f22 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact16 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact7 h; have f10 := fact20 h; have f11 := fact58 n23; have f12 := fact36 n33
  have f13 := fact73 n43; have f14 := fact23 p; have f15 := fact12 p; have f16 := fact86 p
  have f17 := fact68 p; have f18 := fact69 p; have f19 := fact70 p; have f20 := fact15 p
  have f21 := fact99 p; have f22 := fact100 p; have f23 := fact101 p; have f24 := fact60 p
  have f25 := fact61 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact102 n00
  have f8 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact104 n01; have f10 := fact105 n01; have f11 := fact106 n01; have f12 := fact107 p
  have f13 := fact108 p; have f14 := fact109 p; have f15 := fact110 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact20 h; have f10 := fact111 n02; have f11 := fact112 n02; have f12 := fact113 n02
  have f13 := fact114 p; have f14 := fact107 p; have f15 := fact109 p; have f16 := fact115 p
  have f17 := fact116 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact117 n03
  have f8 := fact109 p; have f9 := fact118 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 2) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact102 n00; have f10 := fact119 n00; have f11 := fact120 n00; have f12 := fact121 p
  have f13 := fact122 p; have f14 := fact123 p; have f15 := fact124 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 2) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact104 n01
  have f8 := fact125 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 2) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact111 n02
  have f8 := fact126 p; have f9 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 2) : False := by
  have f0 := fact19 h; have f1 := fact16 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact20 h; have f10 := fact117 n03; have f11 := fact127 n03; have f12 := fact128 n03
  have f13 := fact121 p; have f14 := fact129 p; have f15 := fact130 p; have f16 := fact124 p
  have f17 := fact131 p; have f18 := fact132 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact133 n00; have f5 := fact134 p; have f6 := fact135 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact7 h; have f7 := fact104 n01
  have f8 := fact136 p; have f9 := fact135 p; have f10 := fact137 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact113 n02; have f5 := fact134 p; have f6 := fact135 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact7 h; have f7 := fact117 n03
  have f8 := fact135 p; have f9 := fact137 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact7 h; have f7 := fact102 n00
  have f8 := fact138 p; have f9 := fact139 p; have f10 := fact140 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact141 n01; have f5 := fact142 p; have f6 := fact140 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact7 h; have f7 := fact111 n02
  have f8 := fact139 p; have f9 := fact140 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact128 n03; have f5 := fact142 p; have f6 := fact140 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact102 n00; have f9 := fact120 n00; have f10 := fact143 p; have f11 := fact144 p
  have f12 := fact145 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact7 h; have f1 := fact28 h; have f2 := fact104 n01; have f3 := fact146 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact7 h; have f1 := fact28 h; have f2 := fact111 n02; have f3 := fact147 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact117 n03; have f9 := fact145 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 6) : False := by
  have f0 := fact7 h; have f1 := fact28 h; have f2 := fact102 n00; have f3 := fact148 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 6) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact104 n01; have f9 := fact106 n01; have f10 := fact149 p; have f11 := fact150 p
  have f12 := fact151 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 6) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact111 n02; have f9 := fact150 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 6) : False := by
  have f0 := fact7 h; have f1 := fact28 h; have f2 := fact117 n03; have f3 := fact152 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact102 n00; have f7 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact20 h; have f7 := fact104 n01
  have f8 := fact154 p; have f9 := fact155 p; have f10 := fact156 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact111 n02; have f7 := fact153 p
  have f8 := fact154 p; have f9 := fact155 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact117 n03
  have f8 := fact153 p; have f9 := fact154 p; have f10 := fact156 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact102 n00
  have f8 := fact157 p; have f9 := fact158 p; have f10 := fact159 p; have f11 := fact26 h
  have f12 := fact27 h; have f13 := fact28 h; have f14 := fact7 h; have f15 := fact29 h
  have f16 := fact30 h; have f17 := fact31 h; have f18 := fact32 h; have f19 := fact33 h
  have f20 := fact34 h; have f21 := fact6 h; have f22 := fact16 h; have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 8) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact104 n01; have f7 := fact160 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact19 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact111 n02
  have f8 := fact157 p; have f9 := fact160 p; have f10 := fact158 p; have f11 := fact26 h
  have f12 := fact27 h; have f13 := fact28 h; have f14 := fact7 h; have f15 := fact29 h
  have f16 := fact30 h; have f17 := fact31 h; have f18 := fact32 h; have f19 := fact33 h
  have f20 := fact34 h; have f21 := fact6 h; have f22 := fact16 h; have f23 := fact20 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact16 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact117 n03; have f7 := fact157 p
  have f8 := fact160 p; have f9 := fact159 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n20 : Neg r 2 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell0 h n20 n30 p
  · exact cell1 h n20 n31
  · exact cell2 h n10 n32 p
  · exact cell3 h n20 n33 p

private theorem cover1 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell5 h n10 n22 n30 n50 p
  · exact cell6 h n30 n51
  · exact cell7 h n10 n30 n52 p
  · exact cell8 h n22 n30 n53 p

private theorem cover2 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n70 : Neg r 7 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell10 h n10 n22 n33 n50 p
  · exact cell11 h n10 n22 n51 n70 p
  · exact cell12 h n33 n52 p
  · exact cell13 h n10 n22 n33 n53 n70 p

private theorem cover3 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover2 h n10 n22 n33 n70 o5 p
  · exact cell14 h n10 n22 n71 p
  · exact cell15 h n33 n72
  · exact cell16 h n10 n22 n73 p

private theorem cover4 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover1 h n10 n22 n30 o5 p
  · exact cell9 h n10 n31 p
  · exact cell2 h n10 n32 p
  · exact cover3 h n10 n22 n33 o5 o7 p

private theorem cover5 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (o2 : Outside r 2) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover0 h n10 n20 o3 p
  · exact cell4 h n10 n21 p
  · exact cover4 h n10 n22 o3 o5 o7 p
  · exact cell17 h n10 n23 p

private theorem cover6 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell18 h n11 n40
  · exact cell19 h n11 n41 p
  · exact cell20 h n11 n42 p
  · exact cell21 h n11 n43 p

private theorem cover7 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell22 h n12 n30 p
  · exact cell23 h n12 n31 p
  · exact cell24 h n12 n32 p
  · exact cell25 h n12 n33 p

private theorem cover8 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell27 h n22 n30 n50 p
  · exact cell6 h n30 n51
  · exact cell28 h n13 n30 n52 p
  · exact cell8 h n22 n30 n53 p

private theorem cover9 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (o2 : Outside r 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell0 h n20 n30 p
  · exact cell26 h n13 n21 n30 p
  · exact cover8 h n13 n22 n30 o5 p
  · exact cell29 h n23 n30 p

private theorem cover10 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell32 h n41 n60
  · exact cell33 h n13 n31 n41 n61 n81 p
  · exact cell34 h n13 n31 n41 n62 n81 p
  · exact cell35 h n31 n41 n63 n81 p

private theorem cover11 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n81 : Neg r 8 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell36 h n13 n42 n60 n81
  · exact cell37 h n13 n42 n61 p
  · exact cell38 h n13 n42 n62 n81 p
  · exact cell39 h n31 n42 n63 p

private theorem cover12 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n81 : Neg r 8 1) (o4 : Outside r 4) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell31 h n40 n81
  · exact cover10 h n13 n31 n41 n81 o6 p
  · exact cover11 h n13 n31 n42 n81 o6 p
  · exact cell40 h n13 n31 n43 n81 p

private theorem cover13 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell44 h n31 n70
  · exact cell45 h n40 n71 n83
  · exact cell46 h n72 n83
  · exact cell47 h n22 n73 p

private theorem cover14 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (o2 : Outside r 2) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell42 h n20 n31
  · exact cell43 h n21 n40
  · exact cover13 h n22 n31 n40 n83 o7 p
  · exact cell48 h n23 n31 n40 p

private theorem cover15 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n83 : Neg r 8 3) (o2 : Outside r 2) (o4 : Outside r 4) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover14 h n31 n40 n83 o2 o7 p
  · exact cell49 h n41 n83 p
  · exact cell50 h n42 n83
  · exact cell51 h n31 n43 p

private theorem cover16 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell30 h n31 n80
  · exact cover12 h n13 n31 n81 o4 o6 p
  · exact cell41 h n13 n82 p
  · exact cover15 h n31 n83 o2 o4 o7 p

private theorem cover17 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n70 : Neg r 7 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell54 h n22 n33 n50 p
  · exact cell55 h n22 n33 n51 n70 p
  · exact cell12 h n33 n52 p
  · exact cell56 h n22 n33 n53 n70 p

private theorem cover18 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cover17 h n22 n33 n70 o5 p
  · exact cell57 h n33 n40 n71
  · exact cell15 h n33 n72
  · exact cell58 h n22 n33 n73 p

private theorem cover19 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (o2 : Outside r 2) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell53 h n13 n20 n33 n40 p
  · exact cell43 h n21 n40
  · exact cover18 h n22 n33 n40 o5 o7 p
  · exact cell59 h n23 n33 n40 p

private theorem cover20 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell62 h n20 n43 p
  · exact cell63 h n21 n33 n43 p
  · exact cell64 h n13 n22 n43
  · exact cell65 h n23 n33 n43 p

private theorem cover21 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover19 h n13 n33 n40 o2 o5 o7 p
  · exact cell60 h n33 n41 p
  · exact cell61 h n33 n42
  · exact cover20 h n13 n33 n43 o2 p

private theorem cover22 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover9 h n13 n30 o2 o5 p
  · exact cover16 h n13 n31 o2 o4 o6 o7 o8 p
  · exact cell52 h n13 n32 p
  · exact cover21 h n13 n33 o2 o4 o5 o7 p

private theorem cover23 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover5 h n10 o2 o3 o5 o7 p
  · exact cover6 h n11 o4 p
  · exact cover7 h n12 o3 p
  · exact cover22 h n13 o2 o3 o4 o5 o6 o7 o8 p

private theorem cover24 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell66 h n00 p
  · exact cell67 h n01 p
  · exact cell68 h n02 p
  · exact cell69 h n03 p

private theorem cover25 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 2) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell70 h n00 p
  · exact cell71 h n01 p
  · exact cell72 h n02 p
  · exact cell73 h n03 p

private theorem cover26 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell74 h n00 p
  · exact cell75 h n01 p
  · exact cell76 h n02 p
  · exact cell77 h n03 p

private theorem cover27 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 4) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell78 h n00 p
  · exact cell79 h n01 p
  · exact cell80 h n02 p
  · exact cell81 h n03 p

private theorem cover28 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell82 h n00 p
  · exact cell83 h n01 p
  · exact cell84 h n02 p
  · exact cell85 h n03 p

private theorem cover29 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 6) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell86 h n00 p
  · exact cell87 h n01 p
  · exact cell88 h n02 p
  · exact cell89 h n03 p

private theorem cover30 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell90 h n00 p
  · exact cell91 h n01 p
  · exact cell92 h n02 p
  · exact cell93 h n03 p

private theorem cover31 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell94 h n00 p
  · exact cell95 h n01 p
  · exact cell96 h n02 p
  · exact cell97 h n03 p

private theorem valid {r : Register} (h : Regular r false 1) (i : Fin 9) (j : Fin 4) :
    ((Piece r i.val).line r true 1 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,corrected,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk,Fin.ext_iff] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r true 1) :
    (Piece r 1).contains r true 1 ∨ (Piece r 2).contains r true 1 ∨ (Piece r 3).contains r true 1 ∨ (Piece r 4).contains r true 1 ∨ (Piece r 5).contains r true 1 ∨ (Piece r 6).contains r true 1 ∨ (Piece r 7).contains r true 1 ∨ (Piece r 8).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r true 1 (valid h.regular 0) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover23 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r true 1 (valid h.regular 1) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover24 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r true 1 (valid h.regular 2) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover25 h (outside 0 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r true 1 (valid h.regular 3) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover26 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r true 1 (valid h.regular 4) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 0 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r true 1 (valid h.regular 5) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover28 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r true 1 (valid h.regular 6) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover29 h (outside 0 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r true 1 (valid h.regular 7) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover30 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r true 1 (valid h.regular 8) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover31 h (outside 0 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r false 1) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 9, (corrected r false (-1) false i.val).lattice r (-1) true 1) :
    ((corrected r false (-1) false 0).contains r true 1) ↔ ∃ i : Fin 8, (corrected r false (-1) false (i.val+1)).contains r true 1 := by
  let h : Hyp r := ⟨regular,multiple,lattice⟩
  constructor
  · intro p
    have hit := inclusion0 h p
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

end FLatticePaper.Tiles.CorrectedRegisterShortTwoDirectMidOdd
