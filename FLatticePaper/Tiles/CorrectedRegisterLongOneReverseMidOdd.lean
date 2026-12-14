import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The elongated corrected diagram, with prefix letter 1, previous sign 1,
sector 1, and odd physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterLongOneReverseMidOdd

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r true 1 true i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r true 1 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r true 1 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r true 1
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 10, (Piece r i.val).lattice r (-1) true 1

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
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact2 {r : Register} (b0 : Hyp r) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact3 {r : Register} (b0 : Hyp r) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact4 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact5 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact6 {r : Register} (b0 : Hyp r) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact7 {r : Register} (b0 : Hyp r) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact8 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact9 {r : Register} (b0 : Neg r 3 0) :
    r.Y + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact10 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d < r.M - r.X + r.T := by
  normalize_fact b0 4

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + (r.d - r.n) ∨ -r.S + -r.X + 4 * (r.M + (r.S + r.T)) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + (r.d - r.n) ∨ -r.S + -r.X + 3 * (r.M + (r.S + r.T)) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact14 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + (r.d - r.n) ∨ -r.S + -r.X + 2 * (r.M + (r.S + r.T)) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact15 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.M + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact16 {r : Register} (b0 : Pos r 0) :
    r.Y ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact17 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n ≤ r.M + (r.S + r.T) + 4 := by
  normalize_fact b0 3 0

private theorem fact18 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact19 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact20 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact21 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X + r.S + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact22 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact23 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact24 {r : Register} (b0 : Neg r 5 3) :
    r.T < r.X - r.M + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < 1 + (r.M + (r.S + r.T)) ∨ r.Y + (-r.d + -r.n) + 1 + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact26 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y := by
  normalize_fact b0 0

private theorem fact27 {r : Register} (b0 : Neg r 3 2) :
    r.X + r.S + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact28 {r : Register} (b0 : Pos r 0) :
    -1 < r.X + r.S + (r.d + -r.n) ∨ -(2 * r.d) + -r.Y + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact29 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact30 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact31 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact32 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact33 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact34 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact35 {r : Register} (b0 : Hyp r) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact36 {r : Register} (b0 : Hyp r) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact37 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact38 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X + r.S + r.n - r.M := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.X := by
  normalize_fact b0 5

private theorem fact40 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact41 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) < 1 ∨ r.d + (r.S + r.T) < r.M + r.T - r.X := by
  normalize_fact b0 6

private theorem fact42 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X - r.M + r.n) < 1 ∨ 2 * r.T < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact43 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < 4 + (r.M + (r.S + r.T)) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 1

private theorem fact44 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < 3 + (r.M + (r.S + r.T)) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact45 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < 2 + (r.M + (r.S + r.T)) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact46 {r : Register} (b0 : Pos r 0) :
    r.X + r.S + r.n < r.M + (r.S + r.T) ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact47 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + r.M)) := by
  normalize_fact b0 0

private theorem fact48 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y - (-1 + r.M)) < -1 ∨ -r.T < r.X - (r.M + r.T) + 1 + r.S := by
  normalize_fact b0 4

private theorem fact49 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) < r.Y - (-1 + r.M) ∨ 0 < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 5

private theorem fact50 {r : Register} (b0 : Pos r 0) :
    r.Y < 2 + (r.M + 2 * (r.S + r.T)) ∨ r.X + r.S + 1 ≤ -(2 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 3

private theorem fact51 {r : Register} (b0 : Pos r 0) :
    r.Y < 1 + (r.M + 2 * (r.S + r.T)) ∨ r.X + r.S + 1 + r.M + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact52 {r : Register} (b0 : Pos r 0) :
    r.Y < r.M + 2 * (r.S + r.T) ∨ r.X + r.S + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact53 {r : Register} (b0 : Pos r 0) :
    -2 < r.X + r.S + (r.d + -r.n) ∨ 2 * (r.M + 2 * (r.S + r.T)) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact54 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact56 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact57 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Pos r 0) :
    -4 < r.X + r.S + (r.d + -r.n) ∨ 4 * (r.M + 2 * (r.S + r.T)) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 1

private theorem fact59 {r : Register} (b0 : Pos r 0) :
    -3 < r.X + r.S + (r.d + -r.n) ∨ 3 * (r.M + 2 * (r.S + r.T)) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact60 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - r.Y < -1 ∨ -r.T < r.X - r.M + 1 := by
  normalize_fact b0 4

private theorem fact61 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - r.Y < 1 ∨ r.T < r.X - r.M + 1 := by
  normalize_fact b0 6

private theorem fact62 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) < -1 ∨ r.d < r.T + -1 + (r.M - r.T) - r.X + r.T := by
  normalize_fact b0 4

private theorem fact63 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) < 1 ∨ r.d + r.T < r.T + -1 + (r.M - r.T) - r.X := by
  normalize_fact b0 6

private theorem fact64 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ r.d + r.X < -r.S := by
  normalize_fact b0 5

private theorem fact66 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M) := by
  normalize_fact b0 0

private theorem fact67 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M - r.Y := by
  normalize_fact b0 5

private theorem fact68 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact69 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - (r.M + -1) - r.M) := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X + r.S + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact71 {r : Register} (b0 : Neg r 7 2) :
    r.X - r.T + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact72 {r : Register} (b0 : Neg r 7 3) :
    r.T < r.X - r.T + r.n := by
  normalize_fact b0 0

private theorem fact73 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < 1 ∨ 2 * r.d + 2 * (r.S + r.T) < -1 + r.M - r.Y := by
  normalize_fact b0 6

private theorem fact74 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X - r.M + r.n) := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) - r.M) := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Neg r 8 2) :
    r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact77 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M - r.Y + 2 * (r.S + r.T) := by
  normalize_fact b0 4

private theorem fact78 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) < 0 ∨ r.d < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X := by
  normalize_fact b0 5

private theorem fact79 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M + -1) - r.M) < 1 ∨ r.T < r.X - r.T := by
  normalize_fact b0 6

private theorem fact80 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M)) := by
  normalize_fact b0 0

private theorem fact81 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y := by
  normalize_fact b0 5

private theorem fact82 {r : Register} (b0 : Neg r 6 3) :
    r.T ≤ 4 + (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n) := by
  normalize_fact b0 0

private theorem fact83 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T ≤ 4 + (r.X + r.S + r.n) := by
  normalize_fact b0 0

private theorem fact84 {r : Register} (b0 : Neg r 8 3) :
    r.T < r.X - (r.T + -1 + (r.M - r.T)) + r.n := by
  normalize_fact b0 0

private theorem fact85 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2) := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Neg r 4 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact87 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact88 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) < -1 ∨ r.d < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + r.T := by
  normalize_fact b0 4

private theorem fact89 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) < 1 ∨ r.d + r.T < r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X := by
  normalize_fact b0 6

private theorem fact90 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) < r.Y - r.M ∨ 0 < r.X + r.S + 1 := by
  normalize_fact b0 5

private theorem fact91 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M) < 1 ∨ r.S + r.T < r.X + r.S + 1 := by
  normalize_fact b0 6

private theorem fact92 {r : Register} (b0 : Pos r 0) :
    r.Y < 4 + (r.M + 2 * (r.S + r.T)) ∨ r.X + r.S + 1 ≤ -(4 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 1

private theorem fact93 {r : Register} (b0 : Pos r 0) :
    r.Y < 3 + (r.M + 2 * (r.S + r.T)) ∨ r.X + r.S + 1 ≤ -(3 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 2

private theorem fact94 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact95 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n) < -3 ∨ -(3 * (2 * r.T)) < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 2

private theorem fact96 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact97 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n - r.M := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact99 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < -2 ∨ r.d + -(2 * (r.S + r.T)) + r.X < -r.S := by
  normalize_fact b0 3

private theorem fact100 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) + r.X < -r.S := by
  normalize_fact b0 4

private theorem fact101 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact102 {r : Register} (b0 : Pos r 9) :
    -4 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.M + (r.S + r.T)) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact103 {r : Register} (b0 : Pos r 9) :
    -3 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.M + (r.S + r.T)) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact104 {r : Register} (b0 : Pos r 9) :
    -2 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M + (r.S + r.T)) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact105 {r : Register} (b0 : Pos r 9) :
    -1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ -r.d + (r.T - r.X) + r.M + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact106 {r : Register} (b0 : Pos r 9) :
    r.Y ≤ r.M + 2 * (r.S + r.T) + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact107 {r : Register} (b0 : Pos r 9) :
    -1 < r.X - r.T + (r.d + -r.n) ∨ -(2 * r.d) + (r.M - 1 - r.Y) + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact108 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n ≤ r.M + (r.S + r.T) + 4 := by
  normalize_fact b0 3 0

private theorem fact109 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < 2 + (r.M + (r.S + r.T)) ∨ r.Y - (r.M - 1) + (-r.d + -r.n) + 1 ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact110 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < 1 + (r.M + (r.S + r.T)) ∨ r.Y - (r.M - 1) + (-r.d + -r.n) + 1 + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact111 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) ∨ 0 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 := by
  normalize_fact b0 5

private theorem fact112 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) < 2 + (r.M + 2 * (r.S + r.T)) ∨ r.X - r.T + 1 ≤ -(2 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 3

private theorem fact113 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) < 1 + (r.M + 2 * (r.S + r.T)) ∨ r.X - r.T + 1 + r.M + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact114 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) < r.M + 2 * (r.S + r.T) ∨ r.X - r.T + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact115 {r : Register} (b0 : Pos r 9) :
    -4 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact116 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y + 2 * r.T := by
  normalize_fact b0 4

private theorem fact117 {r : Register} (b0 : Pos r 9) :
    -2 < r.X - r.T + (r.d + -r.n) ∨ r.M - 1 - r.Y + 2 * (r.M + 2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact118 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M)) < 1 ∨ r.T < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 := by
  normalize_fact b0 6

private theorem fact119 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M) < 2 ∨ 2 * (r.S + r.T) < r.X + r.S + 1 := by
  normalize_fact b0 7

private theorem fact120 {r : Register} (b0 : Pos r 9) :
    -4 < r.X - r.T + (r.d + -r.n) ∨ r.M - 1 - r.Y + 4 * (r.M + 2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 1

private theorem fact121 {r : Register} (b0 : Pos r 9) :
    -3 < r.X - r.T + (r.d + -r.n) ∨ r.M - 1 - r.Y + 3 * (r.M + 2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact122 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) < 4 + (r.M + 2 * (r.S + r.T)) ∨ r.X - r.T + 1 ≤ -(4 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 1

private theorem fact123 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < r.M + (r.S + r.T) ∨ r.Y - (r.M - 1) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact124 {r : Register} (b0 : Neg r 1 2) :
    r.X + r.S + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact125 {r : Register} (b0 : Pos r 9) :
    r.Y - (r.M - 1) < 3 + (r.M + 2 * (r.S + r.T)) ∨ r.X - r.T + 1 ≤ -(3 * (r.M + (r.S + r.T))) := by
  normalize_fact b0 1 2

private theorem fact126 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < 4 + (r.M + (r.S + r.T)) ∨ r.Y - (r.M - 1) + (-r.d + -r.n) + 1 ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 1

private theorem fact127 {r : Register} (b0 : Pos r 9) :
    r.X - r.T + r.n < 3 + (r.M + (r.S + r.T)) ∨ r.Y - (r.M - 1) + (-r.d + -r.n) + 1 ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact128 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X + r.S + r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - r.M + (-r.d + -r.n) + 1 := by
  normalize_fact b0 7

private theorem fact129 {r : Register} (b0 : Neg r 2 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < 0 ∨ 2 * r.d < -1 + r.M - r.Y := by
  normalize_fact b0 5

private theorem fact130 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (r.M + r.T) + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (-1 + r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact131 {r : Register} (b0 : Neg r 8 0) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) < 0 ∨ r.d < r.T + -1 + (r.M - r.T) - r.X := by
  normalize_fact b0 5

private theorem fact132 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T < r.X - (r.M + r.T) + r.n ∨ 0 < r.Y - (-1 + r.M) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact133 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - r.Y < 2 ∨ 2 * r.T < r.X - r.M + 1 := by
  normalize_fact b0 7

private theorem fact134 {r : Register} (b0 : Neg r 5 2) :
    r.X - r.M + (r.d + -r.n) < -1 ∨ r.Y + 2 * r.d < 2 * r.T := by
  normalize_fact b0 4

private theorem fact135 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) < r.M + r.T - r.X := by
  normalize_fact b0 4

private theorem fact136 {r : Register} (b0 : Neg r 2 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) < 0 ∨ r.d < r.M + r.T - r.X := by
  normalize_fact b0 5

private theorem fact137 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact138 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact139 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact140 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) < r.Y ∨ 0 < r.X + r.S + 1 := by
  normalize_fact b0 5

private theorem fact141 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - r.Y < 1 ∨ r.M + (r.S + r.T) < r.X + r.S + 1 := by
  normalize_fact b0 6

private theorem fact142 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 1 + 2 * (r.S + r.T) ∨ r.X + r.S + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact143 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 2 * (r.S + r.T) ∨ r.X + r.S + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact144 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X + r.S + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact145 {r : Register} (b0 : Pos r 1) :
    r.X + r.S + r.n < r.S + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact146 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact147 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S + (r.d + -r.n) < -1 ∨ -(2 * (r.S + r.T)) + -r.M + r.Y < -(2 * r.d) := by
  normalize_fact b0 4

private theorem fact148 {r : Register} (b0 : Neg r 0 2) :
    r.X + r.S + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact149 {r : Register} (b0 : Pos r 1) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ -r.d + (-r.S + -r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact150 {r : Register} (b0 : Pos r 1) :
    -2 < r.X + r.S + (r.d + -r.n) ∨ r.M - r.Y + 2 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact151 {r : Register} (b0 : Pos r 1) :
    -1 < r.X + r.S + (r.d + -r.n) ∨ r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact152 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) ≤ 4 + (r.X + r.S + r.n) := by
  normalize_fact b0 0

private theorem fact153 {r : Register} (b0 : Pos r 1) :
    r.X + r.S + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact154 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact155 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S + -r.M) < r.T - r.X := by
  normalize_fact b0 4

private theorem fact156 {r : Register} (b0 : Neg r 9 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact157 {r : Register} (b0 : Pos r 2) :
    -2 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M + r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact158 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ -r.d + (r.M + r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact159 {r : Register} (b0 : Pos r 2) :
    -1 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact160 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact161 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact162 {r : Register} (b0 : Pos r 2) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (-1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact163 {r : Register} (b0 : Neg r 9 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact164 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.X - (r.M + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact165 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) ≤ 4 + (r.X - r.T + r.n) := by
  normalize_fact b0 0

private theorem fact166 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) < r.X - r.T + r.n ∨ 0 < r.Y - (r.M - 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact167 {r : Register} (b0 : Neg r 9 3) :
    r.M + (r.S + r.T) - (r.X - r.T + r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y - (r.M - 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact168 {r : Register} (b0 : Pos r 2) :
    r.Y - (-1 + r.M) < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact169 {r : Register} (b0 : Pos r 2) :
    r.Y - (-1 + r.M) < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact170 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) + r.n < 1 + (r.S + r.T) ∨ r.Y - (-1 + r.M) + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact171 {r : Register} (b0 : Pos r 2) :
    r.X - (r.M + r.T) + r.n < r.S + r.T ∨ r.Y - (-1 + r.M) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact172 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d + r.X < -r.S := by
  normalize_fact b0 5

private theorem fact173 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact174 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X + r.S + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact175 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact176 {r : Register} (b0 : Pos r 3) :
    r.X + r.S + r.n ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact177 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact178 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact179 {r : Register} (b0 : Pos r 4) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact180 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) - (r.Y - (r.M - 1)) < 1 ∨ r.M + (r.S + r.T) < r.X - r.T + 1 := by
  normalize_fact b0 6

private theorem fact181 {r : Register} (b0 : Pos r 4) :
    r.Y ≤ r.M + (r.M + 2 * (r.S + r.T) + -2) := by
  normalize_fact b0 1 0

private theorem fact182 {r : Register} (b0 : Neg r 0 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S + -r.M) + r.X < -r.S := by
  normalize_fact b0 4

private theorem fact183 {r : Register} (b0 : Pos r 5) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact184 {r : Register} (b0 : Pos r 5) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact185 {r : Register} (b0 : Pos r 5) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ 2 * r.T ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact186 {r : Register} (b0 : Pos r 5) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact187 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact188 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact189 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) < r.X + r.S + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact190 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) - (r.X + r.S + r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact191 {r : Register} (b0 : Pos r 5) :
    r.Y < 2 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact192 {r : Register} (b0 : Pos r 5) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact193 {r : Register} (b0 : Pos r 5) :
    r.X - r.M + r.n < 1 + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact194 {r : Register} (b0 : Pos r 5) :
    r.X - r.M + r.n < r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact195 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact196 {r : Register} (b0 : Neg r 9 1) :
    r.M + 2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ 0 < r.X - r.T + 1 := by
  normalize_fact b0 5

private theorem fact197 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact198 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact199 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact200 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact201 {r : Register} (b0 : Neg r 9 2) :
    r.X - r.T + (r.d + -r.n) < -1 ∨ 2 * r.d + (-(2 * (r.S + r.T)) + -r.M) < r.M - 1 - r.Y := by
  normalize_fact b0 4

private theorem fact202 {r : Register} (b0 : Neg r 9 2) :
    r.X - r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M - 1 - r.Y := by
  normalize_fact b0 5

private theorem fact203 {r : Register} (b0 : Pos r 6) :
    -1 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) ∨ r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact204 {r : Register} (b0 : Pos r 6) :
    -2 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y + 2 * (2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact205 {r : Register} (b0 : Pos r 6) :
    -1 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y + 2 * r.T ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact206 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact207 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact208 {r : Register} (b0 : Pos r 7) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact209 {r : Register} (b0 : Pos r 7) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact210 {r : Register} (b0 : Pos r 7) :
    r.Y ≤ 2 * r.S + 4 + r.M + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact211 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact212 {r : Register} (b0 : Pos r 8) :
    r.Y ≤ 2 * r.S + 4 + r.M + (r.M + -1 + (2 * r.T - r.M) + 1) := by
  normalize_fact b0 1 0

private theorem fact213 {r : Register} (b0 : Pos r 8) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact214 {r : Register} (b0 : Pos r 8) :
    r.X - (r.T + -1 + (r.M - r.T)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem cell0 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact9 n30; have f10 := fact10 n50; have f11 := fact11 p; have f12 := fact12 p
  have f13 := fact13 p; have f14 := fact14 p; have f15 := fact15 p; have f16 := fact16 p
  have f17 := fact17 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact18 n20; have f7 := fact19 n51
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact18 n20
  have f9 := fact9 n30; have f10 := fact20 n52; have f11 := fact14 p; have f12 := fact15 p
  have f13 := fact21 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact22 h; have f7 := fact23 h; have f8 := fact9 n30
  have f9 := fact24 n53; have f10 := fact11 p; have f11 := fact15 p; have f12 := fact25 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact18 n20; have f7 := fact26 n31
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact22 h; have f7 := fact23 h; have f8 := fact18 n20
  have f9 := fact27 n32; have f10 := fact28 p; have f11 := fact29 h; have f12 := fact30 h
  have f13 := fact31 h; have f14 := fact32 h; have f15 := fact33 h; have f16 := fact34 h
  have f17 := fact35 h; have f18 := fact36 h; have f19 := fact37 h; have f20 := fact5 h
  have f21 := fact0 h; have f22 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact38 n33; have f10 := fact10 n50; have f11 := fact39 n50; have f12 := fact11 p
  have f13 := fact12 p; have f14 := fact13 p; have f15 := fact14 p; have f16 := fact15 p
  have f17 := fact16 p; have f18 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact18 n20
  have f9 := fact38 n33; have f10 := fact20 n52; have f11 := fact40 n52; have f12 := fact14 p
  have f13 := fact15 p; have f14 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact30 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact22 h; have f11 := fact31 h; have f12 := fact23 h
  have f13 := fact41 n20; have f14 := fact38 n33; have f15 := fact24 n53; have f16 := fact42 n53
  have f17 := fact11 p; have f18 := fact12 p; have f19 := fact13 p; have f20 := fact14 p
  have f21 := fact16 p; have f22 := fact17 p; have f23 := fact43 p; have f24 := fact44 p
  have f25 := fact45 p; have f26 := fact25 p; have f27 := fact46 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact22 h; have f8 := fact23 h
  have f9 := fact47 n21; have f10 := fact48 n21; have f11 := fact49 n21; have f12 := fact11 p
  have f13 := fact16 p; have f14 := fact50 p; have f15 := fact51 p; have f16 := fact52 p
  have f17 := fact21 p; have f18 := fact53 p; have f19 := fact46 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact54 n22
  have f9 := fact9 n30; have f10 := fact55 n40; have f11 := fact10 n50; have f12 := fact56 n80
  have f13 := fact11 p; have f14 := fact12 p; have f15 := fact13 p; have f16 := fact14 p
  have f17 := fact15 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n50 : Neg r 5 0) (n80 : Neg r 8 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact26 n31; have f7 := fact57 n50; have f8 := fact56 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact22 h
  have f9 := fact27 n32; have f10 := fact55 n40; have f11 := fact57 n50; have f12 := fact56 n80
  have f13 := fact11 p; have f14 := fact12 p; have f15 := fact13 p; have f16 := fact14 p
  have f17 := fact15 p; have f18 := fact21 p; have f19 := fact58 p; have f20 := fact59 p
  have f21 := fact53 p; have f22 := fact28 p; have f23 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact54 n22
  have f9 := fact38 n33; have f10 := fact55 n40; have f11 := fact10 n50; have f12 := fact39 n50
  have f13 := fact11 p; have f14 := fact12 p; have f15 := fact13 p; have f16 := fact14 p
  have f17 := fact15 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n51 : Neg r 5 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact19 n51; have f8 := fact60 n51
  have f9 := fact61 n51; have f10 := fact56 n80; have f11 := fact62 n80; have f12 := fact63 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact9 n30; have f8 := fact20 n52
  have f9 := fact15 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact22 h; have f7 := fact64 n10; have f8 := fact65 n10
  have f9 := fact54 n22; have f10 := fact26 n31; have f11 := fact55 n40; have f12 := fact56 n80
  have f13 := fact11 p; have f14 := fact59 p; have f15 := fact53 p; have f16 := fact28 p
  have f17 := fact17 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact66 n11; have f6 := fact55 n40; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact22 h; have f7 := fact67 n12; have f8 := fact54 n22
  have f9 := fact26 n31; have f10 := fact55 n40; have f11 := fact56 n80; have f12 := fact11 p
  have f13 := fact59 p; have f14 := fact53 p; have f15 := fact28 p; have f16 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact26 n31; have f7 := fact68 n70
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact22 h; have f7 := fact26 n31; have f8 := fact69 n71
  have f9 := fact56 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n40 : Neg r 4 0) (n72 : Neg r 7 2) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h
  have f4 := fact70 n13; have f5 := fact55 n40; have f6 := fact71 n72
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n52 : Neg r 5 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact20 n52; have f7 := fact72 n73
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact22 h
  have f9 := fact27 n32; have f10 := fact55 n40; have f11 := fact20 n52; have f12 := fact56 n80
  have f13 := fact11 p; have f14 := fact12 p; have f15 := fact13 p; have f16 := fact14 p
  have f17 := fact15 p; have f18 := fact21 p; have f19 := fact58 p; have f20 := fact59 p
  have f21 := fact53 p; have f22 := fact28 p; have f23 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact38 n33; have f8 := fact20 n52
  have f9 := fact40 n52; have f10 := fact15 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact30 h; have f1 := fact0 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact29 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact7 h; have f9 := fact8 h; have f10 := fact22 h; have f11 := fact23 h
  have f12 := fact54 n22; have f13 := fact73 n22; have f14 := fact55 n40; have f15 := fact74 n53
  have f16 := fact42 n53; have f17 := fact56 n80; have f18 := fact62 n80; have f19 := fact11 p
  have f20 := fact12 p; have f21 := fact13 p; have f22 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact55 n40; have f6 := fact75 n81; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact9 n30; have f7 := fact76 n82; have f8 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact22 h; have f8 := fact64 n10
  have f9 := fact65 n10; have f10 := fact54 n22; have f11 := fact26 n31; have f12 := fact55 n40
  have f13 := fact76 n82; have f14 := fact11 p; have f15 := fact21 p; have f16 := fact58 p
  have f17 := fact59 p; have f18 := fact53 p; have f19 := fact28 p; have f20 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact77 n12; have f8 := fact67 n12
  have f9 := fact54 n22; have f10 := fact26 n31; have f11 := fact55 n40; have f12 := fact76 n82
  have f13 := fact11 p; have f14 := fact21 p; have f15 := fact58 p; have f16 := fact59 p
  have f17 := fact53 p; have f18 := fact28 p; have f19 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact70 n13; have f7 := fact55 n40; have f8 := fact78 n60
  have f9 := fact69 n71; have f10 := fact79 n71; have f11 := fact76 n82; have f12 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n61 : Neg r 6 1) (n71 : Neg r 7 1) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact55 n40; have f7 := fact80 n61; have f8 := fact69 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact70 n13; have f7 := fact55 n40; have f8 := fact81 n62
  have f9 := fact69 n71; have f10 := fact79 n71; have f11 := fact76 n82; have f12 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n63 : Neg r 6 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact82 n63; have f7 := fact76 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact70 n13; have f7 := fact71 n72; have f8 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n73 : Neg r 7 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h; have f4 := fact8 h
  have f5 := fact72 n73; have f6 := fact76 n82; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact22 h; have f8 := fact23 h
  have f9 := fact64 n10; have f10 := fact27 n32; have f11 := fact55 n40; have f12 := fact76 n82
  have f13 := fact11 p; have f14 := fact12 p; have f15 := fact13 p; have f16 := fact14 p
  have f17 := fact15 p; have f18 := fact16 p; have f19 := fact21 p; have f20 := fact58 p
  have f21 := fact59 p; have f22 := fact53 p; have f23 := fact28 p; have f24 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact77 n12; have f7 := fact27 n32; have f8 := fact55 n40
  have f9 := fact76 n82; have f10 := fact15 p; have f11 := fact16 p; have f12 := fact21 p
  have f13 := fact58 p; have f14 := fact59 p; have f15 := fact53 p; have f16 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) (n82 : Neg r 8 2) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact22 h; have f7 := fact83 n13; have f8 := fact27 n32
  have f9 := fact76 n82; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n82 : Neg r 8 2) : False := by
  have f0 := fact3 h; have f1 := fact7 h; have f2 := fact38 n33; have f3 := fact76 n82
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n83 : Neg r 8 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact22 h; have f10 := fact54 n22; have f11 := fact73 n22; have f12 := fact55 n40
  have f13 := fact84 n83; have f14 := fact11 p; have f15 := fact12 p; have f16 := fact13 p
  have f17 := fact14 p; have f18 := fact46 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact85 n41; have f8 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact9 n30; have f6 := fact86 n42; have f7 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact65 n10; have f7 := fact26 n31; have f8 := fact87 n60
  have f9 := fact28 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact66 n11; have f7 := fact87 n60
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact67 n12; have f7 := fact26 n31; have f8 := fact87 n60
  have f9 := fact28 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact83 n13
  have f9 := fact88 n60; have f10 := fact89 n60; have f11 := fact69 n71; have f12 := fact79 n71
  have f13 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact3 h; have f1 := fact7 h; have f2 := fact86 n42; have f3 := fact72 n73
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact27 n32; have f7 := fact87 n60; have f8 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact38 n33; have f6 := fact86 n42; have f7 := fact39 n50; have f8 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact23 h; have f7 := fact38 n33; have f8 := fact86 n42
  have f9 := fact19 n51; have f10 := fact68 n70; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact38 n33; have f8 := fact88 n60
  have f9 := fact78 n60; have f10 := fact69 n71; have f11 := fact79 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact38 n33; have f6 := fact71 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact37 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact6 h; have f5 := fact7 h; have f6 := fact38 n33; have f7 := fact86 n42
  have f8 := fact20 n52; have f9 := fact40 n52; have f10 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n53 : Neg r 5 3) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact86 n42; have f7 := fact74 n53
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact80 n61; have f8 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact22 h; have f8 := fact64 n10
  have f9 := fact65 n10; have f10 := fact26 n31; have f11 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact37 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact66 n11; have f11 := fact90 n11; have f12 := fact91 n11
  have f13 := fact86 n42; have f14 := fact81 n62; have f15 := fact51 p; have f16 := fact52 p
  have f17 := fact21 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact23 h
  have f9 := fact77 n12; have f10 := fact67 n12; have f11 := fact54 n22; have f12 := fact26 n31
  have f13 := fact86 n42; have f14 := fact51 p; have f15 := fact21 p; have f16 := fact58 p
  have f17 := fact59 p; have f18 := fact53 p; have f19 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact22 h
  have f9 := fact23 h; have f10 := fact83 n13; have f11 := fact70 n13; have f12 := fact26 n31
  have f13 := fact86 n42; have f14 := fact81 n62; have f15 := fact69 n71; have f16 := fact92 p
  have f17 := fact93 p; have f18 := fact50 p; have f19 := fact51 p; have f20 := fact52 p
  have f21 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n42 : Neg r 4 2) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact22 h; have f7 := fact83 n13; have f8 := fact70 n13
  have f9 := fact86 n42; have f10 := fact71 n72; have f11 := fact52 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact22 h; have f8 := fact64 n10
  have f9 := fact27 n32; have f10 := fact28 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact90 n11; have f8 := fact27 n32
  have f9 := fact86 n42; have f10 := fact51 p; have f11 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact23 h
  have f9 := fact77 n12; have f10 := fact27 n32; have f11 := fact86 n42; have f12 := fact94 n62
  have f13 := fact15 p; have f14 := fact16 p; have f15 := fact51 p; have f16 := fact21 p
  have f17 := fact58 p; have f18 := fact59 p; have f19 := fact53 p; have f20 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) (n42 : Neg r 4 2) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact22 h; have f7 := fact83 n13; have f8 := fact27 n32
  have f9 := fact86 n42; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n62 : Neg r 6 2) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact38 n33; have f7 := fact94 n62
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n63 : Neg r 6 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact23 h
  have f9 := fact86 n42; have f10 := fact82 n63; have f11 := fact95 n63; have f12 := fact96 n63
  have f13 := fact15 p; have f14 := fact51 p; have f15 := fact52 p; have f16 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact22 h; have f8 := fact54 n22
  have f9 := fact97 n43; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact22 h; have f8 := fact98 n23
  have f9 := fact17 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact22 h; have f10 := fact23 h; have f11 := fact64 n10; have f12 := fact99 n10
  have f13 := fact100 n10; have f14 := fact101 p; have f15 := fact102 p; have f16 := fact103 p
  have f17 := fact104 p; have f18 := fact105 p; have f19 := fact106 p; have f20 := fact107 p
  have f21 := fact108 p; have f22 := fact109 p; have f23 := fact110 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact66 n11; have f7 := fact87 n60
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact85 n41; have f8 := fact111 n61
  have f9 := fact101 p; have f10 := fact106 p; have f11 := fact112 p; have f12 := fact113 p
  have f13 := fact114 p; have f14 := fact115 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact22 h; have f7 := fact23 h; have f8 := fact85 n41
  have f9 := fact116 n62; have f10 := fact106 p; have f11 := fact114 p; have f12 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact66 n11
  have f9 := fact85 n41; have f10 := fact82 n63; have f11 := fact112 p; have f12 := fact113 p
  have f13 := fact114 p; have f14 := fact108 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact86 n42; have f8 := fact111 n61
  have f9 := fact118 n61; have f10 := fact101 p; have f11 := fact106 p; have f12 := fact112 p
  have f13 := fact113 p; have f14 := fact114 p; have f15 := fact115 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (p : Pos r 9) : False := by
  have f0 := fact30 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact22 h; have f10 := fact31 h; have f11 := fact23 h; have f12 := fact119 n11
  have f13 := fact86 n42; have f14 := fact116 n62; have f15 := fact81 n62; have f16 := fact101 p
  have f17 := fact106 p; have f18 := fact112 p; have f19 := fact113 p; have f20 := fact115 p
  have f21 := fact120 p; have f22 := fact121 p; have f23 := fact117 p; have f24 := fact107 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact66 n11
  have f9 := fact86 n42; have f10 := fact82 n63; have f11 := fact96 n63; have f12 := fact112 p
  have f13 := fact113 p; have f14 := fact114 p; have f15 := fact108 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact22 h
  have f9 := fact23 h; have f10 := fact66 n11; have f11 := fact97 n43; have f12 := fact101 p
  have f13 := fact106 p; have f14 := fact122 p; have f15 := fact113 p; have f16 := fact114 p
  have f17 := fact123 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact22 h; have f8 := fact124 n12
  have f9 := fact115 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact9 n30; have f8 := fact101 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact70 n13
  have f9 := fact87 n60; have f10 := fact88 n60; have f11 := fact78 n60; have f12 := fact69 n71
  have f13 := fact79 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact83 n13; have f8 := fact26 n31
  have f9 := fact85 n41; have f10 := fact111 n61; have f11 := fact69 n71; have f12 := fact106 p
  have f13 := fact122 p; have f14 := fact125 p; have f15 := fact112 p; have f16 := fact113 p
  have f17 := fact114 p; have f18 := fact115 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact83 n13; have f8 := fact26 n31
  have f9 := fact86 n42; have f10 := fact111 n61; have f11 := fact118 n61; have f12 := fact106 p
  have f13 := fact122 p; have f14 := fact125 p; have f15 := fact112 p; have f16 := fact113 p
  have f17 := fact114 p; have f18 := fact115 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact22 h; have f8 := fact23 h
  have f9 := fact26 n31; have f10 := fact97 n43; have f11 := fact69 n71; have f12 := fact106 p
  have f13 := fact122 p; have f14 := fact125 p; have f15 := fact112 p; have f16 := fact113 p
  have f17 := fact114 p; have f18 := fact115 p; have f19 := fact108 p; have f20 := fact126 p
  have f21 := fact127 p; have f22 := fact109 p; have f23 := fact110 p; have f24 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact30 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact29 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact7 h; have f10 := fact8 h; have f11 := fact22 h
  have f12 := fact83 n13; have f13 := fact128 n13; have f14 := fact26 n31; have f15 := fact94 n62
  have f16 := fact81 n62; have f17 := fact69 n71; have f18 := fact79 n71; have f19 := fact106 p
  have f20 := fact122 p; have f21 := fact125 p; have f22 := fact112 p; have f23 := fact113 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact47 n21; have f7 := fact55 n40
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact22 h; have f7 := fact55 n40; have f8 := fact69 n71
  have f9 := fact56 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n83 : Neg r 8 3) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h
  have f4 := fact129 n22; have f5 := fact26 n31; have f6 := fact84 n83
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact22 h; have f6 := fact23 h; have f7 := fact130 n23; have f8 := fact26 n31
  have f9 := fact55 n40; have f10 := fact82 n63; have f11 := fact69 n71; have f12 := fact106 p
  have f13 := fact115 p; have f14 := fact127 p; have f15 := fact109 p; have f16 := fact110 p
  have f17 := fact123 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact85 n41; have f8 := fact82 n63
  have f9 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact86 n42; have f8 := fact82 n63
  have f9 := fact96 n63; have f10 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact22 h
  have f9 := fact23 h; have f10 := fact26 n31; have f11 := fact97 n43; have f12 := fact82 n63
  have f13 := fact69 n71; have f14 := fact101 p; have f15 := fact106 p; have f16 := fact122 p
  have f17 := fact125 p; have f18 := fact112 p; have f19 := fact113 p; have f20 := fact114 p
  have f21 := fact115 p; have f22 := fact108 p; have f23 := fact126 p; have f24 := fact127 p
  have f25 := fact109 p; have f26 := fact110 p; have f27 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact22 h; have f10 := fact83 n13; have f11 := fact128 n13; have f12 := fact26 n31
  have f13 := fact71 n72; have f14 := fact101 p; have f15 := fact106 p; have f16 := fact122 p
  have f17 := fact125 p; have f18 := fact112 p; have f19 := fact113 p; have f20 := fact115 p
  have f21 := fact107 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n73 : Neg r 7 3) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact26 n31; have f8 := fact19 n51
  have f9 := fact61 n51; have f10 := fact72 n73; have f11 := fact56 n80; have f12 := fact62 n80
  have f13 := fact131 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n53 : Neg r 5 3) (n80 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact129 n22; have f7 := fact74 n53; have f8 := fact42 n53
  have f9 := fact62 n80; have f10 := fact101 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact129 n22; have f6 := fact84 n83; have f7 := fact101 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact23 h; have f8 := fact83 n13
  have f9 := fact132 n23; have f10 := fact130 n23; have f11 := fact26 n31; have f12 := fact55 n40
  have f13 := fact72 n73; have f14 := fact106 p; have f15 := fact115 p; have f16 := fact108 p
  have f17 := fact126 p; have f18 := fact127 p; have f19 := fact109 p; have f20 := fact110 p
  have f21 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact85 n41; have f7 := fact72 n73; have f8 := fact114 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact22 h
  have f9 := fact23 h; have f10 := fact47 n21; have f11 := fact26 n31; have f12 := fact97 n43
  have f13 := fact72 n73; have f14 := fact101 p; have f15 := fact106 p; have f16 := fact122 p
  have f17 := fact125 p; have f18 := fact112 p; have f19 := fact113 p; have f20 := fact114 p
  have f21 := fact115 p; have f22 := fact108 p; have f23 := fact126 p; have f24 := fact127 p
  have f25 := fact109 p; have f26 := fact110 p; have f27 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n43 : Neg r 4 3) (n73 : Neg r 7 3) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact22 h; have f7 := fact54 n22; have f8 := fact97 n43
  have f9 := fact72 n73; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n73 : Neg r 7 3) (p : Pos r 9) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact132 n23; have f7 := fact26 n31; have f8 := fact97 n43
  have f9 := fact72 n73; have f10 := fact101 p; have f11 := fact114 p; have f12 := fact108 p
  have f13 := fact126 p; have f14 := fact127 p; have f15 := fact109 p; have f16 := fact110 p
  have f17 := fact123 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact22 h; have f8 := fact83 n13
  have f9 := fact27 n32; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n50 : Neg r 5 0) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact57 n50; have f8 := fact101 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact18 n20; have f7 := fact19 n51
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell104 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n51 : Neg r 5 1) (n80 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact54 n22
  have f9 := fact38 n33; have f10 := fact133 n51; have f11 := fact56 n80; have f12 := fact131 n80
  have f13 := fact101 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell105 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact130 n23; have f7 := fact55 n40; have f8 := fact19 n51
  have f9 := fact123 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell106 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n41 : Neg r 4 1) (p : Pos r 9) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact38 n33; have f6 := fact85 n41; have f7 := fact114 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell107 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (p : Pos r 9) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact38 n33; have f6 := fact86 n42; have f7 := fact118 n61; have f8 := fact114 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell108 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n63 : Neg r 6 3) (p : Pos r 9) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact38 n33; have f6 := fact86 n42; have f7 := fact96 n63; have f8 := fact114 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell109 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (p : Pos r 9) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact97 n43; have f7 := fact19 n51; have f8 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell110 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n52 : Neg r 5 2) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact22 h
  have f9 := fact83 n13; have f10 := fact38 n33; have f11 := fact20 n52; have f12 := fact134 n52
  have f13 := fact40 n52; have f14 := fact105 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell111 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact37 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact18 n20; have f11 := fact135 n20; have f12 := fact136 n20
  have f13 := fact38 n33; have f14 := fact42 n53; have f15 := fact104 p; have f16 := fact105 p
  have f17 := fact108 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell112 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (n80 : Neg r 8 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact22 h; have f7 := fact54 n22; have f8 := fact129 n22
  have f9 := fact38 n33; have f10 := fact55 n40; have f11 := fact42 n53; have f12 := fact56 n80
  have f13 := fact102 p; have f14 := fact103 p; have f15 := fact104 p; have f16 := fact105 p
  have f17 := fact108 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell113 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n83 : Neg r 8 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact22 h; have f8 := fact54 n22
  have f9 := fact129 n22; have f10 := fact38 n33; have f11 := fact84 n83; have f12 := fact105 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell114 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact23 h
  have f9 := fact83 n13; have f10 := fact132 n23; have f11 := fact130 n23; have f12 := fact38 n33
  have f13 := fact55 n40; have f14 := fact104 p; have f15 := fact108 p; have f16 := fact126 p
  have f17 := fact127 p; have f18 := fact109 p; have f19 := fact110 p; have f20 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell115 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact135 n20; have f8 := fact38 n33
  have f9 := fact97 n43; have f10 := fact104 p; have f11 := fact108 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell116 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n43 : Neg r 4 3) (p : Pos r 9) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact22 h; have f7 := fact23 h; have f8 := fact47 n21
  have f9 := fact97 n43; have f10 := fact123 p; have f11 := fact29 h; have f12 := fact30 h
  have f13 := fact31 h; have f14 := fact32 h; have f15 := fact33 h; have f16 := fact34 h
  have f17 := fact35 h; have f18 := fact36 h; have f19 := fact37 h; have f20 := fact5 h
  have f21 := fact0 h; have f22 := fact1 h
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell117 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n43 : Neg r 4 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact22 h; have f8 := fact54 n22
  have f9 := fact38 n33; have f10 := fact97 n43; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell118 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (p : Pos r 9) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact23 h
  have f9 := fact132 n23; have f10 := fact38 n33; have f11 := fact97 n43; have f12 := fact74 n53
  have f13 := fact101 p; have f14 := fact104 p; have f15 := fact114 p; have f16 := fact108 p
  have f17 := fact126 p; have f18 := fact127 p; have f19 := fact109 p; have f20 := fact110 p
  have f21 := fact123 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell119 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact137 n00; have f8 := fact138 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell120 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact22 h; have f8 := fact23 h
  have f9 := fact139 n01; have f10 := fact140 n01; have f11 := fact141 n01; have f12 := fact142 p
  have f13 := fact143 p; have f14 := fact144 p; have f15 := fact145 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell121 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact22 h
  have f9 := fact23 h; have f10 := fact146 n02; have f11 := fact147 n02; have f12 := fact148 n02
  have f13 := fact149 p; have f14 := fact142 p; have f15 := fact144 p; have f16 := fact150 p
  have f17 := fact151 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell122 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact152 n03; have f8 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell123 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact22 h
  have f9 := fact154 n90; have f10 := fact155 n90; have f11 := fact156 n90; have f12 := fact157 p
  have f13 := fact158 p; have f14 := fact159 p; have f15 := fact160 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell124 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact161 n91; have f8 := fact162 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell125 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact163 n92; have f8 := fact164 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell126 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact22 h
  have f9 := fact23 h; have f10 := fact165 n93; have f11 := fact166 n93; have f12 := fact167 n93
  have f13 := fact157 p; have f14 := fact168 p; have f15 := fact169 p; have f16 := fact160 p
  have f17 := fact170 p; have f18 := fact171 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell127 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h
  have f4 := fact172 n00; have f5 := fact173 p; have f6 := fact174 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell128 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact22 h; have f7 := fact139 n01; have f8 := fact175 p
  have f9 := fact174 p; have f10 := fact176 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell129 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h
  have f4 := fact148 n02; have f5 := fact173 p; have f6 := fact174 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell130 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact23 h; have f7 := fact152 n03; have f8 := fact173 p
  have f9 := fact175 p; have f10 := fact176 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell131 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact22 h; have f7 := fact154 n90; have f8 := fact177 p
  have f9 := fact178 p; have f10 := fact179 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell132 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 4) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h
  have f4 := fact180 n91; have f5 := fact181 p; have f6 := fact179 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell133 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact163 n92; have f8 := fact177 p
  have f9 := fact181 p; have f10 := fact178 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell134 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 4) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h
  have f4 := fact167 n93; have f5 := fact181 p; have f6 := fact179 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell135 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact29 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact8 h; have f9 := fact22 h; have f10 := fact31 h; have f11 := fact137 n00
  have f12 := fact182 n00; have f13 := fact172 n00; have f14 := fact183 p; have f15 := fact184 p
  have f16 := fact185 p; have f17 := fact186 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell136 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact22 h; have f1 := fact31 h; have f2 := fact139 n01; have f3 := fact187 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell137 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact22 h; have f1 := fact31 h; have f2 := fact146 n02; have f3 := fact188 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell138 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact30 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact29 h; have f7 := fact6 h
  have f8 := fact7 h; have f9 := fact8 h; have f10 := fact22 h; have f11 := fact31 h
  have f12 := fact23 h; have f13 := fact152 n03; have f14 := fact189 n03; have f15 := fact190 n03
  have f16 := fact183 p; have f17 := fact191 p; have f18 := fact192 p; have f19 := fact186 p
  have f20 := fact193 p; have f21 := fact194 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell139 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 6) : False := by
  have f0 := fact22 h; have f1 := fact31 h; have f2 := fact154 n90; have f3 := fact195 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell140 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 6) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact29 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact8 h; have f9 := fact22 h; have f10 := fact31 h; have f11 := fact161 n91
  have f12 := fact196 n91; have f13 := fact180 n91; have f14 := fact197 p; have f15 := fact198 p
  have f16 := fact199 p; have f17 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell141 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 6) : False := by
  have f0 := fact30 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact29 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact7 h; have f9 := fact8 h; have f10 := fact22 h; have f11 := fact31 h
  have f12 := fact23 h; have f13 := fact163 n92; have f14 := fact201 n92; have f15 := fact202 n92
  have f16 := fact203 p; have f17 := fact197 p; have f18 := fact199 p; have f19 := fact204 p
  have f20 := fact205 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell142 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 6) : False := by
  have f0 := fact22 h; have f1 := fact31 h; have f2 := fact165 n93; have f3 := fact206 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell143 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact137 n00; have f8 := fact207 p
  have f9 := fact208 p; have f10 := fact209 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell144 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact139 n01; have f7 := fact210 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell145 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact22 h; have f7 := fact146 n02; have f8 := fact208 p
  have f9 := fact209 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell146 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact152 n03; have f7 := fact209 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell147 {r : Register} (h : Hyp r) (n90 : Neg r 9 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact154 n90; have f7 := fact211 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell148 {r : Register} (h : Hyp r) (n91 : Neg r 9 1) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact161 n91; have f8 := fact212 p
  have f9 := fact213 p; have f10 := fact214 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell149 {r : Register} (h : Hyp r) (n92 : Neg r 9 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact163 n92; have f7 := fact213 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell150 {r : Register} (h : Hyp r) (n93 : Neg r 9 3) (p : Pos r 8) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact22 h; have f7 := fact165 n93; have f8 := fact213 p
  have f9 := fact214 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell0 h n30 n50 p
  · exact cell1 h n20 n51
  · exact cell2 h n20 n30 n52 p
  · exact cell3 h n30 n53 p

private theorem cover1 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell6 h n33 n50 p
  · exact cell1 h n20 n51
  · exact cell7 h n20 n33 n52 p
  · exact cell8 h n20 n33 n53 p

private theorem cover2 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover0 h n20 n30 o5 p
  · exact cell4 h n20 n31
  · exact cell5 h n20 n32 p
  · exact cover1 h n20 n33 o5 p

private theorem cover3 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (n80 : Neg r 8 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell10 h n22 n30 n40 n50 n80 p
  · exact cell11 h n31 n50 n80
  · exact cell12 h n32 n40 n50 n80 p
  · exact cell13 h n22 n33 n40 n50 p

private theorem cover4 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n80 : Neg r 8 0) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell19 h n31 n70
  · exact cell20 h n31 n71 n80
  · exact cell21 h n13 n40 n72
  · exact cell22 h n52 n73

private theorem cover5 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n80 : Neg r 8 0) (o1 : Outside r 1) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell16 h n10 n22 n31 n40 n80 p
  · exact cell17 h n11 n40
  · exact cell18 h n12 n22 n31 n40 n80 p
  · exact cover4 h n13 n31 n40 n52 n80 o7

private theorem cover6 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n80 : Neg r 8 0) (o1 : Outside r 1) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell15 h n30 n52 p
  · exact cover5 h n22 n31 n40 n52 n80 o1 o7 p
  · exact cell23 h n32 n40 n52 n80 p
  · exact cell24 h n33 n52 p

private theorem cover7 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n80 : Neg r 8 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cover3 h n22 n40 n50 n80 o3 p
  · exact cell14 h n51 n80
  · exact cover6 h n22 n40 n52 n80 o1 o3 o7 p
  · exact cell25 h n22 n40 n53 n80 p

private theorem cover8 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (n82 : Neg r 8 2) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell30 h n13 n40 n60 n71 n82 p
  · exact cell31 h n40 n61 n71
  · exact cell32 h n13 n40 n62 n71 n82 p
  · exact cell33 h n63 n82

private theorem cover9 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell19 h n31 n70
  · exact cover8 h n13 n40 n71 n82 o6 p
  · exact cell34 h n13 n72 p
  · exact cell35 h n73 n82

private theorem cover10 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (o1 : Outside r 1) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell28 h n10 n22 n31 n40 n82 p
  · exact cell17 h n11 n40
  · exact cell29 h n12 n22 n31 n40 n82 p
  · exact cover9 h n13 n31 n40 n82 o6 o7 p

private theorem cover11 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell36 h n10 n32 n40 n82 p
  · exact cell17 h n11 n40
  · exact cell37 h n12 n32 n40 n82 p
  · exact cell38 h n13 n32 n82

private theorem cover12 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (o1 : Outside r 1) (o3 : Outside r 3) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell27 h n30 n82 p
  · exact cover10 h n22 n31 n40 n82 o1 o6 o7 p
  · exact cover11 h n32 n40 n82 o1 p
  · exact cell39 h n33 n82

private theorem cover13 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover7 h n22 n40 n80 o1 o3 o5 o7 p
  · exact cell26 h n40 n81
  · exact cover12 h n22 n40 n82 o1 o3 o6 o7 p
  · exact cell40 h n22 n40 n83 p

private theorem cover14 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell19 h n31 n70
  · exact cell46 h n13 n60 n71 p
  · exact cell34 h n13 n72 p
  · exact cell47 h n42 n73

private theorem cover15 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (o1 : Outside r 1) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell43 h n10 n31 n60 p
  · exact cell44 h n11 n60
  · exact cell45 h n12 n31 n60 p
  · exact cover14 h n13 n31 n42 n60 o7 p

private theorem cover16 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (n60 : Neg r 6 0) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell50 h n33 n42 n51 n70
  · exact cell51 h n33 n60 n71
  · exact cell52 h n33 n72
  · exact cell47 h n42 n73

private theorem cover17 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell49 h n33 n42 n50 p
  · exact cover16 h n33 n42 n51 n60 o7
  · exact cell53 h n33 n42 n52 p
  · exact cell54 h n42 n53

private theorem cover18 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n60 : Neg r 6 0) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell42 h n30 n42 p
  · exact cover15 h n31 n42 n60 o1 o7 p
  · exact cell48 h n32 n60 p
  · exact cover17 h n33 n42 n60 o5 o7 p

private theorem cover19 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell19 h n31 n70
  · exact cell59 h n13 n31 n42 n62 n71 p
  · exact cell60 h n13 n42 n72 p
  · exact cell47 h n42 n73

private theorem cover20 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (o1 : Outside r 1) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell56 h n10 n31 p
  · exact cell57 h n11 n42 n62 p
  · exact cell58 h n12 n22 n31 n42 p
  · exact cover19 h n13 n31 n42 n62 o7 p

private theorem cover21 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (o1 : Outside r 1) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell61 h n10 n32 p
  · exact cell62 h n11 n32 n42 p
  · exact cell63 h n12 n32 n42 n62 p
  · exact cell64 h n13 n32 n42

private theorem cover22 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (o1 : Outside r 1) (o3 : Outside r 3) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell42 h n30 n42 p
  · exact cover20 h n22 n31 n42 n62 o1 o7 p
  · exact cover21 h n32 n42 n62 o1 p
  · exact cell65 h n33 n62

private theorem cover23 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (o1 : Outside r 1) (o3 : Outside r 3) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover18 h n42 n60 o1 o3 o5 o7 p
  · exact cell55 h n61 p
  · exact cover22 h n22 n42 n62 o1 o3 o7 p
  · exact cell66 h n42 n63 p

private theorem cover24 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (o1 : Outside r 1) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover13 h n22 n40 o1 o3 o5 o6 o7 o8 p
  · exact cell41 h n41 p
  · exact cover23 h n22 n42 o1 o3 o5 o6 o7 p
  · exact cell67 h n22 n43

private theorem cover25 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover2 h n20 o3 o5 p
  · exact cell9 h n21 p
  · exact cover24 h n22 o1 o3 o4 o5 o6 o7 o8 p
  · exact cell68 h n23 p

private theorem cover26 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n41 : Neg r 4 1) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell70 h n11 n60
  · exact cell71 h n41 n61 p
  · exact cell72 h n41 n62 p
  · exact cell73 h n11 n41 n63 p

private theorem cover27 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell70 h n11 n60
  · exact cell74 h n42 n61 p
  · exact cell75 h n11 n42 n62 p
  · exact cell76 h n11 n42 n63 p

private theorem cover28 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o4 : Outside r 4) (o6 : Outside r 6) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell17 h n11 n40
  · exact cover26 h n11 n41 o6 p
  · exact cover27 h n11 n42 o6 p
  · exact cell77 h n11 n43 p

private theorem cover29 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (o4 : Outside r 4) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell31 h n40 n61 n71
  · exact cell81 h n13 n31 n41 n61 n71 p
  · exact cell82 h n13 n31 n42 n61 p
  · exact cell83 h n31 n43 n71 p

private theorem cover30 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell86 h n40 n71 n80
  · exact cell26 h n40 n81
  · exact cell33 h n63 n82
  · exact cell87 h n22 n31 n83

private theorem cover31 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell4 h n20 n31
  · exact cell85 h n21 n40
  · exact cover30 h n22 n31 n40 n63 n71 o8
  · exact cell88 h n23 n31 n40 n63 n71 p

private theorem cover32 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover31 h n31 n40 n63 n71 o2 o8 p
  · exact cell89 h n41 n63 p
  · exact cell90 h n42 n63 p
  · exact cell91 h n31 n43 n63 n71 p

private theorem cover33 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell80 h n13 n60 n71
  · exact cover29 h n13 n31 n61 n71 o4 p
  · exact cell84 h n13 n31 n62 n71 p
  · exact cover32 h n31 n63 n71 o2 o4 o8 p

private theorem cover34 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (n80 : Neg r 8 0) (o5 : Outside r 5) (p : Pos r 9) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell11 h n31 n50 n80
  · exact cell93 h n31 n51 n73 n80
  · exact cell22 h n52 n73
  · exact cell94 h n22 n53 n80 p

private theorem cover35 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover34 h n22 n31 n73 n80 o5 p
  · exact cell26 h n40 n81
  · exact cell35 h n73 n82
  · exact cell95 h n22 n83 p

private theorem cover36 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n73 : Neg r 7 3) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell4 h n20 n31
  · exact cell85 h n21 n40
  · exact cover35 h n22 n31 n40 n73 o5 o8 p
  · exact cell96 h n13 n23 n31 n40 n73 p

private theorem cover37 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n73 : Neg r 7 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell4 h n20 n31
  · exact cell98 h n21 n31 n43 n73 p
  · exact cell99 h n22 n43 n73
  · exact cell100 h n23 n31 n43 n73 p

private theorem cover38 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover36 h n13 n31 n40 n73 o2 o5 o8 p
  · exact cell97 h n41 n73 p
  · exact cell47 h n42 n73
  · exact cover37 h n31 n43 n73 o2 p

private theorem cover39 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell19 h n31 n70
  · exact cover33 h n13 n31 n71 o2 o4 o6 o8 p
  · exact cell92 h n13 n31 n72 p
  · exact cover38 h n13 n31 n73 o2 o4 o5 o8 p

private theorem cover40 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell104 h n22 n33 n51 n80 p
  · exact cell26 h n40 n81
  · exact cell39 h n33 n82
  · exact cell95 h n22 n83 p

private theorem cover41 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell103 h n20 n51
  · exact cell85 h n21 n40
  · exact cover40 h n22 n33 n40 n51 o8 p
  · exact cell105 h n23 n40 n51 p

private theorem cover42 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (n60 : Neg r 6 0) (o7 : Outside r 7) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell50 h n33 n42 n51 n70
  · exact cell51 h n33 n60 n71
  · exact cell52 h n33 n72
  · exact cell47 h n42 n73

private theorem cover43 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 9) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover42 h n33 n42 n51 n60 o7
  · exact cell107 h n33 n42 n61 p
  · exact cell65 h n33 n62
  · exact cell108 h n33 n42 n63 p

private theorem cover44 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n51 : Neg r 5 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover41 h n33 n40 n51 o2 o8 p
  · exact cell106 h n33 n41 p
  · exact cover43 h n33 n42 n51 o6 o7 p
  · exact cell109 h n43 n51 p

private theorem cover45 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell112 h n22 n33 n40 n53 n80 p
  · exact cell26 h n40 n81
  · exact cell39 h n33 n82
  · exact cell113 h n22 n33 n83 p

private theorem cover46 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n40 : Neg r 4 0) (n53 : Neg r 5 3) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell111 h n20 n33 n53 p
  · exact cell85 h n21 n40
  · exact cover45 h n22 n33 n40 n53 o8 p
  · exact cell114 h n13 n23 n33 n40 p

private theorem cover47 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (o2 : Outside r 2) (p : Pos r 9) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell115 h n20 n33 n43 p
  · exact cell116 h n21 n43 p
  · exact cell117 h n22 n33 n43
  · exact cell118 h n23 n33 n43 n53 p

private theorem cover48 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (n53 : Neg r 5 3) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover46 h n13 n33 n40 n53 o2 o8 p
  · exact cell106 h n33 n41 p
  · exact cell54 h n42 n53
  · exact cover47 h n33 n43 n53 o2 p

private theorem cover49 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell102 h n50 p
  · exact cover44 h n33 n51 o2 o4 o6 o7 o8 p
  · exact cell110 h n13 n33 n52 p
  · exact cover48 h n13 n33 n53 o2 o4 o8 p

private theorem cover50 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell79 h n30 p
  · exact cover39 h n13 n31 o2 o4 o5 o6 o7 o8 p
  · exact cell101 h n13 n32
  · exact cover49 h n13 n33 o2 o4 o5 o6 o7 o8 p

private theorem cover51 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 9) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell69 h n10 p
  · exact cover28 h n11 o4 o6 p
  · exact cell78 h n12 p
  · exact cover50 h n13 o2 o3 o4 o5 o6 o7 o8 p

private theorem cover52 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell119 h n00 p
  · exact cell120 h n01 p
  · exact cell121 h n02 p
  · exact cell122 h n03 p

private theorem cover53 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 2) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell123 h n90 p
  · exact cell124 h n91 p
  · exact cell125 h n92 p
  · exact cell126 h n93 p

private theorem cover54 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell127 h n00 p
  · exact cell128 h n01 p
  · exact cell129 h n02 p
  · exact cell130 h n03 p

private theorem cover55 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 4) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell131 h n90 p
  · exact cell132 h n91 p
  · exact cell133 h n92 p
  · exact cell134 h n93 p

private theorem cover56 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell135 h n00 p
  · exact cell136 h n01 p
  · exact cell137 h n02 p
  · exact cell138 h n03 p

private theorem cover57 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 6) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell139 h n90 p
  · exact cell140 h n91 p
  · exact cell141 h n92 p
  · exact cell142 h n93 p

private theorem cover58 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell143 h n00 p
  · exact cell144 h n01 p
  · exact cell145 h n02 p
  · exact cell146 h n03 p

private theorem cover59 {r : Register} (h : Hyp r) (o9 : Outside r 9) (p : Pos r 8) : False := by
  rcases o9 with n90 | n91 | n92 | n93
  · exact cell147 h n90 p
  · exact cell148 h n91 p
  · exact cell149 h n92 p
  · exact cell150 h n93 p

private theorem valid {r : Register} (h : Regular r true 1) (i : Fin 10) (j : Fin 4) :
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
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover25 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r true 1 (valid h.regular 1) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover52 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r true 1 (valid h.regular 2) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover53 h (outside 9 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r true 1 (valid h.regular 3) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover54 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r true 1 (valid h.regular 4) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover55 h (outside 9 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r true 1 (valid h.regular 5) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover56 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r true 1 (valid h.regular 6) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover57 h (outside 9 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r true 1 (valid h.regular 7) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover58 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r true 1) :
    (Piece r 0).contains r true 1 ∨ (Piece r 9).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r true 1 (valid h.regular 8) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover59 h (outside 9 (by tauto)) p

private theorem inclusion9 {r : Register} (h : Hyp r) (yes : (Piece r 9).contains r true 1) :
    (Piece r 1).contains r true 1 ∨ (Piece r 2).contains r true 1 ∨ (Piece r 3).contains r true 1 ∨ (Piece r 4).contains r true 1 ∨ (Piece r 5).contains r true 1 ∨ (Piece r 6).contains r true 1 ∨ (Piece r 7).contains r true 1 ∨ (Piece r 8).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 9) r true 1 (valid h.regular 9) yes
  have outside (i : Fin 10) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover51 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r true 1) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 10, (corrected r true 1 true i.val).lattice r (-1) true 1) :
    ((corrected r true 1 true 0).contains r true 1 ∨ (corrected r true 1 true 9).contains r true 1) ↔ ∃ i : Fin 8, (corrected r true 1 true (i.val+1)).contains r true 1 := by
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

end FLatticePaper.Tiles.CorrectedRegisterLongOneReverseMidOdd
