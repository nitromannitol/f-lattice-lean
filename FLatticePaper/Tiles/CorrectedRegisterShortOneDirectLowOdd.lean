import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The ordinary corrected diagram, with prefix letter 1, previous sign -1,
sector 0, and odd physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterShortOneDirectLowOdd

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r true (-1) false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r true 0 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r true 0 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r true 0
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 9, (Piece r i.val).lattice r 1 true 0

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 9) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,corrected,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact1 {r : Register} (b0 : Hyp r) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact2 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact3 {r : Register} (b0 : Hyp r) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact4 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact5 {r : Register} (b0 : Hyp r) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact6 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact7 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact8 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact9 {r : Register} (b0 : Hyp r) :
    0 < r.Y + (r.d - r.n) ∨ r.Y + (r.d - r.n) < 0 ∨ r.X + r.d ≤ 0 ∨ r.M ≤ r.X + r.d := by
  normalize_fact gap b0 5 0 0 0 0

private theorem fact10 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 6

private theorem fact11 {r : Register} (b0 : Neg r 3 0) :
    r.Y - 1 + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 0 4

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact14 {r : Register} (b0 : Pos r 0) :
    1 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 0 6

private theorem fact15 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X - (-r.T + -r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact16 {r : Register} (b0 : Pos r 0) :
    0 < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact17 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact18 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact19 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact20 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact21 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact22 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 1 + 2 * r.d := by
  normalize_fact b0 6

private theorem fact23 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact24 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.T + -r.S) + r.n) := by
  normalize_fact b0 0

private theorem fact25 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (-r.T + -r.S) + r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y + 1 + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact26 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + r.n ≤ r.M + (r.S + r.T) + (r.S + r.T) + 4 := by
  normalize_fact b0 3 0

private theorem fact27 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact28 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y - 1 := by
  normalize_fact b0 0

private theorem fact30 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M) := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Hyp r) :
    2 * (r.S + r.T) < r.Y - r.M ∨ r.Y - r.M < 2 * (r.S + r.T) ∨ r.X ≤ 1 ∨ 1 ≤ r.X - r.M := by
  normalize_fact gap b0 1 1 0 (-1) 0

private theorem fact33 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) < r.Y - r.M ∨ r.X - r.M < 1 := by
  normalize_fact b0 5

private theorem fact34 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 4 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -(4 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 1

private theorem fact36 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 3 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -(3 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 2

private theorem fact37 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 2 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -(2 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 3

private theorem fact38 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 1 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 1 4

private theorem fact39 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + r.n < 1 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ 2 - (r.Y + 1 + (-r.d - r.n)) + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact40 {r : Register} (b0 : Neg r 4 2) :
    r.X - (1 - r.T - r.S) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M) < 1 ∨ r.S + r.T < 1 - (r.X - r.M) := by
  normalize_fact b0 6

private theorem fact42 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (1 - r.T - r.S) + r.n - r.M := by
  normalize_fact b0 0

private theorem fact43 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact45 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - r.M + 2 * r.d := by
  normalize_fact b0 6

private theorem fact46 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact47 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < -4 ∨ -(4 * r.T) < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1

private theorem fact48 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 0 ∨ 0 < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 5

private theorem fact49 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact50 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M - 1)) < 1 ∨ r.T < r.M - r.T - r.X := by
  normalize_fact b0 6

private theorem fact51 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T)) := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - r.M + 2 * r.d := by
  normalize_fact b0 7

private theorem fact54 {r : Register} (b0 : Hyp r) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact55 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) ∨ r.Y - (2 * (r.S + r.T) - 1) < r.M ∨ r.X ≤ 1 - r.T ∨ r.S + r.M ≤ r.X - (1 - r.T - r.S) := by
  normalize_fact gap b0 4 1 0 0 1

private theorem fact56 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) ∨ r.X - (r.M + 1 - r.T - 1) < 1 := by
  normalize_fact b0 5

private theorem fact57 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T)) < 1 ∨ r.T < 1 - (r.X - (r.M + 1 - r.T - 1)) := by
  normalize_fact b0 6

private theorem fact58 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - 2 * r.T) := by
  normalize_fact b0 0

private theorem fact60 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : Hyp r) :
    0 < r.X - (1 - r.T - r.S) + (r.d + -r.n) ∨ r.X - (1 - r.T - r.S) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d := by
  normalize_fact gap b0 4 2 0 0 0

private theorem fact62 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + 1 + 2 * r.d := by
  normalize_fact b0 7

private theorem fact63 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Neg r 8 2) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Pos r 0) :
    -4 < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact66 {r : Register} (b0 : Pos r 0) :
    -3 < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact67 {r : Register} (b0 : Pos r 0) :
    -2 < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact68 {r : Register} (b0 : Pos r 0) :
    -1 < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact69 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact70 {r : Register} (b0 : Neg r 8 3) :
    r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n := by
  normalize_fact b0 0

private theorem fact71 {r : Register} (b0 : Neg r 6 3) :
    r.T ≤ 4 + (r.X - (r.M + 1 - r.T - 1) + r.n) := by
  normalize_fact b0 0

private theorem fact72 {r : Register} (b0 : Neg r 6 3) :
    r.T < r.X - (r.M + 1 - r.T - 1) + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact73 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + 1 - r.T - 1) + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact74 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S < r.Y - (r.M - 1) ∨ r.X < r.M - r.T := by
  normalize_fact b0 5

private theorem fact75 {r : Register} (b0 : Neg r 7 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact77 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact78 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d := by
  normalize_fact b0 6

private theorem fact79 {r : Register} (b0 : Neg r 5 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Neg r 5 2) :
    r.X + (r.d + -r.n) < 1 ∨ 2 * r.T < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact81 {r : Register} (b0 : Neg r 5 2) :
    r.X + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 7

private theorem fact82 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact83 {r : Register} (b0 : Neg r 7 3) :
    r.T < r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 0

private theorem fact84 {r : Register} (b0 : Hyp r) :
    r.S < r.X - r.T + r.n - r.M ∨ r.X - r.T + r.n - r.M < r.S ∨ r.Y - 1 + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 + (-r.d - r.n) := by
  normalize_fact gap b0 3 3 0 0 0

private theorem fact85 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact86 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X - r.M + r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y - r.M + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact87 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 7

private theorem fact88 {r : Register} (b0 : Neg r 3 2) :
    r.X - r.T + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact89 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact90 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -(4 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 0 1

private theorem fact91 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -(3 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 0 2

private theorem fact92 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -(2 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 0 3

private theorem fact93 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨ r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 0 0

private theorem fact94 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact95 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * r.T < r.X + r.d := by
  normalize_fact b0 7

private theorem fact96 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d := by
  normalize_fact b0 7

private theorem fact97 {r : Register} (b0 : Neg r 5 3) :
    r.T < r.X + r.n ∨ r.Y + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact98 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact99 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < -1 ∨ -(2 * r.T) < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 4

private theorem fact100 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) < -2 ∨ -(2 * r.T) < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d := by
  normalize_fact b0 3

private theorem fact102 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X - r.T + r.n - r.M := by
  normalize_fact b0 0

private theorem fact103 {r : Register} (b0 : Pos r 0) :
    2 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 0 7

private theorem fact104 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact105 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact106 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact107 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 1) < -1 ∨ -r.T + -r.S + (-r.T + -r.S + -r.M) < 2 * (1 - (r.X - (-r.T + -r.S))) := by
  normalize_fact b0 4

private theorem fact108 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - r.M := by
  normalize_fact b0 1 3

private theorem fact109 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - r.M) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact110 {r : Register} (b0 : Pos r 1) :
    1 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 2 6

private theorem fact111 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact112 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - r.M + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact113 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact114 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact115 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) ≤ 4 + (r.X - (-r.T + -r.S) + r.n) := by
  normalize_fact b0 0

private theorem fact116 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) < 2 := by
  normalize_fact b0 5

private theorem fact117 {r : Register} (b0 : Pos r 1) :
    1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact118 {r : Register} (b0 : Pos r 1) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact119 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X - r.M := by
  normalize_fact b0 1 1

private theorem fact120 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X - r.M := by
  normalize_fact b0 1 2

private theorem fact121 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < 2 * (r.X - (-r.T + -r.S) + r.d) := by
  normalize_fact b0 6

private theorem fact122 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact123 {r : Register} (b0 : Pos r 2) :
    0 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact124 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.X - (-r.T + -r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact125 {r : Register} (b0 : Pos r 2) :
    0 < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact126 {r : Register} (b0 : Pos r 2) :
    r.X - (-r.T + -r.S) + r.n < r.S + r.T ∨ 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact127 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact128 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y + 1 + 2 * r.d := by
  normalize_fact b0 6

private theorem fact129 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 < 2 * (r.S + r.T) ∨ 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 5

private theorem fact130 {r : Register} (b0 : Pos r 2) :
    r.X - (-r.T + -r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact131 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S + r.M ∨ r.S + 2 * r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 1 1

private theorem fact132 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 2 ∨ r.M + (r.S + r.T) + (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 7

private theorem fact133 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 3 ∨ 3 * (r.M + (r.S + r.T) + (r.S + r.T)) < 2 * (r.X - (-r.T + -r.S) + r.d) := by
  normalize_fact b0 8

private theorem fact134 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact135 {r : Register} (b0 : Pos r 3) :
    r.X - r.T + r.n ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact136 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact137 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact138 {r : Register} (b0 : Hyp r) :
    r.S < r.X - r.T + r.n - r.M ∨ r.X - r.T + r.n - r.M < r.S ∨ r.Y - 1 + (-r.d - r.n) ≤ -r.M ∨ 0 ≤ r.Y - 1 + (-r.d - r.n) := by
  normalize_fact gap b0 3 3 0 (-1) 0

private theorem fact139 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) - (r.X - (-r.T + -r.S) + r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < 2 - (r.Y + 1 + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact140 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact141 {r : Register} (b0 : Pos r 4) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact142 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) ∨ r.Y - (2 * (r.S + r.T) - 1) < r.M ∨ r.M + r.X ≤ 1 - r.T - r.S ∨ 1 ≤ r.X + r.S + r.T := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact143 {r : Register} (b0 : Hyp r) :
    0 < r.X - (1 - r.T - r.S) + (r.d + -r.n) ∨ r.X - (1 - r.T - r.S) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d ≤ r.M ∨ 2 * r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d := by
  normalize_fact gap b0 4 2 0 1 0

private theorem fact144 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact145 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 1) < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < 2 * (1 - (r.X - (-r.T + -r.S))) := by
  normalize_fact b0 6

private theorem fact146 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.X - (1 - r.T - r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact147 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 2 ∨ 2 * (r.M + 2 * (r.S + r.T)) < r.Y + 1 + 2 * r.d := by
  normalize_fact b0 7

private theorem fact148 {r : Register} (b0 : Pos r 4) :
    r.X - (1 - r.T - r.S) + r.n ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact149 {r : Register} (b0 : Pos r 5) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact150 {r : Register} (b0 : Pos r 5) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact151 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact152 {r : Register} (b0 : Pos r 5) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact153 {r : Register} (b0 : Pos r 5) :
    r.X + r.n < r.T ∨ 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact154 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact155 {r : Register} (b0 : Pos r 5) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact156 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact157 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 3

private theorem fact158 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 4

private theorem fact159 {r : Register} (b0 : Pos r 6) :
    1 < r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact160 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + 1 - r.T - 1) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact161 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact162 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact163 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact164 {r : Register} (b0 : Pos r 7) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact165 {r : Register} (b0 : Pos r 7) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact166 {r : Register} (b0 : Pos r 7) :
    r.Y ≤ 2 * r.S + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact167 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact168 {r : Register} (b0 : Pos r 8) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact169 {r : Register} (b0 : Pos r 8) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact170 {r : Register} (b0 : Pos r 8) :
    r.Y ≤ 2 * r.S + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem cell0 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h; have f9 := fact9 h
  have f10 := fact10 n20; have f11 := fact11 n30; have f12 := fact12 p; have f13 := fact13 p
  have f14 := fact14 p; have f15 := fact15 p; have f16 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact17 h; have f3 := fact5 h
  have f4 := fact6 h; have f5 := fact7 h; have f6 := fact8 h; have f7 := fact18 h
  have f8 := fact19 n21; have f9 := fact11 n30; have f10 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact21 h; have f10 := fact22 n22; have f11 := fact11 n30; have f12 := fact12 p
  have f13 := fact20 p; have f14 := fact15 p; have f15 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact23 h; have f7 := fact8 h; have f8 := fact21 h
  have f9 := fact9 h; have f10 := fact24 n23; have f11 := fact25 n23; have f12 := fact11 n30
  have f13 := fact13 p; have f14 := fact14 p; have f15 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact27 h; have f3 := fact28 n10
  have f4 := fact29 n31; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact21 h; have f2 := fact30 n11; have f3 := fact31 n40
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact4 h; have f2 := fact21 h; have f3 := fact32 h
  have f4 := fact33 n11; have f5 := fact29 n31; have f6 := fact34 n41; have f7 := fact20 p
  have f8 := fact35 p; have f9 := fact36 p; have f10 := fact37 p; have f11 := fact38 p
  have f12 := fact26 p; have f13 := fact39 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact4 h; have f2 := fact21 h; have f3 := fact29 n31
  have f4 := fact40 n42; have f5 := fact16 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact8 h; have f6 := fact21 h; have f7 := fact32 h; have f8 := fact33 n11
  have f9 := fact41 n11; have f10 := fact29 n31; have f11 := fact42 n43; have f12 := fact20 p
  have f13 := fact35 p; have f14 := fact36 p; have f15 := fact37 p; have f16 := fact38 p
  have f17 := fact15 p; have f18 := fact26 p; have f19 := fact39 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact27 h; have f3 := fact29 n31
  have f4 := fact43 n70; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact17 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact7 h; have f9 := fact45 n12; have f10 := fact46 n60; have f11 := fact47 n60
  have f12 := fact48 n60; have f13 := fact49 n71; have f14 := fact50 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n61 : Neg r 6 1) : False := by
  have f0 := fact0 h; have f1 := fact21 h; have f2 := fact31 n40; have f3 := fact51 n61
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact6 h; have f3 := fact8 h
  have f4 := fact21 h; have f5 := fact32 h; have f6 := fact52 n12; have f7 := fact53 n12
  have f8 := fact29 n31; have f9 := fact34 n41; have f10 := fact49 n71; have f11 := fact20 p
  have f12 := fact35 p; have f13 := fact36 p; have f14 := fact37 p; have f15 := fact38 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact54 h; have f1 := fact27 h; have f2 := fact7 h; have f3 := fact52 n12
  have f4 := fact29 n31; have f5 := fact40 n42; have f6 := fact51 n61; have f7 := fact15 p
  have f8 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact21 h; have f8 := fact32 h
  have f9 := fact55 h; have f10 := fact52 n12; have f11 := fact53 n12; have f12 := fact29 n31
  have f13 := fact42 n43; have f14 := fact56 n61; have f15 := fact57 n61; have f16 := fact49 n71
  have f17 := fact20 p; have f18 := fact35 p; have f19 := fact36 p; have f20 := fact37 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact31 n40; have f7 := fact49 n71; have f8 := fact58 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact44 h; have f1 := fact27 h; have f2 := fact31 n40; have f3 := fact59 n81
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact21 h; have f2 := fact60 n20; have f3 := fact29 n31
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact44 h; have f1 := fact5 h; have f2 := fact7 h; have f3 := fact19 n21
  have f4 := fact31 n40; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact54 h; have f3 := fact4 h
  have f4 := fact27 h; have f5 := fact5 h; have f6 := fact7 h; have f7 := fact21 h
  have f8 := fact61 h; have f9 := fact52 n12; have f10 := fact22 n22; have f11 := fact62 n22
  have f12 := fact29 n31; have f13 := fact31 n40; have f14 := fact63 n62; have f15 := fact49 n71
  have f16 := fact64 n82; have f17 := fact15 p; have f18 := fact65 p; have f19 := fact66 p
  have f20 := fact67 p; have f21 := fact68 p; have f22 := fact16 p; have f23 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (n82 : Neg r 8 2) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact27 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact24 n23; have f7 := fact69 n23
  have f8 := fact29 n31; have f9 := fact31 n40; have f10 := fact50 n71; have f11 := fact64 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (n83 : Neg r 8 3) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact27 h; have f3 := fact5 h
  have f4 := fact18 h; have f5 := fact31 n40; have f6 := fact63 n62; have f7 := fact49 n71
  have f8 := fact70 n83; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact34 n41; have f6 := fact63 n62; have f7 := fact38 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact54 h; have f1 := fact27 h; have f2 := fact7 h; have f3 := fact29 n31
  have f4 := fact40 n42; have f5 := fact63 n62; have f6 := fact49 n71; have f7 := fact15 p
  have f8 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n62 : Neg r 6 2) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact5 h
  have f4 := fact7 h; have f5 := fact42 n43; have f6 := fact63 n62; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact27 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact8 h; have f9 := fact21 h; have f10 := fact52 n12; have f11 := fact53 n12
  have f12 := fact29 n31; have f13 := fact71 n63; have f14 := fact72 n63; have f15 := fact73 n63
  have f16 := fact49 n71; have f17 := fact74 n71; have f18 := fact20 p; have f19 := fact35 p
  have f20 := fact36 p; have f21 := fact37 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact21 h; have f7 := fact61 h; have f8 := fact22 n22
  have f9 := fact62 n22; have f10 := fact29 n31; have f11 := fact31 n40; have f12 := fact75 n72
  have f13 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact21 h; have f2 := fact29 n31; have f3 := fact76 n50
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact44 h; have f1 := fact27 h; have f2 := fact17 h; have f3 := fact5 h
  have f4 := fact6 h; have f5 := fact7 h; have f6 := fact29 n31; have f7 := fact77 n51
  have f8 := fact75 n72; have f9 := fact58 n80; have f10 := fact78 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact27 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact24 n23; have f7 := fact69 n23
  have f8 := fact29 n31; have f9 := fact79 n52; have f10 := fact80 n52; have f11 := fact81 n52
  have f12 := fact75 n72; have f13 := fact58 n80; have f14 := fact78 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n53 : Neg r 5 3) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact44 h; have f1 := fact27 h; have f2 := fact6 h; have f3 := fact29 n31
  have f4 := fact82 n53; have f5 := fact75 n72; have f6 := fact58 n80
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (n82 : Neg r 8 2) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact27 h; have f3 := fact5 h
  have f4 := fact6 h; have f5 := fact24 n23; have f6 := fact69 n23; have f7 := fact29 n31
  have f8 := fact75 n72; have f9 := fact64 n82; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact75 n72; have f6 := fact70 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact34 n41; have f6 := fact75 n72; have f7 := fact38 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact27 h; have f3 := fact5 h
  have f4 := fact42 n43; have f5 := fact75 n72; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact27 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact8 h
  have f8 := fact52 n12; have f9 := fact45 n12; have f10 := fact53 n12; have f11 := fact29 n31
  have f12 := fact83 n73; have f13 := fact35 p; have f14 := fact36 p; have f15 := fact37 p
  have f16 := fact26 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact8 h; have f7 := fact21 h; have f8 := fact84 h
  have f9 := fact85 n13; have f10 := fact86 n13; have f11 := fact29 n31; have f12 := fact20 p
  have f13 := fact35 p; have f14 := fact36 p; have f15 := fact15 p; have f16 := fact26 p
  have f17 := fact39 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact21 h; have f8 := fact9 h
  have f9 := fact10 n20; have f10 := fact87 n20; have f11 := fact88 n32; have f12 := fact31 n40
  have f13 := fact89 p; have f14 := fact90 p; have f15 := fact91 p; have f16 := fact92 p
  have f17 := fact12 p; have f18 := fact13 p; have f19 := fact14 p; have f20 := fact15 p
  have f21 := fact16 p; have f22 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact21 h; have f6 := fact22 n22; have f7 := fact31 n40; have f8 := fact46 n60
  have f9 := fact89 p; have f10 := fact90 p; have f11 := fact91 p; have f12 := fact92 p
  have f13 := fact12 p; have f14 := fact15 p; have f15 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact21 h
  have f9 := fact93 h; have f10 := fact9 h; have f11 := fact24 n23; have f12 := fact25 n23
  have f13 := fact88 n32; have f14 := fact31 n40; have f15 := fact94 n50; have f16 := fact95 n50
  have f17 := fact46 n60; have f18 := fact58 n80; have f19 := fact89 p; have f20 := fact90 p
  have f21 := fact91 p; have f22 := fact92 p; have f23 := fact12 p; have f24 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact27 h
  have f4 := fact17 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact24 n23; have f9 := fact69 n23; have f10 := fact88 n32; have f11 := fact77 n51
  have f12 := fact78 n80; have f13 := fact96 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact27 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact7 h; have f9 := fact8 h; have f10 := fact21 h; have f11 := fact24 n23
  have f12 := fact25 n23; have f13 := fact88 n32; have f14 := fact31 n40; have f15 := fact79 n52
  have f16 := fact80 n52; have f17 := fact81 n52; have f18 := fact46 n60; have f19 := fact58 n80
  have f20 := fact78 n80; have f21 := fact89 p; have f22 := fact90 p; have f23 := fact91 p
  have f24 := fact92 p; have f25 := fact12 p; have f26 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact27 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact88 n32; have f7 := fact82 n53
  have f8 := fact97 n53; have f9 := fact98 n53; have f10 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact27 h; have f3 := fact31 n40
  have f4 := fact59 n81; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact27 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact21 h; have f9 := fact24 n23; have f10 := fact69 n23; have f11 := fact25 n23
  have f12 := fact88 n32; have f13 := fact31 n40; have f14 := fact48 n60; have f15 := fact64 n82
  have f16 := fact89 p; have f17 := fact90 p; have f18 := fact91 p; have f19 := fact92 p
  have f20 := fact12 p; have f21 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact27 h; have f3 := fact5 h
  have f4 := fact88 n32; have f5 := fact70 n83; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact21 h; have f10 := fact9 h; have f11 := fact60 n20; have f12 := fact10 n20
  have f13 := fact87 n20; have f14 := fact88 n32; have f15 := fact31 n40; have f16 := fact99 n62
  have f17 := fact58 n80; have f18 := fact89 p; have f19 := fact90 p; have f20 := fact91 p
  have f21 := fact92 p; have f22 := fact12 p; have f23 := fact13 p; have f24 := fact15 p
  have f25 := fact16 p; have f26 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact8 h; have f2 := fact21 h; have f3 := fact19 n21
  have f4 := fact58 n80; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact8 h; have f6 := fact21 h; have f7 := fact100 n22; have f8 := fact22 n22
  have f9 := fact31 n40; have f10 := fact63 n62; have f11 := fact101 n80; have f12 := fact89 p
  have f13 := fact90 p; have f14 := fact91 p; have f15 := fact92 p; have f16 := fact12 p
  have f17 := fact15 p; have f18 := fact16 p; have f19 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (n62 : Neg r 6 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact8 h; have f7 := fact21 h; have f8 := fact9 h
  have f9 := fact24 n23; have f10 := fact25 n23; have f11 := fact88 n32; have f12 := fact31 n40
  have f13 := fact76 n50; have f14 := fact94 n50; have f15 := fact63 n62; have f16 := fact99 n62
  have f17 := fact58 n80; have f18 := fact89 p; have f19 := fact90 p; have f20 := fact91 p
  have f21 := fact92 p; have f22 := fact12 p; have f23 := fact13 p; have f24 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact5 h
  have f4 := fact6 h; have f5 := fact7 h; have f6 := fact88 n32; have f7 := fact77 n51
  have f8 := fact63 n62; have f9 := fact78 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n62 : Neg r 6 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact27 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact8 h
  have f8 := fact21 h; have f9 := fact24 n23; have f10 := fact25 n23; have f11 := fact88 n32
  have f12 := fact31 n40; have f13 := fact81 n52; have f14 := fact63 n62; have f15 := fact58 n80
  have f16 := fact78 n80; have f17 := fact89 p; have f18 := fact90 p; have f19 := fact91 p
  have f20 := fact92 p; have f21 := fact12 p; have f22 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (n62 : Neg r 6 2) : False := by
  have f0 := fact44 h; have f1 := fact27 h; have f2 := fact6 h; have f3 := fact88 n32
  have f4 := fact82 n53; have f5 := fact63 n62; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact21 h; have f10 := fact9 h; have f11 := fact10 n20; have f12 := fact87 n20
  have f13 := fact88 n32; have f14 := fact31 n40; have f15 := fact64 n82; have f16 := fact89 p
  have f17 := fact90 p; have f18 := fact91 p; have f19 := fact92 p; have f20 := fact12 p
  have f21 := fact13 p; have f22 := fact15 p; have f23 := fact16 p; have f24 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact8 h; have f7 := fact21 h; have f8 := fact61 h
  have f9 := fact22 n22; have f10 := fact62 n22; have f11 := fact31 n40; have f12 := fact63 n62
  have f13 := fact89 p; have f14 := fact90 p; have f15 := fact91 p; have f16 := fact92 p
  have f17 := fact12 p; have f18 := fact15 p; have f19 := fact16 p; have f20 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact27 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact8 h; have f9 := fact21 h; have f10 := fact24 n23; have f11 := fact69 n23
  have f12 := fact25 n23; have f13 := fact88 n32; have f14 := fact31 n40; have f15 := fact64 n82
  have f16 := fact89 p; have f17 := fact90 p; have f18 := fact91 p; have f19 := fact92 p
  have f20 := fact12 p; have f21 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n62 : Neg r 6 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact44 h; have f1 := fact27 h; have f2 := fact6 h; have f3 := fact88 n32
  have f4 := fact63 n62; have f5 := fact70 n83; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact7 h
  have f5 := fact88 n32; have f6 := fact71 n63; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact21 h; have f8 := fact32 h
  have f9 := fact88 n32; have f10 := fact34 n41; have f11 := fact37 p; have f12 := fact38 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact54 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact27 h
  have f4 := fact7 h; have f5 := fact8 h; have f6 := fact21 h; have f7 := fact88 n32
  have f8 := fact40 n42; have f9 := fact12 p; have f10 := fact15 p; have f11 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact21 h; have f8 := fact93 h
  have f9 := fact9 h; have f10 := fact88 n32; have f11 := fact42 n43; have f12 := fact94 n50
  have f13 := fact95 n50; have f14 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact44 h; have f1 := fact27 h; have f2 := fact6 h; have f3 := fact88 n32
  have f4 := fact42 n43; have f5 := fact77 n51; have f6 := fact43 n70
  clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h
  have f4 := fact7 h; have f5 := fact88 n32; have f6 := fact42 n43; have f7 := fact46 n60
  have f8 := fact74 n71; have f9 := fact50 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact7 h; have f6 := fact21 h; have f7 := fact32 h; have f8 := fact55 h
  have f9 := fact88 n32; have f10 := fact42 n43; have f11 := fact77 n51; have f12 := fact56 n61
  have f13 := fact57 n61; have f14 := fact49 n71; have f15 := fact20 p; have f16 := fact35 p
  have f17 := fact36 p; have f18 := fact37 p; have f19 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact7 h
  have f5 := fact88 n32; have f6 := fact83 n73; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n52 : Neg r 5 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact7 h
  have f5 := fact42 n43; have f6 := fact79 n52; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact27 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact7 h; have f9 := fact18 h; have f10 := fact88 n32; have f11 := fact42 n43
  have f12 := fact82 n53; have f13 := fact97 n53; have f14 := fact98 n53; have f15 := fact89 p
  have f16 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact102 n33; have f8 := fact103 p
  have f9 := fact20 p; have f10 := fact35 p; have f11 := fact36 p; have f12 := fact26 p
  have f13 := fact39 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact104 n00; have f7 := fact105 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact106 n01; have f11 := fact107 n01; have f12 := fact108 p
  have f13 := fact109 p; have f14 := fact110 p; have f15 := fact111 p; have f16 := fact112 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact113 n02; have f7 := fact114 p; have f8 := fact111 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact17 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact7 h; have f9 := fact8 h; have f10 := fact115 n03; have f11 := fact116 n03
  have f12 := fact117 p; have f13 := fact118 p; have f14 := fact119 p; have f15 := fact120 p
  have f16 := fact108 p; have f17 := fact111 p; have f18 := fact112 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact54 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact27 h
  have f8 := fact5 h; have f9 := fact6 h; have f10 := fact7 h; have f11 := fact8 h
  have f12 := fact104 n00; have f13 := fact121 n00; have f14 := fact122 p; have f15 := fact123 p
  have f16 := fact124 p; have f17 := fact125 p; have f18 := fact126 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact106 n01; have f7 := fact127 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 2) : False := by
  have f0 := fact44 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact54 h
  have f4 := fact3 h; have f5 := fact27 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact7 h; have f9 := fact8 h; have f10 := fact113 n02; have f11 := fact128 n02
  have f12 := fact122 p; have f13 := fact129 p; have f14 := fact124 p; have f15 := fact125 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact115 n03; have f7 := fact124 p; have f8 := fact130 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h; have f4 := fact8 h
  have f5 := fact131 h; have f6 := fact132 n00; have f7 := fact133 n00; have f8 := fact134 p
  have f9 := fact135 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact3 h; have f1 := fact6 h; have f2 := fact7 h; have f3 := fact8 h
  have f4 := fact106 n01; have f5 := fact134 p; have f6 := fact136 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact113 n02; have f6 := fact137 p; have f7 := fact135 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact131 h; have f8 := fact138 h
  have f9 := fact116 n03; have f10 := fact139 n03; have f11 := fact134 p; have f12 := fact136 p
  have f13 := fact135 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact3 h; have f1 := fact6 h; have f2 := fact7 h; have f3 := fact8 h
  have f4 := fact104 n00; have f5 := fact140 p; have f6 := fact141 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 4) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact8 h; have f6 := fact142 h; have f7 := fact143 h; have f8 := fact144 n01
  have f9 := fact145 n01; have f10 := fact140 p; have f11 := fact141 p; have f12 := fact146 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h; have f4 := fact8 h
  have f5 := fact143 h; have f6 := fact128 n02; have f7 := fact147 n02; have f8 := fact140 p
  have f9 := fact141 p; have f10 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact115 n03; have f6 := fact146 p; have f7 := fact148 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact54 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact27 h; have f7 := fact5 h
  have f8 := fact6 h; have f9 := fact7 h; have f10 := fact8 h; have f11 := fact104 n00
  have f12 := fact121 n00; have f13 := fact132 n00; have f14 := fact149 p; have f15 := fact150 p
  have f16 := fact151 p; have f17 := fact152 p; have f18 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact8 h; have f1 := fact21 h; have f2 := fact106 n01; have f3 := fact154 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact113 n02; have f8 := fact151 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact8 h; have f1 := fact21 h; have f2 := fact115 n03; have f3 := fact155 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 6) : False := by
  have f0 := fact8 h; have f1 := fact21 h; have f2 := fact104 n00; have f3 := fact156 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact106 n01; have f10 := fact107 n01; have f11 := fact144 n01; have f12 := fact157 p
  have f13 := fact158 p; have f14 := fact159 p; have f15 := fact160 p; have f16 := fact161 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 6) : False := by
  have f0 := fact8 h; have f1 := fact21 h; have f2 := fact113 n02; have f3 := fact162 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 6) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact115 n03; have f8 := fact160 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact7 h
  have f5 := fact104 n00; have f6 := fact163 p; have f7 := fact164 p; have f8 := fact165 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h
  have f4 := fact18 h; have f5 := fact106 n01; have f6 := fact166 p; have f7 := fact164 p
  have f8 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact7 h
  have f5 := fact113 n02; have f6 := fact163 p; have f7 := fact166 p; have f8 := fact164 p
  have f9 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact115 n03; have f7 := fact163 p; have f8 := fact166 p
  have f9 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h
  have f4 := fact104 n00; have f5 := fact167 p; have f6 := fact168 p; have f7 := fact169 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 8) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact7 h
  have f5 := fact106 n01; have f6 := fact170 p; have f7 := fact168 p; have f8 := fact169 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact113 n02; have f7 := fact167 p; have f8 := fact170 p
  have f9 := fact168 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact7 h
  have f5 := fact115 n03; have f6 := fact167 p; have f7 := fact170 p; have f8 := fact168 p
  have f9 := fact169 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell0 h n20 n30 p
  · exact cell1 h n21 n30 p
  · exact cell2 h n22 n30 p
  · exact cell3 h n23 n30 p

private theorem cover1 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell5 h n11 n40
  · exact cell6 h n11 n31 n41 p
  · exact cell7 h n31 n42 p
  · exact cell8 h n11 n31 n43 p

private theorem cover2 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell11 h n40 n61
  · exact cell12 h n12 n31 n41 n71 p
  · exact cell13 h n12 n31 n42 n61 p
  · exact cell14 h n12 n31 n43 n61 n71 p

private theorem cover3 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (n82 : Neg r 8 2) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell17 h n20 n31
  · exact cell18 h n21 n40
  · exact cell19 h n12 n22 n31 n40 n62 n71 n82 p
  · exact cell20 h n23 n31 n40 n71 n82

private theorem cover4 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell15 h n40 n71 n80
  · exact cell16 h n40 n81
  · exact cover3 h n12 n31 n40 n62 n71 n82 o2 p
  · exact cell21 h n40 n62 n71 n83

private theorem cover5 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover4 h n12 n31 n40 n62 n71 o2 o8 p
  · exact cell22 h n41 n62 p
  · exact cell23 h n31 n42 n62 n71 p
  · exact cell24 h n43 n62

private theorem cover6 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell10 h n12 n60 n71
  · exact cover2 h n12 n31 n61 n71 o4 p
  · exact cover5 h n12 n31 n62 n71 o2 o4 o8 p
  · exact cell25 h n12 n31 n63 n71 p

private theorem cover7 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) (o5 : Outside r 5) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell27 h n31 n50
  · exact cell28 h n31 n51 n72 n80
  · exact cell29 h n23 n31 n52 n72 n80
  · exact cell30 h n31 n53 n72 n80

private theorem cover8 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o5 : Outside r 5) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover7 h n23 n31 n72 n80 o5
  · exact cell16 h n40 n81
  · exact cell31 h n23 n31 n72 n82
  · exact cell32 h n72 n83

private theorem cover9 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell17 h n20 n31
  · exact cell18 h n21 n40
  · exact cell26 h n22 n31 n40 n72 p
  · exact cover8 h n23 n31 n40 n72 o5 o8

private theorem cover10 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover9 h n31 n40 n72 o2 o5 o8 p
  · exact cell33 h n41 n72 p
  · exact cell7 h n31 n42 p
  · exact cell34 h n43 n72

private theorem cover11 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell9 h n31 n70
  · exact cover6 h n12 n31 n71 o2 o4 o6 o8 p
  · exact cover10 h n31 n72 o2 o4 o5 o8 p
  · exact cell35 h n12 n31 n73 p

private theorem cover12 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (o1 : Outside r 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell4 h n10 n31
  · exact cover1 h n11 n31 o4 p
  · exact cover11 h n12 n31 o2 o4 o5 o6 o7 o8 p
  · exact cell36 h n13 n31 p

private theorem cover13 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell39 h n23 n32 n40 n50 n60 n80 p
  · exact cell40 h n23 n32 n51 n80
  · exact cell41 h n23 n32 n40 n52 n60 n80 p
  · exact cell42 h n32 n53 p

private theorem cover14 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover13 h n23 n32 n40 n60 n80 o5 p
  · exact cell43 h n40 n81
  · exact cell44 h n23 n32 n40 n60 n82 p
  · exact cell45 h n32 n83

private theorem cover15 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell37 h n20 n32 n40 p
  · exact cell18 h n21 n40
  · exact cell38 h n22 n40 n60 p
  · exact cover14 h n23 n32 n40 n60 o5 o8 p

private theorem cover16 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n80 : Neg r 8 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell49 h n23 n32 n40 n50 n62 n80 p
  · exact cell50 h n32 n51 n62 n80
  · exact cell51 h n23 n32 n40 n52 n62 n80 p
  · exact cell52 h n32 n53 n62

private theorem cover17 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n80 : Neg r 8 0) (o2 : Outside r 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell46 h n20 n32 n40 n62 n80 p
  · exact cell47 h n21 n80
  · exact cell48 h n22 n40 n62 n80 p
  · exact cover16 h n23 n32 n40 n62 n80 o5 p

private theorem cover18 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n82 : Neg r 8 2) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell53 h n20 n32 n40 n82 p
  · exact cell18 h n21 n40
  · exact cell54 h n22 n40 n62 p
  · exact cell55 h n23 n32 n40 n82 p

private theorem cover19 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover17 h n32 n40 n62 n80 o2 o5 p
  · exact cell43 h n40 n81
  · exact cover18 h n32 n40 n62 n82 o2 p
  · exact cell56 h n32 n62 n83

private theorem cover20 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (o2 : Outside r 2) (o5 : Outside r 5) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover15 h n32 n40 n60 o2 o5 o8 p
  · exact cell11 h n40 n61
  · exact cover19 h n32 n40 n62 o2 o5 o8 p
  · exact cell57 h n32 n63

private theorem cover21 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell62 h n32 n43 n60 n71
  · exact cell63 h n32 n43 n51 n61 n71 p
  · exact cell24 h n43 n62
  · exact cell57 h n32 n63

private theorem cover22 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell61 h n32 n43 n51 n70
  · exact cover21 h n32 n43 n51 n71 o6 p
  · exact cell34 h n43 n72
  · exact cell64 h n32 n73

private theorem cover23 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell60 h n32 n43 n50 p
  · exact cover22 h n32 n43 n51 o6 o7 p
  · exact cell65 h n43 n52
  · exact cell66 h n32 n43 n53 p

private theorem cover24 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover20 h n32 n40 o2 o5 o6 o8 p
  · exact cell58 h n32 n41 p
  · exact cell59 h n32 n42 p
  · exact cover23 h n32 n43 o5 o6 o7 p

private theorem cover25 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover0 h n30 o2 p
  · exact cover12 h n31 o1 o2 o4 o5 o6 o7 o8 p
  · exact cover24 h n32 o2 o4 o5 o6 o7 o8 p
  · exact cell67 h n33 p

private theorem cover26 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell68 h n00 p
  · exact cell69 h n01 p
  · exact cell70 h n02 p
  · exact cell71 h n03 p

private theorem cover27 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 2) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell72 h n00 p
  · exact cell73 h n01 p
  · exact cell74 h n02 p
  · exact cell75 h n03 p

private theorem cover28 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell76 h n00 p
  · exact cell77 h n01 p
  · exact cell78 h n02 p
  · exact cell79 h n03 p

private theorem cover29 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 4) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell80 h n00 p
  · exact cell81 h n01 p
  · exact cell82 h n02 p
  · exact cell83 h n03 p

private theorem cover30 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell84 h n00 p
  · exact cell85 h n01 p
  · exact cell86 h n02 p
  · exact cell87 h n03 p

private theorem cover31 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 6) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell88 h n00 p
  · exact cell89 h n01 p
  · exact cell90 h n02 p
  · exact cell91 h n03 p

private theorem cover32 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell92 h n00 p
  · exact cell93 h n01 p
  · exact cell94 h n02 p
  · exact cell95 h n03 p

private theorem cover33 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell96 h n00 p
  · exact cell97 h n01 p
  · exact cell98 h n02 p
  · exact cell99 h n03 p

private theorem valid {r : Register} (h : Regular r true 0) (i : Fin 9) (j : Fin 4) :
    ((Piece r i.val).line r true 0 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,corrected,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r true 0) :
    (Piece r 1).contains r true 0 ∨ (Piece r 2).contains r true 0 ∨ (Piece r 3).contains r true 0 ∨ (Piece r 4).contains r true 0 ∨ (Piece r 5).contains r true 0 ∨ (Piece r 6).contains r true 0 ∨ (Piece r 7).contains r true 0 ∨ (Piece r 8).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r true 0 (valid h.regular 0) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover25 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r true 0) :
    (Piece r 0).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r true 0 (valid h.regular 1) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover26 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r true 0) :
    (Piece r 0).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r true 0 (valid h.regular 2) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 0 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r true 0) :
    (Piece r 0).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r true 0 (valid h.regular 3) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover28 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r true 0) :
    (Piece r 0).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r true 0 (valid h.regular 4) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover29 h (outside 0 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r true 0) :
    (Piece r 0).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r true 0 (valid h.regular 5) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover30 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r true 0) :
    (Piece r 0).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r true 0 (valid h.regular 6) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover31 h (outside 0 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r true 0) :
    (Piece r 0).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r true 0 (valid h.regular 7) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover32 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r true 0) :
    (Piece r 0).contains r true 0 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r true 0 (valid h.regular 8) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 0) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover33 h (outside 0 (by tauto)) p

/-- At an admissible register the target and the union of the eight pieces contain the same site. -/
theorem coverage (r : Register) (regular : Regular r true 0) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 9, (corrected r true (-1) false i.val).lattice r 1 true 0) :
    ((corrected r true (-1) false 0).contains r true 0) ↔ ∃ i : Fin 8, (corrected r true (-1) false (i.val+1)).contains r true 0 := by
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

end FLatticePaper.Tiles.CorrectedRegisterShortOneDirectLowOdd
