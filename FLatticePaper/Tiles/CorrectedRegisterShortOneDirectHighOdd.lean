import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The ordinary corrected diagram, with prefix letter 1, previous sign -1,
sector 2, and odd physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterShortOneDirectHighOdd

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r true (-1) false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r true 2 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r true 2 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r true 2
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 9, (Piece r i.val).lattice r 1 true 2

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
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact2 {r : Register} (b0 : Hyp r) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact3 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact4 {r : Register} (b0 : Hyp r) :
    0 < r.Y + (r.d - r.n) ∨ r.Y + (r.d - r.n) < 0 ∨ r.X + r.d ≤ 0 ∨ r.M ≤ r.X + r.d := by
  normalize_fact gap b0 5 0 0 0 0

private theorem fact5 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 6

private theorem fact6 {r : Register} (b0 : Neg r 3 0) :
    r.Y - 1 + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact7 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact8 {r : Register} (b0 : Pos r 0) :
    0 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact9 {r : Register} (b0 : Pos r 0) :
    1 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 0 6

private theorem fact10 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact11 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.X - (-r.T + -r.S) + r.n := by
  normalize_fact b0 2 0

private theorem fact12 {r : Register} (b0 : Pos r 0) :
    -1 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact13 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ r.M + (r.S + r.T) + (r.S + r.T) + 4 := by
  normalize_fact b0 3 0

private theorem fact14 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact15 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact16 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact17 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y - 1 := by
  normalize_fact b0 0

private theorem fact18 {r : Register} (b0 : Hyp r) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact19 {r : Register} (b0 : Hyp r) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact20 {r : Register} (b0 : Hyp r) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact21 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact22 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact23 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 7

private theorem fact24 {r : Register} (b0 : Neg r 3 2) :
    r.X - r.T + r.n < 0 := by
  normalize_fact b0 0

private theorem fact25 {r : Register} (b0 : Pos r 0) :
    -1 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 0 4

private theorem fact26 {r : Register} (b0 : Pos r 0) :
    -4 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact27 {r : Register} (b0 : Pos r 0) :
    -3 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact28 {r : Register} (b0 : Pos r 0) :
    -2 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact29 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact30 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X - r.T + (r.d + -r.n) - r.M := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 1 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ 2 - (r.Y + 1 + 2 * r.d) + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact32 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact33 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < -1 ∨ -r.T < r.X - r.M + r.d + r.S := by
  normalize_fact b0 4

private theorem fact34 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) + r.n < 0 ∨ 0 < r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact36 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) + r.n < 1 ∨ 2 * (r.S + r.T) < r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact37 {r : Register} (b0 : Pos r 0) :
    0 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact38 {r : Register} (b0 : Hyp r) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact39 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.T + -r.S) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact41 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -(2 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 0 3

private theorem fact42 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨ r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 0 0

private theorem fact43 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact44 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * r.T < r.X + r.d := by
  normalize_fact b0 7

private theorem fact45 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact46 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ 0 < r.X - r.M + r.d := by
  normalize_fact b0 5

private theorem fact47 {r : Register} (b0 : Neg r 5 2) :
    r.X + r.n < 1 ∨ 2 * r.T < r.Y + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact48 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : Neg r 5 3) :
    r.T < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact50 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M) := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Hyp r) :
    2 * (r.S + r.T) < r.Y - r.M ∨ r.Y - r.M < 2 * (r.S + r.T) ∨ r.X ≤ 1 ∨ 1 ≤ r.X - r.M := by
  normalize_fact gap b0 1 1 0 (-1) 0

private theorem fact53 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) < r.Y - r.M ∨ r.X - r.M < 1 := by
  normalize_fact b0 5

private theorem fact54 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 0

private theorem fact55 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 3 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -(3 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 2

private theorem fact56 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 2 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -(2 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 3

private theorem fact57 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 1 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 1 4

private theorem fact58 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 4 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ 4 * (r.M + 2 * (r.S + r.T)) + 2 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact59 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 3 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ 3 * (r.M + 2 * (r.S + r.T)) + 2 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact60 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 2 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ 2 * (r.M + 2 * (r.S + r.T)) + 2 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact61 {r : Register} (b0 : Neg r 4 2) :
    r.X - (1 - r.T - r.S) + r.n < 0 := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Hyp r) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact63 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M) < 1 ∨ r.S + r.T < 1 - (r.X - r.M) := by
  normalize_fact b0 6

private theorem fact64 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (1 - r.T - r.S) + (r.d + -r.n) - r.M := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact66 {r : Register} (b0 : Hyp r) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact67 {r : Register} (b0 : Hyp r) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact68 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact69 {r : Register} (b0 : Hyp r) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact70 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact71 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + r.n < 1 ∨ 2 * (r.S + r.T) < r.Y - r.M + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact72 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < -4 ∨ -(4 * r.T) < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1

private theorem fact73 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < -1 ∨ -r.T < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 4

private theorem fact74 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 7

private theorem fact75 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M - 1)) < 1 ∨ r.T < r.M - r.T - r.X := by
  normalize_fact b0 6

private theorem fact77 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M - 1)) < 2 ∨ 2 * r.T < r.M - r.T - r.X := by
  normalize_fact b0 7

private theorem fact78 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T)) := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 4 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -(4 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 1

private theorem fact80 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < r.M + 2 * (r.S + r.T) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact81 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) ∨ r.Y - (2 * (r.S + r.T) - 1) < r.M ∨ r.X ≤ 1 - r.T ∨ r.S + r.M ≤ r.X - (1 - r.T - r.S) := by
  normalize_fact gap b0 4 1 0 0 1

private theorem fact82 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) ∨ r.X - (r.M + 1 - r.T - 1) < 1 := by
  normalize_fact b0 5

private theorem fact83 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T)) < 1 ∨ r.T < 1 - (r.X - (r.M + 1 - r.T - 1)) := by
  normalize_fact b0 6

private theorem fact84 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y + 1) < 1 ∨ r.S + r.T < 1 - (r.X - (-r.T + -r.S)) := by
  normalize_fact b0 6

private theorem fact85 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 1 ∨ 2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact87 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact88 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - 2 * r.T) := by
  normalize_fact b0 0

private theorem fact89 {r : Register} (b0 : Neg r 8 2) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n < 0 := by
  normalize_fact b0 0

private theorem fact90 {r : Register} (b0 : Neg r 8 3) :
    r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 0

private theorem fact91 {r : Register} (b0 : Neg r 6 3) :
    r.T ≤ 4 + (r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact92 {r : Register} (b0 : Neg r 6 3) :
    r.T < r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact93 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S < r.Y - (r.M - 1) ∨ r.X < r.M - r.T := by
  normalize_fact b0 5

private theorem fact94 {r : Register} (b0 : Neg r 7 2) :
    r.X - (r.M - r.T) + r.n < 0 := by
  normalize_fact b0 0

private theorem fact95 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact96 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T < r.Y ∨ r.X < 1 := by
  normalize_fact b0 5

private theorem fact97 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - r.Y < 1 ∨ r.T < 1 - r.X := by
  normalize_fact b0 6

private theorem fact98 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d := by
  normalize_fact b0 6

private theorem fact99 {r : Register} (b0 : Neg r 7 3) :
    r.T < r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 0

private theorem fact100 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < -1 ∨ -r.T < r.X + r.d := by
  normalize_fact b0 4

private theorem fact101 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 0 ∨ 0 < r.X + r.d := by
  normalize_fact b0 5

private theorem fact102 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 6

private theorem fact103 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact104 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (-r.T + -r.S) + (r.d + -r.n)) < -1 ∨ r.Y + 1 + 2 * r.d < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact105 {r : Register} (b0 : Neg r 5 2) :
    r.X + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact106 {r : Register} (b0 : Neg r 5 2) :
    r.X + r.n < 0 ∨ 0 < r.Y + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact107 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -(4 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 0 1

private theorem fact108 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -(3 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 0 2

private theorem fact109 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact110 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X - r.M + (r.d + -r.n)) < -1 ∨ r.Y - r.M + 2 * r.d < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact111 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact112 {r : Register} (b0 : Pos r 0) :
    2 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ r.M + (r.S + r.T) + (r.S + r.T) := by
  normalize_fact b0 0 7

private theorem fact113 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact114 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact115 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact116 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 1) < -1 ∨ -r.T + -r.S + (-r.T + -r.S + -r.M) < 2 * (1 - (r.X - (-r.T + -r.S))) := by
  normalize_fact b0 4

private theorem fact117 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X - r.M := by
  normalize_fact b0 1 1

private theorem fact118 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - r.M) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact119 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact120 {r : Register} (b0 : Pos r 1) :
    -3 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact121 {r : Register} (b0 : Pos r 1) :
    -2 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact122 {r : Register} (b0 : Pos r 1) :
    -1 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact123 {r : Register} (b0 : Pos r 1) :
    0 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact124 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact125 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + (r.d + -r.n) < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - r.M + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact126 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact127 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) ≤ 4 + (r.X - (-r.T + -r.S) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact128 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) - (r.X - (-r.T + -r.S) + (r.d + -r.n)) < -1 ∨ -(2 * (r.S + r.T)) < 2 - (r.Y + 1 + 2 * r.d) + r.M := by
  normalize_fact b0 4

private theorem fact129 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d < 2 := by
  normalize_fact b0 5

private theorem fact130 {r : Register} (b0 : Pos r 1) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact131 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - r.M := by
  normalize_fact b0 1 3

private theorem fact132 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + (r.d + -r.n) < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - r.M + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact133 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < 2 * (r.X - (-r.T + -r.S) + r.d) := by
  normalize_fact b0 6

private theorem fact134 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact135 {r : Register} (b0 : Pos r 2) :
    0 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact136 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact137 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.X - (-r.T + -r.S) + r.n := by
  normalize_fact b0 2 0

private theorem fact138 {r : Register} (b0 : Pos r 2) :
    -1 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact139 {r : Register} (b0 : Pos r 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact140 {r : Register} (b0 : Pos r 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact141 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) + r.n < 0 ∨ 0 < r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact142 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) + r.n < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact143 {r : Register} (b0 : Pos r 2) :
    -1 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact144 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 < 2 * (r.S + r.T) ∨ 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 5

private theorem fact145 {r : Register} (b0 : Pos r 2) :
    0 < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact146 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S + r.M ∨ r.S + 2 * r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 1 1

private theorem fact147 {r : Register} (b0 : Hyp r) :
    r.S < r.X - r.T + (r.d + -r.n) - r.M ∨ r.X - r.T + (r.d + -r.n) - r.M < r.S ∨ r.Y - 1 + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - 1 + 2 * r.d := by
  normalize_fact gap b0 3 3 0 0 0

private theorem fact148 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 2 ∨ r.M + (r.S + r.T) + (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 7

private theorem fact149 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 3 ∨ 3 * (r.M + (r.S + r.T) + (r.S + r.T)) < 2 * (r.X - (-r.T + -r.S) + r.d) := by
  normalize_fact b0 8

private theorem fact150 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact151 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact152 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact153 {r : Register} (b0 : Pos r 3) :
    r.X - r.T + (r.d + -r.n) ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact154 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact155 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.X - (1 - r.T - r.S) + r.n := by
  normalize_fact b0 2 0

private theorem fact156 {r : Register} (b0 : Pos r 4) :
    r.X - (1 - r.T - r.S) + (r.d + -r.n) ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact157 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) ∨ r.Y - (2 * (r.S + r.T) - 1) < r.M ∨ r.M + r.X ≤ 1 - r.T - r.S ∨ 1 ≤ r.X + r.S + r.T := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact158 {r : Register} (b0 : Hyp r) :
    0 < r.X - (1 - r.T - r.S) + r.n ∨ r.X - (1 - r.T - r.S) + r.n < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + (-r.d - r.n) := by
  normalize_fact gap b0 4 2 0 0 0

private theorem fact159 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact160 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 1) < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < 2 * (1 - (r.X - (-r.T + -r.S))) := by
  normalize_fact b0 6

private theorem fact161 {r : Register} (b0 : Pos r 4) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact162 {r : Register} (b0 : Pos r 5) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact163 {r : Register} (b0 : Pos r 5) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact164 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact165 {r : Register} (b0 : Pos r 5) :
    -1 < r.X + r.n ∨ r.Y + (-r.d - r.n) ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact166 {r : Register} (b0 : Pos r 5) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact167 {r : Register} (b0 : Pos r 5) :
    r.X + (r.d + -r.n) < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact168 {r : Register} (b0 : Pos r 5) :
    r.X + (r.d + -r.n) < 3 + r.T ∨ 3 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact169 {r : Register} (b0 : Pos r 5) :
    r.X + (r.d + -r.n) < 2 + r.T ∨ 2 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact170 {r : Register} (b0 : Pos r 5) :
    r.X + (r.d + -r.n) < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact171 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact172 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact173 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 3

private theorem fact174 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 4

private theorem fact175 {r : Register} (b0 : Pos r 6) :
    0 < r.X - (r.M + 1 - r.T - 1) + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact176 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact177 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact178 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + r.n := by
  normalize_fact b0 2 0

private theorem fact179 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact180 {r : Register} (b0 : Pos r 7) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact181 {r : Register} (b0 : Pos r 7) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact182 {r : Register} (b0 : Pos r 7) :
    r.Y ≤ 2 * r.S + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact183 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact184 {r : Register} (b0 : Pos r 8) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n := by
  normalize_fact b0 2 0

private theorem fact185 {r : Register} (b0 : Pos r 8) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact186 {r : Register} (b0 : Pos r 8) :
    r.Y ≤ 2 * r.S + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem cell0 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n20; have f6 := fact6 n30; have f7 := fact7 p; have f8 := fact8 p
  have f9 := fact9 p; have f10 := fact10 p; have f11 := fact11 p; have f12 := fact12 p
  have f13 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact14 h; have f1 := fact15 h; have f2 := fact16 n10; have f3 := fact17 n31
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact21 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact22 h; have f9 := fact4 h; have f10 := fact5 n20; have f11 := fact23 n20
  have f12 := fact24 n32; have f13 := fact25 p; have f14 := fact8 p; have f15 := fact9 p
  have f16 := fact10 p; have f17 := fact11 p; have f18 := fact26 p; have f19 := fact27 p
  have f20 := fact28 p; have f21 := fact12 p; have f22 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact29 n20
  have f4 := fact30 n33; have f5 := fact10 p; have f6 := fact31 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n21 : Neg r 2 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact2 h; have f6 := fact16 n10; have f7 := fact32 n21
  have f8 := fact11 p; have f9 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n22 : Neg r 2 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact21 h
  have f8 := fact2 h; have f9 := fact33 n10; have f10 := fact34 n22; have f11 := fact35 n22
  have f12 := fact36 n22; have f13 := fact7 p; have f14 := fact11 p; have f15 := fact12 p
  have f16 := fact37 p; have f17 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact38 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact1 h
  have f8 := fact21 h; have f9 := fact2 h; have f10 := fact3 h; have f11 := fact22 h
  have f12 := fact4 h; have f13 := fact16 n10; have f14 := fact39 n23; have f15 := fact40 n23
  have f16 := fact6 n30; have f17 := fact41 p; have f18 := fact25 p; have f19 := fact8 p
  have f20 := fact9 p; have f21 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact38 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact1 h
  have f8 := fact21 h; have f9 := fact2 h; have f10 := fact42 h; have f11 := fact4 h
  have f12 := fact16 n10; have f13 := fact39 n23; have f14 := fact40 n23; have f15 := fact24 n32
  have f16 := fact43 n50; have f17 := fact44 n50; have f18 := fact8 p; have f19 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact16 n10; have f6 := fact45 n51; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact38 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact1 h
  have f8 := fact21 h; have f9 := fact2 h; have f10 := fact46 n10; have f11 := fact39 n23
  have f12 := fact40 n23; have f13 := fact24 n32; have f14 := fact47 n52; have f15 := fact8 p
  have f16 := fact11 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact38 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact24 n32; have f7 := fact48 n53
  have f8 := fact49 n53; have f9 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact16 n10
  have f4 := fact30 n33; have f5 := fact10 p; have f6 := fact31 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact50 n11; have f7 := fact51 n40
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact21 h
  have f8 := fact2 h; have f9 := fact22 h; have f10 := fact52 h; have f11 := fact53 n11
  have f12 := fact54 n41; have f13 := fact55 p; have f14 := fact56 p; have f15 := fact57 p
  have f16 := fact13 p; have f17 := fact58 p; have f18 := fact59 p; have f19 := fact60 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact50 n11
  have f4 := fact61 n42; have f5 := fact7 p; have f6 := fact37 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact62 h; have f2 := fact14 h; have f3 := fact18 h
  have f4 := fact19 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact22 h; have f10 := fact52 h; have f11 := fact53 n11
  have f12 := fact63 n11; have f13 := fact64 n43; have f14 := fact7 p; have f15 := fact55 p
  have f16 := fact56 p; have f17 := fact57 p; have f18 := fact11 p; have f19 := fact13 p
  have f20 := fact58 p; have f21 := fact59 p; have f22 := fact60 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact65 n12; have f6 := fact5 n20; have f7 := fact6 n30; have f8 := fact7 p
  have f9 := fact8 p; have f10 := fact9 p; have f11 := fact11 p; have f12 := fact12 p
  have f13 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact66 h; have f2 := fact18 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact2 h; have f7 := fact22 h
  have f8 := fact32 n21; have f9 := fact6 n30; have f10 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact67 h; have f1 := fact15 h; have f2 := fact1 h; have f3 := fact68 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact65 n12; have f7 := fact35 n22
  have f8 := fact6 n30; have f9 := fact7 p; have f10 := fact11 p; have f11 := fact12 p
  have f12 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact66 h; have f3 := fact18 h
  have f4 := fact38 h; have f5 := fact69 h; have f6 := fact1 h; have f7 := fact21 h
  have f8 := fact2 h; have f9 := fact3 h; have f10 := fact4 h; have f11 := fact65 n12
  have f12 := fact39 n23; have f13 := fact40 n23; have f14 := fact6 n30; have f15 := fact8 p
  have f16 := fact9 p; have f17 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact14 h; have f1 := fact15 h; have f2 := fact17 n31; have f3 := fact70 n70
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact38 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact1 h
  have f8 := fact71 n12; have f9 := fact72 n60; have f10 := fact73 n60; have f11 := fact74 n60
  have f12 := fact75 n71; have f13 := fact76 n71; have f14 := fact77 n71; have f15 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n61 : Neg r 6 1) (n71 : Neg r 7 1) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact51 n40; have f6 := fact78 n61; have f7 := fact75 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact38 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact52 h; have f10 := fact65 n12; have f11 := fact71 n12
  have f12 := fact17 n31; have f13 := fact54 n41; have f14 := fact75 n71; have f15 := fact10 p
  have f16 := fact79 p; have f17 := fact55 p; have f18 := fact56 p; have f19 := fact57 p
  have f20 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact19 h; have f1 := fact38 h; have f2 := fact69 h; have f3 := fact22 h
  have f4 := fact17 n31; have f5 := fact61 n42; have f6 := fact75 n71; have f7 := fact7 p
  have f8 := fact80 p; have f9 := fact37 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n43 : Neg r 4 3) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact38 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact1 h
  have f8 := fact2 h; have f9 := fact3 h; have f10 := fact52 h; have f11 := fact81 h
  have f12 := fact65 n12; have f13 := fact71 n12; have f14 := fact64 n43; have f15 := fact82 n61
  have f16 := fact83 n61; have f17 := fact56 p; have f18 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact29 n20; have f3 := fact17 n31
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact67 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact1 h
  have f8 := fact68 h; have f9 := fact32 n21; have f10 := fact84 n21; have f11 := fact17 n31
  have f12 := fact51 n40; have f13 := fact85 n62; have f14 := fact86 n62; have f15 := fact75 n71
  have f16 := fact10 p; have f17 := fact27 p; have f18 := fact28 p; have f19 := fact12 p
  have f20 := fact37 p; have f21 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact67 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact68 h; have f7 := fact36 n22
  have f8 := fact17 n31; have f9 := fact51 n40; have f10 := fact85 n62; have f11 := fact75 n71
  have f12 := fact27 p; have f13 := fact28 p; have f14 := fact12 p; have f15 := fact37 p
  have f16 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact20 h
  have f4 := fact21 h; have f5 := fact2 h; have f6 := fact51 n40; have f7 := fact75 n71
  have f8 := fact87 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact14 h; have f1 := fact15 h; have f2 := fact51 n40; have f3 := fact88 n81
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n82 : Neg r 8 2) : False := by
  have f0 := fact18 h; have f1 := fact38 h; have f2 := fact20 h; have f3 := fact3 h
  have f4 := fact39 n23; have f5 := fact40 n23; have f6 := fact17 n31; have f7 := fact89 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n62 : Neg r 6 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact85 n62; have f6 := fact90 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact54 n41; have f6 := fact85 n62; have f7 := fact57 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact38 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact64 n43; have f7 := fact85 n62
  have f8 := fact86 n62; have f9 := fact57 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact67 h; have f5 := fact38 h; have f6 := fact15 h; have f7 := fact20 h
  have f8 := fact1 h; have f9 := fact68 h; have f10 := fact2 h; have f11 := fact3 h
  have f12 := fact65 n12; have f13 := fact71 n12; have f14 := fact17 n31; have f15 := fact91 n63
  have f16 := fact92 n63; have f17 := fact75 n71; have f18 := fact93 n71; have f19 := fact10 p
  have f20 := fact79 p; have f21 := fact55 p; have f22 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact29 n20; have f7 := fact17 n31
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact32 n21; have f7 := fact84 n21
  have f8 := fact17 n31; have f9 := fact51 n40; have f10 := fact94 n72; have f11 := fact11 p
  have f12 := fact26 p; have f13 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact67 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact68 h
  have f8 := fact36 n22; have f9 := fact17 n31; have f10 := fact51 n40; have f11 := fact37 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n50 : Neg r 5 0) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact17 n31; have f3 := fact95 n50
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact38 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact40 n23; have f6 := fact17 n31; have f7 := fact96 n51
  have f8 := fact97 n51; have f9 := fact94 n72; have f10 := fact87 n80; have f11 := fact98 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact38 h; have f3 := fact20 h
  have f4 := fact3 h; have f5 := fact40 n23; have f6 := fact17 n31; have f7 := fact47 n52
  have f8 := fact94 n72; have f9 := fact87 n80; have f10 := fact98 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact48 n53; have f6 := fact94 n72; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact94 n72; have f6 := fact90 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact54 n41; have f6 := fact94 n72; have f7 := fact57 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact17 n31; have f7 := fact61 n42
  have f8 := fact37 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact18 h; have f1 := fact20 h; have f2 := fact64 n43; have f3 := fact94 n72
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact38 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact65 n12
  have f8 := fact71 n12; have f9 := fact17 n31; have f10 := fact99 n73; have f11 := fact79 p
  have f12 := fact55 p; have f13 := fact56 p; have f14 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact42 h; have f10 := fact4 h; have f11 := fact65 n12
  have f12 := fact24 n32; have f13 := fact100 n50; have f14 := fact101 n50; have f15 := fact43 n50
  have f16 := fact44 n50; have f17 := fact25 p; have f18 := fact8 p; have f19 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n51 : Neg r 5 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact45 n51; have f6 := fact70 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact24 n32; have f6 := fact73 n60; have f7 := fact102 n60
  have f8 := fact75 n71; have f9 := fact77 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n61 : Neg r 6 1) : False := by
  have f0 := fact0 h; have f1 := fact3 h; have f2 := fact51 n40; have f3 := fact78 n61
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact66 h; have f3 := fact18 h
  have f4 := fact38 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact52 h; have f10 := fact65 n12; have f11 := fact24 n32
  have f12 := fact54 n41; have f13 := fact45 n51; have f14 := fact79 p; have f15 := fact55 p
  have f16 := fact56 p; have f17 := fact57 p; have f18 := fact11 p; have f19 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact61 n42; have f7 := fact45 n51
  have f8 := fact37 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact66 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact38 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact3 h
  have f8 := fact52 h; have f9 := fact81 h; have f10 := fact65 n12; have f11 := fact24 n32
  have f12 := fact64 n43; have f13 := fact45 n51; have f14 := fact82 n61; have f15 := fact83 n61
  have f16 := fact75 n71; have f17 := fact10 p; have f18 := fact79 p; have f19 := fact55 p
  have f20 := fact56 p; have f21 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact29 n20
  have f4 := fact75 n71; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact67 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact1 h
  have f8 := fact68 h; have f9 := fact22 h; have f10 := fact32 n21; have f11 := fact103 n21
  have f12 := fact84 n21; have f13 := fact24 n32; have f14 := fact51 n40; have f15 := fact45 n51
  have f16 := fact86 n62; have f17 := fact75 n71; have f18 := fact10 p; have f19 := fact27 p
  have f20 := fact28 p; have f21 := fact12 p; have f22 := fact37 p; have f23 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact67 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact68 h; have f7 := fact36 n22
  have f8 := fact51 n40; have f9 := fact45 n51; have f10 := fact75 n71; have f11 := fact37 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact21 h
  have f4 := fact2 h; have f5 := fact51 n40; have f6 := fact45 n51; have f7 := fact75 n71
  have f8 := fact87 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact67 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact68 h; have f7 := fact39 n23
  have f8 := fact104 n23; have f9 := fact40 n23; have f10 := fact45 n51; have f11 := fact76 n71
  have f12 := fact89 n82; have f13 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact18 h; have f1 := fact20 h; have f2 := fact24 n32; have f3 := fact90 n83
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact24 n32; have f2 := fact54 n41; have f3 := fact85 n62
  have f4 := fact57 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact18 h; have f1 := fact38 h; have f2 := fact20 h; have f3 := fact24 n32
  have f4 := fact64 n43; have f5 := fact85 n62; have f6 := fact86 n62; have f7 := fact57 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact24 n32; have f6 := fact91 n63; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n51 : Neg r 5 1) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact29 n20; have f7 := fact45 n51
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact32 n21
  have f8 := fact103 n21; have f9 := fact84 n21; have f10 := fact24 n32; have f11 := fact51 n40
  have f12 := fact45 n51; have f13 := fact94 n72; have f14 := fact11 p; have f15 := fact26 p
  have f16 := fact27 p; have f17 := fact28 p; have f18 := fact12 p; have f19 := fact37 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact67 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact68 h
  have f8 := fact36 n22; have f9 := fact51 n40; have f10 := fact45 n51; have f11 := fact37 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact39 n23; have f7 := fact24 n32
  have f8 := fact97 n51; have f9 := fact94 n72; have f10 := fact98 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (n82 : Neg r 8 2) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact39 n23; have f6 := fact40 n23; have f7 := fact24 n32
  have f8 := fact97 n51; have f9 := fact94 n72; have f10 := fact89 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact24 n32; have f2 := fact54 n41; have f3 := fact94 n72
  have f4 := fact57 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact24 n32; have f6 := fact99 n73; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact67 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact68 h
  have f8 := fact2 h; have f9 := fact3 h; have f10 := fact4 h; have f11 := fact29 n20
  have f12 := fact5 n20; have f13 := fact23 n20; have f14 := fact24 n32; have f15 := fact51 n40
  have f16 := fact105 n52; have f17 := fact106 n52; have f18 := fact107 p; have f19 := fact108 p
  have f20 := fact41 p; have f21 := fact25 p; have f22 := fact8 p; have f23 := fact10 p
  have f24 := fact11 p; have f25 := fact26 p; have f26 := fact27 p; have f27 := fact28 p
  have f28 := fact12 p; have f29 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact1 h; have f5 := fact21 h; have f6 := fact2 h; have f7 := fact32 n21
  have f8 := fact84 n21; have f9 := fact24 n32; have f10 := fact51 n40; have f11 := fact37 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact67 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact68 h
  have f8 := fact3 h; have f9 := fact35 n22; have f10 := fact36 n22; have f11 := fact24 n32
  have f12 := fact51 n40; have f13 := fact105 n52; have f14 := fact107 p; have f15 := fact108 p
  have f16 := fact41 p; have f17 := fact25 p; have f18 := fact10 p; have f19 := fact11 p
  have f20 := fact26 p; have f21 := fact27 p; have f22 := fact28 p; have f23 := fact12 p
  have f24 := fact37 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact67 h; have f3 := fact38 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact68 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact39 n23; have f10 := fact40 n23; have f11 := fact51 n40
  have f12 := fact47 n52; have f13 := fact87 n80; have f14 := fact7 p; have f15 := fact107 p
  have f16 := fact108 p; have f17 := fact41 p; have f18 := fact25 p; have f19 := fact8 p
  have f20 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n40 : Neg r 4 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact66 h; have f3 := fact18 h
  have f4 := fact38 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact3 h
  have f8 := fact39 n23; have f9 := fact40 n23; have f10 := fact51 n40; have f11 := fact89 n82
  have f12 := fact7 p; have f13 := fact107 p; have f14 := fact108 p; have f15 := fact41 p
  have f16 := fact25 p; have f17 := fact8 p; have f18 := fact11 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact38 h; have f1 := fact3 h; have f2 := fact54 n41; have f3 := fact105 n52
  have f4 := fact57 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact2 h
  have f8 := fact65 n12; have f9 := fact5 n20; have f10 := fact24 n32; have f11 := fact61 n42
  have f12 := fact105 n52; have f13 := fact7 p; have f14 := fact8 p; have f15 := fact11 p
  have f16 := fact12 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact32 n21
  have f4 := fact61 n42; have f5 := fact7 p; have f6 := fact37 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact2 h; have f6 := fact35 n22; have f7 := fact61 n42
  have f8 := fact7 p; have f9 := fact12 p; have f10 := fact37 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n42 : Neg r 4 2) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact2 h; have f6 := fact39 n23; have f7 := fact24 n32
  have f8 := fact61 n42; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n52 : Neg r 5 2) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact64 n43; have f6 := fact105 n52; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact24 n32; have f5 := fact49 n53; have f6 := fact7 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n33 : Neg r 3 3) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact2 h; have f7 := fact65 n12
  have f8 := fact30 n33; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact21 h; have f6 := fact2 h; have f7 := fact109 n13
  have f8 := fact6 n30; have f9 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact38 h; have f5 := fact15 h; have f6 := fact69 h; have f7 := fact20 h
  have f8 := fact1 h; have f9 := fact22 h; have f10 := fact110 n13; have f11 := fact111 n13
  have f12 := fact17 n31; have f13 := fact10 p; have f14 := fact79 p; have f15 := fact55 p
  have f16 := fact11 p; have f17 := fact13 p; have f18 := fact59 p; have f19 := fact60 p
  have f20 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n32 : Neg r 3 2) : False := by
  have f0 := fact18 h; have f1 := fact20 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact109 n13; have f5 := fact24 n32; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact38 h
  have f4 := fact69 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact2 h
  have f8 := fact22 h; have f9 := fact110 n13; have f10 := fact30 n33; have f11 := fact112 p
  have f12 := fact55 p; have f13 := fact11 p; have f14 := fact13 p; have f15 := fact59 p
  have f16 := fact60 p; have f17 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact113 n00; have f7 := fact114 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact21 h
  have f8 := fact2 h; have f9 := fact3 h; have f10 := fact115 n01; have f11 := fact116 n01
  have f12 := fact114 p; have f13 := fact117 p; have f14 := fact118 p; have f15 := fact119 p
  have f16 := fact120 p; have f17 := fact121 p; have f18 := fact122 p; have f19 := fact123 p
  have f20 := fact124 p; have f21 := fact125 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact126 n02; have f7 := fact119 p
  have f8 := fact124 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact38 h; have f5 := fact15 h; have f6 := fact20 h; have f7 := fact1 h
  have f8 := fact21 h; have f9 := fact2 h; have f10 := fact3 h; have f11 := fact22 h
  have f12 := fact127 n03; have f13 := fact128 n03; have f14 := fact129 n03; have f15 := fact130 p
  have f16 := fact131 p; have f17 := fact119 p; have f18 := fact124 p; have f19 := fact125 p
  have f20 := fact132 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact21 h
  have f8 := fact2 h; have f9 := fact3 h; have f10 := fact113 n00; have f11 := fact133 n00
  have f12 := fact134 p; have f13 := fact135 p; have f14 := fact136 p; have f15 := fact137 p
  have f16 := fact138 p; have f17 := fact139 p; have f18 := fact140 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 2) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact115 n01; have f7 := fact136 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact66 h; have f3 := fact18 h
  have f4 := fact19 h; have f5 := fact38 h; have f6 := fact15 h; have f7 := fact20 h
  have f8 := fact1 h; have f9 := fact2 h; have f10 := fact3 h; have f11 := fact126 n02
  have f12 := fact141 n02; have f13 := fact142 n02; have f14 := fact143 p; have f15 := fact144 p
  have f16 := fact137 p; have f17 := fact138 p; have f18 := fact145 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 2) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact127 n03; have f7 := fact137 p
  have f8 := fact139 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact14 h; have f1 := fact19 h; have f2 := fact67 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact146 h; have f7 := fact147 h
  have f8 := fact148 n00; have f9 := fact149 n00; have f10 := fact150 p; have f11 := fact151 p
  have f12 := fact152 p; have f13 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact2 h; have f6 := fact115 n01; have f7 := fact151 p
  have f8 := fact152 p; have f9 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact126 n02; have f6 := fact152 p; have f7 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact18 h; have f1 := fact67 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact129 n03; have f5 := fact150 p; have f6 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact2 h; have f6 := fact113 n00; have f7 := fact154 p
  have f8 := fact155 p; have f9 := fact156 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 4) : False := by
  have f0 := fact14 h; have f1 := fact19 h; have f2 := fact67 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact157 h; have f7 := fact158 h
  have f8 := fact159 n01; have f9 := fact160 n01; have f10 := fact154 p; have f11 := fact161 p
  have f12 := fact155 p; have f13 := fact156 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact18 h; have f1 := fact67 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact142 n02; have f5 := fact161 p; have f6 := fact155 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 4) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact15 h; have f3 := fact20 h
  have f4 := fact1 h; have f5 := fact127 n03; have f6 := fact155 p; have f7 := fact156 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell104 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact113 n00; have f10 := fact133 n00; have f11 := fact148 n00
  have f12 := fact162 p; have f13 := fact163 p; have f14 := fact164 p; have f15 := fact165 p
  have f16 := fact166 p; have f17 := fact167 p; have f18 := fact168 p; have f19 := fact169 p
  have f20 := fact170 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell105 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact115 n01; have f3 := fact171 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell106 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact2 h; have f7 := fact126 n02
  have f8 := fact164 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell107 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact127 n03; have f3 := fact166 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell108 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 6) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact113 n00; have f3 := fact172 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell109 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact14 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact15 h; have f5 := fact20 h; have f6 := fact1 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact115 n01; have f10 := fact116 n01; have f11 := fact159 n01
  have f12 := fact173 p; have f13 := fact174 p; have f14 := fact175 p; have f15 := fact176 p
  have f16 := fact177 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell110 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 6) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact126 n02; have f3 := fact178 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell111 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 6) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact2 h; have f7 := fact127 n03
  have f8 := fact176 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell112 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact113 n00; have f6 := fact179 p; have f7 := fact180 p
  have f8 := fact181 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell113 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact14 h; have f1 := fact19 h; have f2 := fact15 h; have f3 := fact1 h
  have f4 := fact115 n01; have f5 := fact182 p; have f6 := fact180 p; have f7 := fact181 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell114 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact126 n02; have f6 := fact179 p; have f7 := fact182 p
  have f8 := fact180 p; have f9 := fact181 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell115 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact127 n03; have f7 := fact179 p
  have f8 := fact182 p; have f9 := fact181 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell116 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact14 h; have f1 := fact19 h; have f2 := fact15 h; have f3 := fact1 h
  have f4 := fact113 n00; have f5 := fact183 p; have f6 := fact184 p; have f7 := fact185 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell117 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 8) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact115 n01; have f6 := fact186 p; have f7 := fact184 p
  have f8 := fact185 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell118 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact1 h; have f6 := fact126 n02; have f7 := fact183 p
  have f8 := fact186 p; have f9 := fact184 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell119 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact14 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact15 h
  have f4 := fact20 h; have f5 := fact127 n03; have f6 := fact183 p; have f7 := fact186 p
  have f8 := fact184 p; have f9 := fact185 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n20 : Neg r 2 0) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell0 h n20 n30 p
  · exact cell1 h n10 n31
  · exact cell2 h n20 n32 p
  · exact cell3 h n20 n33 p

private theorem cover1 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell7 h n10 n23 n32 n50 p
  · exact cell8 h n10 n51
  · exact cell9 h n10 n23 n32 n52 p
  · exact cell10 h n32 n53 p

private theorem cover2 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n23 : Neg r 2 3) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell6 h n10 n23 n30 p
  · exact cell1 h n10 n31
  · exact cover1 h n10 n23 n32 o5 p
  · exact cell11 h n10 n33 p

private theorem cover3 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (o2 : Outside r 2) (o3 : Outside r 3) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cover0 h n10 n20 o3 p
  · exact cell4 h n10 n21 p
  · exact cell5 h n10 n22 p
  · exact cover2 h n10 n23 o3 o5 p

private theorem cover4 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell12 h n11 n40
  · exact cell13 h n11 n41 p
  · exact cell14 h n11 n42 p
  · exact cell15 h n11 n43 p

private theorem cover5 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n30 : Neg r 3 0) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell16 h n12 n20 n30 p
  · exact cell17 h n21 n30 p
  · exact cell18 h n12 n22 n30 p
  · exact cell19 h n12 n23 n30 p

private theorem cover6 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell22 h n40 n61 n71
  · exact cell23 h n12 n31 n41 n71 p
  · exact cell24 h n31 n42 n71 p
  · exact cell25 h n12 n43 n61 p

private theorem cover7 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell29 h n40 n71 n80
  · exact cell30 h n40 n81
  · exact cell31 h n23 n31 n82
  · exact cell32 h n62 n83

private theorem cover8 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell26 h n20 n31
  · exact cell27 h n21 n31 n40 n62 n71 p
  · exact cell28 h n22 n31 n40 n62 n71 p
  · exact cover7 h n23 n31 n40 n62 n71 o8

private theorem cover9 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover8 h n31 n40 n62 n71 o2 o8 p
  · exact cell33 h n41 n62 p
  · exact cell24 h n31 n42 n71 p
  · exact cell34 h n43 n62 p

private theorem cover10 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell21 h n12 n60 n71 p
  · exact cover6 h n12 n31 n61 n71 o4 p
  · exact cover9 h n31 n62 n71 o2 o4 o8 p
  · exact cell35 h n12 n31 n63 n71 p

private theorem cover11 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) (o5 : Outside r 5) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell39 h n31 n50
  · exact cell40 h n23 n31 n51 n72 n80
  · exact cell41 h n23 n31 n52 n72 n80
  · exact cell42 h n53 n72

private theorem cover12 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o5 : Outside r 5) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover11 h n23 n31 n72 n80 o5
  · exact cell30 h n40 n81
  · exact cell31 h n23 n31 n82
  · exact cell43 h n72 n83

private theorem cover13 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell36 h n20 n31
  · exact cell37 h n21 n31 n40 n72 p
  · exact cell38 h n22 n31 n40 p
  · exact cover12 h n23 n31 n40 n72 o5 o8

private theorem cover14 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover13 h n31 n40 n72 o2 o5 o8 p
  · exact cell44 h n41 n72 p
  · exact cell45 h n31 n42 p
  · exact cell46 h n43 n72

private theorem cover15 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell20 h n31 n70
  · exact cover10 h n12 n31 n71 o2 o4 o6 o8 p
  · exact cover14 h n31 n72 o2 o4 o5 o8 p
  · exact cell47 h n12 n31 n73 p

private theorem cover16 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell51 h n40 n61
  · exact cell52 h n12 n32 n41 n51 p
  · exact cell53 h n42 n51 p
  · exact cell54 h n12 n32 n43 n51 n61 n71 p

private theorem cover17 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell58 h n40 n51 n71 n80
  · exact cell30 h n40 n81
  · exact cell59 h n23 n51 n71 n82 p
  · exact cell60 h n32 n83

private theorem cover18 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell55 h n20 n71
  · exact cell56 h n21 n32 n40 n51 n62 n71 p
  · exact cell57 h n22 n40 n51 n71 p
  · exact cover17 h n23 n32 n40 n51 n71 o8 p

private theorem cover19 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover18 h n32 n40 n51 n62 n71 o2 o8 p
  · exact cell61 h n32 n41 n62 p
  · exact cell53 h n42 n51 p
  · exact cell62 h n32 n43 n62 p

private theorem cover20 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell50 h n32 n60 n71
  · exact cover16 h n12 n32 n51 n61 n71 o4 p
  · exact cover19 h n32 n51 n62 n71 o2 o4 o8 p
  · exact cell63 h n32 n63

private theorem cover21 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell67 h n23 n32 n51 n72 n80
  · exact cell30 h n40 n81
  · exact cell68 h n23 n32 n51 n72 n82
  · exact cell60 h n32 n83

private theorem cover22 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell64 h n20 n51
  · exact cell65 h n21 n32 n40 n51 n72 p
  · exact cell66 h n22 n40 n51 p
  · exact cover21 h n23 n32 n40 n51 n72 o8

private theorem cover23 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover22 h n32 n40 n51 n72 o2 o8 p
  · exact cell69 h n32 n41 n72 p
  · exact cell53 h n42 n51 p
  · exact cell46 h n43 n72

private theorem cover24 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell49 h n51 n70
  · exact cover20 h n12 n32 n51 n71 o2 o4 o6 o8 p
  · exact cover23 h n32 n51 n72 o2 o4 o8 p
  · exact cell70 h n32 n73

private theorem cover25 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell74 h n23 n40 n52 n80 p
  · exact cell30 h n40 n81
  · exact cell75 h n23 n40 n82 p
  · exact cell60 h n32 n83

private theorem cover26 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell71 h n20 n32 n40 n52 p
  · exact cell72 h n21 n32 n40 p
  · exact cell73 h n22 n32 n40 n52 p
  · exact cover25 h n23 n32 n40 n52 o8 p

private theorem cover27 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (n52 : Neg r 5 2) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell77 h n12 n20 n32 n42 n52 p
  · exact cell78 h n21 n42 p
  · exact cell79 h n22 n42 p
  · exact cell80 h n23 n32 n42

private theorem cover28 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (n52 : Neg r 5 2) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover26 h n32 n40 n52 o2 o8 p
  · exact cell76 h n41 n52 p
  · exact cover27 h n12 n32 n42 n52 o2 p
  · exact cell81 h n43 n52

private theorem cover29 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n32 : Neg r 3 2) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell48 h n12 n32 n50 p
  · exact cover24 h n12 n32 n51 o2 o4 o6 o7 o8 p
  · exact cover28 h n12 n32 n52 o2 o4 o8 p
  · exact cell82 h n32 n53 p

private theorem cover30 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover5 h n12 n30 o2 p
  · exact cover15 h n12 n31 o2 o4 o5 o6 o7 o8 p
  · exact cover29 h n12 n32 o2 o4 o5 o6 o7 o8 p
  · exact cell83 h n12 n33

private theorem cover31 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (o3 : Outside r 3) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cell84 h n13 n30 p
  · exact cell85 h n13 n31 p
  · exact cell86 h n13 n32
  · exact cell87 h n13 n33 p

private theorem cover32 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cover3 h n10 o2 o3 o5 p
  · exact cover4 h n11 o4 p
  · exact cover30 h n12 o2 o3 o4 o5 o6 o7 o8 p
  · exact cover31 h n13 o3 p

private theorem cover33 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell88 h n00 p
  · exact cell89 h n01 p
  · exact cell90 h n02 p
  · exact cell91 h n03 p

private theorem cover34 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 2) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell92 h n00 p
  · exact cell93 h n01 p
  · exact cell94 h n02 p
  · exact cell95 h n03 p

private theorem cover35 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell96 h n00 p
  · exact cell97 h n01 p
  · exact cell98 h n02 p
  · exact cell99 h n03 p

private theorem cover36 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 4) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell100 h n00 p
  · exact cell101 h n01 p
  · exact cell102 h n02 p
  · exact cell103 h n03 p

private theorem cover37 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell104 h n00 p
  · exact cell105 h n01 p
  · exact cell106 h n02 p
  · exact cell107 h n03 p

private theorem cover38 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 6) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell108 h n00 p
  · exact cell109 h n01 p
  · exact cell110 h n02 p
  · exact cell111 h n03 p

private theorem cover39 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell112 h n00 p
  · exact cell113 h n01 p
  · exact cell114 h n02 p
  · exact cell115 h n03 p

private theorem cover40 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell116 h n00 p
  · exact cell117 h n01 p
  · exact cell118 h n02 p
  · exact cell119 h n03 p

private theorem valid {r : Register} (h : Regular r true 2) (i : Fin 9) (j : Fin 4) :
    ((Piece r i.val).line r true 2 j).valid := by
  have a := h.scale
  have b := h.oddSize
  have c := h.evenSize
  have d := h.run
  have n := h.num
  have g := h.den
  fin_cases i <;> fin_cases j <;>
    norm_num [Piece,corrected,Shape.line,Shape.probe,Probe.line,Line.valid,orientation,
      Prod.smul_mk] at * <;> omega

private theorem inclusion0 {r : Register} (h : Hyp r) (yes : (Piece r 0).contains r true 2) :
    (Piece r 1).contains r true 2 ∨ (Piece r 2).contains r true 2 ∨ (Piece r 3).contains r true 2 ∨ (Piece r 4).contains r true 2 ∨ (Piece r 5).contains r true 2 ∨ (Piece r 6).contains r true 2 ∨ (Piece r 7).contains r true 2 ∨ (Piece r 8).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 0) r true 2 (valid h.regular 0) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover32 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r true 2 (valid h.regular 1) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover33 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r true 2 (valid h.regular 2) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover34 h (outside 0 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r true 2 (valid h.regular 3) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover35 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r true 2 (valid h.regular 4) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover36 h (outside 0 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r true 2 (valid h.regular 5) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover37 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r true 2 (valid h.regular 6) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover38 h (outside 0 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r true 2 (valid h.regular 7) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover39 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r true 2) :
    (Piece r 0).contains r true 2 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r true 2 (valid h.regular 8) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 2) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover40 h (outside 0 (by tauto)) p

/-- At an admissible register the target and the union of the eight pieces contain the same site. -/
theorem coverage (r : Register) (regular : Regular r true 2) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 9, (corrected r true (-1) false i.val).lattice r 1 true 2) :
    ((corrected r true (-1) false 0).contains r true 2) ↔ ∃ i : Fin 8, (corrected r true (-1) false (i.val+1)).contains r true 2 := by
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

end FLatticePaper.Tiles.CorrectedRegisterShortOneDirectHighOdd
