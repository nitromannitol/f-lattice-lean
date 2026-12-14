import FLatticePaper.Tiles.CorrectedRegisterDiagram
import Mathlib.Tactic.ClearExcept

/-! The ordinary corrected diagram, with prefix letter 1, previous sign -1,
sector 1, and odd physical parity. -/

namespace FLatticePaper.Tiles.CorrectedRegisterShortOneDirectMidOdd

open FLatticePaper.Farey CorrectedLevelTests CorrectedRegisterDiagram Lean

private abbrev Piece (r : Register) (i : ℕ) := corrected r true (-1) false i


private abbrev Pos (r : Register) (i : ℕ) := ∀ j, (Piece r i).bounds r true 1 j true
private abbrev Neg (r : Register) (i : ℕ) (j : Fin 4) := (Piece r i).bounds r true 1 j false
private abbrev Outside (r : Register) (i : ℕ) := Neg r i 0 ∨ Neg r i 1 ∨ Neg r i 2 ∨ Neg r i 3

private structure Hyp (r : Register) : Prop where
  regular : Regular r true 1
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 9, (Piece r i.val).lattice r 1 true 1

private abbrev gap {r : Register} (h : Hyp r) (i : Fin 9) (j : Fin 4) (l a k : ℤ) :=
  Shape.gap (h.lattice i) (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j l a k

private abbrev gapS {r : Register} (h : Hyp r) (j k : ℤ) :=
  period_gap (show 0 ≤ r.M by have := h.regular.scale; omega) h.multiple j k

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [Piece,corrected,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, orientation,oldOdd,oldEven,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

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
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact5 {r : Register} (b0 : Hyp r) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact6 {r : Register} (b0 : Hyp r) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact7 {r : Register} (b0 : Hyp r) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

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

private theorem fact17 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact18 {r : Register} (b0 : Hyp r) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact19 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 1 + 2 * r.d := by
  normalize_fact b0 6

private theorem fact20 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + r.n ≤ r.M + (r.S + r.T) + (r.S + r.T) + 4 := by
  normalize_fact b0 3 0

private theorem fact21 {r : Register} (b0 : Hyp r) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact22 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.T + -r.S) + r.n) := by
  normalize_fact b0 0

private theorem fact23 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T - (r.X - (-r.T + -r.S) + r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y + 1 + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact24 {r : Register} (b0 : Neg r 1 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact25 {r : Register} (b0 : Neg r 3 1) :
    r.M < r.Y - 1 := by
  normalize_fact b0 0

private theorem fact26 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - r.M) := by
  normalize_fact b0 0

private theorem fact27 {r : Register} (b0 : Neg r 4 0) :
    r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact28 {r : Register} (b0 : Hyp r) :
    2 * (r.S + r.T) < r.Y - r.M ∨ r.Y - r.M < 2 * (r.S + r.T) ∨ r.X ≤ 1 ∨ 1 ≤ r.X - r.M := by
  normalize_fact gap b0 1 1 0 (-1) 0

private theorem fact29 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) < r.Y - r.M ∨ r.X - r.M < 1 := by
  normalize_fact b0 5

private theorem fact30 {r : Register} (b0 : Neg r 4 1) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 ≤ r.M + 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact32 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 2 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -(2 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 3

private theorem fact33 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 1 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -r.T + -r.S + (-r.T + -r.S + -r.M) := by
  normalize_fact b0 1 4

private theorem fact34 {r : Register} (b0 : Pos r 0) :
    r.X - (-r.T + -r.S) + r.n < 1 + (r.M + (r.S + r.T) + (r.S + r.T)) ∨ 2 - (r.Y + 1 + (-r.d - r.n)) + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact35 {r : Register} (b0 : Neg r 4 2) :
    r.X - (1 - r.T - r.S) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : Pos r 0) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact37 {r : Register} (b0 : Neg r 1 1) :
    2 * (r.S + r.T) - (r.Y - r.M) < 1 ∨ r.S + r.T < 1 - (r.X - r.M) := by
  normalize_fact b0 6

private theorem fact38 {r : Register} (b0 : Neg r 4 3) :
    r.S < r.X - (1 - r.T - r.S) + r.n - r.M := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 4 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -(4 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 1

private theorem fact40 {r : Register} (b0 : Neg r 7 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact42 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - r.M + 2 * r.d := by
  normalize_fact b0 6

private theorem fact43 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact44 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < -4 ∨ -(4 * r.T) < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1

private theorem fact45 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < -1 ∨ -r.T < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 4

private theorem fact46 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 7

private theorem fact47 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact48 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M - 1)) < 1 ∨ r.T < r.M - r.T - r.X := by
  normalize_fact b0 6

private theorem fact49 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S - (r.Y - (r.M - 1)) < 2 ∨ 2 * r.T < r.M - r.T - r.X := by
  normalize_fact b0 7

private theorem fact50 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T)) := by
  normalize_fact b0 0

private theorem fact51 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Neg r 1 2) :
    r.X - r.M + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - r.M + 2 * r.d := by
  normalize_fact b0 7

private theorem fact53 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < 3 + (r.M + 2 * (r.S + r.T)) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ -(3 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 1 2

private theorem fact54 {r : Register} (b0 : Pos r 0) :
    -2 < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d ≤ -(2 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact55 {r : Register} (b0 : Pos r 0) :
    -1 < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d + r.M ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact56 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) ∨ r.Y - (2 * (r.S + r.T) - 1) < r.M ∨ r.X ≤ 1 - r.T ∨ r.S + r.M ≤ r.X - (1 - r.T - r.S) := by
  normalize_fact gap b0 4 1 0 0 1

private theorem fact57 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) ∨ r.X - (r.M + 1 - r.T - 1) < 1 := by
  normalize_fact b0 5

private theorem fact58 {r : Register} (b0 : Neg r 6 1) :
    2 * r.T - (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T)) < 1 ∨ r.T < 1 - (r.X - (r.M + 1 - r.T - 1)) := by
  normalize_fact b0 6

private theorem fact59 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact60 {r : Register} (b0 : Neg r 8 1) :
    2 * r.S ≤ 4 + (r.Y - 2 * r.T) := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact63 {r : Register} (b0 : Neg r 2 1) :
    2 * (r.S + r.T) - (r.Y + 1) < 1 ∨ r.S + r.T < 1 - (r.X - (-r.T + -r.S)) := by
  normalize_fact b0 6

private theorem fact64 {r : Register} (b0 : Neg r 8 2) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Pos r 0) :
    -4 < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d ≤ -(4 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact66 {r : Register} (b0 : Pos r 0) :
    -3 < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d ≤ -(3 * (r.M + 2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact67 {r : Register} (b0 : Hyp r) :
    0 < r.X - (1 - r.T - r.S) + (r.d + -r.n) ∨ r.X - (1 - r.T - r.S) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d := by
  normalize_fact gap b0 4 2 0 0 0

private theorem fact68 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + 1 + 2 * r.d := by
  normalize_fact b0 7

private theorem fact69 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Neg r 2 3) :
    r.S + r.T < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact71 {r : Register} (b0 : Neg r 8 3) :
    r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n := by
  normalize_fact b0 0

private theorem fact72 {r : Register} (b0 : Pos r 0) :
    r.Y + 1 < r.M + 2 * (r.S + r.T) ∨ 2 * (1 - (r.X - (-r.T + -r.S))) ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact73 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact74 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact75 {r : Register} (b0 : Neg r 6 3) :
    r.T ≤ 4 + (r.X - (r.M + 1 - r.T - 1) + r.n) := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Neg r 6 3) :
    r.T < r.X - (r.M + 1 - r.T - 1) + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact77 {r : Register} (b0 : Neg r 6 3) :
    r.T - (r.X - (r.M + 1 - r.T - 1) + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact78 {r : Register} (b0 : Neg r 7 1) :
    2 * r.S < r.Y - (r.M - 1) ∨ r.X < r.M - r.T := by
  normalize_fact b0 5

private theorem fact79 {r : Register} (b0 : Neg r 7 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact80 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact81 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T < r.Y ∨ r.X < 1 := by
  normalize_fact b0 5

private theorem fact82 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T - r.Y < 1 ∨ r.T < 1 - r.X := by
  normalize_fact b0 6

private theorem fact83 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d := by
  normalize_fact b0 6

private theorem fact84 {r : Register} (b0 : Neg r 5 2) :
    r.X + (r.d + -r.n) < 1 ∨ 2 * r.T < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact85 {r : Register} (b0 : Neg r 5 2) :
    r.X + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 7

private theorem fact86 {r : Register} (b0 : Neg r 5 3) :
    r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact87 {r : Register} (b0 : Neg r 7 3) :
    r.T < r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 0

private theorem fact88 {r : Register} (b0 : Hyp r) :
    r.S < r.X - r.T + r.n - r.M ∨ r.X - r.T + r.n - r.M < r.S ∨ r.Y - 1 + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 + (-r.d - r.n) := by
  normalize_fact gap b0 3 3 0 0 0

private theorem fact89 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact90 {r : Register} (b0 : Neg r 1 3) :
    r.S + r.T - (r.X - r.M + r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y - r.M + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact91 {r : Register} (b0 : Neg r 2 0) :
    r.Y + 1 + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 7

private theorem fact92 {r : Register} (b0 : Neg r 3 2) :
    r.X - r.T + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact93 {r : Register} (b0 : Pos r 0) :
    -4 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -(4 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 0 1

private theorem fact94 {r : Register} (b0 : Pos r 0) :
    -3 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -(3 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 0 2

private theorem fact95 {r : Register} (b0 : Pos r 0) :
    -2 < r.Y + 1 + (r.d - r.n) ∨ 2 * (r.X - (-r.T + -r.S) + r.d) ≤ -(2 * (r.M + (r.S + r.T) + (r.S + r.T))) := by
  normalize_fact b0 0 3

private theorem fact96 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨ r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 0 0

private theorem fact97 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact98 {r : Register} (b0 : Neg r 5 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * r.T < r.X + r.d := by
  normalize_fact b0 7

private theorem fact99 {r : Register} (b0 : Neg r 5 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact100 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d := by
  normalize_fact b0 7

private theorem fact101 {r : Register} (b0 : Neg r 5 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact102 {r : Register} (b0 : Neg r 5 3) :
    r.T < r.X + r.n ∨ r.Y + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact103 {r : Register} (b0 : Neg r 5 3) :
    r.T - (r.X + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact104 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 0 ∨ 0 < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 5

private theorem fact105 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < -1 ∨ -(2 * r.T) < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 4

private theorem fact106 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact107 {r : Register} (b0 : Hyp r) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact108 {r : Register} (b0 : Neg r 2 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact109 {r : Register} (b0 : Neg r 8 0) :
    r.Y - 2 * r.T + (r.d - r.n) < -2 ∨ -(2 * r.T) < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d := by
  normalize_fact b0 3

private theorem fact110 {r : Register} (b0 : Hyp r) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact111 {r : Register} (b0 : Neg r 6 2) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 0 ∨ 0 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 5

private theorem fact112 {r : Register} (b0 : Hyp r) :
    4 ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddX

private theorem fact113 {r : Register} (b0 : Hyp r) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact114 {r : Register} (b0 : Neg r 6 0) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 6

private theorem fact115 {r : Register} (b0 : Neg r 3 3) :
    r.S < r.X - r.T + r.n - r.M := by
  normalize_fact b0 0

private theorem fact116 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact117 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact118 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact119 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 1) < -1 ∨ -r.T + -r.S + (-r.T + -r.S + -r.M) < 2 * (1 - (r.X - (-r.T + -r.S))) := by
  normalize_fact b0 4

private theorem fact120 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X - r.M := by
  normalize_fact b0 1 2

private theorem fact121 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - r.M) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact122 {r : Register} (b0 : Pos r 1) :
    1 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 2 6

private theorem fact123 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact124 {r : Register} (b0 : Pos r 1) :
    r.X - r.M + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - r.M + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact125 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact126 {r : Register} (b0 : Pos r 1) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact127 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) ≤ 4 + (r.X - (-r.T + -r.S) + r.n) := by
  normalize_fact b0 0

private theorem fact128 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) < 2 := by
  normalize_fact b0 5

private theorem fact129 {r : Register} (b0 : Pos r 1) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact130 {r : Register} (b0 : Pos r 1) :
    r.Y - r.M < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - r.M := by
  normalize_fact b0 1 3

private theorem fact131 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < 2 * (r.X - (-r.T + -r.S) + r.d) := by
  normalize_fact b0 6

private theorem fact132 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact133 {r : Register} (b0 : Pos r 2) :
    0 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact134 {r : Register} (b0 : Pos r 2) :
    0 < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact135 {r : Register} (b0 : Pos r 2) :
    r.X - (-r.T + -r.S) + r.n < r.S + r.T ∨ 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact136 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact137 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < r.Y + 1 + 2 * r.d := by
  normalize_fact b0 6

private theorem fact138 {r : Register} (b0 : Pos r 2) :
    -3 < r.Y + 1 + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact139 {r : Register} (b0 : Pos r 2) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S)) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact140 {r : Register} (b0 : Pos r 2) :
    -4 ≤ r.X - (-r.T + -r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact141 {r : Register} (b0 : Pos r 2) :
    r.X - (-r.T + -r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact142 {r : Register} (b0 : Hyp r) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S + r.M ∨ r.S + 2 * r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 3 0 0 1 1

private theorem fact143 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 2 ∨ r.M + (r.S + r.T) + (r.S + r.T) < r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 7

private theorem fact144 {r : Register} (b0 : Neg r 0 0) :
    r.Y + 1 + (r.d - r.n) < 3 ∨ 3 * (r.M + (r.S + r.T) + (r.S + r.T)) < 2 * (r.X - (-r.T + -r.S) + r.d) := by
  normalize_fact b0 8

private theorem fact145 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact146 {r : Register} (b0 : Pos r 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact147 {r : Register} (b0 : Pos r 3) :
    r.X - r.T + r.n ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact148 {r : Register} (b0 : Pos r 3) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact149 {r : Register} (b0 : Hyp r) :
    r.S < r.X - r.T + r.n - r.M ∨ r.X - r.T + r.n - r.M < r.S ∨ r.Y - 1 + (-r.d - r.n) ≤ -r.M ∨ 0 ≤ r.Y - 1 + (-r.d - r.n) := by
  normalize_fact gap b0 3 3 0 (-1) 0

private theorem fact150 {r : Register} (b0 : Neg r 0 3) :
    r.M + (r.S + r.T) + (r.S + r.T) - (r.X - (-r.T + -r.S) + r.n) < 1 ∨ r.M + 2 * (r.S + r.T) < 2 - (r.Y + 1 + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact151 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact152 {r : Register} (b0 : Pos r 4) :
    0 ≤ r.X - (1 - r.T - r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact153 {r : Register} (b0 : Pos r 4) :
    r.X - (1 - r.T - r.S) + r.n ≤ r.S + r.M := by
  normalize_fact b0 3 0

private theorem fact154 {r : Register} (b0 : Hyp r) :
    r.M < r.Y - (2 * (r.S + r.T) - 1) ∨ r.Y - (2 * (r.S + r.T) - 1) < r.M ∨ r.M + r.X ≤ 1 - r.T - r.S ∨ 1 ≤ r.X + r.S + r.T := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact155 {r : Register} (b0 : Hyp r) :
    0 < r.X - (1 - r.T - r.S) + (r.d + -r.n) ∨ r.X - (1 - r.T - r.S) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d ≤ r.M ∨ 2 * r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d := by
  normalize_fact gap b0 4 2 0 1 0

private theorem fact156 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact157 {r : Register} (b0 : Neg r 0 1) :
    r.M + 2 * (r.S + r.T) - (r.Y + 1) < 1 ∨ r.M + (r.S + r.T) + (r.S + r.T) < 2 * (1 - (r.X - (-r.T + -r.S))) := by
  normalize_fact b0 6

private theorem fact158 {r : Register} (b0 : Pos r 4) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact159 {r : Register} (b0 : Neg r 0 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 2 ∨ 2 * (r.M + 2 * (r.S + r.T)) < r.Y + 1 + 2 * r.d := by
  normalize_fact b0 7

private theorem fact160 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact161 {r : Register} (b0 : Pos r 5) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact162 {r : Register} (b0 : Pos r 5) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact163 {r : Register} (b0 : Pos r 5) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact164 {r : Register} (b0 : Pos r 5) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact165 {r : Register} (b0 : Pos r 5) :
    r.X + r.n < r.T ∨ 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact166 {r : Register} (b0 : Pos r 5) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact167 {r : Register} (b0 : Pos r 5) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact168 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact169 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 2

private theorem fact170 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 3

private theorem fact171 {r : Register} (b0 : Pos r 6) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 4

private theorem fact172 {r : Register} (b0 : Pos r 6) :
    1 < r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact173 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + 1 - r.T - 1) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact174 {r : Register} (b0 : Pos r 6) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact175 {r : Register} (b0 : Pos r 6) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact176 {r : Register} (b0 : Pos r 7) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact177 {r : Register} (b0 : Pos r 7) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact178 {r : Register} (b0 : Pos r 7) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact179 {r : Register} (b0 : Pos r 7) :
    r.Y ≤ 2 * r.S + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact180 {r : Register} (b0 : Pos r 8) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact181 {r : Register} (b0 : Pos r 8) :
    r.Y ≤ 2 * r.S + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact182 {r : Register} (b0 : Pos r 8) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact183 {r : Register} (b0 : Pos r 8) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem cell0 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h; have f9 := fact9 h
  have f10 := fact10 n20; have f11 := fact11 n30; have f12 := fact12 p; have f13 := fact13 p
  have f14 := fact14 p; have f15 := fact15 p; have f16 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell1 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n30 : Neg r 3 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact17 n21
  have f9 := fact11 n30; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell2 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact18 h; have f10 := fact19 n22; have f11 := fact11 n30; have f12 := fact12 p
  have f13 := fact15 p; have f14 := fact16 p; have f15 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell3 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n30 : Neg r 3 0) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact18 h; have f11 := fact9 h; have f12 := fact22 n23
  have f13 := fact23 n23; have f14 := fact11 n30; have f15 := fact13 p; have f16 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell4 {r : Register} (h : Hyp r) (n10 : Neg r 1 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact24 n10; have f7 := fact25 n31
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell5 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n40 : Neg r 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact26 n11; have f8 := fact27 n40
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell6 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact28 h; have f6 := fact29 n11; have f7 := fact30 n41; have f8 := fact31 p
  have f9 := fact32 p; have f10 := fact33 p; have f11 := fact34 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell7 {r : Register} (h : Hyp r) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact35 n42; have f7 := fact36 p
  have f8 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell8 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact8 h; have f7 := fact28 h; have f8 := fact29 n11
  have f9 := fact37 n11; have f10 := fact25 n31; have f11 := fact38 n43; have f12 := fact31 p
  have f13 := fact39 p; have f14 := fact32 p; have f15 := fact33 p; have f16 := fact15 p
  have f17 := fact20 p; have f18 := fact34 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell9 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h
  have f4 := fact6 h; have f5 := fact25 n31; have f6 := fact40 n70; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell10 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n60 : Neg r 6 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact21 h; have f1 := fact41 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact7 h; have f10 := fact42 n12; have f11 := fact43 n60; have f12 := fact44 n60
  have f13 := fact45 n60; have f14 := fact46 n60; have f15 := fact47 n71; have f16 := fact48 n71
  have f17 := fact49 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell11 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n61 : Neg r 6 1) (n71 : Neg r 7 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact27 n40; have f7 := fact50 n61; have f8 := fact47 n71
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell12 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n41 : Neg r 4 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact18 h; have f11 := fact28 h; have f12 := fact51 n12
  have f13 := fact52 n12; have f14 := fact25 n31; have f15 := fact30 n41; have f16 := fact47 n71
  have f17 := fact31 p; have f18 := fact39 p; have f19 := fact53 p; have f20 := fact32 p
  have f21 := fact33 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell13 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact51 n12; have f9 := fact25 n31; have f10 := fact35 n42; have f11 := fact50 n61
  have f12 := fact47 n71; have f13 := fact31 p; have f14 := fact54 p; have f15 := fact55 p
  have f16 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell14 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n43 : Neg r 4 3) (n61 : Neg r 6 1) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact28 h; have f11 := fact56 h; have f12 := fact51 n12
  have f13 := fact52 n12; have f14 := fact25 n31; have f15 := fact38 n43; have f16 := fact57 n61
  have f17 := fact58 n61; have f18 := fact31 p; have f19 := fact39 p; have f20 := fact53 p
  have f21 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell15 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact8 h; have f7 := fact27 n40
  have f8 := fact47 n71; have f9 := fact59 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell16 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n81 : Neg r 8 1) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact27 n40; have f7 := fact60 n81
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell17 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n71 : Neg r 7 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact61 n20; have f7 := fact25 n31; have f8 := fact27 n40
  have f9 := fact47 n71; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell18 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact18 h; have f9 := fact51 n12; have f10 := fact17 n21; have f11 := fact62 n21
  have f12 := fact63 n21; have f13 := fact25 n31; have f14 := fact27 n40; have f15 := fact47 n71
  have f16 := fact64 n82; have f17 := fact65 p; have f18 := fact66 p; have f19 := fact54 p
  have f20 := fact55 p; have f21 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem cell19 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact41 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact67 h; have f10 := fact51 n12; have f11 := fact19 n22; have f12 := fact68 n22
  have f13 := fact25 n31; have f14 := fact27 n40; have f15 := fact69 n62; have f16 := fact47 n71
  have f17 := fact64 n82; have f18 := fact65 p; have f19 := fact66 p; have f20 := fact54 p
  have f21 := fact55 p; have f22 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell20 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n71 : Neg r 7 1) (n82 : Neg r 8 2) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact51 n12; have f9 := fact22 n23; have f10 := fact70 n23; have f11 := fact25 n31
  have f12 := fact27 n40; have f13 := fact48 n71; have f14 := fact64 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell21 {r : Register} (h : Hyp r) (n62 : Neg r 6 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h
  have f4 := fact6 h; have f5 := fact7 h; have f6 := fact69 n62; have f7 := fact71 n83
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell22 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact30 n41; have f7 := fact69 n62; have f8 := fact33 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell23 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n42 : Neg r 4 2) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h
  have f8 := fact25 n31; have f9 := fact35 n42; have f10 := fact69 n62; have f11 := fact47 n71
  have f12 := fact31 p; have f13 := fact72 p; have f14 := fact54 p; have f15 := fact55 p
  have f16 := fact16 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell24 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact38 n43; have f8 := fact69 n62
  have f9 := fact73 n62; have f10 := fact74 n62; have f11 := fact33 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell25 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n63 : Neg r 6 3) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact51 n12; have f11 := fact42 n12; have f12 := fact52 n12
  have f13 := fact25 n31; have f14 := fact75 n63; have f15 := fact76 n63; have f16 := fact77 n63
  have f17 := fact47 n71; have f18 := fact78 n71; have f19 := fact31 p; have f20 := fact39 p
  have f21 := fact53 p; have f22 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem cell26 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n31 : Neg r 3 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact61 n20; have f8 := fact25 n31
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell27 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact7 h; have f7 := fact62 n21
  have f8 := fact63 n21; have f9 := fact25 n31; have f10 := fact27 n40; have f11 := fact79 n72
  have f12 := fact36 p; have f13 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell28 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact67 h; have f9 := fact19 n22; have f10 := fact68 n22; have f11 := fact25 n31
  have f12 := fact27 n40; have f13 := fact79 n72; have f14 := fact36 p; have f15 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem cell29 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (n50 : Neg r 5 0) (n80 : Neg r 8 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact25 n31; have f7 := fact80 n50; have f8 := fact59 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell30 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n51 : Neg r 5 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact22 n23
  have f8 := fact70 n23; have f9 := fact25 n31; have f10 := fact81 n51; have f11 := fact82 n51
  have f12 := fact79 n72; have f13 := fact59 n80; have f14 := fact83 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell31 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n52 : Neg r 5 2) (n72 : Neg r 7 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact21 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact6 h; have f5 := fact22 n23; have f6 := fact70 n23; have f7 := fact25 n31
  have f8 := fact84 n52; have f9 := fact85 n52; have f10 := fact79 n72; have f11 := fact59 n80
  have f12 := fact83 n80; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell32 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact86 n53; have f7 := fact79 n72
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell33 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (n82 : Neg r 8 2) : False := by
  have f0 := fact21 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact6 h
  have f4 := fact7 h; have f5 := fact51 n12; have f6 := fact22 n23; have f7 := fact70 n23
  have f8 := fact25 n31; have f9 := fact79 n72; have f10 := fact64 n82
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell34 {r : Register} (h : Hyp r) (n72 : Neg r 7 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact79 n72; have f6 := fact71 n83; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell35 {r : Register} (h : Hyp r) (n41 : Neg r 4 1) (n72 : Neg r 7 2) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact5 h; have f3 := fact6 h; have f4 := fact7 h
  have f5 := fact30 n41; have f6 := fact79 n72; have f7 := fact33 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell36 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n72 : Neg r 7 2) : False := by
  have f0 := fact2 h; have f1 := fact6 h; have f2 := fact38 n43; have f3 := fact79 n72
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell37 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n73 : Neg r 7 3) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact51 n12; have f11 := fact42 n12; have f12 := fact52 n12
  have f13 := fact25 n31; have f14 := fact87 n73; have f15 := fact39 p; have f16 := fact53 p
  have f17 := fact32 p; have f18 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell38 {r : Register} (h : Hyp r) (n13 : Neg r 1 3) (n31 : Neg r 3 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact88 h
  have f9 := fact89 n13; have f10 := fact90 n13; have f11 := fact25 n31; have f12 := fact31 p
  have f13 := fact15 p; have f14 := fact34 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell39 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact9 h; have f11 := fact10 n20; have f12 := fact91 n20
  have f13 := fact92 n32; have f14 := fact27 n40; have f15 := fact36 p; have f16 := fact93 p
  have f17 := fact94 p; have f18 := fact95 p; have f19 := fact12 p; have f20 := fact13 p
  have f21 := fact14 p; have f22 := fact15 p; have f23 := fact16 p; have f24 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  all_goals omega

private theorem cell40 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n60 : Neg r 6 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h
  have f4 := fact6 h; have f5 := fact7 h; have f6 := fact17 n21; have f7 := fact43 n60
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell41 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact41 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact7 h; have f10 := fact19 n22; have f11 := fact92 n32; have f12 := fact27 n40
  have f13 := fact43 n60; have f14 := fact36 p; have f15 := fact93 p; have f16 := fact94 p
  have f17 := fact95 p; have f18 := fact12 p; have f19 := fact15 p; have f20 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell42 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact41 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact96 h; have f10 := fact9 h; have f11 := fact22 n23; have f12 := fact23 n23
  have f13 := fact92 n32; have f14 := fact27 n40; have f15 := fact97 n50; have f16 := fact98 n50
  have f17 := fact43 n60; have f18 := fact59 n80; have f19 := fact36 p; have f20 := fact93 p
  have f21 := fact94 p; have f22 := fact95 p; have f23 := fact12 p; have f24 := fact13 p
  have f25 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell43 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n51 : Neg r 5 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact70 n23; have f9 := fact92 n32; have f10 := fact99 n51; have f11 := fact81 n51
  have f12 := fact82 n51; have f13 := fact100 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell44 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact41 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact22 n23; have f9 := fact70 n23; have f10 := fact23 n23; have f11 := fact92 n32
  have f12 := fact27 n40; have f13 := fact101 n52; have f14 := fact84 n52; have f15 := fact85 n52
  have f16 := fact43 n60; have f17 := fact59 n80; have f18 := fact83 n80; have f19 := fact36 p
  have f20 := fact93 p; have f21 := fact94 p; have f22 := fact95 p; have f23 := fact12 p
  have f24 := fact13 p; have f25 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  all_goals omega

private theorem cell45 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact92 n32; have f8 := fact86 n53
  have f9 := fact102 n53; have f10 := fact103 n53; have f11 := fact14 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell46 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact7 h; have f7 := fact22 n23
  have f8 := fact70 n23; have f9 := fact23 n23; have f10 := fact92 n32; have f11 := fact27 n40
  have f12 := fact43 n60; have f13 := fact104 n60; have f14 := fact64 n82; have f15 := fact36 p
  have f16 := fact93 p; have f17 := fact94 p; have f18 := fact95 p; have f19 := fact12 p
  have f20 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell47 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n83 : Neg r 8 3) : False := by
  have f0 := fact2 h; have f1 := fact6 h; have f2 := fact92 n32; have f3 := fact71 n83
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell48 {r : Register} (h : Hyp r) (n40 : Neg r 4 0) (n61 : Neg r 6 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact27 n40; have f8 := fact50 n61
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell49 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact9 h; have f11 := fact61 n20; have f12 := fact10 n20
  have f13 := fact91 n20; have f14 := fact92 n32; have f15 := fact27 n40; have f16 := fact105 n62
  have f17 := fact59 n80; have f18 := fact36 p; have f19 := fact93 p; have f20 := fact94 p
  have f21 := fact95 p; have f22 := fact12 p; have f23 := fact13 p; have f24 := fact15 p
  have f25 := fact16 p; have f26 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  all_goals omega

private theorem cell50 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n80 : Neg r 8 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact106 h; have f3 := fact8 h
  have f4 := fact107 h; have f5 := fact17 n21; have f6 := fact59 n80; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell51 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact8 h
  have f9 := fact108 n22; have f10 := fact19 n22; have f11 := fact92 n32; have f12 := fact27 n40
  have f13 := fact69 n62; have f14 := fact59 n80; have f15 := fact109 n80; have f16 := fact36 p
  have f17 := fact93 p; have f18 := fact94 p; have f19 := fact95 p; have f20 := fact12 p
  have f21 := fact15 p; have f22 := fact16 p; have f23 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem cell52 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n50 : Neg r 5 0) (n62 : Neg r 6 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact110 h; have f1 := fact21 h; have f2 := fact41 h; have f3 := fact0 h
  have f4 := fact1 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact5 h; have f8 := fact6 h
  have f9 := fact7 h; have f10 := fact8 h; have f11 := fact107 h; have f12 := fact9 h
  have f13 := fact22 n23; have f14 := fact23 n23; have f15 := fact92 n32; have f16 := fact27 n40
  have f17 := fact80 n50; have f18 := fact97 n50; have f19 := fact69 n62; have f20 := fact105 n62
  have f21 := fact59 n80; have f22 := fact36 p; have f23 := fact93 p; have f24 := fact94 p
  have f25 := fact95 p; have f26 := fact12 p; have f27 := fact13 p; have f28 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28
  all_goals omega

private theorem cell53 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n51 : Neg r 5 1) (n62 : Neg r 6 2) (n80 : Neg r 8 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact22 n23; have f10 := fact70 n23; have f11 := fact92 n32; have f12 := fact27 n40
  have f13 := fact99 n51; have f14 := fact81 n51; have f15 := fact82 n51; have f16 := fact69 n62
  have f17 := fact111 n62; have f18 := fact59 n80; have f19 := fact83 n80
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell54 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n52 : Neg r 5 2) (n62 : Neg r 6 2) (n80 : Neg r 8 0) (p : Pos r 0) : False := by
  have f0 := fact110 h; have f1 := fact21 h; have f2 := fact41 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact107 h; have f11 := fact22 n23; have f12 := fact70 n23
  have f13 := fact23 n23; have f14 := fact92 n32; have f15 := fact27 n40; have f16 := fact84 n52
  have f17 := fact85 n52; have f18 := fact69 n62; have f19 := fact59 n80; have f20 := fact83 n80
  have f21 := fact36 p; have f22 := fact93 p; have f23 := fact94 p; have f24 := fact95 p
  have f25 := fact12 p; have f26 := fact13 p; have f27 := fact15 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

private theorem cell55 {r : Register} (h : Hyp r) (n53 : Neg r 5 3) (n62 : Neg r 6 2) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h
  have f4 := fact6 h; have f5 := fact7 h; have f6 := fact86 n53; have f7 := fact69 n62
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell56 {r : Register} (h : Hyp r) (n20 : Neg r 2 0) (n32 : Neg r 3 2) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact9 h; have f11 := fact10 n20; have f12 := fact91 n20
  have f13 := fact92 n32; have f14 := fact64 n82; have f15 := fact12 p; have f16 := fact13 p
  have f17 := fact15 p; have f18 := fact16 p; have f19 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem cell57 {r : Register} (h : Hyp r) (n21 : Neg r 2 1) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact8 h; have f7 := fact107 h
  have f8 := fact17 n21; have f9 := fact62 n21; have f10 := fact63 n21; have f11 := fact92 n32
  have f12 := fact27 n40; have f13 := fact36 p; have f14 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell58 {r : Register} (h : Hyp r) (n22 : Neg r 2 2) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact67 h; have f11 := fact19 n22; have f12 := fact68 n22
  have f13 := fact92 n32; have f14 := fact27 n40; have f15 := fact69 n62; have f16 := fact64 n82
  have f17 := fact12 p; have f18 := fact15 p; have f19 := fact16 p; have f20 := fact20 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem cell59 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n82 : Neg r 8 2) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h
  have f8 := fact22 n23; have f9 := fact70 n23; have f10 := fact23 n23; have f11 := fact92 n32
  have f12 := fact64 n82; have f13 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell60 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact92 n32; have f7 := fact75 n63
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell61 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n41 : Neg r 4 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact112 h; have f6 := fact8 h; have f7 := fact107 h; have f8 := fact28 h
  have f9 := fact92 n32; have f10 := fact30 n41; have f11 := fact32 p; have f12 := fact33 p
  have f13 := fact20 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell62 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n42 : Neg r 4 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact113 h; have f6 := fact8 h; have f7 := fact107 h; have f8 := fact92 n32
  have f9 := fact35 n42; have f10 := fact12 p; have f11 := fact15 p; have f12 := fact16 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell63 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n50 : Neg r 5 0) (p : Pos r 0) : False := by
  have f0 := fact110 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact8 h; have f7 := fact107 h
  have f8 := fact96 h; have f9 := fact9 h; have f10 := fact92 n32; have f11 := fact38 n43
  have f12 := fact97 n50; have f13 := fact98 n50; have f14 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell64 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n70 : Neg r 7 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact18 h; have f7 := fact92 n32
  have f8 := fact38 n43; have f9 := fact99 n51; have f10 := fact40 n70
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell65 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n60 : Neg r 6 0) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact92 n32; have f7 := fact38 n43
  have f8 := fact114 n60; have f9 := fact47 n71; have f10 := fact48 n71; have f11 := fact31 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell66 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (p : Pos r 0) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact28 h; have f7 := fact56 h; have f8 := fact92 n32
  have f9 := fact38 n43; have f10 := fact99 n51; have f11 := fact57 n61; have f12 := fact58 n61
  have f13 := fact47 n71; have f14 := fact31 p; have f15 := fact39 p; have f16 := fact53 p
  have f17 := fact32 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell67 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n62 : Neg r 6 2) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact92 n32; have f8 := fact38 n43
  have f9 := fact69 n62; have f10 := fact73 n62; have f11 := fact74 n62; have f12 := fact33 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell68 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n63 : Neg r 6 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact92 n32; have f7 := fact75 n63
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell69 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n73 : Neg r 7 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact92 n32; have f6 := fact87 n73; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem cell70 {r : Register} (h : Hyp r) (n43 : Neg r 4 3) (n52 : Neg r 5 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact38 n43; have f7 := fact101 n52
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell71 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n53 : Neg r 5 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact18 h; have f8 := fact92 n32
  have f9 := fact38 n43; have f10 := fact86 n53; have f11 := fact102 n53; have f12 := fact103 n53
  have f13 := fact14 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem cell72 {r : Register} (h : Hyp r) (n33 : Neg r 3 3) (p : Pos r 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact115 n33; have f6 := fact31 p; have f7 := fact34 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem cell73 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact116 n00; have f8 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell74 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 1) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact18 h; have f10 := fact118 n01; have f11 := fact119 n01; have f12 := fact120 p
  have f13 := fact121 p; have f14 := fact122 p; have f15 := fact123 p; have f16 := fact124 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem cell75 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact125 n02; have f8 := fact126 p
  have f9 := fact123 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell76 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact127 n03; have f10 := fact128 n03; have f11 := fact129 p; have f12 := fact130 p
  have f13 := fact123 p; have f14 := fact124 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell77 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 2) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact116 n00; have f10 := fact131 n00; have f11 := fact132 p; have f12 := fact133 p
  have f13 := fact134 p; have f14 := fact135 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell78 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact118 n01; have f8 := fact136 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell79 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact18 h
  have f9 := fact125 n02; have f10 := fact137 n02; have f11 := fact138 p; have f12 := fact139 p
  have f13 := fact140 p; have f14 := fact134 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem cell80 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact127 n03; have f8 := fact140 p
  have f9 := fact141 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell81 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact7 h
  have f4 := fact142 h; have f5 := fact143 n00; have f6 := fact144 n00; have f7 := fact145 p
  have f8 := fact146 p; have f9 := fact147 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell82 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact118 n01; have f8 := fact148 p
  have f9 := fact146 p; have f10 := fact147 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell83 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact125 n02; have f7 := fact146 p; have f8 := fact147 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell84 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact142 h; have f7 := fact149 h; have f8 := fact128 n03
  have f9 := fact150 n03; have f10 := fact145 p; have f11 := fact146 p; have f12 := fact147 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem cell85 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact116 n00; have f8 := fact151 p
  have f9 := fact152 p; have f10 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell86 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact7 h
  have f4 := fact154 h; have f5 := fact155 h; have f6 := fact156 n01; have f7 := fact157 n01
  have f8 := fact158 p; have f9 := fact152 p; have f10 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell87 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 4) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact5 h; have f3 := fact7 h
  have f4 := fact155 h; have f5 := fact137 n02; have f6 := fact159 n02; have f7 := fact158 p
  have f8 := fact152 p; have f9 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell88 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 4) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact127 n03; have f7 := fact152 p; have f8 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell89 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 5) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact6 h; have f8 := fact7 h
  have f9 := fact8 h; have f10 := fact116 n00; have f11 := fact131 n00; have f12 := fact143 n00
  have f13 := fact160 p; have f14 := fact161 p; have f15 := fact162 p; have f16 := fact163 p
  have f17 := fact164 p; have f18 := fact165 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem cell90 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 5) : False := by
  have f0 := fact8 h; have f1 := fact107 h; have f2 := fact118 n01; have f3 := fact166 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell91 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact125 n02
  have f9 := fact163 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell92 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 5) : False := by
  have f0 := fact8 h; have f1 := fact107 h; have f2 := fact127 n03; have f3 := fact167 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell93 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 6) : False := by
  have f0 := fact8 h; have f1 := fact107 h; have f2 := fact116 n00; have f3 := fact168 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell94 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 6) : False := by
  have f0 := fact21 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h
  have f9 := fact118 n01; have f10 := fact119 n01; have f11 := fact156 n01; have f12 := fact169 p
  have f13 := fact170 p; have f14 := fact171 p; have f15 := fact172 p; have f16 := fact173 p
  have f17 := fact174 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem cell95 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 6) : False := by
  have f0 := fact8 h; have f1 := fact107 h; have f2 := fact125 n02; have f3 := fact175 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem cell96 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 6) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact8 h; have f8 := fact127 n03
  have f9 := fact173 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem cell97 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 7) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact116 n00
  have f8 := fact176 p; have f9 := fact177 p; have f10 := fact178 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell98 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact118 n01; have f8 := fact179 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell99 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 7) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact125 n02
  have f8 := fact176 p; have f9 := fact179 p; have f10 := fact177 p; have f11 := fact178 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cell100 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 7) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact127 n03; have f8 := fact176 p
  have f9 := fact179 p; have f10 := fact178 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell101 {r : Register} (h : Hyp r) (n00 : Neg r 0 0) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact116 n00; have f8 := fact180 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem cell102 {r : Register} (h : Hyp r) (n01 : Neg r 0 1) (p : Pos r 8) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact118 n01
  have f8 := fact181 p; have f9 := fact182 p; have f10 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell103 {r : Register} (h : Hyp r) (n02 : Neg r 0 2) (p : Pos r 8) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact5 h
  have f5 := fact6 h; have f6 := fact7 h; have f7 := fact125 n02; have f8 := fact180 p
  have f9 := fact181 p; have f10 := fact182 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem cell104 {r : Register} (h : Hyp r) (n03 : Neg r 0 3) (p : Pos r 8) : False := by
  have f0 := fact21 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact127 n03
  have f8 := fact180 p; have f9 := fact181 p; have f10 := fact182 p; have f11 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem cover0 {r : Register} (h : Hyp r) (n30 : Neg r 3 0) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell0 h n20 n30 p
  · exact cell1 h n21 n30
  · exact cell2 h n22 n30 p
  · exact cell3 h n23 n30 p

private theorem cover1 {r : Register} (h : Hyp r) (n11 : Neg r 1 1) (n31 : Neg r 3 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell5 h n11 n40
  · exact cell6 h n11 n41 p
  · exact cell7 h n42 p
  · exact cell8 h n11 n31 n43 p

private theorem cover2 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n61 : Neg r 6 1) (n71 : Neg r 7 1) (o4 : Outside r 4) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cell11 h n40 n61 n71
  · exact cell12 h n12 n31 n41 n71 p
  · exact cell13 h n12 n31 n42 n61 n71 p
  · exact cell14 h n12 n31 n43 n61 p

private theorem cover3 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (n82 : Neg r 8 2) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell17 h n20 n31 n40 n71
  · exact cell18 h n12 n21 n31 n40 n71 n82 p
  · exact cell19 h n12 n22 n31 n40 n62 n71 n82 p
  · exact cell20 h n12 n23 n31 n40 n71 n82

private theorem cover4 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cell15 h n40 n71 n80
  · exact cell16 h n40 n81
  · exact cover3 h n12 n31 n40 n62 n71 n82 o2 p
  · exact cell21 h n62 n83

private theorem cover5 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n62 : Neg r 6 2) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover4 h n12 n31 n40 n62 n71 o2 o8 p
  · exact cell22 h n41 n62 p
  · exact cell23 h n31 n42 n62 n71 p
  · exact cell24 h n43 n62 p

private theorem cover6 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n71 : Neg r 7 1) (o2 : Outside r 2) (o4 : Outside r 4) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell10 h n12 n60 n71
  · exact cover2 h n12 n31 n61 n71 o4 p
  · exact cover5 h n12 n31 n62 n71 o2 o4 o8 p
  · exact cell25 h n12 n31 n63 n71 p

private theorem cover7 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (n80 : Neg r 8 0) (o5 : Outside r 5) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell29 h n31 n50 n80
  · exact cell30 h n23 n31 n51 n72 n80
  · exact cell31 h n23 n31 n52 n72 n80
  · exact cell32 h n53 n72

private theorem cover8 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n23 : Neg r 2 3) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o5 : Outside r 5) (o8 : Outside r 8) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover7 h n23 n31 n72 n80 o5
  · exact cell16 h n40 n81
  · exact cell33 h n12 n23 n31 n72 n82
  · exact cell34 h n72 n83

private theorem cover9 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n40 : Neg r 4 0) (n72 : Neg r 7 2) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell26 h n20 n31
  · exact cell27 h n21 n31 n40 n72 p
  · exact cell28 h n22 n31 n40 n72 p
  · exact cover8 h n12 n23 n31 n40 n72 o5 o8

private theorem cover10 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (n72 : Neg r 7 2) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover9 h n12 n31 n40 n72 o2 o5 o8 p
  · exact cell35 h n41 n72 p
  · exact cell7 h n42 p
  · exact cell36 h n43 n72

private theorem cover11 {r : Register} (h : Hyp r) (n12 : Neg r 1 2) (n31 : Neg r 3 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell9 h n31 n70
  · exact cover6 h n12 n31 n71 o2 o4 o6 o8 p
  · exact cover10 h n12 n31 n72 o2 o4 o5 o8 p
  · exact cell37 h n12 n31 n73 p

private theorem cover12 {r : Register} (h : Hyp r) (n31 : Neg r 3 1) (o1 : Outside r 1) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o1 with n10 | n11 | n12 | n13
  · exact cell4 h n10 n31
  · exact cover1 h n11 n31 o4 p
  · exact cover11 h n12 n31 o2 o4 o5 o6 o7 o8 p
  · exact cell38 h n13 n31 p

private theorem cover13 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (n80 : Neg r 8 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell42 h n23 n32 n40 n50 n60 n80 p
  · exact cell43 h n23 n32 n51 n80
  · exact cell44 h n23 n32 n40 n52 n60 n80 p
  · exact cell45 h n32 n53 p

private theorem cover14 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover13 h n23 n32 n40 n60 n80 o5 p
  · exact cell16 h n40 n81
  · exact cell46 h n23 n32 n40 n60 n82 p
  · exact cell47 h n32 n83

private theorem cover15 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n60 : Neg r 6 0) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell39 h n20 n32 n40 p
  · exact cell40 h n21 n60
  · exact cell41 h n22 n32 n40 n60 p
  · exact cover14 h n23 n32 n40 n60 o5 o8 p

private theorem cover16 {r : Register} (h : Hyp r) (n23 : Neg r 2 3) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n80 : Neg r 8 0) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell52 h n23 n32 n40 n50 n62 n80 p
  · exact cell53 h n23 n32 n40 n51 n62 n80
  · exact cell54 h n23 n32 n40 n52 n62 n80 p
  · exact cell55 h n53 n62

private theorem cover17 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n80 : Neg r 8 0) (o2 : Outside r 2) (o5 : Outside r 5) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell49 h n20 n32 n40 n62 n80 p
  · exact cell50 h n21 n80
  · exact cell51 h n22 n32 n40 n62 n80 p
  · exact cover16 h n23 n32 n40 n62 n80 o5 p

private theorem cover18 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (n82 : Neg r 8 2) (o2 : Outside r 2) (p : Pos r 0) : False := by
  rcases o2 with n20 | n21 | n22 | n23
  · exact cell56 h n20 n32 n82 p
  · exact cell57 h n21 n32 n40 p
  · exact cell58 h n22 n32 n40 n62 n82 p
  · exact cell59 h n23 n32 n82 p

private theorem cover19 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (n62 : Neg r 6 2) (o2 : Outside r 2) (o5 : Outside r 5) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o8 with n80 | n81 | n82 | n83
  · exact cover17 h n32 n40 n62 n80 o2 o5 p
  · exact cell16 h n40 n81
  · exact cover18 h n32 n40 n62 n82 o2 p
  · exact cell47 h n32 n83

private theorem cover20 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n40 : Neg r 4 0) (o2 : Outside r 2) (o5 : Outside r 5) (o6 : Outside r 6) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cover15 h n32 n40 n60 o2 o5 o8 p
  · exact cell48 h n40 n61
  · exact cover19 h n32 n40 n62 o2 o5 o8 p
  · exact cell60 h n32 n63

private theorem cover21 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (n71 : Neg r 7 1) (o6 : Outside r 6) (p : Pos r 0) : False := by
  rcases o6 with n60 | n61 | n62 | n63
  · exact cell65 h n32 n43 n60 n71 p
  · exact cell66 h n32 n43 n51 n61 n71 p
  · exact cell67 h n32 n43 n62 p
  · exact cell68 h n32 n63

private theorem cover22 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (n51 : Neg r 5 1) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o7 with n70 | n71 | n72 | n73
  · exact cell64 h n32 n43 n51 n70
  · exact cover21 h n32 n43 n51 n71 o6 p
  · exact cell36 h n43 n72
  · exact cell69 h n32 n73

private theorem cover23 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (n43 : Neg r 4 3) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (p : Pos r 0) : False := by
  rcases o5 with n50 | n51 | n52 | n53
  · exact cell63 h n32 n43 n50 p
  · exact cover22 h n32 n43 n51 o6 o7 p
  · exact cell70 h n43 n52
  · exact cell71 h n32 n43 n53 p

private theorem cover24 {r : Register} (h : Hyp r) (n32 : Neg r 3 2) (o2 : Outside r 2) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o4 with n40 | n41 | n42 | n43
  · exact cover20 h n32 n40 o2 o5 o6 o8 p
  · exact cell61 h n32 n41 p
  · exact cell62 h n32 n42 p
  · exact cover23 h n32 n43 o5 o6 o7 p

private theorem cover25 {r : Register} (h : Hyp r) (o1 : Outside r 1) (o2 : Outside r 2) (o3 : Outside r 3) (o4 : Outside r 4) (o5 : Outside r 5) (o6 : Outside r 6) (o7 : Outside r 7) (o8 : Outside r 8) (p : Pos r 0) : False := by
  rcases o3 with n30 | n31 | n32 | n33
  · exact cover0 h n30 o2 p
  · exact cover12 h n31 o1 o2 o4 o5 o6 o7 o8 p
  · exact cover24 h n32 o2 o4 o5 o6 o7 o8 p
  · exact cell72 h n33 p

private theorem cover26 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 1) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell73 h n00 p
  · exact cell74 h n01 p
  · exact cell75 h n02 p
  · exact cell76 h n03 p

private theorem cover27 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 2) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell77 h n00 p
  · exact cell78 h n01 p
  · exact cell79 h n02 p
  · exact cell80 h n03 p

private theorem cover28 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 3) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell81 h n00 p
  · exact cell82 h n01 p
  · exact cell83 h n02 p
  · exact cell84 h n03 p

private theorem cover29 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 4) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell85 h n00 p
  · exact cell86 h n01 p
  · exact cell87 h n02 p
  · exact cell88 h n03 p

private theorem cover30 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 5) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell89 h n00 p
  · exact cell90 h n01 p
  · exact cell91 h n02 p
  · exact cell92 h n03 p

private theorem cover31 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 6) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell93 h n00 p
  · exact cell94 h n01 p
  · exact cell95 h n02 p
  · exact cell96 h n03 p

private theorem cover32 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 7) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell97 h n00 p
  · exact cell98 h n01 p
  · exact cell99 h n02 p
  · exact cell100 h n03 p

private theorem cover33 {r : Register} (h : Hyp r) (o0 : Outside r 0) (p : Pos r 8) : False := by
  rcases o0 with n00 | n01 | n02 | n03
  · exact cell101 h n00 p
  · exact cell102 h n01 p
  · exact cell103 h n02 p
  · exact cell104 h n03 p

private theorem valid {r : Register} (h : Regular r true 1) (i : Fin 9) (j : Fin 4) :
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
  exact cover25 h (outside 1 (by tauto)) (outside 2 (by tauto)) (outside 3 (by tauto)) (outside 4 (by tauto)) (outside 5 (by tauto)) (outside 6 (by tauto)) (outside 7 (by tauto)) (outside 8 (by tauto)) p

private theorem inclusion1 {r : Register} (h : Hyp r) (yes : (Piece r 1).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 1) r true 1 (valid h.regular 1) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover26 h (outside 0 (by tauto)) p

private theorem inclusion2 {r : Register} (h : Hyp r) (yes : (Piece r 2).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 2) r true 1 (valid h.regular 2) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover27 h (outside 0 (by tauto)) p

private theorem inclusion3 {r : Register} (h : Hyp r) (yes : (Piece r 3).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 3) r true 1 (valid h.regular 3) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover28 h (outside 0 (by tauto)) p

private theorem inclusion4 {r : Register} (h : Hyp r) (yes : (Piece r 4).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 4) r true 1 (valid h.regular 4) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover29 h (outside 0 (by tauto)) p

private theorem inclusion5 {r : Register} (h : Hyp r) (yes : (Piece r 5).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 5) r true 1 (valid h.regular 5) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover30 h (outside 0 (by tauto)) p

private theorem inclusion6 {r : Register} (h : Hyp r) (yes : (Piece r 6).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 6) r true 1 (valid h.regular 6) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover31 h (outside 0 (by tauto)) p

private theorem inclusion7 {r : Register} (h : Hyp r) (yes : (Piece r 7).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 7) r true 1 (valid h.regular 7) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover32 h (outside 0 (by tauto)) p

private theorem inclusion8 {r : Register} (h : Hyp r) (yes : (Piece r 8).contains r true 1) :
    (Piece r 0).contains r true 1 := by
  by_contra no
  have p := Shape.inside_bounds (Piece r 8) r true 1 (valid h.regular 8) yes
  have outside (i : Fin 9) (miss : ¬(Piece r i.val).contains r true 1) : Outside r i.val :=
    Shape.outside_bounds _ _ _ _ (valid h.regular i) miss
  exact cover33 h (outside 0 (by tauto)) p

/-- At an admissible register the target and the union of the component polygons contain the same site. -/
theorem coverage (r : Register) (regular : Regular r true 1) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 9, (corrected r true (-1) false i.val).lattice r 1 true 1) :
    ((corrected r true (-1) false 0).contains r true 1) ↔ ∃ i : Fin 8, (corrected r true (-1) false (i.val+1)).contains r true 1 := by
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

end FLatticePaper.Tiles.CorrectedRegisterShortOneDirectMidOdd
