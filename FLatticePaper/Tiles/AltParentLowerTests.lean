import FLatticePaper.Tiles.AltParentLowerFrame
import Mathlib.Tactic.ClearExcept

/-! The lower standard contact with the selected even grandparent. -/

namespace FLatticePaper.Tiles.AltParentLowerTests

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests AltParentLowerFrame Lean

private abbrev Yes (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape .afterTwo r e i).bounds r par sec j true
private abbrev No (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (j : Fin 4) :=
  (shape .afterTwo r e 3).bounds r par sec j false

private structure Frame (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r false sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 4, (shape .afterTwo r e i.val).lattice r e par sec

private abbrev gap {r : Register} {e : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r e par sec)
    (i j : Fin 4) (l t : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t 0


private theorem valid {r : Register} {e : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r e par sec)
    (sign : e=1 ∨ e= -1) (i j : Fin 4) : ((shape .afterTwo r e i.val).line r par sec j).valid := by
  have p := h.regular.oddSize
  have q := h.regular.evenSize
  have n := h.regular.num
  have d := h.regular.den
  rcases sign with rfl|rfl <;> fin_cases i <;> fin_cases j
  all_goals norm_num [shape,block,Shape.line,Shape.probe,Probe.line,Line.valid] at p q ⊢ <;> omega

set_option maxHeartbeats 400000 in
local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [shape,block,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact1 {r : Register} (b0 : Frame r 1 false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact2 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact4 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact5 {r : Register} (b0 : Frame r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact6 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact7 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact8 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact9 {r : Register} (b0 : Frame r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact10 {r : Register} (b0 : Frame r 1 false 0) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.X - 1 + r.d ≤ 0 ∨ r.M ≤ r.X - 1 + r.d := by
  normalize_fact gap b0 3 0 0 0

private theorem fact11 {r : Register} (b0 : Frame r 1 false 0) :
    1 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.X - 1 + r.d ≤ r.T ∨ r.M ≤ r.X - 1 + r.d - r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact12 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact13 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.T < r.X - 1 + r.d := by
  normalize_fact b0 6

private theorem fact14 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - 1 + r.d := by
  normalize_fact b0 7

private theorem fact15 {r : Register} (b0 : Yes r 1 false 0 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact16 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y + 2 * r.n < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 4

private theorem fact17 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact18 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X < 4 + r.T + r.n ∨ 4 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact19 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X < 3 + r.T + r.n ∨ 3 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact20 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact21 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact22 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact23 {r : Register} (b0 : Yes r 1 false 0 1) :
    -3 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 3 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact24 {r : Register} (b0 : Yes r 1 false 0 1) :
    -2 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact25 {r : Register} (b0 : Yes r 1 false 0 1) :
    -1 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact26 {r : Register} (b0 : Yes r 1 false 0 1) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact27 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact28 {r : Register} (b0 : No r 1 false 0 1) :
    2 * r.T ≤ 4 + (r.Y - 2 * r.T + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact30 {r : Register} (b0 : No r 1 false 0 2) :
    r.X ≤ 5 := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : No r 1 false 0 2) :
    r.X < 1 ∨ 2 * r.T < r.Y := by
  normalize_fact b0 5

private theorem fact32 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y + 2 * r.n < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 2

private theorem fact33 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y + 2 * r.n < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 3

private theorem fact34 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y + 2 * r.n < 2 * r.T ∨ 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact35 {r : Register} (b0 : No r 1 false 0 3) :
    r.T + r.n < r.X - 1 ∨ r.Y - 2 * r.T + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact36 {r : Register} (b0 : Yes r 1 false 0 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact37 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact38 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact39 {r : Register} (b0 : Frame r 1 false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact40 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact41 {r : Register} (b0 : Frame r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact42 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact43 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact44 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact45 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact46 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact47 {r : Register} (b0 : Frame r 1 false 1) :
    0 < r.Y - 2 * r.T + 2 * r.n ∨ r.Y - 2 * r.T + 2 * r.n < 0 ∨ r.X - 1 + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X - 1 + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 0

private theorem fact48 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y - 2 * r.T + 2 * r.n < 0 ∨ 0 < r.X - 1 + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact49 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y - 2 * r.T + 2 * r.n < 1 ∨ r.T < r.X - 1 + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact50 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact51 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 3

private theorem fact52 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact53 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X < 4 + r.T + r.n ∨ 4 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact54 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X < 3 + r.T + r.n ∨ 3 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact55 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact56 {r : Register} (b0 : Yes r 1 false 1 1) :
    -2 < r.Y - 2 * r.T + 2 * r.n ∨ r.n + r.d + (1 - r.X) ≤ -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact57 {r : Register} (b0 : Yes r 1 false 1 1) :
    -1 < r.Y - 2 * r.T + 2 * r.n ∨ r.n + r.d + (1 - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact58 {r : Register} (b0 : Yes r 1 false 1 1) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact59 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact60 {r : Register} (b0 : No r 1 false 1 1) :
    2 * r.T ≤ 4 + (r.Y - 2 * r.T + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact61 {r : Register} (b0 : No r 1 false 1 2) :
    r.X ≤ 5 := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : No r 1 false 1 2) :
    r.X < 1 ∨ 2 * r.T < r.Y := by
  normalize_fact b0 5

private theorem fact63 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact64 {r : Register} (b0 : No r 1 false 1 3) :
    r.T + r.n < r.X - 1 ∨ r.Y - 2 * r.T + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact65 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact66 {r : Register} (b0 : Yes r 1 false 1 2) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact67 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact68 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact69 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact70 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact71 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact72 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact73 {r : Register} (b0 : Frame r 1 false 2) :
    0 < r.Y - 2 * r.T + 2 * r.n ∨ r.Y - 2 * r.T + 2 * r.n < 0 ∨ r.X - 1 + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X - 1 + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 0

private theorem fact74 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y - 2 * r.T + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y - 2 * r.T + 2 * r.n < 0 ∨ 0 < r.X - 1 + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact76 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y - 2 * r.T + 2 * r.n < 1 ∨ r.T < r.X - 1 + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact77 {r : Register} (b0 : Yes r 1 false 2 0) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact78 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact79 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact80 {r : Register} (b0 : Yes r 1 false 2 1) :
    -1 < r.Y - 2 * r.T + 2 * r.n ∨ r.n + r.d + (1 - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact81 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact82 {r : Register} (b0 : Frame r 1 false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact83 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact84 {r : Register} (b0 : No r 1 false 2 1) :
    2 * r.T ≤ 4 + (r.Y - 2 * r.T + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact85 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact86 {r : Register} (b0 : No r 1 false 2 2) :
    r.X ≤ 5 := by
  normalize_fact b0 0

private theorem fact87 {r : Register} (b0 : No r 1 false 2 2) :
    r.X < 1 ∨ 2 * r.T < r.Y := by
  normalize_fact b0 5

private theorem fact88 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact89 {r : Register} (b0 : Yes r 1 false 2 1) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact90 {r : Register} (b0 : No r 1 false 2 3) :
    r.T + r.n < r.X - 1 ∨ r.Y - 2 * r.T + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact91 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 3

private theorem fact92 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact93 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X < 4 + r.T + r.n ∨ 4 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact94 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X < 3 + r.T + r.n ∨ 3 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact95 {r : Register} (b0 : Yes r 1 false 2 1) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact96 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact97 {r : Register} (b0 : Yes r 1 false 2 2) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact98 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact99 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact100 {r : Register} (b0 : Frame r 1 false 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact101 {r : Register} (b0 : Frame r 1 true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact102 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact103 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact104 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact105 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact106 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact107 {r : Register} (b0 : Frame r 1 true 0) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.X - 1 + r.d ≤ 0 ∨ r.M ≤ r.X - 1 + r.d := by
  normalize_fact gap b0 3 0 0 0

private theorem fact108 {r : Register} (b0 : Frame r 1 true 0) :
    1 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.X - 1 + r.d ≤ r.T ∨ r.M ≤ r.X - 1 + r.d - r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact109 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact110 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.T < r.X - 1 + r.d := by
  normalize_fact b0 6

private theorem fact111 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - 1 + r.d := by
  normalize_fact b0 7

private theorem fact112 {r : Register} (b0 : Yes r 1 true 0 0) :
    1 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact113 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact114 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X + r.n < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact115 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact116 {r : Register} (b0 : Yes r 1 true 0 1) :
    -1 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact117 {r : Register} (b0 : Yes r 1 true 0 1) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact118 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact119 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact120 {r : Register} (b0 : No r 1 true 0 1) :
    2 * r.T ≤ 4 + (r.Y - 2 * r.T) := by
  normalize_fact b0 0

private theorem fact121 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact122 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact123 {r : Register} (b0 : Frame r 1 true 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact124 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact125 {r : Register} (b0 : Frame r 1 true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact126 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - 1 + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact127 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - 1 + (r.d + -r.n) < 1 ∨ 2 * r.T < r.Y - 2 * r.T + 2 * r.d := by
  normalize_fact b0 6

private theorem fact128 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y < 2 * r.T ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact129 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact130 {r : Register} (b0 : No r 1 true 0 3) :
    r.T ≤ 4 + (r.X - 1 + r.n) := by
  normalize_fact b0 0

private theorem fact131 {r : Register} (b0 : No r 1 true 0 3) :
    r.T - (r.X - 1 + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y - 2 * r.T + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact132 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact133 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact134 {r : Register} (b0 : Yes r 1 true 0 1) :
    -2 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact135 {r : Register} (b0 : Yes r 1 true 0 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact136 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact137 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact138 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact139 {r : Register} (b0 : Frame r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact140 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact141 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact142 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact143 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact144 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact145 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact146 {r : Register} (b0 : Frame r 1 true 1) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.X - 1 + r.d ≤ 0 ∨ r.M ≤ r.X - 1 + r.d := by
  normalize_fact gap b0 3 0 0 0

private theorem fact147 {r : Register} (b0 : Frame r 1 true 1) :
    1 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.X - 1 + r.d ≤ r.T ∨ r.M ≤ r.X - 1 + r.d - r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact148 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact149 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.T < r.X - 1 + r.d := by
  normalize_fact b0 6

private theorem fact150 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - 1 + r.d := by
  normalize_fact b0 7

private theorem fact151 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact152 {r : Register} (b0 : Yes r 1 true 1 0) :
    1 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact153 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X + r.n < 3 + r.T ∨ 3 * (2 * r.T) + 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 2

private theorem fact154 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X + r.n < 2 + r.T ∨ 2 * (2 * r.T) + 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 3

private theorem fact155 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact156 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact157 {r : Register} (b0 : Yes r 1 true 1 1) :
    -1 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact158 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact159 {r : Register} (b0 : No r 1 true 1 1) :
    2 * r.T ≤ 4 + (r.Y - 2 * r.T) := by
  normalize_fact b0 0

private theorem fact160 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - 1 + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact161 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - 1 + (r.d + -r.n) < 1 ∨ 2 * r.T < r.Y - 2 * r.T + 2 * r.d := by
  normalize_fact b0 6

private theorem fact162 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact163 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact164 {r : Register} (b0 : No r 1 true 1 3) :
    r.T - (r.X - 1 + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y - 2 * r.T + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact165 {r : Register} (b0 : Yes r 1 true 1 1) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact166 {r : Register} (b0 : Yes r 1 true 1 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact167 {r : Register} (b0 : Yes r 1 true 1 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact168 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact169 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact170 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact171 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact172 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact173 {r : Register} (b0 : Frame r 1 true 2) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.X - 1 + r.d ≤ 0 ∨ r.M ≤ r.X - 1 + r.d := by
  normalize_fact gap b0 3 0 0 0

private theorem fact174 {r : Register} (b0 : Frame r 1 true 2) :
    1 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.X - 1 + r.d ≤ r.T ∨ r.M ≤ r.X - 1 + r.d - r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact175 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact176 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 1 ∨ r.T < r.X - 1 + r.d := by
  normalize_fact b0 6

private theorem fact177 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - 1 + r.d := by
  normalize_fact b0 7

private theorem fact178 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact179 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X + (r.d + -r.n) < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact180 {r : Register} (b0 : Yes r 1 true 2 1) :
    -1 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact181 {r : Register} (b0 : Yes r 1 true 2 1) :
    0 ≤ r.X - 1 + r.n := by
  normalize_fact b0 2 0

private theorem fact182 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact183 {r : Register} (b0 : Frame r 1 true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact184 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact185 {r : Register} (b0 : No r 1 true 2 1) :
    2 * r.T ≤ 4 + (r.Y - 2 * r.T) := by
  normalize_fact b0 0

private theorem fact186 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact187 {r : Register} (b0 : No r 1 true 2 2) :
    r.X - 1 + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact188 {r : Register} (b0 : No r 1 true 2 2) :
    r.X - 1 + r.n < 0 ∨ 0 < r.Y - 2 * r.T + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact189 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact190 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact191 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact192 {r : Register} (b0 : No r 1 true 2 3) :
    r.T < r.X - 1 + (r.d + -r.n) ∨ r.Y - 2 * r.T + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact193 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact194 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X + (r.d + -r.n) < 3 + r.T ∨ 3 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact195 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X + (r.d + -r.n) < 2 + r.T ∨ 2 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact196 {r : Register} (b0 : Yes r 1 true 2 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact197 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact198 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact199 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact200 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact201 {r : Register} (b0 : Frame r (-1) false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact202 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact203 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact204 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact205 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact206 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact207 {r : Register} (b0 : Frame r (-1) false 0) :
    1 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.X - (r.T + r.T + -1) + r.d + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1) + r.d + r.T := by
  normalize_fact gap b0 1 0 1 0

private theorem fact208 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact209 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y - 2 * r.T + (r.d - r.n) < -1 ∨ r.d < r.M + -1 - r.X + r.T := by
  normalize_fact b0 4

private theorem fact210 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.d < r.M + -1 - r.X := by
  normalize_fact b0 5

private theorem fact211 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y + 2 * r.n < 1 + 2 * r.T ∨ r.X - r.M + (-r.d + -r.n) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact212 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact213 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.M < 1 + r.X ∨ 2 * r.T ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact214 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact215 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact216 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -2 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact217 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -1 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact218 {r : Register} (b0 : Yes r (-1) false 0 1) :
    0 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact219 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact220 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact221 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact222 {r : Register} (b0 : No r (-1) false 0 1) :
    2 * r.T ≤ 4 + (r.Y - 2 * r.T + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact223 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact224 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact225 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact226 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact227 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X ≤ 4 + (r.M + -1) := by
  normalize_fact b0 0

private theorem fact228 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X - (r.M + -1) < 1 ∨ 2 * r.T < 2 * r.T - r.Y := by
  normalize_fact b0 6

private theorem fact229 {r : Register} (b0 : Frame r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact230 {r : Register} (b0 : No r (-1) false 0 3) :
    r.T ≤ 4 + (r.X - (r.M + -1) + -r.n) := by
  normalize_fact b0 0

private theorem fact231 {r : Register} (b0 : No r (-1) false 0 3) :
    r.T - (r.X - (r.M + -1) + -r.n) < 1 ∨ 2 * r.T < r.Y - 2 * r.T + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact232 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y + 2 * r.n < 2 * r.T ∨ r.X - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact233 {r : Register} (b0 : Yes r (-1) false 0 0) :
    1 < r.T - (r.X - r.M + -r.n) ∨ r.Y + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact234 {r : Register} (b0 : Yes r (-1) false 0 1) :
    1 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ r.M - r.T := by
  normalize_fact b0 0 6

private theorem fact235 {r : Register} (b0 : Yes r (-1) false 0 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact236 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact237 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact238 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact239 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact240 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact241 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact242 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact243 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact244 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact245 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact246 {r : Register} (b0 : Frame r (-1) false 1) :
    1 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.Y - (-2 + 2 * r.T) + 2 * r.n < 1 ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1) + (-r.d + -r.n) + r.T := by
  normalize_fact gap b0 1 0 1 0

private theorem fact247 {r : Register} (b0 : Frame r (-1) false 1) :
    0 < r.Y - 2 * r.T + 2 * r.n ∨ r.Y - 2 * r.T + 2 * r.n < 0 ∨ r.X - (r.M + -1) + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (r.M + -1) + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 (-1)

private theorem fact248 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y - 2 * r.T + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M + -1 - r.X) := by
  normalize_fact b0 5

private theorem fact249 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y - 2 * r.T + 2 * r.n < 1 ∨ r.T < r.n + r.d + (r.M + -1 - r.X) := by
  normalize_fact b0 6

private theorem fact250 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y + (r.d - r.n) < 2 * r.T ∨ r.X - r.M + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact251 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact252 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.M < 1 + r.X ∨ 2 * r.T ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact253 {r : Register} (b0 : Yes r (-1) false 1 1) :
    0 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact254 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact255 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact256 {r : Register} (b0 : No r (-1) false 1 1) :
    2 * r.T ≤ 4 + (r.Y - 2 * r.T + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact257 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact258 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X - (r.M + -1) < 1 ∨ 2 * r.T < 2 * r.T - r.Y := by
  normalize_fact b0 6

private theorem fact259 {r : Register} (b0 : Frame r (-1) false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact260 {r : Register} (b0 : No r (-1) false 1 3) :
    r.T ≤ 4 + (r.X - (r.M + -1) + -r.n) := by
  normalize_fact b0 0

private theorem fact261 {r : Register} (b0 : No r (-1) false 1 3) :
    r.T - (r.X - (r.M + -1) + -r.n) < 1 ∨ 2 * r.T < r.Y - 2 * r.T + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact262 {r : Register} (b0 : Yes r (-1) false 1 0) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact263 {r : Register} (b0 : Yes r (-1) false 1 0) :
    1 < 2 * r.T - (r.Y + (r.d - r.n)) ∨ r.X - r.M + r.d + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact264 {r : Register} (b0 : Yes r (-1) false 1 0) :
    1 < r.T - (r.X - r.M + -r.n) ∨ r.Y + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact265 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -4 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact266 {r : Register} (b0 : Yes r (-1) false 1 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact267 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact268 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact269 {r : Register} (b0 : Frame r (-1) false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact270 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact271 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact272 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact273 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact274 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact275 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact276 {r : Register} (b0 : Frame r (-1) false 2) :
    1 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.Y - (-2 + 2 * r.T) + 2 * r.n < 1 ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1) + (-r.d + -r.n) + r.T := by
  normalize_fact gap b0 1 0 1 0

private theorem fact277 {r : Register} (b0 : Frame r (-1) false 2) :
    0 < r.Y - 2 * r.T + 2 * r.n ∨ r.Y - 2 * r.T + 2 * r.n < 0 ∨ r.X - (r.M + -1) + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (r.M + -1) + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 (-1)

private theorem fact278 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y - 2 * r.T + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact279 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y - 2 * r.T + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M + -1 - r.X) := by
  normalize_fact b0 5

private theorem fact280 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y - 2 * r.T + 2 * r.n < 1 ∨ r.T < r.n + r.d + (r.M + -1 - r.X) := by
  normalize_fact b0 6

private theorem fact281 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact282 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.M < 1 + r.X ∨ 2 * r.T ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact283 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact284 {r : Register} (b0 : Yes r (-1) false 2 1) :
    0 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact285 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact286 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact287 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact288 {r : Register} (b0 : No r (-1) false 2 1) :
    2 * r.T ≤ 4 + (r.Y - 2 * r.T + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact289 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact290 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact291 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X - (r.M + -1) < 1 ∨ 2 * r.T < 2 * r.T - r.Y := by
  normalize_fact b0 6

private theorem fact292 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y + (r.d - r.n) < 2 * r.T ∨ r.X - r.M + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact293 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact294 {r : Register} (b0 : No r (-1) false 2 3) :
    r.T ≤ 4 + (r.X - (r.M + -1) + -r.n) := by
  normalize_fact b0 0

private theorem fact295 {r : Register} (b0 : No r (-1) false 2 3) :
    r.T - (r.X - (r.M + -1) + -r.n) < 1 ∨ 2 * r.T < r.Y - 2 * r.T + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact296 {r : Register} (b0 : Yes r (-1) false 2 0) :
    1 < 2 * r.T - (r.Y + (r.d - r.n)) ∨ r.X - r.M + r.d + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact297 {r : Register} (b0 : Yes r (-1) false 2 0) :
    1 < r.T - (r.X - r.M + -r.n) ∨ r.Y + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact298 {r : Register} (b0 : Yes r (-1) false 2 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact299 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact300 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact301 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact302 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact303 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact304 {r : Register} (b0 : Frame r (-1) true 0) :
    1 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.X - (r.T + r.T + -1) + r.d + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1) + r.d + r.T := by
  normalize_fact gap b0 1 0 1 0

private theorem fact305 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact306 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y - 2 * r.T + (r.d - r.n) < -1 ∨ r.d < r.M + -1 - r.X + r.T := by
  normalize_fact b0 4

private theorem fact307 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.d < r.M + -1 - r.X := by
  normalize_fact b0 5

private theorem fact308 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact309 {r : Register} (b0 : Yes r (-1) true 0 0) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact310 {r : Register} (b0 : Yes r (-1) true 0 0) :
    -4 < r.X - r.M + (r.d + -r.n) ∨ 4 * (2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 1

private theorem fact311 {r : Register} (b0 : Yes r (-1) true 0 0) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ 3 * (2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact312 {r : Register} (b0 : Yes r (-1) true 0 0) :
    -2 < r.X - r.M + (r.d + -r.n) ∨ 2 * (2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact313 {r : Register} (b0 : Yes r (-1) true 0 1) :
    0 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact314 {r : Register} (b0 : Yes r (-1) true 0 1) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact315 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact316 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact317 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact318 {r : Register} (b0 : No r (-1) true 0 1) :
    2 * r.T ≤ 4 + (r.Y - 2 * r.T) := by
  normalize_fact b0 0

private theorem fact319 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X - (r.M + -1) + (r.d + -r.n) < 0 ∨ 2 * r.d < 2 * r.T - r.Y := by
  normalize_fact b0 5

private theorem fact320 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y < 1 + 2 * r.T ∨ r.X - r.M + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact321 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact322 {r : Register} (b0 : No r (-1) true 0 3) :
    r.T ≤ 4 + (r.X - (r.M + -1) + r.n) := by
  normalize_fact b0 0

private theorem fact323 {r : Register} (b0 : No r (-1) true 0 3) :
    r.T < r.X - (r.M + -1) + r.n ∨ 0 < r.Y - 2 * r.T + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact324 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact325 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact326 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact327 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y ≤ r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact328 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact329 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact330 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact331 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact332 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact333 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact334 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact335 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact336 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact337 {r : Register} (b0 : Frame r (-1) true 1) :
    1 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.X - (r.T + r.T + -1) + r.d + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1) + r.d + r.T := by
  normalize_fact gap b0 1 0 1 0

private theorem fact338 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y - 2 * r.T + (r.d - r.n) < -1 ∨ r.d < r.M + -1 - r.X + r.T := by
  normalize_fact b0 4

private theorem fact339 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.d < r.M + -1 - r.X := by
  normalize_fact b0 5

private theorem fact340 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact341 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y < 1 + 2 * r.T ∨ r.X - r.M + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact342 {r : Register} (b0 : Yes r (-1) true 1 0) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact343 {r : Register} (b0 : Yes r (-1) true 1 0) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ 3 * (2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact344 {r : Register} (b0 : Yes r (-1) true 1 0) :
    -2 < r.X - r.M + (r.d + -r.n) ∨ 2 * (2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact345 {r : Register} (b0 : Yes r (-1) true 1 1) :
    0 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact346 {r : Register} (b0 : Yes r (-1) true 1 1) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact347 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact348 {r : Register} (b0 : No r (-1) true 1 1) :
    2 * r.T ≤ 4 + (r.Y - 2 * r.T) := by
  normalize_fact b0 0

private theorem fact349 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X - (r.M + -1) + (r.d + -r.n) < 0 ∨ 2 * r.d < 2 * r.T - r.Y := by
  normalize_fact b0 5

private theorem fact350 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact351 {r : Register} (b0 : No r (-1) true 1 3) :
    r.T ≤ 4 + (r.X - (r.M + -1) + r.n) := by
  normalize_fact b0 0

private theorem fact352 {r : Register} (b0 : No r (-1) true 1 3) :
    r.T < r.X - (r.M + -1) + r.n ∨ 0 < r.Y - 2 * r.T + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact353 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact354 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact355 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact356 {r : Register} (b0 : Yes r (-1) true 1 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact357 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact358 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact359 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact360 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact361 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact362 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact363 {r : Register} (b0 : Frame r (-1) true 2) :
    1 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.X - (r.T + r.T + -1) + r.d + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1) + r.d + r.T := by
  normalize_fact gap b0 1 0 1 0

private theorem fact364 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y - 2 * r.T + (r.d - r.n) < -1 ∨ r.d < r.M + -1 - r.X + r.T := by
  normalize_fact b0 4

private theorem fact365 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.d < r.M + -1 - r.X := by
  normalize_fact b0 5

private theorem fact366 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y < 1 + 2 * r.T ∨ r.X - r.M + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact367 {r : Register} (b0 : Yes r (-1) true 2 0) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact368 {r : Register} (b0 : Yes r (-1) true 2 0) :
    -1 < r.X - r.M + r.n ∨ 2 * r.T + (r.n + r.d) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact369 {r : Register} (b0 : Yes r (-1) true 2 1) :
    0 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact370 {r : Register} (b0 : Yes r (-1) true 2 1) :
    0 ≤ r.X - (r.T + r.T + -1) + r.n := by
  normalize_fact b0 2 0

private theorem fact371 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact372 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact373 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact374 {r : Register} (b0 : No r (-1) true 2 1) :
    2 * r.T ≤ 4 + (r.Y - 2 * r.T) := by
  normalize_fact b0 0

private theorem fact375 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact376 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X - (r.M + -1) + r.n < 1 ∨ 2 * r.T < r.n + r.d + (2 * r.T - r.Y) := by
  normalize_fact b0 6

private theorem fact377 {r : Register} (b0 : Frame r (-1) true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact378 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact379 {r : Register} (b0 : No r (-1) true 2 3) :
    r.T ≤ 4 + (r.X - (r.M + -1) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact380 {r : Register} (b0 : No r (-1) true 2 3) :
    r.T - (r.X - (r.M + -1) + (r.d + -r.n)) < 1 ∨ 2 * r.T < r.Y - 2 * r.T + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact381 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact382 {r : Register} (b0 : Yes r (-1) true 2 0) :
    1 < r.T - (r.X - r.M + (r.d + -r.n)) ∨ r.Y + 2 * r.d + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact383 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact384 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact385 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact386 {r : Register} (b0 : Yes r (-1) true 2 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact387 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem directEvenLowFirst0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h; have f9 := fact9 h
  have f10 := fact10 h; have f11 := fact11 h; have f12 := fact12 n; have f13 := fact13 n
  have f14 := fact14 n; have f15 := fact15 q; have f16 := fact16 q; have f17 := fact17 q
  have f18 := fact18 q; have f19 := fact19 q; have f20 := fact20 q; have f21 := fact21 p
  have f22 := fact22 p; have f23 := fact23 p; have f24 := fact24 p; have f25 := fact25 p
  have f26 := fact26 p; have f27 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact8 h
  have f5 := fact28 n; have f6 := fact29 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact8 h; have f6 := fact30 n; have f7 := fact31 n; have f8 := fact15 q
  have f9 := fact32 q; have f10 := fact33 q; have f11 := fact16 q; have f12 := fact34 q
  have f13 := fact17 q; have f14 := fact21 p; have f15 := fact26 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 3) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact8 h; have f7 := fact9 h; have f8 := fact35 n
  have f9 := fact15 q; have f10 := fact16 q; have f11 := fact17 q; have f12 := fact20 q
  have f13 := fact21 p; have f14 := fact22 p; have f15 := fact23 p; have f16 := fact24 p
  have f17 := fact25 p; have f18 := fact26 p; have f19 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond0 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 2) (n : No r 1 false 0 0) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h; have f4 := fact8 h
  have f5 := fact12 n; have f6 := fact36 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact8 h
  have f5 := fact28 n; have f6 := fact29 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond2 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 2) (n : No r 1 false 0 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact6 h; have f4 := fact8 h
  have f5 := fact30 n; have f6 := fact37 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 2) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h; have f4 := fact8 h
  have f5 := fact29 q; have f6 := fact36 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLow {r : Register} (h : Frame r 1 false 0) :
    Cover (fun i => (shape .afterTwo r 1 i).contains r false 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directEvenLowFirst0 h q p n
    · exact directEvenLowFirst1 h q n
    · exact directEvenLowFirst2 h q p n
    · exact directEvenLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directEvenLowSecond0 h p n
    · exact directEvenLowSecond1 h q n
    · exact directEvenLowSecond2 h p n
    · exact directEvenLowSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 1) (n : No r 1 false 1 0) : False := by
  have f0 := fact38 h; have f1 := fact39 h; have f2 := fact40 h; have f3 := fact41 h
  have f4 := fact42 h; have f5 := fact43 h; have f6 := fact44 h; have f7 := fact45 h
  have f8 := fact46 h; have f9 := fact47 h; have f10 := fact48 n; have f11 := fact49 n
  have f12 := fact50 q; have f13 := fact51 q; have f14 := fact52 q; have f15 := fact53 q
  have f16 := fact54 q; have f17 := fact55 q; have f18 := fact56 p; have f19 := fact57 p
  have f20 := fact58 p; have f21 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 1) : False := by
  have f0 := fact41 h; have f1 := fact42 h; have f2 := fact43 h; have f3 := fact44 h
  have f4 := fact45 h; have f5 := fact46 h; have f6 := fact60 n; have f7 := fact50 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 1) (n : No r 1 false 1 2) : False := by
  have f0 := fact38 h; have f1 := fact39 h; have f2 := fact41 h; have f3 := fact42 h
  have f4 := fact43 h; have f5 := fact44 h; have f6 := fact45 h; have f7 := fact46 h
  have f8 := fact61 n; have f9 := fact62 n; have f10 := fact63 q; have f11 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 1) (n : No r 1 false 1 3) : False := by
  have f0 := fact38 h; have f1 := fact39 h; have f2 := fact40 h; have f3 := fact41 h
  have f4 := fact42 h; have f5 := fact43 h; have f6 := fact44 h; have f7 := fact45 h
  have f8 := fact46 h; have f9 := fact64 n; have f10 := fact50 q; have f11 := fact51 q
  have f12 := fact52 q; have f13 := fact54 q; have f14 := fact55 q; have f15 := fact56 p
  have f16 := fact57 p; have f17 := fact58 p; have f18 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 2) : False := by
  have f0 := fact38 h; have f1 := fact41 h; have f2 := fact42 h; have f3 := fact45 h
  have f4 := fact46 h; have f5 := fact65 h; have f6 := fact50 q; have f7 := fact66 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 1) : False := by
  have f0 := fact41 h; have f1 := fact42 h; have f2 := fact43 h; have f3 := fact44 h
  have f4 := fact45 h; have f5 := fact46 h; have f6 := fact60 n; have f7 := fact50 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond2 {r : Register} (h : Frame r 1 false 1) (p : Yes r 1 false 1 2) (n : No r 1 false 1 2) : False := by
  have f0 := fact38 h; have f1 := fact41 h; have f2 := fact42 h; have f3 := fact43 h
  have f4 := fact45 h; have f5 := fact46 h; have f6 := fact61 n; have f7 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 2) : False := by
  have f0 := fact38 h; have f1 := fact41 h; have f2 := fact42 h; have f3 := fact45 h
  have f4 := fact46 h; have f5 := fact65 h; have f6 := fact50 q; have f7 := fact66 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddle {r : Register} (h : Frame r 1 false 1) :
    Cover (fun i => (shape .afterTwo r 1 i).contains r false 1) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directEvenMiddleFirst0 h q p n
    · exact directEvenMiddleFirst1 h q n
    · exact directEvenMiddleFirst2 h q p n
    · exact directEvenMiddleFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directEvenMiddleSecond0 h q p
    · exact directEvenMiddleSecond1 h q n
    · exact directEvenMiddleSecond2 h p n
    · exact directEvenMiddleSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 1) (n : No r 1 false 2 0) : False := by
  have f0 := fact68 h; have f1 := fact69 h; have f2 := fact70 h; have f3 := fact71 h
  have f4 := fact72 h; have f5 := fact73 h; have f6 := fact74 n; have f7 := fact75 n
  have f8 := fact76 n; have f9 := fact77 q; have f10 := fact78 q; have f11 := fact79 q
  have f12 := fact80 p; have f13 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 1) : False := by
  have f0 := fact68 h; have f1 := fact82 h; have f2 := fact69 h; have f3 := fact71 h
  have f4 := fact83 h; have f5 := fact84 n; have f6 := fact78 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 1) (n : No r 1 false 2 2) : False := by
  have f0 := fact85 h; have f1 := fact68 h; have f2 := fact82 h; have f3 := fact69 h
  have f4 := fact71 h; have f5 := fact83 h; have f6 := fact86 n; have f7 := fact87 n
  have f8 := fact88 q; have f9 := fact89 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 1) (n : No r 1 false 2 3) : False := by
  have f0 := fact85 h; have f1 := fact68 h; have f2 := fact82 h; have f3 := fact69 h
  have f4 := fact70 h; have f5 := fact71 h; have f6 := fact83 h; have f7 := fact72 h
  have f8 := fact90 n; have f9 := fact91 q; have f10 := fact92 q; have f11 := fact93 q
  have f12 := fact94 q; have f13 := fact79 q; have f14 := fact95 p; have f15 := fact80 p
  have f16 := fact89 p; have f17 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond0 {r : Register} (h : Frame r 1 false 2) (p : Yes r 1 false 2 2) (n : No r 1 false 2 0) : False := by
  have f0 := fact68 h; have f1 := fact82 h; have f2 := fact71 h; have f3 := fact83 h
  have f4 := fact96 h; have f5 := fact74 n; have f6 := fact97 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) (n : No r 1 false 2 1) : False := by
  have f0 := fact68 h; have f1 := fact71 h; have f2 := fact96 h; have f3 := fact84 n
  have f4 := fact78 q; have f5 := fact97 p; have f6 := fact98 p; have f7 := fact99 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) (n : No r 1 false 2 2) : False := by
  have f0 := fact68 h; have f1 := fact71 h; have f2 := fact96 h; have f3 := fact100 h
  have f4 := fact86 n; have f5 := fact78 q; have f6 := fact97 p; have f7 := fact98 p
  have f8 := fact99 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) : False := by
  have f0 := fact68 h; have f1 := fact82 h; have f2 := fact71 h; have f3 := fact83 h
  have f4 := fact96 h; have f5 := fact78 q; have f6 := fact97 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHigh {r : Register} (h : Frame r 1 false 2) :
    Cover (fun i => (shape .afterTwo r 1 i).contains r false 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directEvenHighFirst0 h q p n
    · exact directEvenHighFirst1 h q n
    · exact directEvenHighFirst2 h q p n
    · exact directEvenHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directEvenHighSecond0 h p n
    · exact directEvenHighSecond1 h q p n
    · exact directEvenHighSecond2 h q p n
    · exact directEvenHighSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 0) : False := by
  have f0 := fact101 h; have f1 := fact102 h; have f2 := fact103 h; have f3 := fact104 h
  have f4 := fact105 h; have f5 := fact106 h; have f6 := fact107 h; have f7 := fact108 h
  have f8 := fact109 n; have f9 := fact110 n; have f10 := fact111 n; have f11 := fact112 q
  have f12 := fact113 q; have f13 := fact114 q; have f14 := fact115 p; have f15 := fact116 p
  have f16 := fact117 p; have f17 := fact118 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 1) : False := by
  have f0 := fact101 h; have f1 := fact102 h; have f2 := fact103 h; have f3 := fact119 h
  have f4 := fact106 h; have f5 := fact120 n; have f6 := fact121 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 2) : False := by
  have f0 := fact122 h; have f1 := fact102 h; have f2 := fact123 h; have f3 := fact103 h
  have f4 := fact124 h; have f5 := fact104 h; have f6 := fact125 h; have f7 := fact119 h
  have f8 := fact105 h; have f9 := fact106 h; have f10 := fact126 n; have f11 := fact127 n
  have f12 := fact128 q; have f13 := fact112 q; have f14 := fact113 q; have f15 := fact115 p
  have f16 := fact116 p; have f17 := fact118 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 3) : False := by
  have f0 := fact129 h; have f1 := fact102 h; have f2 := fact103 h; have f3 := fact124 h
  have f4 := fact105 h; have f5 := fact106 h; have f6 := fact130 n; have f7 := fact131 n
  have f8 := fact132 q; have f9 := fact113 q; have f10 := fact133 q; have f11 := fact134 p
  have f12 := fact116 p; have f13 := fact117 p; have f14 := fact118 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond0 {r : Register} (h : Frame r 1 true 0) (p : Yes r 1 true 0 2) (n : No r 1 true 0 0) : False := by
  have f0 := fact101 h; have f1 := fact103 h; have f2 := fact119 h; have f3 := fact105 h
  have f4 := fact106 h; have f5 := fact109 n; have f6 := fact135 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 1) : False := by
  have f0 := fact101 h; have f1 := fact102 h; have f2 := fact103 h; have f3 := fact119 h
  have f4 := fact106 h; have f5 := fact120 n; have f6 := fact121 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond2 {r : Register} (h : Frame r 1 true 0) (p : Yes r 1 true 0 2) (n : No r 1 true 0 2) : False := by
  have f0 := fact101 h; have f1 := fact102 h; have f2 := fact103 h; have f3 := fact119 h
  have f4 := fact106 h; have f5 := fact126 n; have f6 := fact136 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 2) : False := by
  have f0 := fact101 h; have f1 := fact103 h; have f2 := fact119 h; have f3 := fact105 h
  have f4 := fact106 h; have f5 := fact121 q; have f6 := fact135 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLow {r : Register} (h : Frame r 1 true 0) :
    Cover (fun i => (shape .afterTwo r 1 i).contains r true 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directOddLowFirst0 h q p n
    · exact directOddLowFirst1 h q n
    · exact directOddLowFirst2 h q p n
    · exact directOddLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directOddLowSecond0 h p n
    · exact directOddLowSecond1 h q n
    · exact directOddLowSecond2 h p n
    · exact directOddLowSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 1) (n : No r 1 true 1 0) : False := by
  have f0 := fact137 h; have f1 := fact138 h; have f2 := fact139 h; have f3 := fact140 h
  have f4 := fact141 h; have f5 := fact142 h; have f6 := fact143 h; have f7 := fact144 h
  have f8 := fact145 h; have f9 := fact146 h; have f10 := fact147 h; have f11 := fact148 n
  have f12 := fact149 n; have f13 := fact150 n; have f14 := fact151 q; have f15 := fact152 q
  have f16 := fact153 q; have f17 := fact154 q; have f18 := fact155 q; have f19 := fact156 p
  have f20 := fact157 p; have f21 := fact158 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 1) : False := by
  have f0 := fact139 h; have f1 := fact140 h; have f2 := fact141 h; have f3 := fact142 h
  have f4 := fact143 h; have f5 := fact144 h; have f6 := fact159 n; have f7 := fact151 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 1) (n : No r 1 true 1 2) : False := by
  have f0 := fact137 h; have f1 := fact138 h; have f2 := fact139 h; have f3 := fact140 h
  have f4 := fact141 h; have f5 := fact142 h; have f6 := fact143 h; have f7 := fact144 h
  have f8 := fact145 h; have f9 := fact160 n; have f10 := fact161 n; have f11 := fact162 q
  have f12 := fact152 q; have f13 := fact163 q; have f14 := fact156 p; have f15 := fact157 p
  have f16 := fact158 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 1) (n : No r 1 true 1 3) : False := by
  have f0 := fact137 h; have f1 := fact139 h; have f2 := fact140 h; have f3 := fact141 h
  have f4 := fact143 h; have f5 := fact144 h; have f6 := fact145 h; have f7 := fact164 n
  have f8 := fact151 q; have f9 := fact155 q; have f10 := fact157 p; have f11 := fact165 p
  have f12 := fact158 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 2) : False := by
  have f0 := fact137 h; have f1 := fact139 h; have f2 := fact140 h; have f3 := fact143 h
  have f4 := fact144 h; have f5 := fact145 h; have f6 := fact151 q; have f7 := fact166 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 1) : False := by
  have f0 := fact139 h; have f1 := fact140 h; have f2 := fact141 h; have f3 := fact142 h
  have f4 := fact143 h; have f5 := fact144 h; have f6 := fact159 n; have f7 := fact151 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond2 {r : Register} (h : Frame r 1 true 1) (p : Yes r 1 true 1 2) (n : No r 1 true 1 2) : False := by
  have f0 := fact137 h; have f1 := fact139 h; have f2 := fact140 h; have f3 := fact141 h
  have f4 := fact143 h; have f5 := fact144 h; have f6 := fact160 n; have f7 := fact167 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 2) : False := by
  have f0 := fact137 h; have f1 := fact139 h; have f2 := fact140 h; have f3 := fact143 h
  have f4 := fact144 h; have f5 := fact145 h; have f6 := fact151 q; have f7 := fact166 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddle {r : Register} (h : Frame r 1 true 1) :
    Cover (fun i => (shape .afterTwo r 1 i).contains r true 1) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directOddMiddleFirst0 h q p n
    · exact directOddMiddleFirst1 h q n
    · exact directOddMiddleFirst2 h q p n
    · exact directOddMiddleFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directOddMiddleSecond0 h q p
    · exact directOddMiddleSecond1 h q n
    · exact directOddMiddleSecond2 h p n
    · exact directOddMiddleSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 1) (n : No r 1 true 2 0) : False := by
  have f0 := fact168 h; have f1 := fact169 h; have f2 := fact170 h; have f3 := fact171 h
  have f4 := fact172 h; have f5 := fact173 h; have f6 := fact174 h; have f7 := fact175 n
  have f8 := fact176 n; have f9 := fact177 n; have f10 := fact178 q; have f11 := fact179 q
  have f12 := fact180 p; have f13 := fact181 p; have f14 := fact182 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 1) : False := by
  have f0 := fact169 h; have f1 := fact183 h; have f2 := fact170 h; have f3 := fact171 h
  have f4 := fact184 h; have f5 := fact185 n; have f6 := fact186 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 1) (n : No r 1 true 2 2) : False := by
  have f0 := fact169 h; have f1 := fact183 h; have f2 := fact170 h; have f3 := fact171 h
  have f4 := fact184 h; have f5 := fact172 h; have f6 := fact187 n; have f7 := fact188 n
  have f8 := fact189 q; have f9 := fact178 q; have f10 := fact180 p; have f11 := fact181 p
  have f12 := fact182 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 1) (n : No r 1 true 2 3) : False := by
  have f0 := fact169 h; have f1 := fact170 h; have f2 := fact190 h; have f3 := fact171 h
  have f4 := fact172 h; have f5 := fact191 h; have f6 := fact192 n; have f7 := fact193 q
  have f8 := fact178 q; have f9 := fact179 q; have f10 := fact194 q; have f11 := fact195 q
  have f12 := fact180 p; have f13 := fact181 p; have f14 := fact182 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond0 {r : Register} (h : Frame r 1 true 2) (p : Yes r 1 true 2 2) (n : No r 1 true 2 0) : False := by
  have f0 := fact169 h; have f1 := fact183 h; have f2 := fact171 h; have f3 := fact184 h
  have f4 := fact172 h; have f5 := fact175 n; have f6 := fact196 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 1) : False := by
  have f0 := fact169 h; have f1 := fact183 h; have f2 := fact170 h; have f3 := fact171 h
  have f4 := fact184 h; have f5 := fact185 n; have f6 := fact186 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond2 {r : Register} (h : Frame r 1 true 2) (p : Yes r 1 true 2 2) (n : No r 1 true 2 2) : False := by
  have f0 := fact169 h; have f1 := fact183 h; have f2 := fact170 h; have f3 := fact171 h
  have f4 := fact184 h; have f5 := fact187 n; have f6 := fact197 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 2) : False := by
  have f0 := fact169 h; have f1 := fact183 h; have f2 := fact171 h; have f3 := fact184 h
  have f4 := fact172 h; have f5 := fact186 q; have f6 := fact196 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHigh {r : Register} (h : Frame r 1 true 2) :
    Cover (fun i => (shape .afterTwo r 1 i).contains r true 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directOddHighFirst0 h q p n
    · exact directOddHighFirst1 h q n
    · exact directOddHighFirst2 h q p n
    · exact directOddHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directOddHighSecond0 h p n
    · exact directOddHighSecond1 h q n
    · exact directOddHighSecond2 h p n
    · exact directOddHighSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 0) : False := by
  have f0 := fact198 h; have f1 := fact199 h; have f2 := fact200 h; have f3 := fact201 h
  have f4 := fact202 h; have f5 := fact203 h; have f6 := fact204 h; have f7 := fact205 h
  have f8 := fact206 h; have f9 := fact207 h; have f10 := fact208 n; have f11 := fact209 n
  have f12 := fact210 n; have f13 := fact211 q; have f14 := fact212 q; have f15 := fact213 q
  have f16 := fact214 p; have f17 := fact215 p; have f18 := fact216 p; have f19 := fact217 p
  have f20 := fact218 p; have f21 := fact219 p; have f22 := fact220 p; have f23 := fact221 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 1) : False := by
  have f0 := fact199 h; have f1 := fact200 h; have f2 := fact202 h; have f3 := fact204 h
  have f4 := fact206 h; have f5 := fact222 n; have f6 := fact223 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 2) : False := by
  have f0 := fact224 h; have f1 := fact199 h; have f2 := fact200 h; have f3 := fact202 h
  have f4 := fact225 h; have f5 := fact204 h; have f6 := fact206 h; have f7 := fact226 h
  have f8 := fact227 n; have f9 := fact228 n; have f10 := fact211 q; have f11 := fact212 q
  have f12 := fact213 q; have f13 := fact216 p; have f14 := fact217 p; have f15 := fact218 p
  have f16 := fact220 p; have f17 := fact221 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 3) : False := by
  have f0 := fact199 h; have f1 := fact200 h; have f2 := fact202 h; have f3 := fact229 h
  have f4 := fact204 h; have f5 := fact205 h; have f6 := fact206 h; have f7 := fact230 n
  have f8 := fact231 n; have f9 := fact232 q; have f10 := fact233 q; have f11 := fact214 p
  have f12 := fact215 p; have f13 := fact218 p; have f14 := fact234 p; have f15 := fact219 p
  have f16 := fact220 p; have f17 := fact221 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond0 {r : Register} (h : Frame r (-1) false 0) (p : Yes r (-1) false 0 2) (n : No r (-1) false 0 0) : False := by
  have f0 := fact199 h; have f1 := fact202 h; have f2 := fact204 h; have f3 := fact205 h
  have f4 := fact206 h; have f5 := fact208 n; have f6 := fact235 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 1) : False := by
  have f0 := fact199 h; have f1 := fact200 h; have f2 := fact202 h; have f3 := fact204 h
  have f4 := fact206 h; have f5 := fact222 n; have f6 := fact223 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 2) : False := by
  have f0 := fact199 h; have f1 := fact202 h; have f2 := fact204 h; have f3 := fact205 h
  have f4 := fact206 h; have f5 := fact223 q; have f6 := fact235 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond3 {r : Register} (h : Frame r (-1) false 0) (p : Yes r (-1) false 0 2) (n : No r (-1) false 0 3) : False := by
  have f0 := fact199 h; have f1 := fact200 h; have f2 := fact202 h; have f3 := fact204 h
  have f4 := fact206 h; have f5 := fact230 n; have f6 := fact236 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLow {r : Register} (h : Frame r (-1) false 0) :
    Cover (fun i => (shape .afterTwo r (-1) i).contains r false 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseEvenLowFirst0 h q p n
    · exact reverseEvenLowFirst1 h q n
    · exact reverseEvenLowFirst2 h q p n
    · exact reverseEvenLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseEvenLowSecond0 h p n
    · exact reverseEvenLowSecond1 h q n
    · exact reverseEvenLowSecond2 h q p
    · exact reverseEvenLowSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 0) : False := by
  have f0 := fact237 h; have f1 := fact238 h; have f2 := fact239 h; have f3 := fact240 h
  have f4 := fact241 h; have f5 := fact242 h; have f6 := fact243 h; have f7 := fact244 h
  have f8 := fact245 h; have f9 := fact246 h; have f10 := fact247 h; have f11 := fact248 n
  have f12 := fact249 n; have f13 := fact250 q; have f14 := fact251 q; have f15 := fact252 q
  have f16 := fact253 p; have f17 := fact254 p; have f18 := fact255 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 1) : False := by
  have f0 := fact239 h; have f1 := fact240 h; have f2 := fact241 h; have f3 := fact242 h
  have f4 := fact243 h; have f5 := fact244 h; have f6 := fact256 n; have f7 := fact257 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 2) : False := by
  have f0 := fact237 h; have f1 := fact239 h; have f2 := fact240 h; have f3 := fact241 h
  have f4 := fact242 h; have f5 := fact243 h; have f6 := fact244 h; have f7 := fact245 h
  have f8 := fact258 n; have f9 := fact250 q; have f10 := fact251 q; have f11 := fact252 q
  have f12 := fact253 p; have f13 := fact254 p; have f14 := fact255 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 3) : False := by
  have f0 := fact237 h; have f1 := fact259 h; have f2 := fact239 h; have f3 := fact240 h
  have f4 := fact241 h; have f5 := fact242 h; have f6 := fact243 h; have f7 := fact244 h
  have f8 := fact245 h; have f9 := fact260 n; have f10 := fact261 n; have f11 := fact262 q
  have f12 := fact263 q; have f13 := fact251 q; have f14 := fact264 q; have f15 := fact265 p
  have f16 := fact253 p; have f17 := fact254 p; have f18 := fact255 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 2) : False := by
  have f0 := fact237 h; have f1 := fact239 h; have f2 := fact240 h; have f3 := fact243 h
  have f4 := fact244 h; have f5 := fact245 h; have f6 := fact257 q; have f7 := fact266 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 1) : False := by
  have f0 := fact239 h; have f1 := fact240 h; have f2 := fact241 h; have f3 := fact242 h
  have f4 := fact243 h; have f5 := fact244 h; have f6 := fact256 n; have f7 := fact257 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 2) : False := by
  have f0 := fact237 h; have f1 := fact239 h; have f2 := fact240 h; have f3 := fact243 h
  have f4 := fact244 h; have f5 := fact245 h; have f6 := fact257 q; have f7 := fact266 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond3 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 2) (n : No r (-1) false 1 3) : False := by
  have f0 := fact237 h; have f1 := fact239 h; have f2 := fact240 h; have f3 := fact241 h
  have f4 := fact243 h; have f5 := fact244 h; have f6 := fact260 n; have f7 := fact267 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddle {r : Register} (h : Frame r (-1) false 1) :
    Cover (fun i => (shape .afterTwo r (-1) i).contains r false 1) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseEvenMiddleFirst0 h q p n
    · exact reverseEvenMiddleFirst1 h q n
    · exact reverseEvenMiddleFirst2 h q p n
    · exact reverseEvenMiddleFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseEvenMiddleSecond0 h q p
    · exact reverseEvenMiddleSecond1 h q n
    · exact reverseEvenMiddleSecond2 h q p
    · exact reverseEvenMiddleSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 0) : False := by
  have f0 := fact268 h; have f1 := fact269 h; have f2 := fact270 h; have f3 := fact271 h
  have f4 := fact272 h; have f5 := fact273 h; have f6 := fact274 h; have f7 := fact275 h
  have f8 := fact276 h; have f9 := fact277 h; have f10 := fact278 n; have f11 := fact279 n
  have f12 := fact280 n; have f13 := fact281 q; have f14 := fact282 q; have f15 := fact283 p
  have f16 := fact284 p; have f17 := fact285 p; have f18 := fact286 p; have f19 := fact287 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 1) : False := by
  have f0 := fact268 h; have f1 := fact269 h; have f2 := fact270 h; have f3 := fact272 h
  have f4 := fact273 h; have f5 := fact288 n; have f6 := fact289 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 2) : False := by
  have f0 := fact290 h; have f1 := fact268 h; have f2 := fact269 h; have f3 := fact270 h
  have f4 := fact272 h; have f5 := fact273 h; have f6 := fact274 h; have f7 := fact291 n
  have f8 := fact292 q; have f9 := fact281 q; have f10 := fact282 q; have f11 := fact283 p
  have f12 := fact293 p; have f13 := fact284 p; have f14 := fact285 p; have f15 := fact286 p
  have f16 := fact287 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 3) : False := by
  have f0 := fact290 h; have f1 := fact268 h; have f2 := fact269 h; have f3 := fact270 h
  have f4 := fact271 h; have f5 := fact272 h; have f6 := fact273 h; have f7 := fact274 h
  have f8 := fact275 h; have f9 := fact294 n; have f10 := fact295 n; have f11 := fact292 q
  have f12 := fact296 q; have f13 := fact281 q; have f14 := fact297 q; have f15 := fact283 p
  have f16 := fact284 p; have f17 := fact286 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond0 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 2) (n : No r (-1) false 2 0) : False := by
  have f0 := fact268 h; have f1 := fact269 h; have f2 := fact272 h; have f3 := fact273 h
  have f4 := fact274 h; have f5 := fact278 n; have f6 := fact298 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 1) : False := by
  have f0 := fact268 h; have f1 := fact269 h; have f2 := fact270 h; have f3 := fact272 h
  have f4 := fact273 h; have f5 := fact288 n; have f6 := fact289 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 2) : False := by
  have f0 := fact268 h; have f1 := fact269 h; have f2 := fact272 h; have f3 := fact273 h
  have f4 := fact274 h; have f5 := fact289 q; have f6 := fact298 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond3 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 2) (n : No r (-1) false 2 3) : False := by
  have f0 := fact268 h; have f1 := fact269 h; have f2 := fact270 h; have f3 := fact272 h
  have f4 := fact273 h; have f5 := fact294 n; have f6 := fact299 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHigh {r : Register} (h : Frame r (-1) false 2) :
    Cover (fun i => (shape .afterTwo r (-1) i).contains r false 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseEvenHighFirst0 h q p n
    · exact reverseEvenHighFirst1 h q n
    · exact reverseEvenHighFirst2 h q p n
    · exact reverseEvenHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseEvenHighSecond0 h p n
    · exact reverseEvenHighSecond1 h q n
    · exact reverseEvenHighSecond2 h q p
    · exact reverseEvenHighSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 0) : False := by
  have f0 := fact300 h; have f1 := fact301 h; have f2 := fact302 h; have f3 := fact303 h
  have f4 := fact304 h; have f5 := fact305 n; have f6 := fact306 n; have f7 := fact307 n
  have f8 := fact308 q; have f9 := fact309 q; have f10 := fact310 q; have f11 := fact311 q
  have f12 := fact312 q; have f13 := fact313 p; have f14 := fact314 p; have f15 := fact315 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 1) : False := by
  have f0 := fact316 h; have f1 := fact300 h; have f2 := fact301 h; have f3 := fact317 h
  have f4 := fact303 h; have f5 := fact318 n; have f6 := fact308 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 2) : False := by
  have f0 := fact300 h; have f1 := fact301 h; have f2 := fact303 h; have f3 := fact319 n
  have f4 := fact320 q; have f5 := fact309 q; have f6 := fact310 q; have f7 := fact311 q
  have f8 := fact312 q; have f9 := fact313 p; have f10 := fact314 p; have f11 := fact315 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 3) : False := by
  have f0 := fact316 h; have f1 := fact300 h; have f2 := fact301 h; have f3 := fact317 h
  have f4 := fact321 h; have f5 := fact303 h; have f6 := fact322 n; have f7 := fact323 n
  have f8 := fact324 q; have f9 := fact325 p; have f10 := fact326 p; have f11 := fact327 p
  have f12 := fact314 p; have f13 := fact315 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond0 {r : Register} (h : Frame r (-1) true 0) (p : Yes r (-1) true 0 2) (n : No r (-1) true 0 0) : False := by
  have f0 := fact316 h; have f1 := fact301 h; have f2 := fact317 h; have f3 := fact321 h
  have f4 := fact303 h; have f5 := fact305 n; have f6 := fact328 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 1) : False := by
  have f0 := fact316 h; have f1 := fact300 h; have f2 := fact301 h; have f3 := fact317 h
  have f4 := fact303 h; have f5 := fact318 n; have f6 := fact308 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 2) : False := by
  have f0 := fact316 h; have f1 := fact301 h; have f2 := fact317 h; have f3 := fact321 h
  have f4 := fact303 h; have f5 := fact308 q; have f6 := fact328 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond3 {r : Register} (h : Frame r (-1) true 0) (p : Yes r (-1) true 0 2) (n : No r (-1) true 0 3) : False := by
  have f0 := fact316 h; have f1 := fact300 h; have f2 := fact301 h; have f3 := fact317 h
  have f4 := fact303 h; have f5 := fact322 n; have f6 := fact329 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLow {r : Register} (h : Frame r (-1) true 0) :
    Cover (fun i => (shape .afterTwo r (-1) i).contains r true 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseOddLowFirst0 h q p n
    · exact reverseOddLowFirst1 h q n
    · exact reverseOddLowFirst2 h q p n
    · exact reverseOddLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseOddLowSecond0 h p n
    · exact reverseOddLowSecond1 h q n
    · exact reverseOddLowSecond2 h q p
    · exact reverseOddLowSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 0) : False := by
  have f0 := fact330 h; have f1 := fact331 h; have f2 := fact332 h; have f3 := fact333 h
  have f4 := fact334 h; have f5 := fact335 h; have f6 := fact336 h; have f7 := fact337 h
  have f8 := fact338 n; have f9 := fact339 n; have f10 := fact340 q; have f11 := fact341 q
  have f12 := fact342 q; have f13 := fact343 q; have f14 := fact344 q; have f15 := fact345 p
  have f16 := fact346 p; have f17 := fact347 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 1) : False := by
  have f0 := fact331 h; have f1 := fact332 h; have f2 := fact333 h; have f3 := fact334 h
  have f4 := fact335 h; have f5 := fact336 h; have f6 := fact348 n; have f7 := fact340 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 2) : False := by
  have f0 := fact330 h; have f1 := fact331 h; have f2 := fact332 h; have f3 := fact333 h
  have f4 := fact334 h; have f5 := fact335 h; have f6 := fact336 h; have f7 := fact349 n
  have f8 := fact340 q; have f9 := fact341 q; have f10 := fact342 q; have f11 := fact343 q
  have f12 := fact344 q; have f13 := fact345 p; have f14 := fact346 p; have f15 := fact347 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 3) : False := by
  have f0 := fact350 h; have f1 := fact330 h; have f2 := fact331 h; have f3 := fact332 h
  have f4 := fact333 h; have f5 := fact335 h; have f6 := fact336 h; have f7 := fact351 n
  have f8 := fact352 n; have f9 := fact353 q; have f10 := fact345 p; have f11 := fact346 p
  have f12 := fact347 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond0 {r : Register} (h : Frame r (-1) true 1) (p : Yes r (-1) true 1 2) (n : No r (-1) true 1 0) : False := by
  have f0 := fact350 h; have f1 := fact331 h; have f2 := fact332 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact354 h; have f6 := fact355 n; have f7 := fact356 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 1) : False := by
  have f0 := fact331 h; have f1 := fact332 h; have f2 := fact333 h; have f3 := fact334 h
  have f4 := fact335 h; have f5 := fact336 h; have f6 := fact348 n; have f7 := fact340 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 2) : False := by
  have f0 := fact350 h; have f1 := fact331 h; have f2 := fact332 h; have f3 := fact334 h
  have f4 := fact335 h; have f5 := fact336 h; have f6 := fact354 h; have f7 := fact340 q
  have f8 := fact356 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond3 {r : Register} (h : Frame r (-1) true 1) (p : Yes r (-1) true 1 2) (n : No r (-1) true 1 3) : False := by
  have f0 := fact350 h; have f1 := fact331 h; have f2 := fact332 h; have f3 := fact333 h
  have f4 := fact335 h; have f5 := fact336 h; have f6 := fact351 n; have f7 := fact357 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddle {r : Register} (h : Frame r (-1) true 1) :
    Cover (fun i => (shape .afterTwo r (-1) i).contains r true 1) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseOddMiddleFirst0 h q p n
    · exact reverseOddMiddleFirst1 h q n
    · exact reverseOddMiddleFirst2 h q p n
    · exact reverseOddMiddleFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseOddMiddleSecond0 h p n
    · exact reverseOddMiddleSecond1 h q n
    · exact reverseOddMiddleSecond2 h q p
    · exact reverseOddMiddleSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 0) : False := by
  have f0 := fact358 h; have f1 := fact359 h; have f2 := fact360 h; have f3 := fact361 h
  have f4 := fact362 h; have f5 := fact363 h; have f6 := fact364 n; have f7 := fact365 n
  have f8 := fact366 q; have f9 := fact367 q; have f10 := fact368 q; have f11 := fact369 p
  have f12 := fact370 p; have f13 := fact371 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 1) : False := by
  have f0 := fact359 h; have f1 := fact372 h; have f2 := fact360 h; have f3 := fact362 h
  have f4 := fact373 h; have f5 := fact374 n; have f6 := fact375 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 2) : False := by
  have f0 := fact358 h; have f1 := fact359 h; have f2 := fact360 h; have f3 := fact361 h
  have f4 := fact362 h; have f5 := fact376 n; have f6 := fact366 q; have f7 := fact367 q
  have f8 := fact368 q; have f9 := fact369 p; have f10 := fact370 p; have f11 := fact371 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 3) : False := by
  have f0 := fact358 h; have f1 := fact359 h; have f2 := fact372 h; have f3 := fact360 h
  have f4 := fact377 h; have f5 := fact361 h; have f6 := fact362 h; have f7 := fact373 h
  have f8 := fact378 h; have f9 := fact379 n; have f10 := fact380 n; have f11 := fact381 q
  have f12 := fact367 q; have f13 := fact382 q; have f14 := fact383 p; have f15 := fact369 p
  have f16 := fact370 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond0 {r : Register} (h : Frame r (-1) true 2) (p : Yes r (-1) true 2 2) (n : No r (-1) true 2 0) : False := by
  have f0 := fact359 h; have f1 := fact372 h; have f2 := fact362 h; have f3 := fact373 h
  have f4 := fact384 h; have f5 := fact385 n; have f6 := fact386 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 1) : False := by
  have f0 := fact359 h; have f1 := fact372 h; have f2 := fact360 h; have f3 := fact362 h
  have f4 := fact373 h; have f5 := fact374 n; have f6 := fact375 q; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 2) : False := by
  have f0 := fact359 h; have f1 := fact372 h; have f2 := fact362 h; have f3 := fact373 h
  have f4 := fact384 h; have f5 := fact375 q; have f6 := fact386 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond3 {r : Register} (h : Frame r (-1) true 2) (p : Yes r (-1) true 2 2) (n : No r (-1) true 2 3) : False := by
  have f0 := fact359 h; have f1 := fact372 h; have f2 := fact360 h; have f3 := fact362 h
  have f4 := fact373 h; have f5 := fact379 n; have f6 := fact387 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHigh {r : Register} (h : Frame r (-1) true 2) :
    Cover (fun i => (shape .afterTwo r (-1) i).contains r true 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseOddHighFirst0 h q p n
    · exact reverseOddHighFirst1 h q n
    · exact reverseOddHighFirst2 h q p n
    · exact reverseOddHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseOddHighSecond0 h p n
    · exact reverseOddHighSecond1 h q n
    · exact reverseOddHighSecond2 h q p
    · exact reverseOddHighSecond3 h p n

/-- Whenever the lower standard copy meets the head, the site also belongs to the vertically
adjacent copy of the same grandparent inside the head. -/
theorem cover (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (h : Regular r false sec)
    (sign : e=1 ∨ e= -1) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 4, (shape .afterTwo r e i.val).lattice r e par sec) :
    Cover (fun i => (shape .afterTwo r e i).contains r par sec) := by
  have frame : Frame r e par sec := ⟨h,multiple,lattice⟩
  rcases sign with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow frame, directEvenMiddle frame, directEvenHigh frame, directOddLow frame, directOddMiddle frame, directOddHigh frame, reverseEvenLow frame, reverseEvenMiddle frame, reverseEvenHigh frame, reverseOddLow frame, reverseOddMiddle frame, reverseOddHigh frame]

end FLatticePaper.Tiles.AltParentLowerTests
