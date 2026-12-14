import FLatticePaper.Tiles.AltParentLowerFrame
import Mathlib.Tactic.ClearExcept

/-! The lower standard contact with the selected even grandparent. -/

namespace FLatticePaper.Tiles.AltParentLowerOneLowTests

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests AltParentLowerFrame Lean

private abbrev Yes (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape (.afterOne false) r e i).bounds r par sec j true
private abbrev No (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (j : Fin 4) :=
  (shape (.afterOne false) r e 3).bounds r par sec j false

private structure Frame (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r false sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 4, (shape (.afterOne false) r e i.val).lattice r e par sec

private abbrev gap {r : Register} {e : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r e par sec)
    (i j : Fin 4) (l t : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t 0


private theorem valid {r : Register} {e : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r e par sec)
    (sign : e=1 ∨ e= -1) (i j : Fin 4) : ((shape (.afterOne false) r e i.val).line r par sec j).valid := by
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
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact2 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact4 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact5 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y - (r.M - 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact6 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact7 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact8 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact9 {r : Register} (b0 : Frame r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact10 {r : Register} (b0 : Frame r 1 false 0) :
    r.M < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < r.M ∨ r.X + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X + (-r.d + -r.n) := by
  normalize_fact gap b0 0 1 0 0

private theorem fact11 {r : Register} (b0 : Frame r 1 false 0) :
    r.M - r.T < r.X ∨ r.X < r.M - r.T ∨ r.M + r.Y ≤ r.M - 1 ∨ r.M ≤ r.Y + 1 := by
  normalize_fact gap b0 1 2 0 (-1)

private theorem fact12 {r : Register} (b0 : Frame r 1 false 0) :
    2 * r.T < r.Y - (r.M - 1 - 2 * r.T) + 2 * r.n ∨ r.Y - (r.M - 1 - 2 * r.T) + 2 * r.n < 2 * r.T ∨ r.M + (r.X - (r.M - r.T - 1) + (-r.d + -r.n)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.T - 1) + (-r.d + -r.n) := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact13 {r : Register} (b0 : No r 1 false 0 1) :
    2 * r.T < r.Y - (r.M - 1 - 2 * r.T) + 2 * r.n ∨ r.X - (r.M - r.T - 1) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact14 {r : Register} (b0 : No r 1 false 0 1) :
    2 * r.T - (r.Y - (r.M - 1 - 2 * r.T) + 2 * r.n) < 1 ∨ r.T < 1 - (r.X - (r.M - r.T - 1) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact15 {r : Register} (b0 : Yes r 1 false 0 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact16 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact17 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact18 {r : Register} (b0 : Yes r 1 false 0 1) :
    -2 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.M - r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact19 {r : Register} (b0 : Yes r 1 false 0 1) :
    -1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.M ≤ r.d + (r.T - r.M) + r.X + r.T := by
  normalize_fact b0 0 4

private theorem fact20 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y - (r.M - 1) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact21 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact22 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X ≤ r.M - r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact23 {r : Register} (b0 : No r 1 false 0 2) :
    r.X - (r.M - r.T - 1) < 1 ∨ 2 * r.T < r.Y - (r.M - 1 - 2 * r.T) := by
  normalize_fact b0 6

private theorem fact24 {r : Register} (b0 : No r 1 false 0 3) :
    r.T - (r.X - (r.M - r.T - 1) + -r.n) < -1 ∨ r.Y - (r.M - 1 - 2 * r.T) + (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact25 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact26 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact27 {r : Register} (b0 : Yes r 1 false 0 2) :
    -4 ≤ r.Y - (r.M - 1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact28 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.M - r.T + -1 + r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact29 {r : Register} (b0 : Frame r 1 false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact30 {r : Register} (b0 : No r 1 false 0 2) :
    r.X ≤ 4 + (r.M - r.T - 1) := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : Frame r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact32 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact33 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact34 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact35 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact36 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact37 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y - (r.M - 1 - 2 * r.T) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact38 {r : Register} (b0 : Yes r 1 false 1 1) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact39 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact40 {r : Register} (b0 : Frame r 1 false 1) :
    r.M < r.Y + (r.d - r.n) ∨ r.Y + (r.d - r.n) < r.M ∨ r.X + r.d ≤ 0 ∨ r.M ≤ r.X + r.d := by
  normalize_fact gap b0 0 1 0 0

private theorem fact41 {r : Register} (b0 : No r 1 false 1 1) :
    2 * r.T - (r.Y - (r.M - 1 - 2 * r.T) + (r.d - r.n)) < -1 ∨ r.X - (r.M - r.T - 1) + r.d < r.T + 1 := by
  normalize_fact b0 4

private theorem fact42 {r : Register} (b0 : No r 1 false 1 1) :
    2 * r.T < r.Y - (r.M - 1 - 2 * r.T) + (r.d - r.n) ∨ r.X - (r.M - r.T - 1) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact43 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact44 {r : Register} (b0 : Yes r 1 false 1 1) :
    -2 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.M - r.T - r.X) ≤ -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact45 {r : Register} (b0 : Yes r 1 false 1 1) :
    -1 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.M - r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact46 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact47 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X ≤ r.M - r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact48 {r : Register} (b0 : No r 1 false 1 2) :
    r.X ≤ 4 + (r.M - r.T - 1) := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : No r 1 false 1 2) :
    r.X - (r.M - r.T - 1) < 1 ∨ 2 * r.T < r.Y - (r.M - 1 - 2 * r.T) := by
  normalize_fact b0 6

private theorem fact50 {r : Register} (b0 : Yes r 1 false 1 1) :
    0 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.M - r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact51 {r : Register} (b0 : No r 1 false 1 3) :
    r.T - (r.X - (r.M - r.T - 1) + -r.n) < -1 ∨ r.Y - (r.M - 1 - 2 * r.T) + (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact52 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact53 {r : Register} (b0 : Yes r 1 false 1 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact54 {r : Register} (b0 : Yes r 1 false 1 2) :
    -4 ≤ r.Y - (r.M - 1 + (r.M - 2 * r.T) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact55 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact56 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.M - r.T + -1 + r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact57 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact58 {r : Register} (b0 : Frame r 1 false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact59 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact60 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact61 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact62 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y - (r.M - 1 - 2 * r.T) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Yes r 1 false 2 1) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact64 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact65 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact66 {r : Register} (b0 : Frame r 1 false 2) :
    r.M < r.Y + (r.d - r.n) ∨ r.Y + (r.d - r.n) < r.M ∨ r.X + r.d ≤ 0 ∨ r.M ≤ r.X + r.d := by
  normalize_fact gap b0 0 1 0 0

private theorem fact67 {r : Register} (b0 : No r 1 false 2 1) :
    2 * r.T - (r.Y - (r.M - 1 - 2 * r.T) + (r.d - r.n)) < -1 ∨ r.X - (r.M - r.T - 1) + r.d < r.T + 1 := by
  normalize_fact b0 4

private theorem fact68 {r : Register} (b0 : No r 1 false 2 1) :
    2 * r.T < r.Y - (r.M - 1 - 2 * r.T) + (r.d - r.n) ∨ r.X - (r.M - r.T - 1) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact69 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact70 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact71 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X ≤ r.M - r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact72 {r : Register} (b0 : No r 1 false 2 2) :
    r.X - (r.M - r.T - 1) < 1 ∨ 2 * r.T < r.Y - (r.M - 1 - 2 * r.T) := by
  normalize_fact b0 6

private theorem fact73 {r : Register} (b0 : No r 1 false 2 3) :
    r.T - (r.X - (r.M - r.T - 1) + -r.n) < -1 ∨ r.Y - (r.M - 1 - 2 * r.T) + (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact74 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact75 {r : Register} (b0 : Yes r 1 false 2 1) :
    -2 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.M - r.T - r.X) ≤ -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact76 {r : Register} (b0 : Yes r 1 false 2 1) :
    -1 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.M - r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact77 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact78 {r : Register} (b0 : Yes r 1 false 2 2) :
    -4 ≤ r.Y - (r.M - 1 + (r.M - 2 * r.T) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact79 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.M - r.T + -1 + r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact80 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.M - r.T + r.n + (r.M - r.T + -1 + r.T) := by
  normalize_fact b0 3 0

private theorem fact81 {r : Register} (b0 : No r 1 false 2 2) :
    r.X ≤ 4 + (r.M - r.T - 1) := by
  normalize_fact b0 0

private theorem fact82 {r : Register} (b0 : Frame r 1 true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact83 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact84 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact85 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact86 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact87 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y - (r.M - 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact88 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact89 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact90 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact91 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact92 {r : Register} (b0 : Frame r 1 true 0) :
    r.M < r.Y ∨ r.Y < r.M ∨ r.X ≤ 0 ∨ r.M ≤ r.X := by
  normalize_fact gap b0 0 1 0 0

private theorem fact93 {r : Register} (b0 : Frame r 1 true 0) :
    0 < r.X - (r.M - r.T) + (r.d + -r.n) ∨ r.X - (r.M - r.T) + (r.d + -r.n) < 0 ∨ r.Y - (r.M - 1) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact gap b0 1 2 0 0

private theorem fact94 {r : Register} (b0 : Frame r 1 true 0) :
    2 * r.T < r.Y - (r.M - 1 - 2 * r.T) ∨ r.Y - (r.M - 1 - 2 * r.T) < 2 * r.T ∨ r.M + (r.X - (r.M - r.T - 1)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.T - 1) := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact95 {r : Register} (b0 : No r 1 true 0 1) :
    2 * r.T < r.Y - (r.M - 1 - 2 * r.T) ∨ r.X - (r.M - r.T - 1) < 1 := by
  normalize_fact b0 5

private theorem fact96 {r : Register} (b0 : No r 1 true 0 1) :
    2 * r.T - (r.Y - (r.M - 1 - 2 * r.T)) < 1 ∨ r.T < 1 - (r.X - (r.M - r.T - 1)) := by
  normalize_fact b0 6

private theorem fact97 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact98 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact99 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y ≤ r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact100 {r : Register} (b0 : Yes r 1 true 0 1) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact101 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M - r.T) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact102 {r : Register} (b0 : Frame r 1 true 0) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 0 ∨ r.X - (r.M - r.T) + r.d ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 1 0 0 0

private theorem fact103 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - (r.M - r.T - 1) + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact104 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact105 {r : Register} (b0 : Yes r 1 true 0 1) :
    -1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.M ≤ r.d + (r.T - r.M) + r.X + r.T := by
  normalize_fact b0 0 4

private theorem fact106 {r : Register} (b0 : Frame r 1 true 0) :
    r.M < r.X + r.n ∨ r.X + r.n < r.M ∨ r.Y + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 0 3 0 0

private theorem fact107 {r : Register} (b0 : No r 1 true 0 3) :
    r.T < r.X - (r.M - r.T - 1) + r.n ∨ r.Y - (r.M - 1 - 2 * r.T) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact108 {r : Register} (b0 : Yes r 1 true 0 2) :
    -4 ≤ r.Y - (r.M - 1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact109 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - (r.M - r.T + -1 + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact110 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - (r.M - r.T + -1 + r.T) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact111 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - (r.M - r.T - 1) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact112 {r : Register} (b0 : Frame r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact113 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact114 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact115 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact116 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact117 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact118 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y - (r.M - 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact119 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact120 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact121 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact122 {r : Register} (b0 : Frame r 1 true 1) :
    r.M < r.Y ∨ r.Y < r.M ∨ r.X ≤ 0 ∨ r.M ≤ r.X := by
  normalize_fact gap b0 0 1 0 0

private theorem fact123 {r : Register} (b0 : Frame r 1 true 1) :
    0 < r.X - (r.M - r.T) + (r.d + -r.n) ∨ r.X - (r.M - r.T) + (r.d + -r.n) < 0 ∨ r.Y - (r.M - 1) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact gap b0 1 2 0 0

private theorem fact124 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.T < r.Y - (r.M - 1 - 2 * r.T) ∨ r.Y - (r.M - 1 - 2 * r.T) < 2 * r.T ∨ r.M + (r.X - (r.M - r.T - 1)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.T - 1) := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact125 {r : Register} (b0 : No r 1 true 1 1) :
    2 * r.T < r.Y - (r.M - 1 - 2 * r.T) ∨ r.X - (r.M - r.T - 1) < 1 := by
  normalize_fact b0 5

private theorem fact126 {r : Register} (b0 : No r 1 true 1 1) :
    2 * r.T - (r.Y - (r.M - 1 - 2 * r.T)) < 1 ∨ r.T < 1 - (r.X - (r.M - r.T - 1)) := by
  normalize_fact b0 6

private theorem fact127 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact128 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact129 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact130 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact131 {r : Register} (b0 : Yes r 1 true 1 1) :
    -1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.M ≤ r.d + (r.T - r.M) + r.X + r.T := by
  normalize_fact b0 0 4

private theorem fact132 {r : Register} (b0 : Yes r 1 true 1 1) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact133 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - (r.M - r.T) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact134 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact135 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact136 {r : Register} (b0 : Frame r 1 true 1) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 0 ∨ r.X - (r.M - r.T) + r.d ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 1 0 0 0

private theorem fact137 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - (r.M - r.T - 1) + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact138 {r : Register} (b0 : Frame r 1 true 1) :
    r.M < r.X + r.n ∨ r.X + r.n < r.M ∨ r.Y + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 0 3 0 0

private theorem fact139 {r : Register} (b0 : No r 1 true 1 3) :
    r.T < r.X - (r.M - r.T - 1) + r.n ∨ r.Y - (r.M - 1 - 2 * r.T) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact140 {r : Register} (b0 : Yes r 1 true 1 2) :
    -4 ≤ r.Y - (r.M - 1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact141 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - (r.M - r.T - 1) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact142 {r : Register} (b0 : Yes r 1 true 1 2) :
    0 ≤ r.X - (r.M - r.T + -1 + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact143 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact144 {r : Register} (b0 : Frame r 1 true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact145 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact146 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact147 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact148 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y - (r.M - 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact149 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact150 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact151 {r : Register} (b0 : Frame r 1 true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact152 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact153 {r : Register} (b0 : Frame r 1 true 2) :
    r.M < r.Y ∨ r.Y < r.M ∨ r.X ≤ 0 ∨ r.M ≤ r.X := by
  normalize_fact gap b0 0 1 0 0

private theorem fact154 {r : Register} (b0 : Frame r 1 true 2) :
    0 < r.X - (r.M - r.T) + r.n ∨ r.X - (r.M - r.T) + r.n < 0 ∨ r.Y - (r.M - 1) + (-r.d - r.n) ≤ -r.M ∨ 0 ≤ r.Y - (r.M - 1) + (-r.d - r.n) := by
  normalize_fact gap b0 1 2 0 (-1)

private theorem fact155 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.T < r.Y - (r.M - 1 - 2 * r.T) ∨ r.Y - (r.M - 1 - 2 * r.T) < 2 * r.T ∨ r.M + (r.X - (r.M - r.T - 1)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.T - 1) := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact156 {r : Register} (b0 : No r 1 true 2 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1 - 2 * r.T)) := by
  normalize_fact b0 0

private theorem fact157 {r : Register} (b0 : No r 1 true 2 1) :
    2 * r.T < r.Y - (r.M - 1 - 2 * r.T) ∨ r.X - (r.M - r.T - 1) < 1 := by
  normalize_fact b0 5

private theorem fact158 {r : Register} (b0 : No r 1 true 2 1) :
    2 * r.T - (r.Y - (r.M - 1 - 2 * r.T)) < 1 ∨ r.T < 1 - (r.X - (r.M - r.T - 1)) := by
  normalize_fact b0 6

private theorem fact159 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact160 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact161 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact162 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X + (r.d + -r.n) ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact163 {r : Register} (b0 : Yes r 1 true 2 1) :
    -1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.M ≤ r.d + (r.T - r.M) + r.X + r.T := by
  normalize_fact b0 0 4

private theorem fact164 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y ≤ r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact165 {r : Register} (b0 : Yes r 1 true 2 1) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact166 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact167 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact168 {r : Register} (b0 : No r 1 true 2 2) :
    r.X - (r.M - r.T - 1) + r.n < 1 ∨ 2 * r.T < r.Y - (r.M - 1 - 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact169 {r : Register} (b0 : No r 1 true 2 3) :
    r.T - (r.X - (r.M - r.T - 1) + (r.d + -r.n)) < -1 ∨ r.Y - (r.M - 1 - 2 * r.T) + 2 * r.d < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact170 {r : Register} (b0 : Yes r 1 true 2 2) :
    -4 ≤ r.Y - (r.M - 1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact171 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - (r.M - r.T + -1 + r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact172 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact173 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact174 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact175 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact176 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact177 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact178 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact179 {r : Register} (b0 : Frame r (-1) false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact180 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact181 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact182 {r : Register} (b0 : Frame r (-1) false 0) :
    2 * r.T < r.Y - (r.M + 1 - 2 * r.T) + 2 * r.n ∨ r.Y - (r.M + 1 - 2 * r.T) + 2 * r.n < 2 * r.T ∨ r.X - (r.M - r.T + 1) + (-r.d + -r.n) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact183 {r : Register} (b0 : No r (-1) false 0 1) :
    2 * r.T < r.Y - (r.M + 1 - 2 * r.T) + 2 * r.n ∨ 0 < r.X - (r.M - r.T + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact184 {r : Register} (b0 : No r (-1) false 0 1) :
    2 * r.T - (r.Y - (r.M + 1 - 2 * r.T) + 2 * r.n) < 1 ∨ r.T < r.X - (r.M - r.T + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact185 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y - 1 + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact186 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.X ≤ r.M + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact187 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact188 {r : Register} (b0 : Yes r (-1) false 0 1) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact189 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact190 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact191 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact192 {r : Register} (b0 : Frame r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact193 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact194 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M - r.T < r.X ∨ r.X < r.M - r.T ∨ r.Y ≤ 1 ∨ r.M ≤ r.Y - 1 := by
  normalize_fact gap b0 0 2 0 0

private theorem fact195 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X < r.M - r.T + 1 ∨ r.Y < r.M + 1 - 2 * r.T := by
  normalize_fact b0 5

private theorem fact196 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact197 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M - r.T + r.n < r.X - r.T ∨ r.X - r.T < r.M - r.T + r.n ∨ r.Y - (r.M + -1) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y - (r.M + -1) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 1 3 0 0

private theorem fact198 {r : Register} (b0 : No r (-1) false 0 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T + 1) + -r.n) := by
  normalize_fact b0 0

private theorem fact199 {r : Register} (b0 : No r (-1) false 0 3) :
    r.T - (r.X - (r.M - r.T + 1) + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M + 1 - 2 * r.T) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact200 {r : Register} (b0 : Yes r (-1) false 0 1) :
    1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ r.M - r.T := by
  normalize_fact b0 0 6

private theorem fact201 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact202 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact203 {r : Register} (b0 : Yes r (-1) false 0 2) :
    -4 ≤ r.Y - (r.M + -1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact204 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact205 {r : Register} (b0 : Frame r (-1) false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact206 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact207 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact208 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact209 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact210 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact211 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact212 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y - (r.M + 1 - 2 * r.T) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact213 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -4 ≤ r.Y - (r.M + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact214 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact215 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact216 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact217 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M - r.T < r.X ∨ r.X < r.M - r.T ∨ r.Y ≤ 1 ∨ r.M ≤ r.Y - 1 := by
  normalize_fact gap b0 0 2 0 0

private theorem fact218 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M - r.T + r.n < r.X - r.T ∨ r.X - r.T < r.M - r.T + r.n ∨ r.Y - (r.M + -1) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y - (r.M + -1) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 1 3 0 0

private theorem fact219 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.T < 1 + (r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n)) ∨ r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n) - 2 * r.T < -1 ∨ r.X - (r.M - r.T + 1) + r.d + 1 ≤ r.T ∨ r.M ≤ r.X - (r.M - r.T + 1) + r.d + 1 - r.T := by
  normalize_fact gap b0 3 1 (-1) 0

private theorem fact220 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.T < r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n) ∨ r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n) < 2 * r.T ∨ r.X - (r.M - r.T + 1) + r.d + 1 ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T + 1) + r.d + 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact221 {r : Register} (b0 : No r (-1) false 1 1) :
    2 * r.T - (r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n)) < 1 ∨ r.T < r.X - (r.M - r.T + 1) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact222 {r : Register} (b0 : No r (-1) false 1 1) :
    2 * r.T - (r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n)) < 2 ∨ 2 * r.T < r.X - (r.M - r.T + 1) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact223 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact224 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact225 {r : Register} (b0 : Yes r (-1) false 1 1) :
    0 < r.Y - (r.M + -1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact226 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact227 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact228 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X < r.M - r.T + 1 ∨ r.Y < r.M + 1 - 2 * r.T := by
  normalize_fact b0 5

private theorem fact229 {r : Register} (b0 : Yes r (-1) false 1 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact230 {r : Register} (b0 : No r (-1) false 1 3) :
    r.T - (r.X - (r.M - r.T + 1) + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M + 1 - 2 * r.T) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact231 {r : Register} (b0 : Yes r (-1) false 1 2) :
    -4 ≤ r.Y - (r.M + -1 + (r.M - 2 * r.T) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact232 {r : Register} (b0 : No r (-1) false 1 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T + 1) + -r.n) := by
  normalize_fact b0 0

private theorem fact233 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact234 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact235 {r : Register} (b0 : Frame r (-1) false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact236 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact237 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact238 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact239 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y - (r.M + 1 - 2 * r.T) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact240 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 ≤ r.Y - (r.M + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact241 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact242 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact243 {r : Register} (b0 : Frame r (-1) false 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact244 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact245 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact246 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M - r.T < r.X ∨ r.X < r.M - r.T ∨ r.Y ≤ 1 ∨ r.M ≤ r.Y - 1 := by
  normalize_fact gap b0 0 2 0 0

private theorem fact247 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M - r.T + r.n < r.X - r.T ∨ r.X - r.T < r.M - r.T + r.n ∨ r.Y - (r.M + -1) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y - (r.M + -1) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 1 3 0 0

private theorem fact248 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.T < 1 + (r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n)) ∨ r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n) - 2 * r.T < -1 ∨ r.X - (r.M - r.T + 1) + r.d + 1 ≤ r.T ∨ r.M ≤ r.X - (r.M - r.T + 1) + r.d + 1 - r.T := by
  normalize_fact gap b0 3 1 (-1) 0

private theorem fact249 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.T < r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n) ∨ r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n) < 2 * r.T ∨ r.X - (r.M - r.T + 1) + r.d + 1 ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T + 1) + r.d + 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact250 {r : Register} (b0 : No r (-1) false 2 1) :
    2 * r.T - (r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n)) < 1 ∨ r.T < r.X - (r.M - r.T + 1) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact251 {r : Register} (b0 : No r (-1) false 2 1) :
    2 * r.T - (r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n)) < 2 ∨ 2 * r.T < r.X - (r.M - r.T + 1) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact252 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact253 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact254 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact255 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact256 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X < r.M - r.T + 1 ∨ r.Y < r.M + 1 - 2 * r.T := by
  normalize_fact b0 5

private theorem fact257 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 < r.Y - (r.M + -1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact258 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact259 {r : Register} (b0 : No r (-1) false 2 3) :
    r.T - (r.X - (r.M - r.T + 1) + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M + 1 - 2 * r.T) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact260 {r : Register} (b0 : Yes r (-1) false 2 1) :
    0 < r.Y - (r.M + -1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact261 {r : Register} (b0 : Yes r (-1) false 2 2) :
    -4 ≤ r.Y - (r.M + -1 + (r.M - 2 * r.T) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact262 {r : Register} (b0 : Yes r (-1) false 2 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact263 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact264 {r : Register} (b0 : No r (-1) false 2 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T + 1) + -r.n) := by
  normalize_fact b0 0

private theorem fact265 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact266 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact267 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact268 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact269 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact270 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact271 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact272 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact273 {r : Register} (b0 : Frame r (-1) true 0) :
    2 * r.T < r.Y - (r.M + 1 - 2 * r.T) ∨ r.Y - (r.M + 1 - 2 * r.T) < 2 * r.T ∨ r.X - (r.M - r.T + 1) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T + 1) + 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact274 {r : Register} (b0 : No r (-1) true 0 1) :
    2 * r.T < r.Y - (r.M + 1 - 2 * r.T) ∨ 0 < r.X - (r.M - r.T + 1) + 1 := by
  normalize_fact b0 5

private theorem fact275 {r : Register} (b0 : No r (-1) true 0 1) :
    2 * r.T - (r.Y - (r.M + 1 - 2 * r.T)) < 1 ∨ r.T < r.X - (r.M - r.T + 1) + 1 := by
  normalize_fact b0 6

private theorem fact276 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact277 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.X - (r.M - r.T) + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact278 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact279 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X - (r.M - r.T + 1) + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M + 1 - 2 * r.T - r.Y + 2 * r.T := by
  normalize_fact b0 4

private theorem fact280 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact281 {r : Register} (b0 : Yes r (-1) true 0 1) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact282 {r : Register} (b0 : Yes r (-1) true 0 1) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact283 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact284 {r : Register} (b0 : No r (-1) true 0 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T + 1) + r.n) := by
  normalize_fact b0 0

private theorem fact285 {r : Register} (b0 : No r (-1) true 0 3) :
    r.T - (r.X - (r.M - r.T + 1) + r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + 1 - 2 * r.T) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact286 {r : Register} (b0 : Yes r (-1) true 0 1) :
    1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ r.M - r.T := by
  normalize_fact b0 0 6

private theorem fact287 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact288 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 ≤ r.Y - (r.M + -1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact289 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact290 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact291 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact292 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact293 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact294 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact295 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact296 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact297 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact298 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact299 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact300 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.T < r.Y - (r.M + 1 - 2 * r.T) ∨ r.Y - (r.M + 1 - 2 * r.T) < 2 * r.T ∨ r.X - (r.M - r.T + 1) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T + 1) + 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact301 {r : Register} (b0 : No r (-1) true 1 1) :
    2 * r.T < r.Y - (r.M + 1 - 2 * r.T) ∨ 0 < r.X - (r.M - r.T + 1) + 1 := by
  normalize_fact b0 5

private theorem fact302 {r : Register} (b0 : No r (-1) true 1 1) :
    2 * r.T - (r.Y - (r.M + 1 - 2 * r.T)) < 1 ∨ r.T < r.X - (r.M - r.T + 1) + 1 := by
  normalize_fact b0 6

private theorem fact303 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact304 {r : Register} (b0 : Yes r (-1) true 1 1) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact305 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact306 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact307 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X - (r.M - r.T + 1) + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M + 1 - 2 * r.T - r.Y + 2 * r.T := by
  normalize_fact b0 4

private theorem fact308 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact309 {r : Register} (b0 : Yes r (-1) true 1 1) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact310 {r : Register} (b0 : No r (-1) true 1 3) :
    r.T - (r.X - (r.M - r.T + 1) + r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + 1 - 2 * r.T) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact311 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact312 {r : Register} (b0 : Yes r (-1) true 1 2) :
    -4 ≤ r.Y - (r.M + -1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact313 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact314 {r : Register} (b0 : No r (-1) true 1 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T + 1) + r.n) := by
  normalize_fact b0 0

private theorem fact315 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact316 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact317 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact318 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact319 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact320 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact321 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y - (r.M + 1 - 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact322 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact323 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact324 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.T < r.Y - (r.M + 1 - 2 * r.T) ∨ r.Y - (r.M + 1 - 2 * r.T) < 2 * r.T ∨ r.X - (r.M - r.T + 1) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T + 1) + 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact325 {r : Register} (b0 : No r (-1) true 2 1) :
    2 * r.T < r.Y - (r.M + 1 - 2 * r.T) ∨ 0 < r.X - (r.M - r.T + 1) + 1 := by
  normalize_fact b0 5

private theorem fact326 {r : Register} (b0 : No r (-1) true 2 1) :
    2 * r.T - (r.Y - (r.M + 1 - 2 * r.T)) < 1 ∨ r.T < r.X - (r.M - r.T + 1) + 1 := by
  normalize_fact b0 6

private theorem fact327 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact328 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact329 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact330 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact331 {r : Register} (b0 : Frame r (-1) true 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact332 {r : Register} (b0 : Frame r (-1) true 2) :
    0 < r.X - (r.M - r.T) + r.n ∨ r.X - (r.M - r.T) + r.n < 0 ∨ r.Y - 1 + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 + (-r.d - r.n) := by
  normalize_fact gap b0 0 2 0 0

private theorem fact333 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X - (r.M - r.T + 1) + r.n < 0 ∨ 0 < r.n + r.d + (r.M + 1 - 2 * r.T - r.Y) := by
  normalize_fact b0 5

private theorem fact334 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact335 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact336 {r : Register} (b0 : Yes r (-1) true 2 1) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact337 {r : Register} (b0 : Yes r (-1) true 2 1) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact338 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact339 {r : Register} (b0 : Frame r (-1) true 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact340 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M - r.T < r.X - r.T + (r.d + -r.n) ∨ r.X - r.T + (r.d + -r.n) < r.M - r.T ∨ r.Y - (r.M + -1) + 2 * r.d ≤ 1 ∨ r.M ≤ r.Y - (r.M + -1) + 2 * r.d - 1 := by
  normalize_fact gap b0 1 3 0 0

private theorem fact341 {r : Register} (b0 : No r (-1) true 2 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T + 1) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact342 {r : Register} (b0 : No r (-1) true 2 3) :
    r.T - (r.X - (r.M - r.T + 1) + (r.d + -r.n)) < 2 ∨ 2 * (2 * r.T) < r.Y - (r.M + 1 - 2 * r.T) + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem fact343 {r : Register} (b0 : Yes r (-1) true 2 1) :
    1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ r.M - r.T := by
  normalize_fact b0 0 6

private theorem fact344 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact345 {r : Register} (b0 : Yes r (-1) true 2 2) :
    -4 ≤ r.Y - (r.M + -1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact346 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem directEvenLowFirst0 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 1) : False := by
  have f0 := fact1 h; have f1 := fact7 h; have f2 := fact8 h; have f3 := fact9 h
  have f4 := fact10 h; have f5 := fact11 h; have f6 := fact12 h; have f7 := fact13 n
  have f8 := fact14 n; have f9 := fact15 q; have f10 := fact16 q; have f11 := fact17 q
  have f12 := fact18 p; have f13 := fact19 p; have f14 := fact20 p; have f15 := fact21 p
  have f16 := fact22 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 2) : False := by
  have f0 := fact7 h; have f1 := fact23 n; have f2 := fact16 q; have f3 := fact21 p
  clear * - f0 f1 f2 f3
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 3) : False := by
  have f0 := fact7 h; have f1 := fact8 h; have f2 := fact9 h; have f3 := fact24 n
  have f4 := fact15 q; have f5 := fact16 q; have f6 := fact17 q; have f7 := fact18 p
  have f8 := fact19 p; have f9 := fact21 p; have f10 := fact22 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 2) (n : No r 1 false 0 0) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact26 h; have f3 := fact8 h
  have f4 := fact5 n; have f5 := fact17 q; have f6 := fact27 p; have f7 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 2) : False := by
  have f0 := fact25 h; have f1 := fact29 h; have f2 := fact3 h; have f3 := fact8 h
  have f4 := fact4 h; have f5 := fact16 q; have f6 := fact17 q; have f7 := fact27 p
  have f8 := fact28 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 2) (n : No r 1 false 0 2) : False := by
  have f0 := fact25 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact30 n; have f5 := fact17 q; have f6 := fact28 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 2) : False := by
  have f0 := fact25 h; have f1 := fact29 h; have f2 := fact3 h; have f3 := fact8 h
  have f4 := fact4 h; have f5 := fact16 q; have f6 := fact17 q; have f7 := fact27 p
  have f8 := fact28 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenLow {r : Register} (h : Frame r 1 false 0) :
    Cover (fun i => (shape (.afterOne false) r 1 i).contains r false 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directEvenLowFirst0 h p n
    · exact directEvenLowFirst1 h q p n
    · exact directEvenLowFirst2 h q p n
    · exact directEvenLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directEvenLowSecond0 h q p n
    · exact directEvenLowSecond1 h q p
    · exact directEvenLowSecond2 h q p n
    · exact directEvenLowSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst0 {r : Register} (h : Frame r 1 false 1) (p : Yes r 1 false 1 1) (n : No r 1 false 1 0) : False := by
  have f0 := fact31 h; have f1 := fact32 h; have f2 := fact33 h; have f3 := fact34 h
  have f4 := fact35 h; have f5 := fact36 h; have f6 := fact37 n; have f7 := fact38 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 1) (n : No r 1 false 1 1) : False := by
  have f0 := fact39 h; have f1 := fact31 h; have f2 := fact32 h; have f3 := fact34 h
  have f4 := fact35 h; have f5 := fact36 h; have f6 := fact40 h; have f7 := fact41 n
  have f8 := fact42 n; have f9 := fact43 q; have f10 := fact44 p; have f11 := fact45 p
  have f12 := fact46 p; have f13 := fact47 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 1) (n : No r 1 false 1 2) : False := by
  have f0 := fact39 h; have f1 := fact31 h; have f2 := fact32 h; have f3 := fact35 h
  have f4 := fact36 h; have f5 := fact48 n; have f6 := fact49 n; have f7 := fact43 q
  have f8 := fact50 p; have f9 := fact46 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 1) (n : No r 1 false 1 3) : False := by
  have f0 := fact39 h; have f1 := fact31 h; have f2 := fact32 h; have f3 := fact34 h
  have f4 := fact35 h; have f5 := fact36 h; have f6 := fact51 n; have f7 := fact43 q
  have f8 := fact52 q; have f9 := fact44 p; have f10 := fact45 p; have f11 := fact46 p
  have f12 := fact47 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 2) (n : No r 1 false 1 0) : False := by
  have f0 := fact39 h; have f1 := fact31 h; have f2 := fact32 h; have f3 := fact33 h
  have f4 := fact35 h; have f5 := fact36 h; have f6 := fact37 n; have f7 := fact53 q
  have f8 := fact54 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 2) : False := by
  have f0 := fact31 h; have f1 := fact32 h; have f2 := fact34 h; have f3 := fact35 h
  have f4 := fact36 h; have f5 := fact55 h; have f6 := fact43 q; have f7 := fact54 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond2 {r : Register} (h : Frame r 1 false 1) (p : Yes r 1 false 1 2) (n : No r 1 false 1 2) : False := by
  have f0 := fact31 h; have f1 := fact32 h; have f2 := fact33 h; have f3 := fact34 h
  have f4 := fact35 h; have f5 := fact36 h; have f6 := fact48 n; have f7 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 2) : False := by
  have f0 := fact31 h; have f1 := fact32 h; have f2 := fact34 h; have f3 := fact35 h
  have f4 := fact36 h; have f5 := fact55 h; have f6 := fact43 q; have f7 := fact54 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddle {r : Register} (h : Frame r 1 false 1) :
    Cover (fun i => (shape (.afterOne false) r 1 i).contains r false 1) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directEvenMiddleFirst0 h p n
    · exact directEvenMiddleFirst1 h q p n
    · exact directEvenMiddleFirst2 h q p n
    · exact directEvenMiddleFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directEvenMiddleSecond0 h q p n
    · exact directEvenMiddleSecond1 h q p
    · exact directEvenMiddleSecond2 h p n
    · exact directEvenMiddleSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst0 {r : Register} (h : Frame r 1 false 2) (p : Yes r 1 false 2 1) (n : No r 1 false 2 0) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact60 h
  have f4 := fact61 h; have f5 := fact62 n; have f6 := fact63 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 1) (n : No r 1 false 2 1) : False := by
  have f0 := fact64 h; have f1 := fact65 h; have f2 := fact66 h; have f3 := fact67 n
  have f4 := fact68 n; have f5 := fact69 q; have f6 := fact70 p; have f7 := fact71 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 1) (n : No r 1 false 2 2) : False := by
  have f0 := fact64 h; have f1 := fact72 n; have f2 := fact69 q; have f3 := fact70 p
  clear * - f0 f1 f2 f3
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 1) (n : No r 1 false 2 3) : False := by
  have f0 := fact64 h; have f1 := fact73 n; have f2 := fact69 q; have f3 := fact74 q
  have f4 := fact75 p; have f5 := fact76 p; have f6 := fact70 p; have f7 := fact71 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) (n : No r 1 false 2 0) : False := by
  have f0 := fact57 h; have f1 := fact60 h; have f2 := fact77 h; have f3 := fact62 n
  have f4 := fact69 q; have f5 := fact78 p; have f6 := fact79 p; have f7 := fact80 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) : False := by
  have f0 := fact57 h; have f1 := fact60 h; have f2 := fact77 h; have f3 := fact69 q
  have f4 := fact74 q; have f5 := fact78 p; have f6 := fact79 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) (n : No r 1 false 2 2) : False := by
  have f0 := fact57 h; have f1 := fact60 h; have f2 := fact77 h; have f3 := fact81 n
  have f4 := fact69 q; have f5 := fact78 p; have f6 := fact79 p; have f7 := fact80 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) : False := by
  have f0 := fact57 h; have f1 := fact60 h; have f2 := fact77 h; have f3 := fact69 q
  have f4 := fact74 q; have f5 := fact78 p; have f6 := fact79 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHigh {r : Register} (h : Frame r 1 false 2) :
    Cover (fun i => (shape (.afterOne false) r 1 i).contains r false 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directEvenHighFirst0 h p n
    · exact directEvenHighFirst1 h q p n
    · exact directEvenHighFirst2 h q p n
    · exact directEvenHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directEvenHighSecond0 h q p n
    · exact directEvenHighSecond1 h q p
    · exact directEvenHighSecond2 h q p n
    · exact directEvenHighSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst0 {r : Register} (h : Frame r 1 true 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 0) : False := by
  have f0 := fact82 h; have f1 := fact83 h; have f2 := fact84 h; have f3 := fact85 h
  have f4 := fact86 h; have f5 := fact87 n; have f6 := fact88 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 1) : False := by
  have f0 := fact89 h; have f1 := fact83 h; have f2 := fact84 h; have f3 := fact90 h
  have f4 := fact91 h; have f5 := fact86 h; have f6 := fact92 h; have f7 := fact93 h
  have f8 := fact94 h; have f9 := fact95 n; have f10 := fact96 n; have f11 := fact97 q
  have f12 := fact98 q; have f13 := fact99 p; have f14 := fact100 p; have f15 := fact101 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 2) : False := by
  have f0 := fact83 h; have f1 := fact84 h; have f2 := fact90 h; have f3 := fact91 h
  have f4 := fact86 h; have f5 := fact102 h; have f6 := fact93 h; have f7 := fact103 n
  have f8 := fact97 q; have f9 := fact104 q; have f10 := fact98 q; have f11 := fact105 p
  have f12 := fact100 p; have f13 := fact101 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 3) : False := by
  have f0 := fact83 h; have f1 := fact84 h; have f2 := fact90 h; have f3 := fact91 h
  have f4 := fact86 h; have f5 := fact106 h; have f6 := fact107 n; have f7 := fact97 q
  have f8 := fact98 q; have f9 := fact105 p; have f10 := fact100 p; have f11 := fact101 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 2) (n : No r 1 true 0 0) : False := by
  have f0 := fact83 h; have f1 := fact84 h; have f2 := fact86 h; have f3 := fact87 n
  have f4 := fact98 q; have f5 := fact108 p; have f6 := fact109 p; have f7 := fact110 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 2) : False := by
  have f0 := fact84 h; have f1 := fact91 h; have f2 := fact86 h; have f3 := fact97 q
  have f4 := fact98 q; have f5 := fact108 p; have f6 := fact109 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 2) (n : No r 1 true 0 2) : False := by
  have f0 := fact83 h; have f1 := fact84 h; have f2 := fact86 h; have f3 := fact111 n
  have f4 := fact98 q; have f5 := fact109 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 2) : False := by
  have f0 := fact84 h; have f1 := fact91 h; have f2 := fact86 h; have f3 := fact97 q
  have f4 := fact98 q; have f5 := fact108 p; have f6 := fact109 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLow {r : Register} (h : Frame r 1 true 0) :
    Cover (fun i => (shape (.afterOne false) r 1 i).contains r true 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directOddLowFirst0 h p n
    · exact directOddLowFirst1 h q p n
    · exact directOddLowFirst2 h q p n
    · exact directOddLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directOddLowSecond0 h q p n
    · exact directOddLowSecond1 h q p
    · exact directOddLowSecond2 h q p n
    · exact directOddLowSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst0 {r : Register} (h : Frame r 1 true 1) (p : Yes r 1 true 1 1) (n : No r 1 true 1 0) : False := by
  have f0 := fact112 h; have f1 := fact113 h; have f2 := fact114 h; have f3 := fact115 h
  have f4 := fact116 h; have f5 := fact117 h; have f6 := fact118 n; have f7 := fact119 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 1) (n : No r 1 true 1 1) : False := by
  have f0 := fact112 h; have f1 := fact113 h; have f2 := fact114 h; have f3 := fact115 h
  have f4 := fact116 h; have f5 := fact117 h; have f6 := fact120 h; have f7 := fact121 h
  have f8 := fact122 h; have f9 := fact123 h; have f10 := fact124 h; have f11 := fact125 n
  have f12 := fact126 n; have f13 := fact127 q; have f14 := fact128 q; have f15 := fact129 q
  have f16 := fact130 q; have f17 := fact131 p; have f18 := fact132 p; have f19 := fact133 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 1) (n : No r 1 true 1 2) : False := by
  have f0 := fact134 h; have f1 := fact135 h; have f2 := fact112 h; have f3 := fact113 h
  have f4 := fact114 h; have f5 := fact115 h; have f6 := fact116 h; have f7 := fact117 h
  have f8 := fact120 h; have f9 := fact121 h; have f10 := fact136 h; have f11 := fact123 h
  have f12 := fact137 n; have f13 := fact128 q; have f14 := fact129 q; have f15 := fact130 q
  have f16 := fact131 p; have f17 := fact132 p; have f18 := fact133 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 1) (n : No r 1 true 1 3) : False := by
  have f0 := fact135 h; have f1 := fact112 h; have f2 := fact113 h; have f3 := fact114 h
  have f4 := fact115 h; have f5 := fact116 h; have f6 := fact117 h; have f7 := fact120 h
  have f8 := fact121 h; have f9 := fact138 h; have f10 := fact139 n; have f11 := fact128 q
  have f12 := fact130 q; have f13 := fact131 p; have f14 := fact132 p; have f15 := fact133 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 2) (n : No r 1 true 1 0) : False := by
  have f0 := fact134 h; have f1 := fact112 h; have f2 := fact113 h; have f3 := fact114 h
  have f4 := fact116 h; have f5 := fact117 h; have f6 := fact118 n; have f7 := fact127 q
  have f8 := fact140 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 2) : False := by
  have f0 := fact112 h; have f1 := fact113 h; have f2 := fact115 h; have f3 := fact116 h
  have f4 := fact117 h; have f5 := fact120 h; have f6 := fact128 q; have f7 := fact140 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond2 {r : Register} (h : Frame r 1 true 1) (p : Yes r 1 true 1 2) (n : No r 1 true 1 2) : False := by
  have f0 := fact112 h; have f1 := fact113 h; have f2 := fact114 h; have f3 := fact115 h
  have f4 := fact116 h; have f5 := fact117 h; have f6 := fact141 n; have f7 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 2) : False := by
  have f0 := fact112 h; have f1 := fact113 h; have f2 := fact115 h; have f3 := fact116 h
  have f4 := fact117 h; have f5 := fact120 h; have f6 := fact128 q; have f7 := fact140 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddle {r : Register} (h : Frame r 1 true 1) :
    Cover (fun i => (shape (.afterOne false) r 1 i).contains r true 1) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directOddMiddleFirst0 h p n
    · exact directOddMiddleFirst1 h q p n
    · exact directOddMiddleFirst2 h q p n
    · exact directOddMiddleFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directOddMiddleSecond0 h q p n
    · exact directOddMiddleSecond1 h q p
    · exact directOddMiddleSecond2 h p n
    · exact directOddMiddleSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst0 {r : Register} (h : Frame r 1 true 2) (p : Yes r 1 true 2 1) (n : No r 1 true 2 0) : False := by
  have f0 := fact143 h; have f1 := fact144 h; have f2 := fact145 h; have f3 := fact146 h
  have f4 := fact147 h; have f5 := fact148 n; have f6 := fact149 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 1) (n : No r 1 true 2 1) : False := by
  have f0 := fact150 h; have f1 := fact151 h; have f2 := fact143 h; have f3 := fact144 h
  have f4 := fact145 h; have f5 := fact146 h; have f6 := fact147 h; have f7 := fact152 h
  have f8 := fact153 h; have f9 := fact154 h; have f10 := fact155 h; have f11 := fact156 n
  have f12 := fact157 n; have f13 := fact158 n; have f14 := fact159 q; have f15 := fact160 q
  have f16 := fact161 q; have f17 := fact162 q; have f18 := fact163 p; have f19 := fact164 p
  have f20 := fact165 p; have f21 := fact166 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 1) (n : No r 1 true 2 2) : False := by
  have f0 := fact143 h; have f1 := fact167 h; have f2 := fact146 h; have f3 := fact152 h
  have f4 := fact168 n; have f5 := fact160 q; have f6 := fact162 q; have f7 := fact163 p
  have f8 := fact165 p; have f9 := fact166 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 1) (n : No r 1 true 2 3) : False := by
  have f0 := fact143 h; have f1 := fact167 h; have f2 := fact146 h; have f3 := fact152 h
  have f4 := fact169 n; have f5 := fact160 q; have f6 := fact162 q; have f7 := fact163 p
  have f8 := fact166 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 2) : False := by
  have f0 := fact143 h; have f1 := fact146 h; have f2 := fact152 h; have f3 := fact160 q
  have f4 := fact162 q; have f5 := fact170 p; have f6 := fact171 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 2) : False := by
  have f0 := fact143 h; have f1 := fact146 h; have f2 := fact152 h; have f3 := fact160 q
  have f4 := fact162 q; have f5 := fact170 p; have f6 := fact171 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 2) : False := by
  have f0 := fact143 h; have f1 := fact146 h; have f2 := fact152 h; have f3 := fact160 q
  have f4 := fact162 q; have f5 := fact170 p; have f6 := fact171 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 2) : False := by
  have f0 := fact143 h; have f1 := fact146 h; have f2 := fact152 h; have f3 := fact160 q
  have f4 := fact162 q; have f5 := fact170 p; have f6 := fact171 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHigh {r : Register} (h : Frame r 1 true 2) :
    Cover (fun i => (shape (.afterOne false) r 1 i).contains r true 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directOddHighFirst0 h p n
    · exact directOddHighFirst1 h q p n
    · exact directOddHighFirst2 h q p n
    · exact directOddHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directOddHighSecond0 h q p
    · exact directOddHighSecond1 h q p
    · exact directOddHighSecond2 h q p
    · exact directOddHighSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst0 {r : Register} (h : Frame r (-1) false 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 0) : False := by
  have f0 := fact172 h; have f1 := fact173 h; have f2 := fact174 h; have f3 := fact175 h
  have f4 := fact176 h; have f5 := fact177 n; have f6 := fact178 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 1) : False := by
  have f0 := fact172 h; have f1 := fact179 h; have f2 := fact174 h; have f3 := fact180 h
  have f4 := fact181 h; have f5 := fact176 h; have f6 := fact182 h; have f7 := fact183 n
  have f8 := fact184 n; have f9 := fact185 q; have f10 := fact186 q; have f11 := fact187 p
  have f12 := fact188 p; have f13 := fact189 p; have f14 := fact190 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 2) : False := by
  have f0 := fact191 h; have f1 := fact173 h; have f2 := fact180 h; have f3 := fact192 h
  have f4 := fact193 h; have f5 := fact194 h; have f6 := fact195 n; have f7 := fact185 q
  have f8 := fact196 q; have f9 := fact187 p; have f10 := fact188 p; have f11 := fact189 p
  have f12 := fact190 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 3) : False := by
  have f0 := fact173 h; have f1 := fact179 h; have f2 := fact180 h; have f3 := fact181 h
  have f4 := fact192 h; have f5 := fact176 h; have f6 := fact193 h; have f7 := fact197 h
  have f8 := fact198 n; have f9 := fact199 n; have f10 := fact185 q; have f11 := fact196 q
  have f12 := fact200 p; have f13 := fact189 p; have f14 := fact190 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 2) (n : No r (-1) false 0 0) : False := by
  have f0 := fact201 h; have f1 := fact173 h; have f2 := fact181 h; have f3 := fact202 h
  have f4 := fact177 n; have f5 := fact196 q; have f6 := fact203 p; have f7 := fact204 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 2) : False := by
  have f0 := fact201 h; have f1 := fact205 h; have f2 := fact175 h; have f3 := fact202 h
  have f4 := fact176 h; have f5 := fact185 q; have f6 := fact196 q; have f7 := fact203 p
  have f8 := fact204 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 2) : False := by
  have f0 := fact201 h; have f1 := fact205 h; have f2 := fact175 h; have f3 := fact202 h
  have f4 := fact176 h; have f5 := fact185 q; have f6 := fact196 q; have f7 := fact203 p
  have f8 := fact204 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 2) (n : No r (-1) false 0 3) : False := by
  have f0 := fact201 h; have f1 := fact173 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact198 n; have f5 := fact196 q; have f6 := fact204 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLow {r : Register} (h : Frame r (-1) false 0) :
    Cover (fun i => (shape (.afterOne false) r (-1) i).contains r false 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseEvenLowFirst0 h p n
    · exact reverseEvenLowFirst1 h q p n
    · exact reverseEvenLowFirst2 h q p n
    · exact reverseEvenLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseEvenLowSecond0 h q p n
    · exact reverseEvenLowSecond1 h q p
    · exact reverseEvenLowSecond2 h q p
    · exact reverseEvenLowSecond3 h q p n

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst0 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 0) : False := by
  have f0 := fact206 h; have f1 := fact207 h; have f2 := fact208 h; have f3 := fact209 h
  have f4 := fact210 h; have f5 := fact211 h; have f6 := fact212 n; have f7 := fact213 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 1) : False := by
  have f0 := fact206 h; have f1 := fact208 h; have f2 := fact209 h; have f3 := fact214 h
  have f4 := fact211 h; have f5 := fact215 h; have f6 := fact216 h; have f7 := fact217 h
  have f8 := fact218 h; have f9 := fact219 h; have f10 := fact220 h; have f11 := fact221 n
  have f12 := fact222 n; have f13 := fact223 q; have f14 := fact224 q; have f15 := fact225 p
  have f16 := fact226 p; have f17 := fact227 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 2) : False := by
  have f0 := fact206 h; have f1 := fact208 h; have f2 := fact209 h; have f3 := fact211 h
  have f4 := fact215 h; have f5 := fact216 h; have f6 := fact217 h; have f7 := fact228 n
  have f8 := fact229 q; have f9 := fact223 q; have f10 := fact224 q; have f11 := fact225 p
  have f12 := fact226 p; have f13 := fact227 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 3) : False := by
  have f0 := fact206 h; have f1 := fact208 h; have f2 := fact209 h; have f3 := fact211 h
  have f4 := fact215 h; have f5 := fact216 h; have f6 := fact218 h; have f7 := fact230 n
  have f8 := fact223 q; have f9 := fact224 q; have f10 := fact225 p; have f11 := fact226 p
  have f12 := fact227 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 2) (n : No r (-1) false 1 0) : False := by
  have f0 := fact206 h; have f1 := fact207 h; have f2 := fact208 h; have f3 := fact209 h
  have f4 := fact210 h; have f5 := fact211 h; have f6 := fact212 n; have f7 := fact229 q
  have f8 := fact231 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 2) : False := by
  have f0 := fact207 h; have f1 := fact208 h; have f2 := fact214 h; have f3 := fact210 h
  have f4 := fact211 h; have f5 := fact215 h; have f6 := fact223 q; have f7 := fact231 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 2) : False := by
  have f0 := fact207 h; have f1 := fact208 h; have f2 := fact214 h; have f3 := fact210 h
  have f4 := fact211 h; have f5 := fact215 h; have f6 := fact223 q; have f7 := fact231 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond3 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 2) (n : No r (-1) false 1 3) : False := by
  have f0 := fact207 h; have f1 := fact208 h; have f2 := fact209 h; have f3 := fact214 h
  have f4 := fact210 h; have f5 := fact211 h; have f6 := fact232 n; have f7 := fact233 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddle {r : Register} (h : Frame r (-1) false 1) :
    Cover (fun i => (shape (.afterOne false) r (-1) i).contains r false 1) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseEvenMiddleFirst0 h p n
    · exact reverseEvenMiddleFirst1 h q p n
    · exact reverseEvenMiddleFirst2 h q p n
    · exact reverseEvenMiddleFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseEvenMiddleSecond0 h q p n
    · exact reverseEvenMiddleSecond1 h q p
    · exact reverseEvenMiddleSecond2 h q p
    · exact reverseEvenMiddleSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst0 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 0) : False := by
  have f0 := fact234 h; have f1 := fact235 h; have f2 := fact236 h; have f3 := fact237 h
  have f4 := fact238 h; have f5 := fact239 n; have f6 := fact240 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 1) : False := by
  have f0 := fact241 h; have f1 := fact234 h; have f2 := fact236 h; have f3 := fact242 h
  have f4 := fact237 h; have f5 := fact243 h; have f6 := fact244 h; have f7 := fact245 h
  have f8 := fact246 h; have f9 := fact247 h; have f10 := fact248 h; have f11 := fact249 h
  have f12 := fact250 n; have f13 := fact251 n; have f14 := fact252 q; have f15 := fact253 q
  have f16 := fact254 p; have f17 := fact255 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 2) : False := by
  have f0 := fact241 h; have f1 := fact234 h; have f2 := fact236 h; have f3 := fact237 h
  have f4 := fact244 h; have f5 := fact246 h; have f6 := fact256 n; have f7 := fact252 q
  have f8 := fact253 q; have f9 := fact240 p; have f10 := fact257 p; have f11 := fact258 p
  have f12 := fact254 p; have f13 := fact255 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 3) : False := by
  have f0 := fact241 h; have f1 := fact234 h; have f2 := fact236 h; have f3 := fact237 h
  have f4 := fact244 h; have f5 := fact247 h; have f6 := fact259 n; have f7 := fact252 q
  have f8 := fact253 q; have f9 := fact240 p; have f10 := fact260 p; have f11 := fact254 p
  have f12 := fact255 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 2) (n : No r (-1) false 2 0) : False := by
  have f0 := fact234 h; have f1 := fact237 h; have f2 := fact244 h; have f3 := fact239 n
  have f4 := fact252 q; have f5 := fact261 p; have f6 := fact262 p; have f7 := fact263 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 2) : False := by
  have f0 := fact234 h; have f1 := fact237 h; have f2 := fact244 h; have f3 := fact252 q
  have f4 := fact253 q; have f5 := fact261 p; have f6 := fact263 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 2) : False := by
  have f0 := fact234 h; have f1 := fact237 h; have f2 := fact244 h; have f3 := fact252 q
  have f4 := fact253 q; have f5 := fact261 p; have f6 := fact263 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 2) (n : No r (-1) false 2 3) : False := by
  have f0 := fact234 h; have f1 := fact237 h; have f2 := fact244 h; have f3 := fact264 n
  have f4 := fact252 q; have f5 := fact261 p; have f6 := fact262 p; have f7 := fact263 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenHigh {r : Register} (h : Frame r (-1) false 2) :
    Cover (fun i => (shape (.afterOne false) r (-1) i).contains r false 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseEvenHighFirst0 h p n
    · exact reverseEvenHighFirst1 h q p n
    · exact reverseEvenHighFirst2 h q p n
    · exact reverseEvenHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseEvenHighSecond0 h q p n
    · exact reverseEvenHighSecond1 h q p
    · exact reverseEvenHighSecond2 h q p
    · exact reverseEvenHighSecond3 h q p n

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst0 {r : Register} (h : Frame r (-1) true 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 0) : False := by
  have f0 := fact265 h; have f1 := fact266 h; have f2 := fact267 h; have f3 := fact268 h
  have f4 := fact269 h; have f5 := fact270 n; have f6 := fact271 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 1) : False := by
  have f0 := fact272 h; have f1 := fact273 h; have f2 := fact274 n; have f3 := fact275 n
  have f4 := fact276 q; have f5 := fact277 q; have f6 := fact278 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 2) : False := by
  have f0 := fact272 h; have f1 := fact279 n; have f2 := fact276 q; have f3 := fact280 q
  have f4 := fact281 p; have f5 := fact282 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 3) : False := by
  have f0 := fact283 h; have f1 := fact272 h; have f2 := fact268 h; have f3 := fact269 h
  have f4 := fact284 n; have f5 := fact285 n; have f6 := fact276 q; have f7 := fact286 p
  have f8 := fact278 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 2) (n : No r (-1) true 0 0) : False := by
  have f0 := fact266 h; have f1 := fact267 h; have f2 := fact269 h; have f3 := fact270 n
  have f4 := fact287 q; have f5 := fact280 q; have f6 := fact288 p; have f7 := fact289 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 2) : False := by
  have f0 := fact267 h; have f1 := fact290 h; have f2 := fact269 h; have f3 := fact276 q
  have f4 := fact280 q; have f5 := fact288 p; have f6 := fact289 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 2) : False := by
  have f0 := fact267 h; have f1 := fact290 h; have f2 := fact269 h; have f3 := fact276 q
  have f4 := fact280 q; have f5 := fact288 p; have f6 := fact289 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 2) (n : No r (-1) true 0 3) : False := by
  have f0 := fact266 h; have f1 := fact267 h; have f2 := fact269 h; have f3 := fact284 n
  have f4 := fact280 q; have f5 := fact289 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddLow {r : Register} (h : Frame r (-1) true 0) :
    Cover (fun i => (shape (.afterOne false) r (-1) i).contains r true 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseOddLowFirst0 h p n
    · exact reverseOddLowFirst1 h q p n
    · exact reverseOddLowFirst2 h q p n
    · exact reverseOddLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseOddLowSecond0 h q p n
    · exact reverseOddLowSecond1 h q p
    · exact reverseOddLowSecond2 h q p
    · exact reverseOddLowSecond3 h q p n

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst0 {r : Register} (h : Frame r (-1) true 1) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 0) : False := by
  have f0 := fact291 h; have f1 := fact292 h; have f2 := fact293 h; have f3 := fact294 h
  have f4 := fact295 h; have f5 := fact296 h; have f6 := fact297 n; have f7 := fact298 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 1) : False := by
  have f0 := fact292 h; have f1 := fact293 h; have f2 := fact299 h; have f3 := fact295 h
  have f4 := fact296 h; have f5 := fact300 h; have f6 := fact301 n; have f7 := fact302 n
  have f8 := fact303 q; have f9 := fact304 p; have f10 := fact305 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 2) : False := by
  have f0 := fact306 h; have f1 := fact292 h; have f2 := fact293 h; have f3 := fact295 h
  have f4 := fact296 h; have f5 := fact307 n; have f6 := fact308 q; have f7 := fact309 p
  have f8 := fact304 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 3) : False := by
  have f0 := fact306 h; have f1 := fact292 h; have f2 := fact293 h; have f3 := fact295 h
  have f4 := fact296 h; have f5 := fact310 n; have f6 := fact303 q; have f7 := fact305 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 2) (n : No r (-1) true 1 0) : False := by
  have f0 := fact291 h; have f1 := fact292 h; have f2 := fact293 h; have f3 := fact294 h
  have f4 := fact295 h; have f5 := fact296 h; have f6 := fact297 n; have f7 := fact311 q
  have f8 := fact312 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 2) : False := by
  have f0 := fact292 h; have f1 := fact293 h; have f2 := fact299 h; have f3 := fact295 h
  have f4 := fact296 h; have f5 := fact313 h; have f6 := fact303 q; have f7 := fact312 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 2) : False := by
  have f0 := fact292 h; have f1 := fact293 h; have f2 := fact299 h; have f3 := fact295 h
  have f4 := fact296 h; have f5 := fact313 h; have f6 := fact303 q; have f7 := fact312 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond3 {r : Register} (h : Frame r (-1) true 1) (p : Yes r (-1) true 1 2) (n : No r (-1) true 1 3) : False := by
  have f0 := fact292 h; have f1 := fact293 h; have f2 := fact294 h; have f3 := fact299 h
  have f4 := fact295 h; have f5 := fact296 h; have f6 := fact314 n; have f7 := fact315 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddle {r : Register} (h : Frame r (-1) true 1) :
    Cover (fun i => (shape (.afterOne false) r (-1) i).contains r true 1) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseOddMiddleFirst0 h p n
    · exact reverseOddMiddleFirst1 h q p n
    · exact reverseOddMiddleFirst2 h q p n
    · exact reverseOddMiddleFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseOddMiddleSecond0 h q p n
    · exact reverseOddMiddleSecond1 h q p
    · exact reverseOddMiddleSecond2 h q p
    · exact reverseOddMiddleSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst0 {r : Register} (h : Frame r (-1) true 2) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 0) : False := by
  have f0 := fact316 h; have f1 := fact317 h; have f2 := fact318 h; have f3 := fact319 h
  have f4 := fact320 h; have f5 := fact321 n; have f6 := fact322 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 1) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact325 n; have f3 := fact326 n
  have f4 := fact327 q; have f5 := fact328 q; have f6 := fact329 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 2) : False := by
  have f0 := fact323 h; have f1 := fact316 h; have f2 := fact318 h; have f3 := fact330 h
  have f4 := fact319 h; have f5 := fact331 h; have f6 := fact332 h; have f7 := fact333 n
  have f8 := fact334 q; have f9 := fact327 q; have f10 := fact335 q; have f11 := fact336 p
  have f12 := fact337 p; have f13 := fact329 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 3) : False := by
  have f0 := fact338 h; have f1 := fact316 h; have f2 := fact339 h; have f3 := fact317 h
  have f4 := fact318 h; have f5 := fact319 h; have f6 := fact331 h; have f7 := fact320 h
  have f8 := fact340 h; have f9 := fact341 n; have f10 := fact342 n; have f11 := fact327 q
  have f12 := fact335 q; have f13 := fact328 q; have f14 := fact343 p; have f15 := fact329 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 2) : False := by
  have f0 := fact316 h; have f1 := fact319 h; have f2 := fact344 h; have f3 := fact327 q
  have f4 := fact335 q; have f5 := fact345 p; have f6 := fact346 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 2) : False := by
  have f0 := fact316 h; have f1 := fact319 h; have f2 := fact344 h; have f3 := fact327 q
  have f4 := fact335 q; have f5 := fact345 p; have f6 := fact346 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 2) : False := by
  have f0 := fact316 h; have f1 := fact319 h; have f2 := fact344 h; have f3 := fact327 q
  have f4 := fact335 q; have f5 := fact345 p; have f6 := fact346 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 2) : False := by
  have f0 := fact316 h; have f1 := fact319 h; have f2 := fact344 h; have f3 := fact327 q
  have f4 := fact335 q; have f5 := fact345 p; have f6 := fact346 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHigh {r : Register} (h : Frame r (-1) true 2) :
    Cover (fun i => (shape (.afterOne false) r (-1) i).contains r true 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseOddHighFirst0 h p n
    · exact reverseOddHighFirst1 h q p n
    · exact reverseOddHighFirst2 h q p n
    · exact reverseOddHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseOddHighSecond0 h q p
    · exact reverseOddHighSecond1 h q p
    · exact reverseOddHighSecond2 h q p
    · exact reverseOddHighSecond3 h q p

/-- Whenever the lower standard copy meets the head, the site also belongs to the vertically
adjacent copy of the same grandparent inside the head. -/
theorem cover (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (h : Regular r false sec)
    (sign : e=1 ∨ e= -1) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 4, (shape (.afterOne false) r e i.val).lattice r e par sec) :
    Cover (fun i => (shape (.afterOne false) r e i).contains r par sec) := by
  have frame : Frame r e par sec := ⟨h,multiple,lattice⟩
  rcases sign with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow frame, directEvenMiddle frame, directEvenHigh frame, directOddLow frame, directOddMiddle frame, directOddHigh frame, reverseEvenLow frame, reverseEvenMiddle frame, reverseEvenHigh frame, reverseOddLow frame, reverseOddMiddle frame, reverseOddHigh frame]

end FLatticePaper.Tiles.AltParentLowerOneLowTests
