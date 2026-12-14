import FLatticePaper.Tiles.AltParentLowerFrame
import Mathlib.Tactic.ClearExcept

/-! The lower standard contact with the selected even grandparent. -/

namespace FLatticePaper.Tiles.AltParentLowerOneHighTests

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests AltParentLowerFrame Lean

private abbrev Yes (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape (.afterOne true) r e i).bounds r par sec j true
private abbrev No (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (j : Fin 4) :=
  (shape (.afterOne true) r e 3).bounds r par sec j false

private structure Frame (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r false sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 4, (shape (.afterOne true) r e i.val).lattice r e par sec

private abbrev gap {r : Register} {e : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r e par sec)
    (i j : Fin 4) (l t : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t 0


private theorem valid {r : Register} {e : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r e par sec)
    (sign : e=1 ∨ e= -1) (i j : Fin 4) : ((shape (.afterOne true) r e i.val).line r par sec j).valid := by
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
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact1 {r : Register} (b0 : Frame r 1 false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact2 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact4 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact5 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact6 {r : Register} (b0 : Frame r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact7 {r : Register} (b0 : Frame r 1 false 0) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 0 ∨ r.X - (r.M - r.T) + r.d ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 3 0 0 0

private theorem fact8 {r : Register} (b0 : Frame r 1 false 0) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.X - (r.M - r.T) + r.d ≤ r.T ∨ r.M ≤ r.X - (r.M - r.T) + r.d - r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact9 {r : Register} (b0 : Frame r 1 false 0) :
    r.T + r.n < r.X - (r.M - r.T) ∨ r.X - (r.M - r.T) < r.T + r.n ∨ r.Y - (r.M - 1) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y - (r.M - 1) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact10 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 6

private theorem fact11 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact12 {r : Register} (b0 : Yes r 1 false 0 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact13 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact14 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact15 {r : Register} (b0 : Yes r 1 false 0 1) :
    -2 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.M - r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact16 {r : Register} (b0 : Yes r 1 false 0 1) :
    -1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.M ≤ r.d + (r.T - r.M) + r.X + r.T := by
  normalize_fact b0 0 4

private theorem fact17 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y - (r.M - 1) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact18 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact19 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X ≤ r.M - r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact20 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact21 {r : Register} (b0 : Frame r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact22 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact23 {r : Register} (b0 : No r 1 false 0 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : No r 1 false 0 2) :
    r.X < r.M - r.T ∨ r.M - 1 < r.Y := by
  normalize_fact b0 5

private theorem fact25 {r : Register} (b0 : No r 1 false 0 3) :
    r.T + r.n < r.X - (r.M - r.T) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact26 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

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
    r.X ≤ 4 + (r.M - r.T) := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact32 {r : Register} (b0 : Frame r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact33 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact34 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact35 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact36 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact37 {r : Register} (b0 : Frame r 1 false 1) :
    0 < r.Y - (r.M - 1) + 2 * r.n ∨ r.Y - (r.M - 1) + 2 * r.n < 0 ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 0

private theorem fact38 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y - (r.M - 1) + 2 * r.n < 0 ∨ 0 < r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact39 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y - (r.M - 1) + 2 * r.n < 1 ∨ r.T < r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact40 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact41 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact42 {r : Register} (b0 : Yes r 1 false 1 1) :
    -2 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.M - r.T - r.X) ≤ -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact43 {r : Register} (b0 : Yes r 1 false 1 1) :
    -1 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.M - r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact44 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact45 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X ≤ r.M - r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact46 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact47 {r : Register} (b0 : No r 1 false 1 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact48 {r : Register} (b0 : No r 1 false 1 2) :
    r.X ≤ 4 + (r.M - r.T) := by
  normalize_fact b0 0

private theorem fact49 {r : Register} (b0 : No r 1 false 1 2) :
    r.X < r.M - r.T ∨ r.M - 1 < r.Y := by
  normalize_fact b0 5

private theorem fact50 {r : Register} (b0 : Yes r 1 false 1 1) :
    0 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.M - r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact51 {r : Register} (b0 : No r 1 false 1 3) :
    r.T + r.n < r.X - (r.M - r.T) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact52 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact53 {r : Register} (b0 : Yes r 1 false 1 2) :
    -4 ≤ r.Y - (r.M - 1 + (r.M - 2 * r.T) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact54 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.M - r.T + -1 + r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact55 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact56 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact57 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact58 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact59 {r : Register} (b0 : Frame r 1 false 2) :
    0 < r.Y - (r.M - 1) + 2 * r.n ∨ r.Y - (r.M - 1) + 2 * r.n < 0 ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 0

private theorem fact60 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y - (r.M - 1) + 2 * r.n < 0 ∨ 0 < r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact61 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y - (r.M - 1) + 2 * r.n < 1 ∨ r.T < r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact62 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact63 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact64 {r : Register} (b0 : Yes r 1 false 2 1) :
    -2 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.M - r.T - r.X) ≤ -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact65 {r : Register} (b0 : Yes r 1 false 2 1) :
    -1 < r.Y - (r.M - 1) + 2 * r.n ∨ r.n + r.d + (r.M - r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact66 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact67 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X ≤ r.M - r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact68 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact69 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact70 {r : Register} (b0 : No r 1 false 2 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact71 {r : Register} (b0 : Yes r 1 false 2 1) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact72 {r : Register} (b0 : No r 1 false 2 2) :
    r.X < r.M - r.T ∨ r.M - 1 < r.Y := by
  normalize_fact b0 5

private theorem fact73 {r : Register} (b0 : No r 1 false 2 3) :
    r.T + r.n < r.X - (r.M - r.T) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact74 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact75 {r : Register} (b0 : Yes r 1 false 2 2) :
    -4 ≤ r.Y - (r.M - 1 + (r.M - 2 * r.T) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact76 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.M - r.T + -1 + r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact77 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.M - r.T + r.n + (r.M - r.T + -1 + r.T) := by
  normalize_fact b0 3 0

private theorem fact78 {r : Register} (b0 : No r 1 false 2 2) :
    r.X ≤ 4 + (r.M - r.T) := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact80 {r : Register} (b0 : Frame r 1 true 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact81 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact82 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact83 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact84 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact85 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact86 {r : Register} (b0 : Frame r 1 true 0) :
    r.M < r.X + r.n ∨ r.X + r.n < r.M ∨ r.Y + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 0 3 0 0

private theorem fact87 {r : Register} (b0 : Frame r 1 true 0) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 0 ∨ r.X - (r.M - r.T) + r.d ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 3 0 0 0

private theorem fact88 {r : Register} (b0 : Frame r 1 true 0) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.X - (r.M - r.T) + r.d ≤ r.T ∨ r.M ≤ r.X - (r.M - r.T) + r.d - r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact89 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 6

private theorem fact90 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact91 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact92 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact93 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact94 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.M - r.T - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact95 {r : Register} (b0 : Yes r 1 true 0 1) :
    -1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.M ≤ r.d + (r.T - r.M) + r.X + r.T := by
  normalize_fact b0 0 4

private theorem fact96 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y ≤ r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact97 {r : Register} (b0 : Yes r 1 true 0 1) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact98 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M - r.T) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact99 {r : Register} (b0 : No r 1 true 0 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact100 {r : Register} (b0 : Frame r 1 true 0) :
    0 < r.X - (r.M - r.T) + (r.d + -r.n) ∨ r.X - (r.M - r.T) + (r.d + -r.n) < 0 ∨ r.Y - (r.M - 1) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact101 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) < 1 ∨ 2 * r.T < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact102 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact103 {r : Register} (b0 : No r 1 true 0 3) :
    r.T - (r.X - (r.M - r.T) + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y - (r.M - 1) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact104 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact105 {r : Register} (b0 : Yes r 1 true 0 2) :
    -4 ≤ r.Y - (r.M - 1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact106 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - (r.M - r.T + -1 + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact107 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact108 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact109 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact110 {r : Register} (b0 : Frame r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact111 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact112 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact113 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact114 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact115 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact116 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact117 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact118 {r : Register} (b0 : Frame r 1 true 1) :
    r.M < r.X + r.n ∨ r.X + r.n < r.M ∨ r.Y + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 0 3 0 0

private theorem fact119 {r : Register} (b0 : Frame r 1 true 1) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 0 ∨ r.X - (r.M - r.T) + r.d ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 3 0 0 0

private theorem fact120 {r : Register} (b0 : Frame r 1 true 1) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.X - (r.M - r.T) + r.d ≤ r.T ∨ r.M ≤ r.X - (r.M - r.T) + r.d - r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact121 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 6

private theorem fact122 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact123 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact124 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact125 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact126 {r : Register} (b0 : Yes r 1 true 1 1) :
    -1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.M ≤ r.d + (r.T - r.M) + r.X + r.T := by
  normalize_fact b0 0 4

private theorem fact127 {r : Register} (b0 : Yes r 1 true 1 1) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact128 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - (r.M - r.T) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact129 {r : Register} (b0 : No r 1 true 1 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact130 {r : Register} (b0 : Frame r 1 true 1) :
    0 < r.X - (r.M - r.T) + (r.d + -r.n) ∨ r.X - (r.M - r.T) + (r.d + -r.n) < 0 ∨ r.Y - (r.M - 1) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact131 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) < 1 ∨ 2 * r.T < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact132 {r : Register} (b0 : No r 1 true 1 3) :
    r.T - (r.X - (r.M - r.T) + r.n) < 1 ∨ 2 * r.T < 1 - (r.Y - (r.M - 1) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact133 {r : Register} (b0 : Yes r 1 true 1 2) :
    -4 ≤ r.Y - (r.M - 1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact134 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact135 {r : Register} (b0 : Yes r 1 true 1 2) :
    0 ≤ r.X - (r.M - r.T + -1 + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact136 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact137 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact138 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact139 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact140 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact141 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact142 {r : Register} (b0 : Frame r 1 true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact143 {r : Register} (b0 : Frame r 1 true 2) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 0 ∨ r.X - (r.M - r.T) + r.d ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 3 0 0 0

private theorem fact144 {r : Register} (b0 : Frame r 1 true 2) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.X - (r.M - r.T) + r.d ≤ r.T ∨ r.M ≤ r.X - (r.M - r.T) + r.d - r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact145 {r : Register} (b0 : Frame r 1 true 2) :
    r.T < r.X - (r.M - r.T) + (r.d + -r.n) ∨ r.X - (r.M - r.T) + (r.d + -r.n) < r.T ∨ r.Y - (r.M - 1) + 2 * r.d ≤ 1 ∨ r.M ≤ r.Y - (r.M - 1) + 2 * r.d - 1 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact146 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 6

private theorem fact147 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ 2 * r.T < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact148 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact149 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact150 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact151 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X + (r.d + -r.n) ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact152 {r : Register} (b0 : Yes r 1 true 2 1) :
    -1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.M ≤ r.d + (r.T - r.M) + r.X + r.T := by
  normalize_fact b0 0 4

private theorem fact153 {r : Register} (b0 : Yes r 1 true 2 1) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact154 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact155 {r : Register} (b0 : No r 1 true 2 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact156 {r : Register} (b0 : No r 1 true 2 2) :
    r.X - (r.M - r.T) + r.n < 0 ∨ 0 < r.Y - (r.M - 1) + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact157 {r : Register} (b0 : No r 1 true 2 3) :
    r.T < r.X - (r.M - r.T) + (r.d + -r.n) ∨ r.Y - (r.M - 1) + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact158 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact159 {r : Register} (b0 : Yes r 1 true 2 2) :
    -4 ≤ r.Y - (r.M - 1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact160 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - (r.M - r.T + -1 + r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact161 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact162 {r : Register} (b0 : Frame r (-1) false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact163 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact164 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact165 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact166 {r : Register} (b0 : Frame r (-1) false 0) :
    1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 1 ∨ r.X - r.T + r.d + r.T ≤ 0 ∨ r.M ≤ r.X - r.T + r.d + r.T := by
  normalize_fact gap b0 1 0 1 0

private theorem fact167 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < -1 ∨ r.d < r.M - r.T - r.X + r.T := by
  normalize_fact b0 4

private theorem fact168 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 0 ∨ r.d < r.M - r.T - r.X := by
  normalize_fact b0 5

private theorem fact169 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y - 1 + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact170 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact171 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact172 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact173 {r : Register} (b0 : Yes r (-1) false 0 1) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact174 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y - (r.M + -1) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact175 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact176 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact177 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact178 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact179 {r : Register} (b0 : Frame r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact180 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact181 {r : Register} (b0 : No r (-1) false 0 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact182 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact183 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M - r.T < r.X ∨ r.X < r.M - r.T ∨ r.Y ≤ 1 ∨ r.M ≤ r.Y - 1 := by
  normalize_fact gap b0 0 2 0 0

private theorem fact184 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X - (r.M - r.T) < 1 ∨ 2 * r.T < r.M + 1 - r.Y := by
  normalize_fact b0 6

private theorem fact185 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M < r.Y - 1 + 2 * r.n ∨ r.Y - 1 + 2 * r.n < r.M ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 0 1 0 0

private theorem fact186 {r : Register} (b0 : Frame r (-1) false 0) :
    r.T + r.n < r.X - (r.M - r.T) ∨ r.X - (r.M - r.T) < r.T + r.n ∨ r.Y - (r.M + 1) + (r.d + r.n) + 1 ≤ 0 ∨ r.M ≤ r.Y - (r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact187 {r : Register} (b0 : No r (-1) false 0 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact188 {r : Register} (b0 : No r (-1) false 0 3) :
    r.T - (r.X - (r.M - r.T) + -r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact189 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.X ≤ r.M + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact190 {r : Register} (b0 : Yes r (-1) false 0 1) :
    1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ r.M - r.T := by
  normalize_fact b0 0 6

private theorem fact191 {r : Register} (b0 : Frame r (-1) false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact192 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact193 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact194 {r : Register} (b0 : Yes r (-1) false 0 2) :
    -4 ≤ r.Y - (r.M + -1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact195 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact196 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact197 {r : Register} (b0 : Frame r (-1) false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact198 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact199 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact200 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact201 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact202 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact203 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact204 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M - r.T < r.X ∨ r.X < r.M - r.T ∨ r.Y ≤ 1 ∨ r.M ≤ r.Y - 1 := by
  normalize_fact gap b0 0 2 0 0

private theorem fact205 {r : Register} (b0 : Frame r (-1) false 1) :
    1 < r.Y - (r.M + -1) + 2 * r.n ∨ r.Y - (r.M + -1) + 2 * r.n < 1 ∨ r.X - r.T + (-r.d + -r.n) + r.T ≤ 0 ∨ r.M ≤ r.X - r.T + (-r.d + -r.n) + r.T := by
  normalize_fact gap b0 1 0 1 0

private theorem fact206 {r : Register} (b0 : Frame r (-1) false 1) :
    0 < r.Y - (r.M + 1) + 2 * r.n ∨ r.Y - (r.M + 1) + 2 * r.n < 0 ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 (-1)

private theorem fact207 {r : Register} (b0 : Frame r (-1) false 1) :
    r.T + r.n < r.X - (r.M - r.T) ∨ r.X - (r.M - r.T) < r.T + r.n ∨ r.Y - (r.M + 1) + (r.d + r.n) + 1 ≤ 0 ∨ r.M ≤ r.Y - (r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact208 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y - (r.M + 1) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M - r.T - r.X) := by
  normalize_fact b0 5

private theorem fact209 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y - (r.M + 1) + 2 * r.n < 1 ∨ r.T < r.n + r.d + (r.M - r.T - r.X) := by
  normalize_fact b0 6

private theorem fact210 {r : Register} (b0 : Yes r (-1) false 1 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact211 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact212 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact213 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.X ≤ r.M + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact214 {r : Register} (b0 : Yes r (-1) false 1 1) :
    0 < r.Y - (r.M + -1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact215 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact216 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact217 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact218 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact219 {r : Register} (b0 : No r (-1) false 1 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact220 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X - (r.M - r.T) < 1 ∨ 2 * r.T < r.M + 1 - r.Y := by
  normalize_fact b0 6

private theorem fact221 {r : Register} (b0 : No r (-1) false 1 3) :
    r.T - (r.X - (r.M - r.T) + -r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact222 {r : Register} (b0 : Yes r (-1) false 1 2) :
    -4 ≤ r.Y - (r.M + -1 + (r.M - 2 * r.T) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact223 {r : Register} (b0 : No r (-1) false 1 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact224 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact225 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact226 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact227 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact228 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact229 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact230 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact231 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact232 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M - r.T < r.X ∨ r.X < r.M - r.T ∨ r.Y ≤ 1 ∨ r.M ≤ r.Y - 1 := by
  normalize_fact gap b0 0 2 0 0

private theorem fact233 {r : Register} (b0 : Frame r (-1) false 2) :
    1 < r.Y - (r.M + -1) + 2 * r.n ∨ r.Y - (r.M + -1) + 2 * r.n < 1 ∨ r.X - r.T + (-r.d + -r.n) + r.T ≤ 0 ∨ r.M ≤ r.X - r.T + (-r.d + -r.n) + r.T := by
  normalize_fact gap b0 1 0 1 0

private theorem fact234 {r : Register} (b0 : Frame r (-1) false 2) :
    0 < r.Y - (r.M + 1) + 2 * r.n ∨ r.Y - (r.M + 1) + 2 * r.n < 0 ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 (-1)

private theorem fact235 {r : Register} (b0 : Frame r (-1) false 2) :
    r.T + r.n < r.X - (r.M - r.T) ∨ r.X - (r.M - r.T) < r.T + r.n ∨ r.Y - (r.M + 1) + (r.d + r.n) + 1 ≤ 0 ∨ r.M ≤ r.Y - (r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact236 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y - (r.M + 1) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M - r.T - r.X) := by
  normalize_fact b0 5

private theorem fact237 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y - (r.M + 1) + 2 * r.n < 1 ∨ r.T < r.n + r.d + (r.M - r.T - r.X) := by
  normalize_fact b0 6

private theorem fact238 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact239 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact240 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.X ≤ r.M + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact241 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 ≤ r.Y - (r.M + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact242 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 < r.Y - (r.M + -1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact243 {r : Register} (b0 : Yes r (-1) false 2 1) :
    0 < r.Y - (r.M + -1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact244 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact245 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact246 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact247 {r : Register} (b0 : No r (-1) false 2 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact248 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X - (r.M - r.T) < 1 ∨ 2 * r.T < r.M + 1 - r.Y := by
  normalize_fact b0 6

private theorem fact249 {r : Register} (b0 : No r (-1) false 2 3) :
    r.T - (r.X - (r.M - r.T) + -r.n) < 1 ∨ 2 * r.T < r.Y - (r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact250 {r : Register} (b0 : Yes r (-1) false 2 2) :
    -4 ≤ r.Y - (r.M + -1 + (r.M - 2 * r.T) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact251 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact252 {r : Register} (b0 : Yes r (-1) false 2 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact253 {r : Register} (b0 : No r (-1) false 2 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact254 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact255 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact256 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact257 {r : Register} (b0 : Frame r (-1) true 0) :
    1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 1 ∨ r.X - r.T + r.d + r.T ≤ 0 ∨ r.M ≤ r.X - r.T + r.d + r.T := by
  normalize_fact gap b0 1 0 1 0

private theorem fact258 {r : Register} (b0 : Frame r (-1) true 0) :
    0 < r.X - (r.M - r.T) + (r.d + -r.n) ∨ r.X - (r.M - r.T) + (r.d + -r.n) < 0 ∨ r.Y - (r.M + 1) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (r.M + 1) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact259 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < -1 ∨ r.d < r.M - r.T - r.X + r.T := by
  normalize_fact b0 4

private theorem fact260 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 0 ∨ r.d < r.M - r.T - r.X := by
  normalize_fact b0 5

private theorem fact261 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact262 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact263 {r : Register} (b0 : Yes r (-1) true 0 1) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact264 {r : Register} (b0 : Yes r (-1) true 0 1) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact265 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact266 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact267 {r : Register} (b0 : No r (-1) true 0 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact268 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact269 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact270 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + 1 - r.Y := by
  normalize_fact b0 5

private theorem fact271 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact272 {r : Register} (b0 : Frame r (-1) true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact273 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact274 {r : Register} (b0 : No r (-1) true 0 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact275 {r : Register} (b0 : No r (-1) true 0 3) :
    r.T < r.X - (r.M - r.T) + r.n ∨ 0 < r.Y - (r.M + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact276 {r : Register} (b0 : Yes r (-1) true 0 1) :
    1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ r.M - r.T := by
  normalize_fact b0 0 6

private theorem fact277 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact278 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact279 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 ≤ r.Y - (r.M + -1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact280 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact281 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact282 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact283 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact284 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact285 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact286 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact287 {r : Register} (b0 : Frame r (-1) true 1) :
    1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 1 ∨ r.X - r.T + r.d + r.T ≤ 0 ∨ r.M ≤ r.X - r.T + r.d + r.T := by
  normalize_fact gap b0 1 0 1 0

private theorem fact288 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < -1 ∨ r.d < r.M - r.T - r.X + r.T := by
  normalize_fact b0 4

private theorem fact289 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 0 ∨ r.d < r.M - r.T - r.X := by
  normalize_fact b0 5

private theorem fact290 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact291 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact292 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact293 {r : Register} (b0 : Yes r (-1) true 1 1) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact294 {r : Register} (b0 : Yes r (-1) true 1 1) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact295 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact296 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact297 {r : Register} (b0 : No r (-1) true 1 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact298 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + 1 - r.Y := by
  normalize_fact b0 5

private theorem fact299 {r : Register} (b0 : No r (-1) true 1 3) :
    r.T < r.X - (r.M - r.T) + r.n ∨ 0 < r.Y - (r.M + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact300 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact301 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact302 {r : Register} (b0 : Yes r (-1) true 1 2) :
    -4 ≤ r.Y - (r.M + -1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact303 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact304 {r : Register} (b0 : No r (-1) true 1 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact305 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact306 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact307 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact308 {r : Register} (b0 : Frame r (-1) true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact309 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact310 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact311 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact312 {r : Register} (b0 : Frame r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact313 {r : Register} (b0 : Frame r (-1) true 2) :
    0 < r.X - (r.M - r.T) + r.n ∨ r.X - (r.M - r.T) + r.n < 0 ∨ r.Y - 1 + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 + (-r.d - r.n) := by
  normalize_fact gap b0 0 2 0 0

private theorem fact314 {r : Register} (b0 : Frame r (-1) true 2) :
    1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 1 ∨ r.X - r.T + r.d + r.T ≤ 0 ∨ r.M ≤ r.X - r.T + r.d + r.T := by
  normalize_fact gap b0 1 0 1 0

private theorem fact315 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < -1 ∨ r.d < r.M - r.T - r.X + r.T := by
  normalize_fact b0 4

private theorem fact316 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y - (r.M + 1) + (r.d - r.n) < 0 ∨ r.d < r.M - r.T - r.X := by
  normalize_fact b0 5

private theorem fact317 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact318 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact319 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact320 {r : Register} (b0 : Yes r (-1) true 2 1) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact321 {r : Register} (b0 : Yes r (-1) true 2 1) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact322 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact323 {r : Register} (b0 : No r (-1) true 2 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M + 1)) := by
  normalize_fact b0 0

private theorem fact324 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact325 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact326 {r : Register} (b0 : Frame r (-1) true 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact327 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X - (r.M - r.T) + r.n < 1 ∨ 2 * r.T < r.n + r.d + (r.M + 1 - r.Y) := by
  normalize_fact b0 6

private theorem fact328 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact329 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact330 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact331 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M < r.Y - 1 ∨ r.Y - 1 < r.M ∨ r.X ≤ r.M - r.T ∨ r.M ≤ r.X - (r.M - r.T) := by
  normalize_fact gap b0 0 1 0 0

private theorem fact332 {r : Register} (b0 : Frame r (-1) true 2) :
    r.T < r.X - (r.M - r.T) + (r.d + -r.n) ∨ r.X - (r.M - r.T) + (r.d + -r.n) < r.T ∨ r.Y - (r.M + 1) + 2 * r.d + 1 ≤ 0 ∨ r.M ≤ r.Y - (r.M + 1) + 2 * r.d + 1 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact333 {r : Register} (b0 : No r (-1) true 2 3) :
    r.T - (r.X - (r.M - r.T) + (r.d + -r.n)) < 1 ∨ 2 * r.T < r.Y - (r.M + 1) + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact334 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact335 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact336 {r : Register} (b0 : Yes r (-1) true 2 2) :
    -4 ≤ r.Y - (r.M + -1 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact337 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem directEvenLowFirst0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h; have f9 := fact9 h
  have f10 := fact10 n; have f11 := fact11 n; have f12 := fact12 q; have f13 := fact13 q
  have f14 := fact14 q; have f15 := fact15 p; have f16 := fact16 p; have f17 := fact17 p
  have f18 := fact18 p; have f19 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 1) : False := by
  have f0 := fact20 h; have f1 := fact0 h; have f2 := fact21 h; have f3 := fact22 h
  have f4 := fact5 h; have f5 := fact23 n; have f6 := fact13 q; have f7 := fact14 q
  have f8 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 2) : False := by
  have f0 := fact2 h; have f1 := fact24 n; have f2 := fact13 q; have f3 := fact18 p
  clear * - f0 f1 f2 f3
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 3) : False := by
  have f0 := fact2 h; have f1 := fact4 h; have f2 := fact6 h; have f3 := fact25 n
  have f4 := fact12 q; have f5 := fact13 q; have f6 := fact14 q; have f7 := fact15 p
  have f8 := fact16 p; have f9 := fact18 p; have f10 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 2) (n : No r 1 false 0 0) : False := by
  have f0 := fact20 h; have f1 := fact22 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact26 n; have f5 := fact14 q; have f6 := fact27 p; have f7 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 2) (n : No r 1 false 0 1) : False := by
  have f0 := fact20 h; have f1 := fact0 h; have f2 := fact3 h; have f3 := fact23 n
  have f4 := fact13 q; have f5 := fact14 q; have f6 := fact28 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 2) (n : No r 1 false 0 2) : False := by
  have f0 := fact20 h; have f1 := fact29 h; have f2 := fact0 h; have f3 := fact22 h
  have f4 := fact5 h; have f5 := fact30 n; have f6 := fact14 q; have f7 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 2) : False := by
  have f0 := fact20 h; have f1 := fact29 h; have f2 := fact22 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact13 q; have f6 := fact14 q; have f7 := fact27 p
  have f8 := fact28 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenLow {r : Register} (h : Frame r 1 false 0) :
    Cover (fun i => (shape (.afterOne true) r 1 i).contains r false 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directEvenLowFirst0 h q p n
    · exact directEvenLowFirst1 h q p n
    · exact directEvenLowFirst2 h q p n
    · exact directEvenLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directEvenLowSecond0 h q p n
    · exact directEvenLowSecond1 h q p n
    · exact directEvenLowSecond2 h q p n
    · exact directEvenLowSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 1) (n : No r 1 false 1 0) : False := by
  have f0 := fact31 h; have f1 := fact32 h; have f2 := fact33 h; have f3 := fact34 h
  have f4 := fact35 h; have f5 := fact36 h; have f6 := fact37 h; have f7 := fact38 n
  have f8 := fact39 n; have f9 := fact40 q; have f10 := fact41 q; have f11 := fact42 p
  have f12 := fact43 p; have f13 := fact44 p; have f14 := fact45 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 1) : False := by
  have f0 := fact32 h; have f1 := fact33 h; have f2 := fact46 h; have f3 := fact34 h
  have f4 := fact35 h; have f5 := fact36 h; have f6 := fact47 n; have f7 := fact40 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 1) (n : No r 1 false 1 2) : False := by
  have f0 := fact31 h; have f1 := fact32 h; have f2 := fact33 h; have f3 := fact34 h
  have f4 := fact35 h; have f5 := fact36 h; have f6 := fact48 n; have f7 := fact49 n
  have f8 := fact40 q; have f9 := fact50 p; have f10 := fact44 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 1) (n : No r 1 false 1 3) : False := by
  have f0 := fact31 h; have f1 := fact32 h; have f2 := fact33 h; have f3 := fact34 h
  have f4 := fact35 h; have f5 := fact36 h; have f6 := fact51 n; have f7 := fact40 q
  have f8 := fact41 q; have f9 := fact42 p; have f10 := fact43 p; have f11 := fact44 p
  have f12 := fact45 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 2) : False := by
  have f0 := fact32 h; have f1 := fact33 h; have f2 := fact34 h; have f3 := fact35 h
  have f4 := fact36 h; have f5 := fact52 h; have f6 := fact40 q; have f7 := fact53 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 1) : False := by
  have f0 := fact32 h; have f1 := fact33 h; have f2 := fact46 h; have f3 := fact34 h
  have f4 := fact35 h; have f5 := fact36 h; have f6 := fact47 n; have f7 := fact40 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond2 {r : Register} (h : Frame r 1 false 1) (p : Yes r 1 false 1 2) (n : No r 1 false 1 2) : False := by
  have f0 := fact31 h; have f1 := fact32 h; have f2 := fact33 h; have f3 := fact46 h
  have f4 := fact35 h; have f5 := fact36 h; have f6 := fact48 n; have f7 := fact54 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 2) : False := by
  have f0 := fact32 h; have f1 := fact33 h; have f2 := fact34 h; have f3 := fact35 h
  have f4 := fact36 h; have f5 := fact52 h; have f6 := fact40 q; have f7 := fact53 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddle {r : Register} (h : Frame r 1 false 1) :
    Cover (fun i => (shape (.afterOne true) r 1 i).contains r false 1) := by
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
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact58 h
  have f4 := fact59 h; have f5 := fact60 n; have f6 := fact61 n; have f7 := fact62 q
  have f8 := fact63 q; have f9 := fact64 p; have f10 := fact65 p; have f11 := fact66 p
  have f12 := fact67 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 1) (n : No r 1 false 2 1) : False := by
  have f0 := fact68 h; have f1 := fact69 h; have f2 := fact57 h; have f3 := fact70 n
  have f4 := fact62 q; have f5 := fact71 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 1) (n : No r 1 false 2 2) : False := by
  have f0 := fact55 h; have f1 := fact72 n; have f2 := fact62 q; have f3 := fact66 p
  clear * - f0 f1 f2 f3
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 1) (n : No r 1 false 2 3) : False := by
  have f0 := fact55 h; have f1 := fact73 n; have f2 := fact62 q; have f3 := fact63 q
  have f4 := fact64 p; have f5 := fact65 p; have f6 := fact66 p; have f7 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) : False := by
  have f0 := fact68 h; have f1 := fact57 h; have f2 := fact74 h; have f3 := fact62 q
  have f4 := fact63 q; have f5 := fact75 p; have f6 := fact76 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) (n : No r 1 false 2 1) : False := by
  have f0 := fact68 h; have f1 := fact57 h; have f2 := fact74 h; have f3 := fact70 n
  have f4 := fact62 q; have f5 := fact75 p; have f6 := fact76 p; have f7 := fact77 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) (n : No r 1 false 2 2) : False := by
  have f0 := fact68 h; have f1 := fact57 h; have f2 := fact74 h; have f3 := fact78 n
  have f4 := fact62 q; have f5 := fact75 p; have f6 := fact76 p; have f7 := fact77 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) : False := by
  have f0 := fact68 h; have f1 := fact57 h; have f2 := fact74 h; have f3 := fact62 q
  have f4 := fact63 q; have f5 := fact75 p; have f6 := fact76 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHigh {r : Register} (h : Frame r 1 false 2) :
    Cover (fun i => (shape (.afterOne true) r 1 i).contains r false 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directEvenHighFirst0 h q p n
    · exact directEvenHighFirst1 h q p n
    · exact directEvenHighFirst2 h q p n
    · exact directEvenHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directEvenHighSecond0 h q p
    · exact directEvenHighSecond1 h q p n
    · exact directEvenHighSecond2 h q p n
    · exact directEvenHighSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 0) : False := by
  have f0 := fact79 h; have f1 := fact80 h; have f2 := fact81 h; have f3 := fact82 h
  have f4 := fact83 h; have f5 := fact84 h; have f6 := fact85 h; have f7 := fact86 h
  have f8 := fact87 h; have f9 := fact88 h; have f10 := fact89 n; have f11 := fact90 n
  have f12 := fact91 q; have f13 := fact92 q; have f14 := fact93 p; have f15 := fact94 p
  have f16 := fact95 p; have f17 := fact96 p; have f18 := fact97 p; have f19 := fact98 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 1) : False := by
  have f0 := fact79 h; have f1 := fact81 h; have f2 := fact85 h; have f3 := fact99 n
  have f4 := fact91 q; have f5 := fact92 q; have f6 := fact97 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 2) : False := by
  have f0 := fact79 h; have f1 := fact81 h; have f2 := fact82 h; have f3 := fact84 h
  have f4 := fact85 h; have f5 := fact87 h; have f6 := fact100 h; have f7 := fact101 n
  have f8 := fact91 q; have f9 := fact102 q; have f10 := fact92 q; have f11 := fact95 p
  have f12 := fact97 p; have f13 := fact98 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 3) : False := by
  have f0 := fact79 h; have f1 := fact81 h; have f2 := fact82 h; have f3 := fact84 h
  have f4 := fact85 h; have f5 := fact86 h; have f6 := fact103 n; have f7 := fact91 q
  have f8 := fact92 q; have f9 := fact95 p; have f10 := fact97 p; have f11 := fact98 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 2) (n : No r 1 true 0 0) : False := by
  have f0 := fact81 h; have f1 := fact84 h; have f2 := fact85 h; have f3 := fact104 n
  have f4 := fact92 q; have f5 := fact105 p; have f6 := fact106 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 2) (n : No r 1 true 0 1) : False := by
  have f0 := fact79 h; have f1 := fact81 h; have f2 := fact85 h; have f3 := fact99 n
  have f4 := fact91 q; have f5 := fact92 q; have f6 := fact106 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 2) (n : No r 1 true 0 2) : False := by
  have f0 := fact79 h; have f1 := fact81 h; have f2 := fact85 h; have f3 := fact107 n
  have f4 := fact92 q; have f5 := fact106 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 2) : False := by
  have f0 := fact81 h; have f1 := fact84 h; have f2 := fact85 h; have f3 := fact91 q
  have f4 := fact92 q; have f5 := fact105 p; have f6 := fact106 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLow {r : Register} (h : Frame r 1 true 0) :
    Cover (fun i => (shape (.afterOne true) r 1 i).contains r true 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directOddLowFirst0 h q p n
    · exact directOddLowFirst1 h q p n
    · exact directOddLowFirst2 h q p n
    · exact directOddLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directOddLowSecond0 h q p n
    · exact directOddLowSecond1 h q p n
    · exact directOddLowSecond2 h q p n
    · exact directOddLowSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 1) (n : No r 1 true 1 0) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact110 h; have f3 := fact111 h
  have f4 := fact112 h; have f5 := fact113 h; have f6 := fact114 h; have f7 := fact115 h
  have f8 := fact116 h; have f9 := fact117 h; have f10 := fact118 h; have f11 := fact119 h
  have f12 := fact120 h; have f13 := fact121 n; have f14 := fact122 n; have f15 := fact123 q
  have f16 := fact124 q; have f17 := fact125 q; have f18 := fact126 p; have f19 := fact127 p
  have f20 := fact128 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 1) : False := by
  have f0 := fact110 h; have f1 := fact111 h; have f2 := fact112 h; have f3 := fact113 h
  have f4 := fact114 h; have f5 := fact115 h; have f6 := fact129 n; have f7 := fact123 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 1) (n : No r 1 true 1 2) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact110 h; have f3 := fact111 h
  have f4 := fact112 h; have f5 := fact113 h; have f6 := fact114 h; have f7 := fact115 h
  have f8 := fact116 h; have f9 := fact117 h; have f10 := fact119 h; have f11 := fact130 h
  have f12 := fact131 n; have f13 := fact123 q; have f14 := fact124 q; have f15 := fact125 q
  have f16 := fact126 p; have f17 := fact127 p; have f18 := fact128 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 1) (n : No r 1 true 1 3) : False := by
  have f0 := fact109 h; have f1 := fact110 h; have f2 := fact111 h; have f3 := fact112 h
  have f4 := fact113 h; have f5 := fact114 h; have f6 := fact115 h; have f7 := fact116 h
  have f8 := fact117 h; have f9 := fact118 h; have f10 := fact132 n; have f11 := fact123 q
  have f12 := fact125 q; have f13 := fact126 p; have f14 := fact127 p; have f15 := fact128 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 2) : False := by
  have f0 := fact110 h; have f1 := fact111 h; have f2 := fact113 h; have f3 := fact114 h
  have f4 := fact115 h; have f5 := fact116 h; have f6 := fact123 q; have f7 := fact133 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 1) : False := by
  have f0 := fact110 h; have f1 := fact111 h; have f2 := fact112 h; have f3 := fact113 h
  have f4 := fact114 h; have f5 := fact115 h; have f6 := fact129 n; have f7 := fact123 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond2 {r : Register} (h : Frame r 1 true 1) (p : Yes r 1 true 1 2) (n : No r 1 true 1 2) : False := by
  have f0 := fact108 h; have f1 := fact110 h; have f2 := fact111 h; have f3 := fact112 h
  have f4 := fact114 h; have f5 := fact115 h; have f6 := fact134 n; have f7 := fact135 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 2) : False := by
  have f0 := fact110 h; have f1 := fact111 h; have f2 := fact113 h; have f3 := fact114 h
  have f4 := fact115 h; have f5 := fact116 h; have f6 := fact123 q; have f7 := fact133 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddle {r : Register} (h : Frame r 1 true 1) :
    Cover (fun i => (shape (.afterOne true) r 1 i).contains r true 1) := by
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
  have f0 := fact136 h; have f1 := fact137 h; have f2 := fact138 h; have f3 := fact139 h
  have f4 := fact140 h; have f5 := fact141 h; have f6 := fact142 h; have f7 := fact143 h
  have f8 := fact144 h; have f9 := fact145 h; have f10 := fact146 n; have f11 := fact147 n
  have f12 := fact148 q; have f13 := fact149 q; have f14 := fact150 q; have f15 := fact151 q
  have f16 := fact152 p; have f17 := fact153 p; have f18 := fact154 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 1) (n : No r 1 true 2 1) : False := by
  have f0 := fact137 h; have f1 := fact138 h; have f2 := fact140 h; have f3 := fact155 n
  have f4 := fact149 q; have f5 := fact151 q; have f6 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 1) (n : No r 1 true 2 2) : False := by
  have f0 := fact137 h; have f1 := fact139 h; have f2 := fact140 h; have f3 := fact141 h
  have f4 := fact156 n; have f5 := fact149 q; have f6 := fact151 q; have f7 := fact152 p
  have f8 := fact153 p; have f9 := fact154 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 1) (n : No r 1 true 2 3) : False := by
  have f0 := fact137 h; have f1 := fact139 h; have f2 := fact140 h; have f3 := fact141 h
  have f4 := fact157 n; have f5 := fact149 q; have f6 := fact151 q; have f7 := fact152 p
  have f8 := fact154 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 2) (n : No r 1 true 2 0) : False := by
  have f0 := fact137 h; have f1 := fact140 h; have f2 := fact141 h; have f3 := fact158 n
  have f4 := fact151 q; have f5 := fact159 p; have f6 := fact160 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 2) : False := by
  have f0 := fact137 h; have f1 := fact140 h; have f2 := fact141 h; have f3 := fact149 q
  have f4 := fact151 q; have f5 := fact159 p; have f6 := fact160 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 2) : False := by
  have f0 := fact137 h; have f1 := fact140 h; have f2 := fact141 h; have f3 := fact149 q
  have f4 := fact151 q; have f5 := fact159 p; have f6 := fact160 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 2) : False := by
  have f0 := fact137 h; have f1 := fact140 h; have f2 := fact141 h; have f3 := fact149 q
  have f4 := fact151 q; have f5 := fact159 p; have f6 := fact160 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHigh {r : Register} (h : Frame r 1 true 2) :
    Cover (fun i => (shape (.afterOne true) r 1 i).contains r true 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directOddHighFirst0 h q p n
    · exact directOddHighFirst1 h q p n
    · exact directOddHighFirst2 h q p n
    · exact directOddHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directOddHighSecond0 h q p n
    · exact directOddHighSecond1 h q p
    · exact directOddHighSecond2 h q p
    · exact directOddHighSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 0) : False := by
  have f0 := fact161 h; have f1 := fact162 h; have f2 := fact163 h; have f3 := fact164 h
  have f4 := fact165 h; have f5 := fact166 h; have f6 := fact167 n; have f7 := fact168 n
  have f8 := fact169 q; have f9 := fact170 q; have f10 := fact171 p; have f11 := fact172 p
  have f12 := fact173 p; have f13 := fact174 p; have f14 := fact175 p; have f15 := fact176 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 1) : False := by
  have f0 := fact177 h; have f1 := fact178 h; have f2 := fact179 h; have f3 := fact180 h
  have f4 := fact165 h; have f5 := fact181 n; have f6 := fact169 q; have f7 := fact170 q
  have f8 := fact176 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 2) : False := by
  have f0 := fact161 h; have f1 := fact178 h; have f2 := fact163 h; have f3 := fact179 h
  have f4 := fact182 h; have f5 := fact183 h; have f6 := fact184 n; have f7 := fact169 q
  have f8 := fact170 q; have f9 := fact172 p; have f10 := fact173 p; have f11 := fact175 p
  have f12 := fact176 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 3) : False := by
  have f0 := fact178 h; have f1 := fact162 h; have f2 := fact163 h; have f3 := fact164 h
  have f4 := fact179 h; have f5 := fact165 h; have f6 := fact182 h; have f7 := fact185 h
  have f8 := fact186 h; have f9 := fact187 n; have f10 := fact188 n; have f11 := fact169 q
  have f12 := fact170 q; have f13 := fact189 q; have f14 := fact190 p; have f15 := fact175 p
  have f16 := fact176 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 2) (n : No r (-1) false 0 0) : False := by
  have f0 := fact177 h; have f1 := fact191 h; have f2 := fact180 h; have f3 := fact192 h
  have f4 := fact165 h; have f5 := fact193 n; have f6 := fact170 q; have f7 := fact194 p
  have f8 := fact195 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 2) (n : No r (-1) false 0 1) : False := by
  have f0 := fact177 h; have f1 := fact178 h; have f2 := fact164 h; have f3 := fact181 n
  have f4 := fact169 q; have f5 := fact170 q; have f6 := fact195 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 2) : False := by
  have f0 := fact177 h; have f1 := fact191 h; have f2 := fact180 h; have f3 := fact192 h
  have f4 := fact165 h; have f5 := fact169 q; have f6 := fact170 q; have f7 := fact194 p
  have f8 := fact195 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 2) (n : No r (-1) false 0 3) : False := by
  have f0 := fact177 h; have f1 := fact191 h; have f2 := fact178 h; have f3 := fact180 h
  have f4 := fact165 h; have f5 := fact187 n; have f6 := fact170 q; have f7 := fact195 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenLow {r : Register} (h : Frame r (-1) false 0) :
    Cover (fun i => (shape (.afterOne true) r (-1) i).contains r false 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseEvenLowFirst0 h q p n
    · exact reverseEvenLowFirst1 h q p n
    · exact reverseEvenLowFirst2 h q p n
    · exact reverseEvenLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseEvenLowSecond0 h q p n
    · exact reverseEvenLowSecond1 h q p n
    · exact reverseEvenLowSecond2 h q p
    · exact reverseEvenLowSecond3 h q p n

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 0) : False := by
  have f0 := fact196 h; have f1 := fact197 h; have f2 := fact198 h; have f3 := fact199 h
  have f4 := fact200 h; have f5 := fact201 h; have f6 := fact202 h; have f7 := fact203 h
  have f8 := fact204 h; have f9 := fact205 h; have f10 := fact206 h; have f11 := fact207 h
  have f12 := fact208 n; have f13 := fact209 n; have f14 := fact210 q; have f15 := fact211 q
  have f16 := fact212 q; have f17 := fact213 q; have f18 := fact214 p; have f19 := fact215 p
  have f20 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 1) : False := by
  have f0 := fact217 h; have f1 := fact198 h; have f2 := fact199 h; have f3 := fact218 h
  have f4 := fact200 h; have f5 := fact201 h; have f6 := fact219 n; have f7 := fact211 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 2) : False := by
  have f0 := fact196 h; have f1 := fact198 h; have f2 := fact199 h; have f3 := fact201 h
  have f4 := fact202 h; have f5 := fact203 h; have f6 := fact204 h; have f7 := fact220 n
  have f8 := fact210 q; have f9 := fact211 q; have f10 := fact212 q; have f11 := fact214 p
  have f12 := fact215 p; have f13 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 3) : False := by
  have f0 := fact196 h; have f1 := fact198 h; have f2 := fact199 h; have f3 := fact201 h
  have f4 := fact202 h; have f5 := fact203 h; have f6 := fact207 h; have f7 := fact221 n
  have f8 := fact211 q; have f9 := fact212 q; have f10 := fact214 p; have f11 := fact215 p
  have f12 := fact216 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 2) : False := by
  have f0 := fact217 h; have f1 := fact198 h; have f2 := fact218 h; have f3 := fact200 h
  have f4 := fact201 h; have f5 := fact202 h; have f6 := fact211 q; have f7 := fact222 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 1) : False := by
  have f0 := fact217 h; have f1 := fact198 h; have f2 := fact199 h; have f3 := fact218 h
  have f4 := fact200 h; have f5 := fact201 h; have f6 := fact219 n; have f7 := fact211 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 2) : False := by
  have f0 := fact217 h; have f1 := fact198 h; have f2 := fact218 h; have f3 := fact200 h
  have f4 := fact201 h; have f5 := fact202 h; have f6 := fact211 q; have f7 := fact222 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond3 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 2) (n : No r (-1) false 1 3) : False := by
  have f0 := fact196 h; have f1 := fact217 h; have f2 := fact198 h; have f3 := fact199 h
  have f4 := fact200 h; have f5 := fact201 h; have f6 := fact223 n; have f7 := fact224 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddle {r : Register} (h : Frame r (-1) false 1) :
    Cover (fun i => (shape (.afterOne true) r (-1) i).contains r false 1) := by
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
  have f0 := fact225 h; have f1 := fact226 h; have f2 := fact227 h; have f3 := fact228 h
  have f4 := fact229 h; have f5 := fact230 h; have f6 := fact231 h; have f7 := fact232 h
  have f8 := fact233 h; have f9 := fact234 h; have f10 := fact235 h; have f11 := fact236 n
  have f12 := fact237 n; have f13 := fact238 q; have f14 := fact239 q; have f15 := fact240 q
  have f16 := fact241 p; have f17 := fact242 p; have f18 := fact243 p; have f19 := fact244 p
  have f20 := fact245 p; have f21 := fact246 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 1) : False := by
  have f0 := fact226 h; have f1 := fact227 h; have f2 := fact229 h; have f3 := fact247 n
  have f4 := fact238 q; have f5 := fact241 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 2) : False := by
  have f0 := fact225 h; have f1 := fact226 h; have f2 := fact227 h; have f3 := fact229 h
  have f4 := fact230 h; have f5 := fact232 h; have f6 := fact248 n; have f7 := fact238 q
  have f8 := fact239 q; have f9 := fact241 p; have f10 := fact242 p; have f11 := fact244 p
  have f12 := fact245 p; have f13 := fact246 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 3) : False := by
  have f0 := fact225 h; have f1 := fact226 h; have f2 := fact227 h; have f3 := fact229 h
  have f4 := fact230 h; have f5 := fact235 h; have f6 := fact249 n; have f7 := fact238 q
  have f8 := fact239 q; have f9 := fact241 p; have f10 := fact243 p; have f11 := fact245 p
  have f12 := fact246 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 2) : False := by
  have f0 := fact226 h; have f1 := fact229 h; have f2 := fact230 h; have f3 := fact238 q
  have f4 := fact239 q; have f5 := fact250 p; have f6 := fact251 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 2) (n : No r (-1) false 2 1) : False := by
  have f0 := fact226 h; have f1 := fact229 h; have f2 := fact230 h; have f3 := fact247 n
  have f4 := fact238 q; have f5 := fact250 p; have f6 := fact252 p; have f7 := fact251 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 2) : False := by
  have f0 := fact226 h; have f1 := fact229 h; have f2 := fact230 h; have f3 := fact238 q
  have f4 := fact239 q; have f5 := fact250 p; have f6 := fact251 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 2) (n : No r (-1) false 2 3) : False := by
  have f0 := fact226 h; have f1 := fact229 h; have f2 := fact230 h; have f3 := fact253 n
  have f4 := fact238 q; have f5 := fact250 p; have f6 := fact252 p; have f7 := fact251 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenHigh {r : Register} (h : Frame r (-1) false 2) :
    Cover (fun i => (shape (.afterOne true) r (-1) i).contains r false 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseEvenHighFirst0 h q p n
    · exact reverseEvenHighFirst1 h q p n
    · exact reverseEvenHighFirst2 h q p n
    · exact reverseEvenHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseEvenHighSecond0 h q p
    · exact reverseEvenHighSecond1 h q p n
    · exact reverseEvenHighSecond2 h q p
    · exact reverseEvenHighSecond3 h q p n

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 0) : False := by
  have f0 := fact254 h; have f1 := fact255 h; have f2 := fact256 h; have f3 := fact257 h
  have f4 := fact258 h; have f5 := fact259 n; have f6 := fact260 n; have f7 := fact261 q
  have f8 := fact262 q; have f9 := fact263 p; have f10 := fact264 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 1) : False := by
  have f0 := fact255 h; have f1 := fact265 h; have f2 := fact266 h; have f3 := fact267 n
  have f4 := fact268 q; have f5 := fact262 q; have f6 := fact269 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 2) : False := by
  have f0 := fact256 h; have f1 := fact270 n; have f2 := fact268 q; have f3 := fact262 q
  have f4 := fact263 p; have f5 := fact264 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 3) : False := by
  have f0 := fact271 h; have f1 := fact256 h; have f2 := fact272 h; have f3 := fact273 h
  have f4 := fact266 h; have f5 := fact274 n; have f6 := fact275 n; have f7 := fact268 q
  have f8 := fact276 p; have f9 := fact269 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 2) (n : No r (-1) true 0 0) : False := by
  have f0 := fact265 h; have f1 := fact277 h; have f2 := fact266 h; have f3 := fact278 n
  have f4 := fact262 q; have f5 := fact279 p; have f6 := fact280 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 2) (n : No r (-1) true 0 1) : False := by
  have f0 := fact255 h; have f1 := fact265 h; have f2 := fact266 h; have f3 := fact267 n
  have f4 := fact268 q; have f5 := fact262 q; have f6 := fact280 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 2) : False := by
  have f0 := fact265 h; have f1 := fact277 h; have f2 := fact266 h; have f3 := fact268 q
  have f4 := fact262 q; have f5 := fact279 p; have f6 := fact280 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 2) (n : No r (-1) true 0 3) : False := by
  have f0 := fact255 h; have f1 := fact265 h; have f2 := fact266 h; have f3 := fact274 n
  have f4 := fact262 q; have f5 := fact280 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddLow {r : Register} (h : Frame r (-1) true 0) :
    Cover (fun i => (shape (.afterOne true) r (-1) i).contains r true 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseOddLowFirst0 h q p n
    · exact reverseOddLowFirst1 h q p n
    · exact reverseOddLowFirst2 h q p n
    · exact reverseOddLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseOddLowSecond0 h q p n
    · exact reverseOddLowSecond1 h q p n
    · exact reverseOddLowSecond2 h q p
    · exact reverseOddLowSecond3 h q p n

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 0) : False := by
  have f0 := fact281 h; have f1 := fact282 h; have f2 := fact283 h; have f3 := fact284 h
  have f4 := fact285 h; have f5 := fact286 h; have f6 := fact287 h; have f7 := fact288 n
  have f8 := fact289 n; have f9 := fact290 q; have f10 := fact291 q; have f11 := fact292 q
  have f12 := fact293 p; have f13 := fact294 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 1) : False := by
  have f0 := fact282 h; have f1 := fact283 h; have f2 := fact295 h; have f3 := fact296 h
  have f4 := fact284 h; have f5 := fact285 h; have f6 := fact297 n; have f7 := fact291 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 2) : False := by
  have f0 := fact281 h; have f1 := fact282 h; have f2 := fact283 h; have f3 := fact284 h
  have f4 := fact285 h; have f5 := fact298 n; have f6 := fact292 q; have f7 := fact293 p
  have f8 := fact294 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 3) : False := by
  have f0 := fact281 h; have f1 := fact282 h; have f2 := fact283 h; have f3 := fact284 h
  have f4 := fact285 h; have f5 := fact299 n; have f6 := fact291 q; have f7 := fact300 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 2) : False := by
  have f0 := fact282 h; have f1 := fact283 h; have f2 := fact296 h; have f3 := fact284 h
  have f4 := fact285 h; have f5 := fact301 h; have f6 := fact291 q; have f7 := fact302 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 1) : False := by
  have f0 := fact282 h; have f1 := fact283 h; have f2 := fact295 h; have f3 := fact296 h
  have f4 := fact284 h; have f5 := fact285 h; have f6 := fact297 n; have f7 := fact291 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 2) : False := by
  have f0 := fact282 h; have f1 := fact283 h; have f2 := fact296 h; have f3 := fact284 h
  have f4 := fact285 h; have f5 := fact301 h; have f6 := fact291 q; have f7 := fact302 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond3 {r : Register} (h : Frame r (-1) true 1) (p : Yes r (-1) true 1 2) (n : No r (-1) true 1 3) : False := by
  have f0 := fact303 h; have f1 := fact282 h; have f2 := fact283 h; have f3 := fact295 h
  have f4 := fact284 h; have f5 := fact285 h; have f6 := fact304 n; have f7 := fact305 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddle {r : Register} (h : Frame r (-1) true 1) :
    Cover (fun i => (shape (.afterOne true) r (-1) i).contains r true 1) := by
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
    · exact reverseOddMiddleSecond0 h q p
    · exact reverseOddMiddleSecond1 h q n
    · exact reverseOddMiddleSecond2 h q p
    · exact reverseOddMiddleSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 0) : False := by
  have f0 := fact306 h; have f1 := fact307 h; have f2 := fact308 h; have f3 := fact309 h
  have f4 := fact310 h; have f5 := fact311 h; have f6 := fact312 h; have f7 := fact313 h
  have f8 := fact314 h; have f9 := fact315 n; have f10 := fact316 n; have f11 := fact317 q
  have f12 := fact318 q; have f13 := fact319 q; have f14 := fact320 p; have f15 := fact321 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 1) : False := by
  have f0 := fact322 h; have f1 := fact307 h; have f2 := fact309 h; have f3 := fact323 n
  have f4 := fact318 q; have f5 := fact319 q; have f6 := fact324 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 2) : False := by
  have f0 := fact306 h; have f1 := fact322 h; have f2 := fact307 h; have f3 := fact325 h
  have f4 := fact309 h; have f5 := fact326 h; have f6 := fact313 h; have f7 := fact327 n
  have f8 := fact317 q; have f9 := fact318 q; have f10 := fact319 q; have f11 := fact320 p
  have f12 := fact321 p; have f13 := fact324 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 3) : False := by
  have f0 := fact306 h; have f1 := fact328 h; have f2 := fact322 h; have f3 := fact329 h
  have f4 := fact307 h; have f5 := fact309 h; have f6 := fact330 h; have f7 := fact331 h
  have f8 := fact332 h; have f9 := fact333 n; have f10 := fact317 q; have f11 := fact318 q
  have f12 := fact319 q; have f13 := fact334 q; have f14 := fact320 p; have f15 := fact321 p
  have f16 := fact324 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 2) (n : No r (-1) true 2 0) : False := by
  have f0 := fact322 h; have f1 := fact309 h; have f2 := fact310 h; have f3 := fact335 n
  have f4 := fact319 q; have f5 := fact336 p; have f6 := fact337 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 2) : False := by
  have f0 := fact322 h; have f1 := fact309 h; have f2 := fact310 h; have f3 := fact318 q
  have f4 := fact319 q; have f5 := fact336 p; have f6 := fact337 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 2) : False := by
  have f0 := fact322 h; have f1 := fact309 h; have f2 := fact310 h; have f3 := fact318 q
  have f4 := fact319 q; have f5 := fact336 p; have f6 := fact337 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 2) : False := by
  have f0 := fact322 h; have f1 := fact309 h; have f2 := fact310 h; have f3 := fact318 q
  have f4 := fact319 q; have f5 := fact336 p; have f6 := fact337 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHigh {r : Register} (h : Frame r (-1) true 2) :
    Cover (fun i => (shape (.afterOne true) r (-1) i).contains r true 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseOddHighFirst0 h q p n
    · exact reverseOddHighFirst1 h q p n
    · exact reverseOddHighFirst2 h q p n
    · exact reverseOddHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseOddHighSecond0 h q p n
    · exact reverseOddHighSecond1 h q p
    · exact reverseOddHighSecond2 h q p
    · exact reverseOddHighSecond3 h q p

/-- Whenever the lower standard copy meets the head, the site also belongs to the vertically
adjacent copy of the same grandparent inside the head. -/
theorem cover (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (h : Regular r false sec)
    (sign : e=1 ∨ e= -1) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 4, (shape (.afterOne true) r e i.val).lattice r e par sec) :
    Cover (fun i => (shape (.afterOne true) r e i).contains r par sec) := by
  have frame : Frame r e par sec := ⟨h,multiple,lattice⟩
  rcases sign with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow frame, directEvenMiddle frame, directEvenHigh frame, directOddLow frame, directOddMiddle frame, directOddHigh frame, reverseEvenLow frame, reverseEvenMiddle frame, reverseEvenHigh frame, reverseOddLow frame, reverseOddMiddle frame, reverseOddHigh frame]

end FLatticePaper.Tiles.AltParentLowerOneHighTests
