import FLatticePaper.Tiles.LAltFrame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the elongated L entry of sign `-` at a `1` exit: a piece and the slot
translated by the alternate shift against the faces of the slot, and the slot and its alternate translate against the
faces of its standard translate (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LAltTestsOneMinus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LAltFrame Lean

private abbrev Yes (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape r true prev (decide (orientation true prev ≠ 1)) false i).bounds r par sec j true
private abbrev No (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) (j : Fin 4) :=
  (shape r true prev (decide (orientation true prev ≠ 1)) false i).bounds r par sec j false

private structure Frame (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r true sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 7, (shape r true prev (decide (orientation true prev ≠ 1)) false i.val).lattice r (orientation true prev) par sec

private abbrev gap {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (i : Fin 7) (j : Fin 4) (l t k : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t k

set_option hygiene false in

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 7) (j : Fin 4) : ((shape r true prev (decide (orientation true prev ≠ 1)) false i.val).line r par sec j).valid := by
  have p := h.regular.oddSize
  have q := h.regular.evenSize
  have n := h.regular.num
  have d := h.regular.den
  have s := h.regular.run
  have m := h.regular.scale
  rcases sign with rfl|rfl <;> fin_cases i <;> fin_cases j
  all_goals norm_num [shape,corrected,orientation,Shape.line,Shape.probe,Probe.line,Line.valid] at p q s m ⊢ <;> omega

set_option maxHeartbeats 400000 in
local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [shape,corrected,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

set_option hygiene false in
local macro "close_case" : tactic =>
  `(tactic| (all_goals first | omega | (rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;> rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;> omega)))

private theorem fact0 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact2 {r : Register} (b0 : Frame r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact4 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact5 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact6 {r : Register} (b0 : No r 1 false 0 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact7 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact8 {r : Register} (b0 : Yes r 1 false 0 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact9 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact10 {r : Register} (b0 : Yes r 1 false 0 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact11 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact12 {r : Register} (b0 : No r 1 false 0 4 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact13 {r : Register} (b0 : Frame r 1 false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact14 {r : Register} (b0 : Frame r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact15 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact16 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact17 {r : Register} (b0 : No r 1 false 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact18 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.Y - r.M + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact19 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact20 {r : Register} (b0 : No r 1 false 0 4 2) :
    r.X < r.T ∨ r.Y < r.M + -1 + r.M := by
  normalize_fact b0 5

private theorem fact21 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact22 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 - r.M < 1 + r.X ∨ 2 * r.T + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact23 {r : Register} (b0 : No r 1 false 0 4 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact25 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact26 {r : Register} (b0 : Frame r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact27 {r : Register} (b0 : No r 1 false 0 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact28 {r : Register} (b0 : Yes r 1 false 0 2) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact29 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact30 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact31 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.X + r.S < 1 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact32 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.X + r.S < r.S + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact33 {r : Register} (b0 : Frame r 1 false 0) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y + 1 ≤ r.M ∨ r.M + -1 + r.M ≤ r.Y := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact34 {r : Register} (b0 : No r 1 false 0 4 2) :
    r.X - r.T < 1 ∨ 2 * (r.S + r.T) < r.M + -1 + r.M - r.Y := by
  normalize_fact b0 6

private theorem fact35 {r : Register} (b0 : Yes r 1 false 0 2) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact36 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact37 {r : Register} (b0 : No r 1 false 0 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) + r.X < -r.S := by
  normalize_fact b0 4

private theorem fact38 {r : Register} (b0 : Yes r 1 false 0 4) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact39 {r : Register} (b0 : Yes r 1 false 0 4) :
    -4 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact40 {r : Register} (b0 : Yes r 1 false 0 4) :
    -3 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact41 {r : Register} (b0 : Yes r 1 false 0 4) :
    -2 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact42 {r : Register} (b0 : Yes r 1 false 0 4) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ -r.d + (r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact43 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.T < 1 + r.X ∨ 2 * (r.S + r.T) + (r.M + -1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact44 {r : Register} (b0 : No r 1 false 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M + 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact45 {r : Register} (b0 : No r 1 false 0 6 2) :
    r.X + r.S ≤ 4 := by
  normalize_fact b0 0

private theorem fact46 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact47 {r : Register} (b0 : Frame r 1 false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact48 {r : Register} (b0 : No r 1 false 0 6 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1 + r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact49 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact50 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.Y - r.M + 2 * r.n < 4 + 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact51 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.Y - r.M + 2 * r.n < 3 + 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact52 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.Y - r.M + 2 * r.n < 2 + 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact53 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.Y - r.M + 2 * r.n < 1 + 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact54 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.Y - r.M + 2 * r.n < 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact55 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact56 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact57 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact58 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact59 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact60 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact61 {r : Register} (b0 : No r 1 false 1 4 0) :
    r.Y - (r.M + -1 + r.M) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Yes r 1 false 1 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact63 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact64 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact65 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact66 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact67 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact68 {r : Register} (b0 : Frame r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact69 {r : Register} (b0 : No r 1 false 1 4 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Frame r 1 false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact71 {r : Register} (b0 : Frame r 1 false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact72 {r : Register} (b0 : Yes r 1 false 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact73 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact74 {r : Register} (b0 : No r 1 false 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact76 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact77 {r : Register} (b0 : No r 1 false 1 4 2) :
    r.X < r.T ∨ r.Y < r.M + -1 + r.M := by
  normalize_fact b0 5

private theorem fact78 {r : Register} (b0 : Yes r 1 false 1 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n ∨ r.n + r.d + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact79 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact80 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 - r.M < 1 + r.X ∨ 2 * r.T + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact81 {r : Register} (b0 : No r 1 false 1 4 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact82 {r : Register} (b0 : Frame r 1 false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact83 {r : Register} (b0 : No r 1 false 1 4 0) :
    r.Y - (r.M + -1 + r.M) + 2 * r.n < 1 ∨ r.S + r.T < r.n + r.d + (r.T - r.X) := by
  normalize_fact b0 6

private theorem fact84 {r : Register} (b0 : Yes r 1 false 1 2) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact85 {r : Register} (b0 : Yes r 1 false 1 2) :
    0 < r.Y - (r.M + -1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact86 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact87 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact88 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact89 {r : Register} (b0 : Frame r 1 false 1) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y + 1 ≤ r.M ∨ r.M + -1 + r.M ≤ r.Y := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact90 {r : Register} (b0 : No r 1 false 1 4 2) :
    r.X - r.T < 1 ∨ 2 * (r.S + r.T) < r.M + -1 + r.M - r.Y := by
  normalize_fact b0 6

private theorem fact91 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact92 {r : Register} (b0 : No r 1 false 1 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 5

private theorem fact93 {r : Register} (b0 : Yes r 1 false 1 4) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact94 {r : Register} (b0 : Yes r 1 false 1 4) :
    0 < r.Y - (r.M + -1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact95 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.T < 1 + r.X ∨ 2 * (r.S + r.T) + (r.M + -1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact96 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.X + r.S < r.S + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact97 {r : Register} (b0 : No r 1 false 1 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : No r 1 false 1 6 2) :
    r.X + r.S ≤ 4 := by
  normalize_fact b0 0

private theorem fact99 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact100 {r : Register} (b0 : No r 1 false 1 6 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1 + r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact101 {r : Register} (b0 : Yes r 1 false 1 5) :
    1 < 2 * (r.S + r.T) - (r.Y - r.M + (r.d - r.n)) ∨ r.X + r.S + r.d + 1 ≤ r.S + r.T := by
  normalize_fact b0 1 6

private theorem fact102 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact103 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact104 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact105 {r : Register} (b0 : No r 1 false 2 4 0) :
    r.Y - (r.M + -1 + r.M) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact106 {r : Register} (b0 : Yes r 1 false 2 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact107 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact108 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact109 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact110 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact111 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact112 {r : Register} (b0 : Frame r 1 false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact113 {r : Register} (b0 : Frame r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact114 {r : Register} (b0 : Yes r 1 false 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact115 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact116 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact117 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact118 {r : Register} (b0 : No r 1 false 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact119 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact120 {r : Register} (b0 : No r 1 false 2 4 2) :
    r.X < r.T ∨ r.Y < r.M + -1 + r.M := by
  normalize_fact b0 5

private theorem fact121 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 - r.M < 1 + r.X ∨ 2 * r.T + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact122 {r : Register} (b0 : No r 1 false 2 4 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact123 {r : Register} (b0 : No r 1 false 2 4 0) :
    r.Y - (r.M + -1 + r.M) + 2 * r.n < 1 ∨ r.S + r.T < r.n + r.d + (r.T - r.X) := by
  normalize_fact b0 6

private theorem fact124 {r : Register} (b0 : Yes r 1 false 2 2) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact125 {r : Register} (b0 : Yes r 1 false 2 2) :
    0 < r.Y - (r.M + -1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact126 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact127 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact128 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact129 {r : Register} (b0 : Frame r 1 false 2) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y + 1 ≤ r.M ∨ r.M + -1 + r.M ≤ r.Y := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact130 {r : Register} (b0 : No r 1 false 2 4 2) :
    r.X - r.T < 1 ∨ 2 * (r.S + r.T) < r.M + -1 + r.M - r.Y := by
  normalize_fact b0 6

private theorem fact131 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact132 {r : Register} (b0 : No r 1 false 2 4 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact133 {r : Register} (b0 : No r 1 false 2 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 5

private theorem fact134 {r : Register} (b0 : Yes r 1 false 2 4) :
    0 < r.Y - (r.M + -1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact135 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact136 {r : Register} (b0 : No r 1 false 2 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact137 {r : Register} (b0 : No r 1 false 2 6 2) :
    r.X + r.S ≤ 4 := by
  normalize_fact b0 0

private theorem fact138 {r : Register} (b0 : Yes r 1 false 2 4) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact139 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact140 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact141 {r : Register} (b0 : No r 1 false 2 6 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1 + r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact142 {r : Register} (b0 : Yes r 1 false 2 5) :
    1 < 2 * (r.S + r.T) - (r.Y - r.M + (r.d - r.n)) ∨ r.X + r.S + r.d + 1 ≤ r.S + r.T := by
  normalize_fact b0 1 6

private theorem fact143 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.X + r.S < r.S + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact144 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact145 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact146 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact147 {r : Register} (b0 : No r 1 true 0 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact148 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact149 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact150 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact151 {r : Register} (b0 : Yes r 1 true 0 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact152 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y ≤ r.M + (r.M + 2 * (r.S + r.T) + -2) := by
  normalize_fact b0 1 0

private theorem fact153 {r : Register} (b0 : Yes r 1 true 0 5) :
    r.X + r.S + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact154 {r : Register} (b0 : Frame r 1 true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact155 {r : Register} (b0 : Frame r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact156 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact157 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact158 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact159 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact160 {r : Register} (b0 : No r 1 true 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M)) := by
  normalize_fact b0 0

private theorem fact161 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact162 {r : Register} (b0 : No r 1 true 0 4 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact163 {r : Register} (b0 : No r 1 true 0 4 2) :
    r.X - r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + -1 + r.M - r.Y := by
  normalize_fact b0 5

private theorem fact164 {r : Register} (b0 : Yes r 1 true 0 1) :
    -1 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) ∨ r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact165 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact166 {r : Register} (b0 : Yes r 1 true 0 1) :
    -1 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y + 2 * r.T ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact167 {r : Register} (b0 : No r 1 true 0 4 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + r.n) := by
  normalize_fact b0 0

private theorem fact168 {r : Register} (b0 : No r 1 true 0 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact169 {r : Register} (b0 : Yes r 1 true 0 2) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact170 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact171 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact172 {r : Register} (b0 : Yes r 1 true 0 2) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact173 {r : Register} (b0 : Yes r 1 true 0 5) :
    r.X + r.S + r.n < r.S + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact174 {r : Register} (b0 : Yes r 1 true 0 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact175 {r : Register} (b0 : No r 1 true 0 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) + r.X < -r.S := by
  normalize_fact b0 4

private theorem fact176 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact177 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact178 {r : Register} (b0 : Yes r 1 true 0 4) :
    -3 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact179 {r : Register} (b0 : Yes r 1 true 0 4) :
    -2 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact180 {r : Register} (b0 : Yes r 1 true 0 4) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ -r.d + (r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact181 {r : Register} (b0 : Yes r 1 true 0 4) :
    -1 < r.X - r.T + (r.d + -r.n) ∨ r.M + -1 + r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact182 {r : Register} (b0 : No r 1 true 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact183 {r : Register} (b0 : No r 1 true 0 6 2) :
    r.X + r.S + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact184 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact185 {r : Register} (b0 : No r 1 true 0 6 3) :
    r.S + r.T - (r.X + r.S + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1 + r.M + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact186 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact187 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact188 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact189 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact190 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact191 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact192 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact193 {r : Register} (b0 : No r 1 true 1 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact194 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact195 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact196 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact197 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact198 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact199 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y ≤ r.M + (r.M + 2 * (r.S + r.T) + -2) := by
  normalize_fact b0 1 0

private theorem fact200 {r : Register} (b0 : Yes r 1 true 1 5) :
    r.X + r.S + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact201 {r : Register} (b0 : No r 1 true 1 4 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact202 {r : Register} (b0 : Frame r 1 true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact203 {r : Register} (b0 : Frame r 1 true 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact204 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact205 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact206 {r : Register} (b0 : No r 1 true 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M)) := by
  normalize_fact b0 0

private theorem fact207 {r : Register} (b0 : Yes r 1 true 1 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact208 {r : Register} (b0 : No r 1 true 1 4 2) :
    r.X - r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + -1 + r.M - r.Y := by
  normalize_fact b0 5

private theorem fact209 {r : Register} (b0 : Yes r 1 true 1 1) :
    -1 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) ∨ r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact210 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact211 {r : Register} (b0 : Yes r 1 true 1 1) :
    -1 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y + 2 * r.T ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact212 {r : Register} (b0 : No r 1 true 1 4 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + r.n) := by
  normalize_fact b0 0

private theorem fact213 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact214 {r : Register} (b0 : No r 1 true 1 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact215 {r : Register} (b0 : Yes r 1 true 1 2) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact216 {r : Register} (b0 : Yes r 1 true 1 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact217 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact218 {r : Register} (b0 : Yes r 1 true 1 5) :
    r.X + r.S + r.n < r.S + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact219 {r : Register} (b0 : Yes r 1 true 1 2) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact220 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.Y ≤ 2 * r.S + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact221 {r : Register} (b0 : Yes r 1 true 1 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact222 {r : Register} (b0 : No r 1 true 1 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) + r.X < -r.S := by
  normalize_fact b0 4

private theorem fact223 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact224 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact225 {r : Register} (b0 : Yes r 1 true 1 4) :
    -3 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact226 {r : Register} (b0 : Yes r 1 true 1 4) :
    -2 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact227 {r : Register} (b0 : Yes r 1 true 1 4) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ -r.d + (r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact228 {r : Register} (b0 : Yes r 1 true 1 4) :
    -1 < r.X - r.T + (r.d + -r.n) ∨ r.M + -1 + r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact229 {r : Register} (b0 : Yes r 1 true 1 5) :
    r.X + r.S + r.n < 1 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact230 {r : Register} (b0 : No r 1 true 1 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact231 {r : Register} (b0 : No r 1 true 1 6 2) :
    r.X + r.S + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact232 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact233 {r : Register} (b0 : No r 1 true 1 6 3) :
    r.S + r.T - (r.X + r.S + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1 + r.M + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact234 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact235 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact236 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact237 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact238 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact239 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact240 {r : Register} (b0 : No r 1 true 2 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact241 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact242 {r : Register} (b0 : Yes r 1 true 2 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact243 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.X + r.S + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact244 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact245 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y ≤ r.M + (r.M + 2 * (r.S + r.T) + -2) := by
  normalize_fact b0 1 0

private theorem fact246 {r : Register} (b0 : No r 1 true 2 4 2) :
    r.X - r.T + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact247 {r : Register} (b0 : Frame r 1 true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact248 {r : Register} (b0 : Frame r 1 true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact249 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact250 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact251 {r : Register} (b0 : No r 1 true 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M)) := by
  normalize_fact b0 0

private theorem fact252 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact253 {r : Register} (b0 : Frame r 1 true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact254 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact255 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact256 {r : Register} (b0 : No r 1 true 2 4 2) :
    r.X - r.T + r.n < 0 ∨ 0 < r.n + r.d + (r.M + -1 + r.M - r.Y) := by
  normalize_fact b0 5

private theorem fact257 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact258 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact259 {r : Register} (b0 : Yes r 1 true 2 1) :
    -2 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ∨ r.n + r.d + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y) ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact260 {r : Register} (b0 : Yes r 1 true 2 1) :
    -1 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ∨ r.n + r.d + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M - r.Y) ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact261 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact262 {r : Register} (b0 : Frame r 1 true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact263 {r : Register} (b0 : No r 1 true 2 4 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact264 {r : Register} (b0 : Yes r 1 true 2 5) :
    -4 ≤ r.X + r.S + r.n := by
  normalize_fact b0 2 0

private theorem fact265 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact266 {r : Register} (b0 : No r 1 true 2 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact267 {r : Register} (b0 : Yes r 1 true 2 2) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact268 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact269 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact270 {r : Register} (b0 : Frame r 1 true 2) :
    0 < r.X - r.T + r.n ∨ r.X - r.T + r.n < 0 ∨ r.Y - (r.M + -1 + r.M) + (-r.d - r.n) ≤ -r.M ∨ 0 ≤ r.Y - (r.M + -1 + r.M) + (-r.d - r.n) := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact271 {r : Register} (b0 : No r 1 true 2 4 2) :
    r.X - r.T + r.n < 1 ∨ 2 * (r.S + r.T) < r.n + r.d + (r.M + -1 + r.M - r.Y) := by
  normalize_fact b0 6

private theorem fact272 {r : Register} (b0 : Yes r 1 true 2 2) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact273 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y ≤ 2 * r.S + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact274 {r : Register} (b0 : Yes r 1 true 2 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + r.n := by
  normalize_fact b0 2 0

private theorem fact275 {r : Register} (b0 : No r 1 true 2 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact276 {r : Register} (b0 : No r 1 true 2 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) + r.X < -r.S := by
  normalize_fact b0 4

private theorem fact277 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact278 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact279 {r : Register} (b0 : Yes r 1 true 2 4) :
    -3 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact280 {r : Register} (b0 : Yes r 1 true 2 4) :
    -2 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact281 {r : Register} (b0 : Yes r 1 true 2 4) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ -r.d + (r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact282 {r : Register} (b0 : Yes r 1 true 2 4) :
    0 < r.X - r.T + r.n ∨ r.n + r.d + (r.M + -1 + r.M - r.Y) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact283 {r : Register} (b0 : No r 1 true 2 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact284 {r : Register} (b0 : No r 1 true 2 6 2) :
    r.X + r.S + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact285 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact286 {r : Register} (b0 : No r 1 true 2 6 3) :
    r.S + r.T - (r.X + r.S + (r.d + -r.n)) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1 + r.M + 1) + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact287 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact288 {r : Register} (b0 : Yes r 1 true 2 4) :
    -2 < r.X - r.T + r.n ∨ r.n + r.d + (r.M + -1 + r.M - r.Y) ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact289 {r : Register} (b0 : Yes r 1 true 2 4) :
    -1 < r.X - r.T + r.n ∨ r.n + r.d + (r.M + -1 + r.M - r.Y) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact290 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.Y - r.M < 4 + 2 * (r.S + r.T) ∨ r.X + r.S + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact291 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.Y - r.M < 2 * (r.S + r.T) ∨ r.X + r.S + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact292 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.X + r.S + (r.d + -r.n) < 3 + (r.S + r.T) ∨ r.Y - r.M + 2 * r.d + 1 ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact293 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.X + r.S + (r.d + -r.n) < r.S + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact294 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact295 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact296 {r : Register} (b0 : Frame r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact297 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact298 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact299 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact300 {r : Register} (b0 : No r (-1) false 0 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact301 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact302 {r : Register} (b0 : Yes r (-1) false 0 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact303 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact304 {r : Register} (b0 : Yes r (-1) false 0 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact305 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y - (2 * (r.S + r.T) - 1 + r.M) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact306 {r : Register} (b0 : No r (-1) false 0 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact307 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact308 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact309 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact310 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact311 {r : Register} (b0 : No r (-1) false 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact312 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.Y - r.M + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact313 {r : Register} (b0 : No r (-1) false 0 4 2) :
    r.X ≤ 4 + (r.M - r.S - r.T) := by
  normalize_fact b0 0

private theorem fact314 {r : Register} (b0 : Frame r (-1) false 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact315 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact316 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact317 {r : Register} (b0 : No r (-1) false 0 4 3) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.Y - (r.M - 1 + r.M) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact318 {r : Register} (b0 : Yes r (-1) false 0 1) :
    1 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) ∨ r.X - (r.M + 1 - r.T - 1) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact319 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact320 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X - (r.M + 1 - r.T - 1) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact321 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact322 {r : Register} (b0 : No r (-1) false 0 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M - r.S - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact323 {r : Register} (b0 : Yes r (-1) false 0 2) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact324 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.Y - (r.M - 1 + r.M) + 2 * r.n ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact325 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact326 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact327 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.M < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact328 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.M < 1 + r.X ∨ 2 * (r.S + r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact329 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact330 {r : Register} (b0 : Yes r (-1) false 0 2) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact331 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact332 {r : Register} (b0 : Frame r (-1) false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact333 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact334 {r : Register} (b0 : No r (-1) false 0 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact335 {r : Register} (b0 : No r (-1) false 0 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact336 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact337 {r : Register} (b0 : Yes r (-1) false 0 4) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact338 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y - (r.M - 1 + r.M) + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact339 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.M ≤ r.X + 4 + r.T + r.S := by
  normalize_fact b0 2 0

private theorem fact340 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X - (r.M - r.S - r.T) < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (r.M - 1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact341 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X - (r.M - r.S - r.T) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (r.M - 1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact342 {r : Register} (b0 : No r (-1) false 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M + 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact343 {r : Register} (b0 : No r (-1) false 0 6 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1 + r.M + 1) := by
  normalize_fact b0 6

private theorem fact344 {r : Register} (b0 : No r (-1) false 0 6 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) := by
  normalize_fact b0 0

private theorem fact345 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S - r.T) := by
  normalize_fact b0 3 0

private theorem fact346 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact347 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact348 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact349 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact350 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact351 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact352 {r : Register} (b0 : No r (-1) false 1 4 0) :
    r.Y - (r.M - 1 + r.M) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact353 {r : Register} (b0 : Yes r (-1) false 1 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact354 {r : Register} (b0 : Yes r (-1) false 1 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact355 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact356 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact357 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact358 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y - (2 * (r.S + r.T) - 1 + r.M) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact359 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact360 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact361 {r : Register} (b0 : No r (-1) false 1 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact362 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact363 {r : Register} (b0 : Frame r (-1) false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact364 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact365 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact366 {r : Register} (b0 : No r (-1) false 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact367 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact368 {r : Register} (b0 : No r (-1) false 1 4 2) :
    r.X ≤ 4 + (r.M - r.S - r.T) := by
  normalize_fact b0 0

private theorem fact369 {r : Register} (b0 : No r (-1) false 1 4 3) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.Y - (r.M - 1 + r.M) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact370 {r : Register} (b0 : Yes r (-1) false 1 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n ∨ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact371 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact372 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X - (r.M + 1 - r.T - 1) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact373 {r : Register} (b0 : Frame r (-1) false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact374 {r : Register} (b0 : No r (-1) false 1 4 0) :
    r.Y - (r.M - 1 + r.M) + 2 * r.n < 1 ∨ r.S + r.T < r.X - (r.M - r.S - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact375 {r : Register} (b0 : Yes r (-1) false 1 2) :
    0 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact376 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact377 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact378 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact379 {r : Register} (b0 : Yes r (-1) false 1 2) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact380 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact381 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact382 {r : Register} (b0 : No r (-1) false 1 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + 2 * r.n < 0 ∨ 0 < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact383 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact384 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -4 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact385 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -3 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact386 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -2 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact387 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -1 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact388 {r : Register} (b0 : Yes r (-1) false 1 4) :
    0 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact389 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X - (r.M - r.S - r.T) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (r.M - 1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact390 {r : Register} (b0 : No r (-1) false 1 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact391 {r : Register} (b0 : No r (-1) false 1 6 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1 + r.M + 1) := by
  normalize_fact b0 6

private theorem fact392 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact393 {r : Register} (b0 : No r (-1) false 1 6 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) := by
  normalize_fact b0 0

private theorem fact394 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S - r.T) := by
  normalize_fact b0 3 0

private theorem fact395 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact396 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact397 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact398 {r : Register} (b0 : No r (-1) false 2 4 0) :
    r.Y - (r.M - 1 + r.M) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact399 {r : Register} (b0 : Yes r (-1) false 2 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact400 {r : Register} (b0 : Yes r (-1) false 2 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact401 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact402 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact403 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y - (2 * (r.S + r.T) - 1 + r.M) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact404 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact405 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact406 {r : Register} (b0 : Frame r (-1) false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact407 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact408 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact409 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact410 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact411 {r : Register} (b0 : No r (-1) false 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact412 {r : Register} (b0 : No r (-1) false 2 4 2) :
    r.X ≤ 4 + (r.M - r.S - r.T) := by
  normalize_fact b0 0

private theorem fact413 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact414 {r : Register} (b0 : Frame r (-1) false 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact415 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact416 {r : Register} (b0 : No r (-1) false 2 4 3) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.Y - (r.M - 1 + r.M) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact417 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact418 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X - (r.M + 1 - r.T - 1) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact419 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact420 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact421 {r : Register} (b0 : No r (-1) false 2 4 0) :
    r.Y - (r.M - 1 + r.M) + 2 * r.n < 1 ∨ r.S + r.T < r.X - (r.M - r.S - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact422 {r : Register} (b0 : Yes r (-1) false 2 2) :
    0 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact423 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact424 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact425 {r : Register} (b0 : Yes r (-1) false 2 2) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact426 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact427 {r : Register} (b0 : No r (-1) false 2 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact428 {r : Register} (b0 : No r (-1) false 2 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + 2 * r.n < 0 ∨ 0 < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact429 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact430 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -4 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact431 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -3 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact432 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -2 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact433 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -1 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact434 {r : Register} (b0 : Yes r (-1) false 2 4) :
    0 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact435 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact436 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X - (r.M - r.S - r.T) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (r.M - 1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact437 {r : Register} (b0 : Yes r (-1) false 2 5) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact438 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.M < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 2

private theorem fact439 {r : Register} (b0 : No r (-1) false 2 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact440 {r : Register} (b0 : No r (-1) false 2 6 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1 + r.M + 1) := by
  normalize_fact b0 6

private theorem fact441 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact442 {r : Register} (b0 : No r (-1) false 2 6 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) := by
  normalize_fact b0 0

private theorem fact443 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S - r.T) := by
  normalize_fact b0 3 0

private theorem fact444 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact445 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact446 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact447 {r : Register} (b0 : No r (-1) true 0 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact448 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact449 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact450 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.X - (1 - r.T - r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact451 {r : Register} (b0 : Yes r (-1) true 0 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact452 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact453 {r : Register} (b0 : Yes r (-1) true 0 5) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact454 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact455 {r : Register} (b0 : Frame r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact456 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact457 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact458 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact459 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact460 {r : Register} (b0 : No r (-1) true 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M)) := by
  normalize_fact b0 0

private theorem fact461 {r : Register} (b0 : No r (-1) true 0 4 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact462 {r : Register} (b0 : Frame r (-1) true 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact463 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact464 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact465 {r : Register} (b0 : No r (-1) true 0 4 3) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + r.n ∨ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact466 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact467 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact468 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact469 {r : Register} (b0 : No r (-1) true 0 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M - r.S - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact470 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact471 {r : Register} (b0 : Yes r (-1) true 0 2) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact472 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y ≤ 2 * r.S + 4 + (r.M - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact473 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact474 {r : Register} (b0 : Yes r (-1) true 0 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact475 {r : Register} (b0 : Yes r (-1) true 0 5) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact476 {r : Register} (b0 : Yes r (-1) true 0 5) :
    0 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact477 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact478 {r : Register} (b0 : Frame r (-1) true 0) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + r.n ∨ r.X - (r.M - r.S - r.T) + r.n < r.S + r.T ∨ r.M + (r.Y - (r.M - 1 + r.M) + (-r.d - r.n)) ≤ 1 ∨ 1 ≤ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) := by
  normalize_fact gap b0 4 3 0 (-1) 0

private theorem fact479 {r : Register} (b0 : No r (-1) true 0 4 3) :
    r.S + r.T - (r.X - (r.M - r.S - r.T) + r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y - (r.M - 1 + r.M) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact480 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact481 {r : Register} (b0 : No r (-1) true 0 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact482 {r : Register} (b0 : No r (-1) true 0 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact483 {r : Register} (b0 : No r (-1) true 0 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact484 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact485 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact486 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -3 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact487 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -2 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact488 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact489 {r : Register} (b0 : Yes r (-1) true 0 4) :
    0 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact490 {r : Register} (b0 : Yes r (-1) true 0 4) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact491 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X - (r.M - r.S - r.T) + r.n < r.S + r.T ∨ 1 ≤ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact492 {r : Register} (b0 : Yes r (-1) true 0 5) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact493 {r : Register} (b0 : No r (-1) true 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact494 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact495 {r : Register} (b0 : No r (-1) true 0 6 2) :
    r.X - r.M + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1 + r.M + 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact496 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X - (r.M - r.S - r.T) + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact497 {r : Register} (b0 : Yes r (-1) true 0 5) :
    r.Y - r.M < 2 * (r.S + r.T) ∨ 1 ≤ r.X - r.M := by
  normalize_fact b0 1 5

private theorem fact498 {r : Register} (b0 : No r (-1) true 0 6 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + r.n) := by
  normalize_fact b0 0

private theorem fact499 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X - (r.M - r.S - r.T) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact500 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact501 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact502 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact503 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact504 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact505 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact506 {r : Register} (b0 : No r (-1) true 1 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact507 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact508 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact509 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.X - (1 - r.T - r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact510 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact511 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact512 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact513 {r : Register} (b0 : Yes r (-1) true 1 5) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact514 {r : Register} (b0 : No r (-1) true 1 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact515 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact516 {r : Register} (b0 : Frame r (-1) true 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact517 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact518 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact519 {r : Register} (b0 : No r (-1) true 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M)) := by
  normalize_fact b0 0

private theorem fact520 {r : Register} (b0 : Yes r (-1) true 1 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact521 {r : Register} (b0 : No r (-1) true 1 4 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact522 {r : Register} (b0 : No r (-1) true 1 4 3) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + r.n ∨ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact523 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact524 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact525 {r : Register} (b0 : No r (-1) true 1 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M - r.S - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact526 {r : Register} (b0 : Yes r (-1) true 1 2) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact527 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.Y ≤ 2 * r.S + 4 + (r.M - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact528 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact529 {r : Register} (b0 : Yes r (-1) true 1 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact530 {r : Register} (b0 : Yes r (-1) true 1 5) :
    0 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact531 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact532 {r : Register} (b0 : Yes r (-1) true 1 2) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact533 {r : Register} (b0 : Frame r (-1) true 1) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + r.n ∨ r.X - (r.M - r.S - r.T) + r.n < r.S + r.T ∨ r.M + (r.Y - (r.M - 1 + r.M) + (-r.d - r.n)) ≤ 1 ∨ 1 ≤ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) := by
  normalize_fact gap b0 4 3 0 (-1) 0

private theorem fact534 {r : Register} (b0 : No r (-1) true 1 4 3) :
    r.S + r.T - (r.X - (r.M - r.S - r.T) + r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y - (r.M - 1 + r.M) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact535 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact536 {r : Register} (b0 : Frame r (-1) true 1) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact537 {r : Register} (b0 : Frame r (-1) true 1) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact538 {r : Register} (b0 : No r (-1) true 1 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact539 {r : Register} (b0 : No r (-1) true 1 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact540 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact541 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact542 {r : Register} (b0 : Yes r (-1) true 1 4) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact543 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X - (r.M - r.S - r.T) + r.n < r.S + r.T ∨ 1 ≤ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact544 {r : Register} (b0 : Yes r (-1) true 1 5) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact545 {r : Register} (b0 : No r (-1) true 1 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact546 {r : Register} (b0 : No r (-1) true 1 6 2) :
    r.X - r.M + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1 + r.M + 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact547 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (r.M - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact548 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X - (r.M - r.S - r.T) + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact549 {r : Register} (b0 : Yes r (-1) true 1 5) :
    r.Y - r.M < 2 * (r.S + r.T) ∨ 1 ≤ r.X - r.M := by
  normalize_fact b0 1 5

private theorem fact550 {r : Register} (b0 : No r (-1) true 1 6 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + r.n) := by
  normalize_fact b0 0

private theorem fact551 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X - (r.M - r.S - r.T) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact552 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact553 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact554 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact555 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact556 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact557 {r : Register} (b0 : No r (-1) true 2 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact558 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact559 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact560 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact561 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact562 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact563 {r : Register} (b0 : No r (-1) true 2 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact564 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact565 {r : Register} (b0 : Frame r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact566 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact567 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact568 {r : Register} (b0 : No r (-1) true 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M)) := by
  normalize_fact b0 0

private theorem fact569 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact570 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact571 {r : Register} (b0 : No r (-1) true 2 4 2) :
    r.X - (r.M - r.S - r.T) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact572 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + r.n := by
  normalize_fact b0 2 0

private theorem fact573 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.X - r.M + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact574 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact575 {r : Register} (b0 : No r (-1) true 2 4 3) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + (r.d + -r.n) ∨ r.Y - (r.M - 1 + r.M) + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact576 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact577 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact578 {r : Register} (b0 : No r (-1) true 2 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M - r.S - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact579 {r : Register} (b0 : Yes r (-1) true 2 2) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact580 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact581 {r : Register} (b0 : Yes r (-1) true 2 2) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact582 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y ≤ 2 * r.S + 4 + (r.M - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact583 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact584 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact585 {r : Register} (b0 : Yes r (-1) true 2 5) :
    0 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact586 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact587 {r : Register} (b0 : No r (-1) true 2 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact588 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact589 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact590 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -3 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact591 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -2 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact592 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact593 {r : Register} (b0 : Yes r (-1) true 2 4) :
    0 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact594 {r : Register} (b0 : Yes r (-1) true 2 4) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact595 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (r.M - 1 + r.M) + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact596 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -4 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(4 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact597 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -3 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact598 {r : Register} (b0 : No r (-1) true 2 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact599 {r : Register} (b0 : Frame r (-1) true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact600 {r : Register} (b0 : No r (-1) true 2 6 2) :
    r.X - r.M + r.n < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1 + r.M + 1) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact601 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (r.M - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact602 {r : Register} (b0 : No r (-1) true 2 6 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact603 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem cell_p00_0_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 n; have f7 := fact7 q; have f8 := fact8 p; have f9 := fact9 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact10 q; have f6 := fact11 q; have f7 := fact7 q; have f8 := fact9 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact12 n; have f6 := fact10 q; have f7 := fact11 q; have f8 := fact7 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h; have f4 := fact5 h
  have f5 := fact10 q; have f6 := fact11 q; have f7 := fact7 q; have f8 := fact9 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 4 0) : False := by
  have f0 := fact13 h; have f1 := fact14 h; have f2 := fact6 n; have f3 := fact15 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 1) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact17 n; have f6 := fact15 q; have f7 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact19 h; have f3 := fact3 h
  have f4 := fact13 h; have f5 := fact14 h; have f6 := fact20 n; have f7 := fact15 q
  have f8 := fact21 q; have f9 := fact22 q; have f10 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 3) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact13 h; have f6 := fact23 n; have f7 := fact15 q
  have f8 := fact18 p; have f9 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 0) : False := by
  have f0 := fact24 h; have f1 := fact0 h; have f2 := fact16 h; have f3 := fact25 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact13 h; have f7 := fact14 h
  have f8 := fact26 h; have f9 := fact27 n; have f10 := fact28 q; have f11 := fact29 q
  have f12 := fact30 q; have f13 := fact8 p; have f14 := fact9 p; have f15 := fact31 p
  have f16 := fact32 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 1) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact17 n; have f6 := fact29 q; have f7 := fact30 q
  have f8 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact13 h
  have f8 := fact33 h; have f9 := fact20 n; have f10 := fact34 n; have f11 := fact35 q
  have f12 := fact29 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 4 3) : False := by
  have f0 := fact13 h; have f1 := fact14 h; have f2 := fact23 n; have f3 := fact30 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact36 q; have f6 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact36 q; have f6 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact12 n; have f6 := fact36 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact5 h; have f5 := fact36 q; have f6 := fact9 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 0) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact19 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact14 h
  have f8 := fact37 n; have f9 := fact38 q; have f10 := fact39 q; have f11 := fact40 q
  have f12 := fact41 q; have f13 := fact42 q; have f14 := fact43 q; have f15 := fact18 p
  have f16 := fact9 p; have f17 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_1 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 1) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact44 n; have f7 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 2) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact3 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact45 n; have f7 := fact38 q
  have f8 := fact46 q; have f9 := fact18 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 3) : False := by
  have f0 := fact24 h; have f1 := fact47 h; have f2 := fact0 h; have f3 := fact16 h
  have f4 := fact1 h; have f5 := fact19 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact5 h; have f9 := fact14 h; have f10 := fact26 h; have f11 := fact48 n
  have f12 := fact38 q; have f13 := fact39 q; have f14 := fact40 q; have f15 := fact41 q
  have f16 := fact42 q; have f17 := fact43 q; have f18 := fact49 q; have f19 := fact8 p
  have f20 := fact18 p; have f21 := fact50 p; have f22 := fact51 p; have f23 := fact52 p
  have f24 := fact53 p; have f25 := fact54 p; have f26 := fact9 p; have f27 := fact32 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  close_case

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r false 0) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r false 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p00_0_0 h q p n
    · exact cell_p00_0_1 h q p
    · exact cell_p00_0_2 h q n
    · exact cell_p00_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p00_1_0 h q n
    · exact cell_p00_1_1 h q p n
    · exact cell_p00_1_2 h q p n
    · exact cell_p00_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p00_2_0 h q p n
    · exact cell_p00_2_1 h q p n
    · exact cell_p00_2_2 h q n
    · exact cell_p00_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p00_3_0 h q p
    · exact cell_p00_3_1 h q p
    · exact cell_p00_3_2 h q n
    · exact cell_p00_3_3 h q p

private theorem std_p00 {r : Register} (h : Frame r 1 false 0)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r false 0) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r false 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 6).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p00_4_0 h q p n
  · exact cell_p00_4_1 h p n
  · exact cell_p00_4_2 h q p n
  · exact cell_p00_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 4 0) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact58 h
  have f4 := fact59 h; have f5 := fact60 h; have f6 := fact61 n; have f7 := fact62 q
  have f8 := fact63 q; have f9 := fact64 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact65 h
  have f4 := fact58 h; have f5 := fact59 h; have f6 := fact60 h; have f7 := fact62 q
  have f8 := fact66 q; have f9 := fact63 q; have f10 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 4 2) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact58 h
  have f4 := fact59 h; have f5 := fact60 h; have f6 := fact68 h; have f7 := fact69 n
  have f8 := fact62 q; have f9 := fact66 q; have f10 := fact63 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact65 h
  have f4 := fact58 h; have f5 := fact59 h; have f6 := fact60 h; have f7 := fact62 q
  have f8 := fact66 q; have f9 := fact63 q; have f10 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 4 0) : False := by
  have f0 := fact70 h; have f1 := fact71 h; have f2 := fact61 n; have f3 := fact72 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 1) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact73 h
  have f4 := fact65 h; have f5 := fact58 h; have f6 := fact59 h; have f7 := fact74 n
  have f8 := fact72 q; have f9 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 2) : False := by
  have f0 := fact55 h; have f1 := fact76 h; have f2 := fact56 h; have f3 := fact57 h
  have f4 := fact73 h; have f5 := fact65 h; have f6 := fact58 h; have f7 := fact59 h
  have f8 := fact70 h; have f9 := fact69 n; have f10 := fact77 n; have f11 := fact72 q
  have f12 := fact78 q; have f13 := fact79 q; have f14 := fact80 q; have f15 := fact75 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 3) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact73 h
  have f4 := fact65 h; have f5 := fact58 h; have f6 := fact59 h; have f7 := fact70 h
  have f8 := fact81 n; have f9 := fact72 q; have f10 := fact75 p; have f11 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 0) : False := by
  have f0 := fact55 h; have f1 := fact82 h; have f2 := fact56 h; have f3 := fact57 h
  have f4 := fact73 h; have f5 := fact65 h; have f6 := fact58 h; have f7 := fact59 h
  have f8 := fact60 h; have f9 := fact83 n; have f10 := fact84 q; have f11 := fact85 q
  have f12 := fact86 q; have f13 := fact87 q; have f14 := fact88 q; have f15 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 1) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact73 h
  have f4 := fact65 h; have f5 := fact58 h; have f6 := fact59 h; have f7 := fact74 n
  have f8 := fact87 q; have f9 := fact88 q; have f10 := fact75 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 4 2) : False := by
  have f0 := fact76 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact73 h
  have f4 := fact58 h; have f5 := fact59 h; have f6 := fact60 h; have f7 := fact70 h
  have f8 := fact68 h; have f9 := fact89 h; have f10 := fact77 n; have f11 := fact90 n
  have f12 := fact84 q; have f13 := fact87 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 3) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact73 h
  have f4 := fact58 h; have f5 := fact59 h; have f6 := fact60 h; have f7 := fact81 n
  have f8 := fact84 q; have f9 := fact86 q; have f10 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact73 h
  have f4 := fact58 h; have f5 := fact59 h; have f6 := fact91 q; have f7 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact73 h
  have f4 := fact58 h; have f5 := fact59 h; have f6 := fact91 q; have f7 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 4 2) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact73 h
  have f4 := fact58 h; have f5 := fact59 h; have f6 := fact69 n; have f7 := fact91 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact73 h
  have f4 := fact58 h; have f5 := fact59 h; have f6 := fact91 q; have f7 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 0) : False := by
  have f0 := fact55 h; have f1 := fact76 h; have f2 := fact56 h; have f3 := fact57 h
  have f4 := fact73 h; have f5 := fact65 h; have f6 := fact58 h; have f7 := fact59 h
  have f8 := fact60 h; have f9 := fact92 n; have f10 := fact93 q; have f11 := fact94 q
  have f12 := fact95 q; have f13 := fact75 p; have f14 := fact67 p; have f15 := fact96 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_1 {r : Register} (h : Frame r 1 false 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 1) : False := by
  have f0 := fact56 h; have f1 := fact57 h; have f2 := fact73 h; have f3 := fact65 h
  have f4 := fact58 h; have f5 := fact59 h; have f6 := fact60 h; have f7 := fact97 n
  have f8 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 2) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact73 h
  have f4 := fact65 h; have f5 := fact58 h; have f6 := fact59 h; have f7 := fact60 h
  have f8 := fact98 n; have f9 := fact93 q; have f10 := fact99 q; have f11 := fact75 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 3) : False := by
  have f0 := fact76 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact73 h
  have f4 := fact58 h; have f5 := fact59 h; have f6 := fact60 h; have f7 := fact100 n
  have f8 := fact93 q; have f9 := fact95 q; have f10 := fact75 p; have f11 := fact101 p
  have f12 := fact96 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r false 1) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r false 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p01_0_0 h q n
    · exact cell_p01_0_1 h q p
    · exact cell_p01_0_2 h q n
    · exact cell_p01_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p01_1_0 h q n
    · exact cell_p01_1_1 h q p n
    · exact cell_p01_1_2 h q p n
    · exact cell_p01_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p01_2_0 h q p n
    · exact cell_p01_2_1 h q p n
    · exact cell_p01_2_2 h q n
    · exact cell_p01_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p01_3_0 h q p
    · exact cell_p01_3_1 h q p
    · exact cell_p01_3_2 h q n
    · exact cell_p01_3_3 h q p

private theorem std_p01 {r : Register} (h : Frame r 1 false 1)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r false 1) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r false 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 6).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p01_4_0 h q p n
  · exact cell_p01_4_1 h p n
  · exact cell_p01_4_2 h q p n
  · exact cell_p01_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 0) : False := by
  have f0 := fact102 h; have f1 := fact103 h; have f2 := fact104 h; have f3 := fact105 n
  have f4 := fact106 q; have f5 := fact107 q; have f6 := fact108 q; have f7 := fact109 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact102 h; have f1 := fact103 h; have f2 := fact104 h; have f3 := fact106 q
  have f4 := fact110 q; have f5 := fact107 q; have f6 := fact111 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact102 h; have f1 := fact103 h; have f2 := fact104 h; have f3 := fact106 q
  have f4 := fact110 q; have f5 := fact107 q; have f6 := fact111 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact102 h; have f1 := fact103 h; have f2 := fact104 h; have f3 := fact106 q
  have f4 := fact110 q; have f5 := fact107 q; have f6 := fact111 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 4 0) : False := by
  have f0 := fact112 h; have f1 := fact113 h; have f2 := fact105 n; have f3 := fact114 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 1) : False := by
  have f0 := fact102 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact103 h
  have f4 := fact117 h; have f5 := fact118 n; have f6 := fact114 q; have f7 := fact109 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 2) : False := by
  have f0 := fact119 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact117 h
  have f4 := fact104 h; have f5 := fact112 h; have f6 := fact113 h; have f7 := fact120 n
  have f8 := fact114 q; have f9 := fact121 q; have f10 := fact109 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 3) : False := by
  have f0 := fact102 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact103 h
  have f4 := fact117 h; have f5 := fact112 h; have f6 := fact122 n; have f7 := fact114 q
  have f8 := fact109 p; have f9 := fact111 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 0) : False := by
  have f0 := fact102 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact103 h
  have f4 := fact117 h; have f5 := fact104 h; have f6 := fact123 n; have f7 := fact124 q
  have f8 := fact125 q; have f9 := fact126 q; have f10 := fact127 q; have f11 := fact128 q
  have f12 := fact111 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 1) : False := by
  have f0 := fact102 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact103 h
  have f4 := fact117 h; have f5 := fact118 n; have f6 := fact127 q; have f7 := fact128 q
  have f8 := fact109 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 4 2) : False := by
  have f0 := fact119 h; have f1 := fact102 h; have f2 := fact115 h; have f3 := fact116 h
  have f4 := fact103 h; have f5 := fact117 h; have f6 := fact104 h; have f7 := fact112 h
  have f8 := fact129 h; have f9 := fact120 n; have f10 := fact130 n; have f11 := fact124 q
  have f12 := fact127 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 3) : False := by
  have f0 := fact102 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact103 h
  have f4 := fact117 h; have f5 := fact104 h; have f6 := fact122 n; have f7 := fact124 q
  have f8 := fact109 p; have f9 := fact111 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact102 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact103 h
  have f4 := fact117 h; have f5 := fact131 q; have f6 := fact111 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact102 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact103 h
  have f4 := fact117 h; have f5 := fact131 q; have f6 := fact111 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 4 2) : False := by
  have f0 := fact102 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact103 h
  have f4 := fact117 h; have f5 := fact132 n; have f6 := fact131 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact102 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact103 h
  have f4 := fact117 h; have f5 := fact131 q; have f6 := fact111 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 0) : False := by
  have f0 := fact119 h; have f1 := fact102 h; have f2 := fact115 h; have f3 := fact116 h
  have f4 := fact103 h; have f5 := fact117 h; have f6 := fact104 h; have f7 := fact112 h
  have f8 := fact133 n; have f9 := fact134 q; have f10 := fact135 q; have f11 := fact111 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_1 {r : Register} (h : Frame r 1 false 2) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 1) : False := by
  have f0 := fact102 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact103 h
  have f4 := fact117 h; have f5 := fact104 h; have f6 := fact136 n; have f7 := fact109 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 2) : False := by
  have f0 := fact102 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact103 h
  have f4 := fact117 h; have f5 := fact104 h; have f6 := fact137 n; have f7 := fact138 q
  have f8 := fact135 q; have f9 := fact109 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 3) : False := by
  have f0 := fact102 h; have f1 := fact115 h; have f2 := fact116 h; have f3 := fact139 h
  have f4 := fact103 h; have f5 := fact117 h; have f6 := fact104 h; have f7 := fact140 h
  have f8 := fact141 n; have f9 := fact138 q; have f10 := fact135 q; have f11 := fact142 p
  have f12 := fact143 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r false 2) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r false 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p02_0_0 h q p n
    · exact cell_p02_0_1 h q p
    · exact cell_p02_0_2 h q p
    · exact cell_p02_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p02_1_0 h q n
    · exact cell_p02_1_1 h q p n
    · exact cell_p02_1_2 h q p n
    · exact cell_p02_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p02_2_0 h q p n
    · exact cell_p02_2_1 h q p n
    · exact cell_p02_2_2 h q n
    · exact cell_p02_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p02_3_0 h q p
    · exact cell_p02_3_1 h q p
    · exact cell_p02_3_2 h q n
    · exact cell_p02_3_3 h q p

private theorem std_p02 {r : Register} (h : Frame r 1 false 2)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r false 2) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r false 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 6).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p02_4_0 h q p n
  · exact cell_p02_4_1 h p n
  · exact cell_p02_4_2 h q p n
  · exact cell_p02_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 0) : False := by
  have f0 := fact144 h; have f1 := fact145 h; have f2 := fact146 h; have f3 := fact147 n
  have f4 := fact148 q; have f5 := fact149 q; have f6 := fact150 q; have f7 := fact151 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact144 h; have f1 := fact145 h; have f2 := fact146 h; have f3 := fact148 q
  have f4 := fact152 q; have f5 := fact149 q; have f6 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact144 h; have f1 := fact145 h; have f2 := fact146 h; have f3 := fact148 q
  have f4 := fact152 q; have f5 := fact149 q; have f6 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact144 h; have f1 := fact145 h; have f2 := fact146 h; have f3 := fact148 q
  have f4 := fact152 q; have f5 := fact149 q; have f6 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 4 0) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact147 n; have f3 := fact156 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 1) : False := by
  have f0 := fact157 h; have f1 := fact158 h; have f2 := fact144 h; have f3 := fact159 h
  have f4 := fact146 h; have f5 := fact160 n; have f6 := fact156 q; have f7 := fact151 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 2) : False := by
  have f0 := fact157 h; have f1 := fact158 h; have f2 := fact144 h; have f3 := fact161 h
  have f4 := fact159 h; have f5 := fact145 h; have f6 := fact146 h; have f7 := fact154 h
  have f8 := fact162 n; have f9 := fact163 n; have f10 := fact156 q; have f11 := fact164 q
  have f12 := fact165 q; have f13 := fact166 q; have f14 := fact151 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 3) : False := by
  have f0 := fact157 h; have f1 := fact158 h; have f2 := fact144 h; have f3 := fact159 h
  have f4 := fact146 h; have f5 := fact154 h; have f6 := fact167 n; have f7 := fact156 q
  have f8 := fact151 p; have f9 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 0) : False := by
  have f0 := fact158 h; have f1 := fact144 h; have f2 := fact145 h; have f3 := fact146 h
  have f4 := fact168 n; have f5 := fact169 q; have f6 := fact170 q; have f7 := fact171 q
  have f8 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 1) : False := by
  have f0 := fact157 h; have f1 := fact158 h; have f2 := fact144 h; have f3 := fact159 h
  have f4 := fact146 h; have f5 := fact160 n; have f6 := fact170 q; have f7 := fact171 q
  have f8 := fact151 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 2) : False := by
  have f0 := fact158 h; have f1 := fact144 h; have f2 := fact145 h; have f3 := fact146 h
  have f4 := fact162 n; have f5 := fact163 n; have f6 := fact172 q; have f7 := fact169 q
  have f8 := fact170 q; have f9 := fact171 q; have f10 := fact173 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 4 3) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact167 n; have f3 := fact171 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact157 h; have f1 := fact158 h; have f2 := fact144 h; have f3 := fact159 h
  have f4 := fact146 h; have f5 := fact174 q; have f6 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact157 h; have f1 := fact158 h; have f2 := fact144 h; have f3 := fact159 h
  have f4 := fact146 h; have f5 := fact174 q; have f6 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 4 2) : False := by
  have f0 := fact157 h; have f1 := fact158 h; have f2 := fact144 h; have f3 := fact159 h
  have f4 := fact146 h; have f5 := fact162 n; have f6 := fact174 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact157 h; have f1 := fact158 h; have f2 := fact144 h; have f3 := fact159 h
  have f4 := fact146 h; have f5 := fact174 q; have f6 := fact153 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 0) : False := by
  have f0 := fact157 h; have f1 := fact158 h; have f2 := fact144 h; have f3 := fact159 h
  have f4 := fact145 h; have f5 := fact146 h; have f6 := fact175 n; have f7 := fact176 q
  have f8 := fact177 q; have f9 := fact178 q; have f10 := fact179 q; have f11 := fact180 q
  have f12 := fact181 q; have f13 := fact151 p; have f14 := fact153 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_1 {r : Register} (h : Frame r 1 true 0) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 1) : False := by
  have f0 := fact157 h; have f1 := fact158 h; have f2 := fact144 h; have f3 := fact159 h
  have f4 := fact145 h; have f5 := fact146 h; have f6 := fact182 n; have f7 := fact151 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 2) : False := by
  have f0 := fact157 h; have f1 := fact158 h; have f2 := fact144 h; have f3 := fact159 h
  have f4 := fact145 h; have f5 := fact146 h; have f6 := fact183 n; have f7 := fact176 q
  have f8 := fact184 q; have f9 := fact151 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 3) : False := by
  have f0 := fact157 h; have f1 := fact158 h; have f2 := fact144 h; have f3 := fact159 h
  have f4 := fact145 h; have f5 := fact146 h; have f6 := fact185 n; have f7 := fact176 q
  have f8 := fact186 q; have f9 := fact173 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r true 0) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r true 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p10_0_0 h q p n
    · exact cell_p10_0_1 h q p
    · exact cell_p10_0_2 h q p
    · exact cell_p10_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p10_1_0 h q n
    · exact cell_p10_1_1 h q p n
    · exact cell_p10_1_2 h q p n
    · exact cell_p10_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p10_2_0 h q p n
    · exact cell_p10_2_1 h q p n
    · exact cell_p10_2_2 h q p n
    · exact cell_p10_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p10_3_0 h q p
    · exact cell_p10_3_1 h q p
    · exact cell_p10_3_2 h q n
    · exact cell_p10_3_3 h q p

private theorem std_p10 {r : Register} (h : Frame r 1 true 0)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r true 0) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r true 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 6).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p10_4_0 h q p n
  · exact cell_p10_4_1 h p n
  · exact cell_p10_4_2 h q p n
  · exact cell_p10_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 4 0) : False := by
  have f0 := fact187 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact191 h; have f5 := fact192 h; have f6 := fact193 n; have f7 := fact194 q
  have f8 := fact195 q; have f9 := fact196 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact197 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact198 h
  have f4 := fact190 h; have f5 := fact191 h; have f6 := fact192 h; have f7 := fact194 q
  have f8 := fact199 q; have f9 := fact195 q; have f10 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 4 2) : False := by
  have f0 := fact197 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact198 h
  have f4 := fact190 h; have f5 := fact191 h; have f6 := fact192 h; have f7 := fact201 n
  have f8 := fact194 q; have f9 := fact199 q; have f10 := fact195 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact197 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact198 h
  have f4 := fact190 h; have f5 := fact191 h; have f6 := fact192 h; have f7 := fact194 q
  have f8 := fact199 q; have f9 := fact195 q; have f10 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 4 0) : False := by
  have f0 := fact202 h; have f1 := fact203 h; have f2 := fact193 n; have f3 := fact204 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 1) : False := by
  have f0 := fact197 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact205 h
  have f4 := fact198 h; have f5 := fact190 h; have f6 := fact191 h; have f7 := fact206 n
  have f8 := fact204 q; have f9 := fact207 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 2) : False := by
  have f0 := fact197 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact189 h
  have f4 := fact205 h; have f5 := fact198 h; have f6 := fact190 h; have f7 := fact191 h
  have f8 := fact192 h; have f9 := fact202 h; have f10 := fact201 n; have f11 := fact208 n
  have f12 := fact204 q; have f13 := fact209 q; have f14 := fact210 q; have f15 := fact211 q
  have f16 := fact207 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 3) : False := by
  have f0 := fact197 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact205 h
  have f4 := fact198 h; have f5 := fact190 h; have f6 := fact191 h; have f7 := fact202 h
  have f8 := fact212 n; have f9 := fact204 q; have f10 := fact207 p; have f11 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 0) : False := by
  have f0 := fact188 h; have f1 := fact205 h; have f2 := fact198 h; have f3 := fact190 h
  have f4 := fact192 h; have f5 := fact213 h; have f6 := fact214 n; have f7 := fact215 q
  have f8 := fact216 q; have f9 := fact217 q; have f10 := fact200 p; have f11 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 1) : False := by
  have f0 := fact197 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact205 h
  have f4 := fact198 h; have f5 := fact190 h; have f6 := fact191 h; have f7 := fact206 n
  have f8 := fact216 q; have f9 := fact217 q; have f10 := fact207 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 2) : False := by
  have f0 := fact188 h; have f1 := fact205 h; have f2 := fact198 h; have f3 := fact190 h
  have f4 := fact192 h; have f5 := fact213 h; have f6 := fact201 n; have f7 := fact208 n
  have f8 := fact215 q; have f9 := fact216 q; have f10 := fact217 q; have f11 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 3) : False := by
  have f0 := fact197 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact205 h
  have f4 := fact190 h; have f5 := fact191 h; have f6 := fact192 h; have f7 := fact212 n
  have f8 := fact219 q; have f9 := fact220 q; have f10 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact197 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact205 h
  have f4 := fact190 h; have f5 := fact191 h; have f6 := fact221 q; have f7 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact197 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact205 h
  have f4 := fact190 h; have f5 := fact191 h; have f6 := fact221 q; have f7 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 4 2) : False := by
  have f0 := fact197 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact205 h
  have f4 := fact190 h; have f5 := fact191 h; have f6 := fact201 n; have f7 := fact221 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact197 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact205 h
  have f4 := fact190 h; have f5 := fact191 h; have f6 := fact221 q; have f7 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 0) : False := by
  have f0 := fact197 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact189 h
  have f4 := fact205 h; have f5 := fact198 h; have f6 := fact190 h; have f7 := fact191 h
  have f8 := fact192 h; have f9 := fact213 h; have f10 := fact222 n; have f11 := fact223 q
  have f12 := fact224 q; have f13 := fact225 q; have f14 := fact226 q; have f15 := fact227 q
  have f16 := fact228 q; have f17 := fact207 p; have f18 := fact200 p; have f19 := fact229 p
  have f20 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_1 {r : Register} (h : Frame r 1 true 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 1) : False := by
  have f0 := fact188 h; have f1 := fact189 h; have f2 := fact205 h; have f3 := fact198 h
  have f4 := fact190 h; have f5 := fact191 h; have f6 := fact192 h; have f7 := fact230 n
  have f8 := fact207 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 2) : False := by
  have f0 := fact197 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact205 h
  have f4 := fact198 h; have f5 := fact190 h; have f6 := fact191 h; have f7 := fact192 h
  have f8 := fact231 n; have f9 := fact223 q; have f10 := fact232 q; have f11 := fact207 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 3) : False := by
  have f0 := fact197 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact189 h
  have f4 := fact205 h; have f5 := fact190 h; have f6 := fact191 h; have f7 := fact192 h
  have f8 := fact233 n; have f9 := fact223 q; have f10 := fact234 q; have f11 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r true 1) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r true 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p11_0_0 h q n
    · exact cell_p11_0_1 h q p
    · exact cell_p11_0_2 h q n
    · exact cell_p11_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p11_1_0 h q n
    · exact cell_p11_1_1 h q p n
    · exact cell_p11_1_2 h q p n
    · exact cell_p11_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p11_2_0 h q p n
    · exact cell_p11_2_1 h q p n
    · exact cell_p11_2_2 h q p n
    · exact cell_p11_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p11_3_0 h q p
    · exact cell_p11_3_1 h q p
    · exact cell_p11_3_2 h q n
    · exact cell_p11_3_3 h q p

private theorem std_p11 {r : Register} (h : Frame r 1 true 1)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r true 1) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r true 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 6).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p11_4_0 h q p n
  · exact cell_p11_4_1 h p n
  · exact cell_p11_4_2 h q p n
  · exact cell_p11_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 0) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact237 h; have f3 := fact238 h
  have f4 := fact239 h; have f5 := fact240 n; have f6 := fact241 q; have f7 := fact242 p
  have f8 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact237 h; have f3 := fact238 h
  have f4 := fact239 h; have f5 := fact244 q; have f6 := fact245 q; have f7 := fact241 q
  have f8 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 4 2) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact237 h; have f3 := fact238 h
  have f4 := fact239 h; have f5 := fact246 n; have f6 := fact244 q; have f7 := fact245 q
  have f8 := fact241 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact237 h; have f3 := fact238 h
  have f4 := fact239 h; have f5 := fact244 q; have f6 := fact245 q; have f7 := fact241 q
  have f8 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 4 0) : False := by
  have f0 := fact247 h; have f1 := fact248 h; have f2 := fact240 n; have f3 := fact249 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 1) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact250 h; have f3 := fact237 h
  have f4 := fact238 h; have f5 := fact251 n; have f6 := fact249 q; have f7 := fact252 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 2) : False := by
  have f0 := fact250 h; have f1 := fact253 h; have f2 := fact254 h; have f3 := fact237 h
  have f4 := fact255 h; have f5 := fact247 h; have f6 := fact248 h; have f7 := fact256 n
  have f8 := fact249 q; have f9 := fact257 q; have f10 := fact258 q; have f11 := fact259 q
  have f12 := fact260 q; have f13 := fact261 q; have f14 := fact252 p; have f15 := fact243 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 3) : False := by
  have f0 := fact262 h; have f1 := fact235 h; have f2 := fact236 h; have f3 := fact250 h
  have f4 := fact237 h; have f5 := fact238 h; have f6 := fact247 h; have f7 := fact263 n
  have f8 := fact261 q; have f9 := fact264 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 0) : False := by
  have f0 := fact265 h; have f1 := fact235 h; have f2 := fact250 h; have f3 := fact237 h
  have f4 := fact239 h; have f5 := fact266 n; have f6 := fact267 q; have f7 := fact268 q
  have f8 := fact269 q; have f9 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 1) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact250 h; have f3 := fact237 h
  have f4 := fact238 h; have f5 := fact251 n; have f6 := fact268 q; have f7 := fact269 q
  have f8 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 4 2) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact250 h; have f3 := fact237 h
  have f4 := fact238 h; have f5 := fact239 h; have f6 := fact270 h; have f7 := fact256 n
  have f8 := fact271 n; have f9 := fact272 q; have f10 := fact273 q; have f11 := fact268 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 3) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact250 h; have f3 := fact237 h
  have f4 := fact238 h; have f5 := fact239 h; have f6 := fact263 n; have f7 := fact272 q
  have f8 := fact252 p; have f9 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact250 h; have f3 := fact237 h
  have f4 := fact238 h; have f5 := fact274 q; have f6 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact250 h; have f3 := fact237 h
  have f4 := fact238 h; have f5 := fact274 q; have f6 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 4 2) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact250 h; have f3 := fact237 h
  have f4 := fact238 h; have f5 := fact246 n; have f6 := fact274 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact250 h; have f3 := fact237 h
  have f4 := fact238 h; have f5 := fact274 q; have f6 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 0) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact250 h; have f3 := fact253 h
  have f4 := fact237 h; have f5 := fact238 h; have f6 := fact239 h; have f7 := fact255 h
  have f8 := fact275 n; have f9 := fact276 n; have f10 := fact277 q; have f11 := fact278 q
  have f12 := fact279 q; have f13 := fact280 q; have f14 := fact281 q; have f15 := fact282 q
  have f16 := fact252 p; have f17 := fact243 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_1 {r : Register} (h : Frame r 1 true 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 1) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact250 h; have f3 := fact237 h
  have f4 := fact238 h; have f5 := fact239 h; have f6 := fact283 n; have f7 := fact252 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 2) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact250 h; have f3 := fact237 h
  have f4 := fact238 h; have f5 := fact239 h; have f6 := fact284 n; have f7 := fact277 q
  have f8 := fact285 q; have f9 := fact252 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 3) : False := by
  have f0 := fact235 h; have f1 := fact236 h; have f2 := fact250 h; have f3 := fact253 h
  have f4 := fact254 h; have f5 := fact237 h; have f6 := fact238 h; have f7 := fact239 h
  have f8 := fact255 h; have f9 := fact248 h; have f10 := fact286 n; have f11 := fact277 q
  have f12 := fact278 q; have f13 := fact279 q; have f14 := fact280 q; have f15 := fact281 q
  have f16 := fact287 q; have f17 := fact288 q; have f18 := fact289 q; have f19 := fact252 p
  have f20 := fact290 p; have f21 := fact291 p; have f22 := fact243 p; have f23 := fact292 p
  have f24 := fact293 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  close_case

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r true 2) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r true 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p12_0_0 h q p n
    · exact cell_p12_0_1 h q p
    · exact cell_p12_0_2 h q n
    · exact cell_p12_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p12_1_0 h q n
    · exact cell_p12_1_1 h q p n
    · exact cell_p12_1_2 h q p n
    · exact cell_p12_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p12_2_0 h q p n
    · exact cell_p12_2_1 h q p n
    · exact cell_p12_2_2 h q n
    · exact cell_p12_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p12_3_0 h q p
    · exact cell_p12_3_1 h q p
    · exact cell_p12_3_2 h q n
    · exact cell_p12_3_3 h q p

private theorem std_p12 {r : Register} (h : Frame r 1 true 2)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r true 2) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) false 5).contains r true 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 6).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p12_4_0 h q p n
  · exact cell_p12_4_1 h p n
  · exact cell_p12_4_2 h q p n
  · exact cell_p12_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 0) : False := by
  have f0 := fact294 h; have f1 := fact295 h; have f2 := fact296 h; have f3 := fact297 h
  have f4 := fact298 h; have f5 := fact299 h; have f6 := fact300 n; have f7 := fact301 q
  have f8 := fact302 p; have f9 := fact303 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact294 h; have f1 := fact295 h; have f2 := fact297 h; have f3 := fact298 h
  have f4 := fact299 h; have f5 := fact304 q; have f6 := fact305 q; have f7 := fact301 q
  have f8 := fact303 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact294 h; have f1 := fact295 h; have f2 := fact297 h; have f3 := fact298 h
  have f4 := fact299 h; have f5 := fact304 q; have f6 := fact305 q; have f7 := fact301 q
  have f8 := fact303 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 4 3) : False := by
  have f0 := fact294 h; have f1 := fact295 h; have f2 := fact297 h; have f3 := fact298 h
  have f4 := fact299 h; have f5 := fact306 n; have f6 := fact304 q; have f7 := fact305 q
  have f8 := fact301 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 4 0) : False := by
  have f0 := fact307 h; have f1 := fact308 h; have f2 := fact300 n; have f3 := fact309 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 1) : False := by
  have f0 := fact294 h; have f1 := fact310 h; have f2 := fact295 h; have f3 := fact297 h
  have f4 := fact299 h; have f5 := fact311 n; have f6 := fact309 q; have f7 := fact312 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 2) : False := by
  have f0 := fact294 h; have f1 := fact310 h; have f2 := fact295 h; have f3 := fact297 h
  have f4 := fact299 h; have f5 := fact307 h; have f6 := fact313 n; have f7 := fact309 q
  have f8 := fact312 p; have f9 := fact303 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 3) : False := by
  have f0 := fact294 h; have f1 := fact310 h; have f2 := fact314 h; have f3 := fact295 h
  have f4 := fact315 h; have f5 := fact316 h; have f6 := fact297 h; have f7 := fact299 h
  have f8 := fact307 h; have f9 := fact317 n; have f10 := fact309 q; have f11 := fact318 q
  have f12 := fact319 q; have f13 := fact320 q; have f14 := fact312 p; have f15 := fact303 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 0) : False := by
  have f0 := fact321 h; have f1 := fact294 h; have f2 := fact310 h; have f3 := fact314 h
  have f4 := fact295 h; have f5 := fact316 h; have f6 := fact297 h; have f7 := fact298 h
  have f8 := fact299 h; have f9 := fact322 n; have f10 := fact323 q; have f11 := fact324 q
  have f12 := fact325 q; have f13 := fact326 q; have f14 := fact302 p; have f15 := fact312 p
  have f16 := fact303 p; have f17 := fact327 p; have f18 := fact328 p; have f19 := fact329 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 1) : False := by
  have f0 := fact294 h; have f1 := fact310 h; have f2 := fact295 h; have f3 := fact297 h
  have f4 := fact299 h; have f5 := fact311 n; have f6 := fact325 q; have f7 := fact326 q
  have f8 := fact312 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 4 2) : False := by
  have f0 := fact307 h; have f1 := fact308 h; have f2 := fact313 n; have f3 := fact325 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 3) : False := by
  have f0 := fact294 h; have f1 := fact310 h; have f2 := fact314 h; have f3 := fact295 h
  have f4 := fact316 h; have f5 := fact297 h; have f6 := fact298 h; have f7 := fact299 h
  have f8 := fact317 n; have f9 := fact330 q; have f10 := fact323 q; have f11 := fact326 q
  have f12 := fact303 p; have f13 := fact329 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact294 h; have f1 := fact310 h; have f2 := fact295 h; have f3 := fact297 h
  have f4 := fact299 h; have f5 := fact331 q; have f6 := fact303 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact294 h; have f1 := fact310 h; have f2 := fact295 h; have f3 := fact297 h
  have f4 := fact299 h; have f5 := fact331 q; have f6 := fact303 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact294 h; have f1 := fact310 h; have f2 := fact295 h; have f3 := fact297 h
  have f4 := fact299 h; have f5 := fact331 q; have f6 := fact303 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 4 3) : False := by
  have f0 := fact294 h; have f1 := fact310 h; have f2 := fact295 h; have f3 := fact297 h
  have f4 := fact299 h; have f5 := fact306 n; have f6 := fact331 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 0) : False := by
  have f0 := fact321 h; have f1 := fact332 h; have f2 := fact294 h; have f3 := fact310 h
  have f4 := fact314 h; have f5 := fact295 h; have f6 := fact316 h; have f7 := fact296 h
  have f8 := fact297 h; have f9 := fact298 h; have f10 := fact299 h; have f11 := fact333 h
  have f12 := fact334 n; have f13 := fact335 n; have f14 := fact336 q; have f15 := fact337 q
  have f16 := fact338 q; have f17 := fact339 q; have f18 := fact340 q; have f19 := fact341 q
  have f20 := fact302 p; have f21 := fact312 p; have f22 := fact303 p; have f23 := fact329 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_1 {r : Register} (h : Frame r (-1) false 0) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 1) : False := by
  have f0 := fact294 h; have f1 := fact310 h; have f2 := fact295 h; have f3 := fact297 h
  have f4 := fact298 h; have f5 := fact299 h; have f6 := fact342 n; have f7 := fact312 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 2) : False := by
  have f0 := fact294 h; have f1 := fact310 h; have f2 := fact295 h; have f3 := fact297 h
  have f4 := fact298 h; have f5 := fact299 h; have f6 := fact343 n; have f7 := fact336 q
  have f8 := fact338 q; have f9 := fact329 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 3) : False := by
  have f0 := fact294 h; have f1 := fact310 h; have f2 := fact295 h; have f3 := fact297 h
  have f4 := fact298 h; have f5 := fact299 h; have f6 := fact344 n; have f7 := fact336 q
  have f8 := fact345 q; have f9 := fact312 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r false 0) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r false 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m00_0_0 h q p n
    · exact cell_m00_0_1 h q p
    · exact cell_m00_0_2 h q p
    · exact cell_m00_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m00_1_0 h q n
    · exact cell_m00_1_1 h q p n
    · exact cell_m00_1_2 h q p n
    · exact cell_m00_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m00_2_0 h q p n
    · exact cell_m00_2_1 h q p n
    · exact cell_m00_2_2 h q n
    · exact cell_m00_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m00_3_0 h q p
    · exact cell_m00_3_1 h q p
    · exact cell_m00_3_2 h q p
    · exact cell_m00_3_3 h q n

private theorem std_m00 {r : Register} (h : Frame r (-1) false 0)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r false 0) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r false 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 6).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m00_4_0 h q p n
  · exact cell_m00_4_1 h p n
  · exact cell_m00_4_2 h q p n
  · exact cell_m00_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 4 0) : False := by
  have f0 := fact346 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact349 h
  have f4 := fact350 h; have f5 := fact351 h; have f6 := fact352 n; have f7 := fact353 q
  have f8 := fact354 q; have f9 := fact355 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact356 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact357 h
  have f4 := fact349 h; have f5 := fact350 h; have f6 := fact351 h; have f7 := fact353 q
  have f8 := fact358 q; have f9 := fact355 q; have f10 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact356 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact357 h
  have f4 := fact349 h; have f5 := fact350 h; have f6 := fact351 h; have f7 := fact353 q
  have f8 := fact358 q; have f9 := fact355 q; have f10 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 4 3) : False := by
  have f0 := fact356 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact349 h
  have f4 := fact350 h; have f5 := fact351 h; have f6 := fact360 h; have f7 := fact361 n
  have f8 := fact353 q; have f9 := fact358 q; have f10 := fact355 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 4 0) : False := by
  have f0 := fact362 h; have f1 := fact363 h; have f2 := fact352 n; have f3 := fact364 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 1) : False := by
  have f0 := fact356 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact365 h
  have f4 := fact357 h; have f5 := fact349 h; have f6 := fact350 h; have f7 := fact366 n
  have f8 := fact364 q; have f9 := fact367 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 2) : False := by
  have f0 := fact356 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact365 h
  have f4 := fact357 h; have f5 := fact349 h; have f6 := fact350 h; have f7 := fact362 h
  have f8 := fact368 n; have f9 := fact364 q; have f10 := fact367 p; have f11 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 3) : False := by
  have f0 := fact356 h; have f1 := fact346 h; have f2 := fact347 h; have f3 := fact348 h
  have f4 := fact365 h; have f5 := fact349 h; have f6 := fact350 h; have f7 := fact351 h
  have f8 := fact362 h; have f9 := fact361 n; have f10 := fact369 n; have f11 := fact364 q
  have f12 := fact370 q; have f13 := fact371 q; have f14 := fact372 q; have f15 := fact367 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 0) : False := by
  have f0 := fact373 h; have f1 := fact346 h; have f2 := fact347 h; have f3 := fact348 h
  have f4 := fact365 h; have f5 := fact349 h; have f6 := fact350 h; have f7 := fact351 h
  have f8 := fact374 n; have f9 := fact375 q; have f10 := fact376 q; have f11 := fact377 q
  have f12 := fact359 p; have f13 := fact378 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 1) : False := by
  have f0 := fact356 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact365 h
  have f4 := fact357 h; have f5 := fact349 h; have f6 := fact350 h; have f7 := fact366 n
  have f8 := fact376 q; have f9 := fact377 q; have f10 := fact367 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 2) : False := by
  have f0 := fact356 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact365 h
  have f4 := fact349 h; have f5 := fact350 h; have f6 := fact351 h; have f7 := fact368 n
  have f8 := fact379 q; have f9 := fact380 q; have f10 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 3) : False := by
  have f0 := fact373 h; have f1 := fact346 h; have f2 := fact347 h; have f3 := fact348 h
  have f4 := fact365 h; have f5 := fact349 h; have f6 := fact350 h; have f7 := fact351 h
  have f8 := fact361 n; have f9 := fact369 n; have f10 := fact375 q; have f11 := fact376 q
  have f12 := fact377 q; have f13 := fact378 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact356 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact365 h
  have f4 := fact349 h; have f5 := fact350 h; have f6 := fact381 q; have f7 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact356 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact365 h
  have f4 := fact349 h; have f5 := fact350 h; have f6 := fact381 q; have f7 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact356 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact365 h
  have f4 := fact349 h; have f5 := fact350 h; have f6 := fact381 q; have f7 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 4 3) : False := by
  have f0 := fact356 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact365 h
  have f4 := fact349 h; have f5 := fact350 h; have f6 := fact361 n; have f7 := fact381 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 0) : False := by
  have f0 := fact356 h; have f1 := fact346 h; have f2 := fact347 h; have f3 := fact348 h
  have f4 := fact365 h; have f5 := fact357 h; have f6 := fact349 h; have f7 := fact350 h
  have f8 := fact351 h; have f9 := fact382 n; have f10 := fact383 q; have f11 := fact384 q
  have f12 := fact385 q; have f13 := fact386 q; have f14 := fact387 q; have f15 := fact388 q
  have f16 := fact389 q; have f17 := fact367 p; have f18 := fact359 p; have f19 := fact378 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_1 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 1) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact365 h; have f3 := fact357 h
  have f4 := fact349 h; have f5 := fact350 h; have f6 := fact351 h; have f7 := fact390 n
  have f8 := fact367 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 2) : False := by
  have f0 := fact356 h; have f1 := fact346 h; have f2 := fact347 h; have f3 := fact348 h
  have f4 := fact365 h; have f5 := fact357 h; have f6 := fact349 h; have f7 := fact350 h
  have f8 := fact351 h; have f9 := fact391 n; have f10 := fact383 q; have f11 := fact392 q
  have f12 := fact378 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 3) : False := by
  have f0 := fact356 h; have f1 := fact347 h; have f2 := fact348 h; have f3 := fact365 h
  have f4 := fact357 h; have f5 := fact349 h; have f6 := fact350 h; have f7 := fact351 h
  have f8 := fact393 n; have f9 := fact383 q; have f10 := fact394 q; have f11 := fact367 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r false 1) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r false 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m01_0_0 h q n
    · exact cell_m01_0_1 h q p
    · exact cell_m01_0_2 h q p
    · exact cell_m01_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m01_1_0 h q n
    · exact cell_m01_1_1 h q p n
    · exact cell_m01_1_2 h q p n
    · exact cell_m01_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m01_2_0 h q p n
    · exact cell_m01_2_1 h q p n
    · exact cell_m01_2_2 h q p n
    · exact cell_m01_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m01_3_0 h q p
    · exact cell_m01_3_1 h q p
    · exact cell_m01_3_2 h q p
    · exact cell_m01_3_3 h q n

private theorem std_m01 {r : Register} (h : Frame r (-1) false 1)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r false 1) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r false 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 6).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m01_4_0 h q p n
  · exact cell_m01_4_1 h p n
  · exact cell_m01_4_2 h q p n
  · exact cell_m01_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 0) : False := by
  have f0 := fact395 h; have f1 := fact396 h; have f2 := fact397 h; have f3 := fact398 n
  have f4 := fact399 q; have f5 := fact400 q; have f6 := fact401 q; have f7 := fact402 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact395 h; have f1 := fact396 h; have f2 := fact397 h; have f3 := fact399 q
  have f4 := fact403 q; have f5 := fact401 q; have f6 := fact404 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact395 h; have f1 := fact396 h; have f2 := fact397 h; have f3 := fact399 q
  have f4 := fact403 q; have f5 := fact401 q; have f6 := fact404 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact395 h; have f1 := fact396 h; have f2 := fact397 h; have f3 := fact399 q
  have f4 := fact403 q; have f5 := fact401 q; have f6 := fact404 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 4 0) : False := by
  have f0 := fact405 h; have f1 := fact406 h; have f2 := fact398 n; have f3 := fact407 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 1) : False := by
  have f0 := fact395 h; have f1 := fact408 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact410 h; have f5 := fact411 n; have f6 := fact407 q; have f7 := fact402 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 2) : False := by
  have f0 := fact395 h; have f1 := fact408 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact410 h; have f5 := fact405 h; have f6 := fact412 n; have f7 := fact407 q
  have f8 := fact402 p; have f9 := fact404 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 3) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact395 h; have f3 := fact408 h
  have f4 := fact409 h; have f5 := fact396 h; have f6 := fact410 h; have f7 := fact405 h
  have f8 := fact415 h; have f9 := fact416 n; have f10 := fact407 q; have f11 := fact417 q
  have f12 := fact418 q; have f13 := fact402 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 0) : False := by
  have f0 := fact395 h; have f1 := fact409 h; have f2 := fact419 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact420 h; have f6 := fact421 n; have f7 := fact422 q
  have f8 := fact423 q; have f9 := fact424 q; have f10 := fact404 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 1) : False := by
  have f0 := fact395 h; have f1 := fact408 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact410 h; have f5 := fact411 n; have f6 := fact423 q; have f7 := fact424 q
  have f8 := fact402 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 2) : False := by
  have f0 := fact395 h; have f1 := fact408 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact410 h; have f5 := fact397 h; have f6 := fact412 n; have f7 := fact425 q
  have f8 := fact402 p; have f9 := fact404 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 3) : False := by
  have f0 := fact413 h; have f1 := fact395 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact397 h; have f5 := fact416 n; have f6 := fact422 q; have f7 := fact423 q
  have f8 := fact424 q; have f9 := fact404 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact395 h; have f1 := fact408 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact410 h; have f5 := fact426 q; have f6 := fact404 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact395 h; have f1 := fact408 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact410 h; have f5 := fact426 q; have f6 := fact404 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact395 h; have f1 := fact408 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact410 h; have f5 := fact426 q; have f6 := fact404 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 4 3) : False := by
  have f0 := fact395 h; have f1 := fact408 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact410 h; have f5 := fact427 n; have f6 := fact426 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 0) : False := by
  have f0 := fact395 h; have f1 := fact408 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact410 h; have f5 := fact397 h; have f6 := fact428 n; have f7 := fact429 q
  have f8 := fact430 q; have f9 := fact431 q; have f10 := fact432 q; have f11 := fact433 q
  have f12 := fact434 q; have f13 := fact435 q; have f14 := fact436 q; have f15 := fact437 p
  have f16 := fact402 p; have f17 := fact404 p; have f18 := fact438 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_1 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 1) : False := by
  have f0 := fact395 h; have f1 := fact408 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact410 h; have f5 := fact397 h; have f6 := fact439 n; have f7 := fact402 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 2) : False := by
  have f0 := fact395 h; have f1 := fact408 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact410 h; have f5 := fact397 h; have f6 := fact440 n; have f7 := fact429 q
  have f8 := fact435 q; have f9 := fact441 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 3) : False := by
  have f0 := fact395 h; have f1 := fact408 h; have f2 := fact409 h; have f3 := fact396 h
  have f4 := fact410 h; have f5 := fact397 h; have f6 := fact442 n; have f7 := fact429 q
  have f8 := fact443 q; have f9 := fact402 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r false 2) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r false 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m02_0_0 h q p n
    · exact cell_m02_0_1 h q p
    · exact cell_m02_0_2 h q p
    · exact cell_m02_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m02_1_0 h q n
    · exact cell_m02_1_1 h q p n
    · exact cell_m02_1_2 h q p n
    · exact cell_m02_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m02_2_0 h q p n
    · exact cell_m02_2_1 h q p n
    · exact cell_m02_2_2 h q p n
    · exact cell_m02_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m02_3_0 h q p
    · exact cell_m02_3_1 h q p
    · exact cell_m02_3_2 h q p
    · exact cell_m02_3_3 h q n

private theorem std_m02 {r : Register} (h : Frame r (-1) false 2)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r false 2) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r false 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 6).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m02_4_0 h q p n
  · exact cell_m02_4_1 h p n
  · exact cell_m02_4_2 h q p n
  · exact cell_m02_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 0) : False := by
  have f0 := fact444 h; have f1 := fact445 h; have f2 := fact446 h; have f3 := fact447 n
  have f4 := fact448 q; have f5 := fact449 q; have f6 := fact450 q; have f7 := fact451 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact444 h; have f1 := fact445 h; have f2 := fact446 h; have f3 := fact448 q
  have f4 := fact452 q; have f5 := fact450 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact444 h; have f1 := fact445 h; have f2 := fact446 h; have f3 := fact448 q
  have f4 := fact452 q; have f5 := fact450 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact444 h; have f1 := fact445 h; have f2 := fact446 h; have f3 := fact448 q
  have f4 := fact452 q; have f5 := fact450 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 4 0) : False := by
  have f0 := fact454 h; have f1 := fact455 h; have f2 := fact447 n; have f3 := fact456 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 1) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact444 h; have f3 := fact459 h
  have f4 := fact446 h; have f5 := fact460 n; have f6 := fact456 q; have f7 := fact451 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 2) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact444 h; have f3 := fact459 h
  have f4 := fact446 h; have f5 := fact454 h; have f6 := fact461 n; have f7 := fact456 q
  have f8 := fact451 p; have f9 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 4 3) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact462 h; have f3 := fact444 h
  have f4 := fact463 h; have f5 := fact459 h; have f6 := fact446 h; have f7 := fact454 h
  have f8 := fact464 h; have f9 := fact465 n; have f10 := fact456 q; have f11 := fact466 q
  have f12 := fact467 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 0) : False := by
  have f0 := fact444 h; have f1 := fact468 h; have f2 := fact445 h; have f3 := fact446 h
  have f4 := fact455 h; have f5 := fact469 n; have f6 := fact470 q; have f7 := fact471 q
  have f8 := fact472 q; have f9 := fact473 q; have f10 := fact474 p; have f11 := fact451 p
  have f12 := fact475 p; have f13 := fact476 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 1) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact444 h; have f3 := fact459 h
  have f4 := fact446 h; have f5 := fact460 n; have f6 := fact477 q; have f7 := fact473 q
  have f8 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 4 2) : False := by
  have f0 := fact454 h; have f1 := fact455 h; have f2 := fact461 n; have f3 := fact477 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 4 3) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact444 h; have f3 := fact459 h
  have f4 := fact445 h; have f5 := fact446 h; have f6 := fact478 h; have f7 := fact465 n
  have f8 := fact479 n; have f9 := fact470 q; have f10 := fact472 q; have f11 := fact473 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact444 h; have f3 := fact459 h
  have f4 := fact446 h; have f5 := fact480 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact444 h; have f3 := fact459 h
  have f4 := fact446 h; have f5 := fact480 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact444 h; have f3 := fact459 h
  have f4 := fact446 h; have f5 := fact480 q; have f6 := fact453 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 4 3) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact444 h; have f3 := fact459 h
  have f4 := fact446 h; have f5 := fact481 n; have f6 := fact480 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 0) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact462 h; have f3 := fact444 h
  have f4 := fact468 h; have f5 := fact463 h; have f6 := fact459 h; have f7 := fact445 h
  have f8 := fact446 h; have f9 := fact454 h; have f10 := fact482 n; have f11 := fact483 n
  have f12 := fact484 q; have f13 := fact485 q; have f14 := fact486 q; have f15 := fact487 q
  have f16 := fact488 q; have f17 := fact489 q; have f18 := fact490 q; have f19 := fact491 q
  have f20 := fact451 p; have f21 := fact453 p; have f22 := fact492 p; have f23 := fact476 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_1 {r : Register} (h : Frame r (-1) true 0) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 1) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact444 h; have f3 := fact459 h
  have f4 := fact445 h; have f5 := fact446 h; have f6 := fact493 n; have f7 := fact451 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 2) : False := by
  have f0 := fact494 h; have f1 := fact457 h; have f2 := fact458 h; have f3 := fact444 h
  have f4 := fact468 h; have f5 := fact459 h; have f6 := fact445 h; have f7 := fact446 h
  have f8 := fact454 h; have f9 := fact455 h; have f10 := fact495 n; have f11 := fact484 q
  have f12 := fact496 q; have f13 := fact451 p; have f14 := fact497 p; have f15 := fact492 p
  have f16 := fact476 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 3) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact444 h; have f3 := fact459 h
  have f4 := fact445 h; have f5 := fact446 h; have f6 := fact498 n; have f7 := fact484 q
  have f8 := fact499 q; have f9 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r true 0) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r true 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m10_0_0 h q p n
    · exact cell_m10_0_1 h q p
    · exact cell_m10_0_2 h q p
    · exact cell_m10_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m10_1_0 h q n
    · exact cell_m10_1_1 h q p n
    · exact cell_m10_1_2 h q p n
    · exact cell_m10_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m10_2_0 h q p n
    · exact cell_m10_2_1 h q p n
    · exact cell_m10_2_2 h q n
    · exact cell_m10_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m10_3_0 h q p
    · exact cell_m10_3_1 h q p
    · exact cell_m10_3_2 h q p
    · exact cell_m10_3_3 h q n

private theorem std_m10 {r : Register} (h : Frame r (-1) true 0)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r true 0) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r true 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 6).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m10_4_0 h q p n
  · exact cell_m10_4_1 h p n
  · exact cell_m10_4_2 h q p n
  · exact cell_m10_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 4 0) : False := by
  have f0 := fact500 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact503 h
  have f4 := fact504 h; have f5 := fact505 h; have f6 := fact506 n; have f7 := fact507 q
  have f8 := fact508 q; have f9 := fact509 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact511 h
  have f4 := fact503 h; have f5 := fact504 h; have f6 := fact505 h; have f7 := fact507 q
  have f8 := fact512 q; have f9 := fact509 q; have f10 := fact513 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact511 h
  have f4 := fact503 h; have f5 := fact504 h; have f6 := fact505 h; have f7 := fact507 q
  have f8 := fact512 q; have f9 := fact509 q; have f10 := fact513 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 4 3) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact511 h
  have f4 := fact503 h; have f5 := fact504 h; have f6 := fact505 h; have f7 := fact514 n
  have f8 := fact507 q; have f9 := fact512 q; have f10 := fact509 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 4 0) : False := by
  have f0 := fact515 h; have f1 := fact516 h; have f2 := fact506 n; have f3 := fact517 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 1) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact518 h
  have f4 := fact511 h; have f5 := fact503 h; have f6 := fact504 h; have f7 := fact519 n
  have f8 := fact517 q; have f9 := fact520 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 2) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact518 h
  have f4 := fact511 h; have f5 := fact503 h; have f6 := fact504 h; have f7 := fact515 h
  have f8 := fact521 n; have f9 := fact517 q; have f10 := fact520 p; have f11 := fact513 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 4 3) : False := by
  have f0 := fact510 h; have f1 := fact500 h; have f2 := fact501 h; have f3 := fact502 h
  have f4 := fact518 h; have f5 := fact503 h; have f6 := fact504 h; have f7 := fact505 h
  have f8 := fact515 h; have f9 := fact522 n; have f10 := fact517 q; have f11 := fact523 q
  have f12 := fact524 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 0) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact511 h
  have f4 := fact503 h; have f5 := fact504 h; have f6 := fact505 h; have f7 := fact525 n
  have f8 := fact526 q; have f9 := fact527 q; have f10 := fact528 q; have f11 := fact529 p
  have f12 := fact530 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 1) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact518 h
  have f4 := fact511 h; have f5 := fact503 h; have f6 := fact504 h; have f7 := fact519 n
  have f8 := fact531 q; have f9 := fact528 q; have f10 := fact520 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 2) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact518 h
  have f4 := fact503 h; have f5 := fact504 h; have f6 := fact505 h; have f7 := fact521 n
  have f8 := fact532 q; have f9 := fact527 q; have f10 := fact513 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 4 3) : False := by
  have f0 := fact500 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact518 h
  have f4 := fact503 h; have f5 := fact504 h; have f6 := fact505 h; have f7 := fact515 h
  have f8 := fact533 h; have f9 := fact522 n; have f10 := fact534 n; have f11 := fact532 q
  have f12 := fact528 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact518 h
  have f4 := fact503 h; have f5 := fact504 h; have f6 := fact535 q; have f7 := fact513 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact518 h
  have f4 := fact503 h; have f5 := fact504 h; have f6 := fact535 q; have f7 := fact513 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact518 h
  have f4 := fact503 h; have f5 := fact504 h; have f6 := fact535 q; have f7 := fact513 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 4 3) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact518 h
  have f4 := fact503 h; have f5 := fact504 h; have f6 := fact514 n; have f7 := fact535 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 0) : False := by
  have f0 := fact510 h; have f1 := fact500 h; have f2 := fact501 h; have f3 := fact502 h
  have f4 := fact518 h; have f5 := fact536 h; have f6 := fact511 h; have f7 := fact503 h
  have f8 := fact504 h; have f9 := fact505 h; have f10 := fact537 h; have f11 := fact515 h
  have f12 := fact516 h; have f13 := fact538 n; have f14 := fact539 n; have f15 := fact540 q
  have f16 := fact541 q; have f17 := fact542 q; have f18 := fact543 q; have f19 := fact520 p
  have f20 := fact513 p; have f21 := fact544 p; have f22 := fact530 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_1 {r : Register} (h : Frame r (-1) true 1) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 1) : False := by
  have f0 := fact501 h; have f1 := fact502 h; have f2 := fact518 h; have f3 := fact511 h
  have f4 := fact503 h; have f5 := fact504 h; have f6 := fact505 h; have f7 := fact545 n
  have f8 := fact520 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 2) : False := by
  have f0 := fact510 h; have f1 := fact500 h; have f2 := fact501 h; have f3 := fact502 h
  have f4 := fact518 h; have f5 := fact503 h; have f6 := fact504 h; have f7 := fact505 h
  have f8 := fact546 n; have f9 := fact540 q; have f10 := fact547 q; have f11 := fact548 q
  have f12 := fact549 p; have f13 := fact530 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 3) : False := by
  have f0 := fact510 h; have f1 := fact501 h; have f2 := fact502 h; have f3 := fact518 h
  have f4 := fact511 h; have f5 := fact503 h; have f6 := fact504 h; have f7 := fact505 h
  have f8 := fact550 n; have f9 := fact540 q; have f10 := fact551 q; have f11 := fact520 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r true 1) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r true 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m11_0_0 h q n
    · exact cell_m11_0_1 h q p
    · exact cell_m11_0_2 h q p
    · exact cell_m11_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m11_1_0 h q n
    · exact cell_m11_1_1 h q p n
    · exact cell_m11_1_2 h q p n
    · exact cell_m11_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m11_2_0 h q p n
    · exact cell_m11_2_1 h q p n
    · exact cell_m11_2_2 h q p n
    · exact cell_m11_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m11_3_0 h q p
    · exact cell_m11_3_1 h q p
    · exact cell_m11_3_2 h q p
    · exact cell_m11_3_3 h q n

private theorem std_m11 {r : Register} (h : Frame r (-1) true 1)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r true 1) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r true 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 6).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m11_4_0 h q p n
  · exact cell_m11_4_1 h p n
  · exact cell_m11_4_2 h q p n
  · exact cell_m11_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 0) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact554 h; have f3 := fact555 h
  have f4 := fact556 h; have f5 := fact557 n; have f6 := fact558 q; have f7 := fact559 p
  have f8 := fact560 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact554 h; have f3 := fact555 h
  have f4 := fact556 h; have f5 := fact561 q; have f6 := fact562 q; have f7 := fact558 q
  have f8 := fact560 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact554 h; have f3 := fact555 h
  have f4 := fact556 h; have f5 := fact561 q; have f6 := fact562 q; have f7 := fact558 q
  have f8 := fact560 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 4 3) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact554 h; have f3 := fact555 h
  have f4 := fact556 h; have f5 := fact563 n; have f6 := fact561 q; have f7 := fact562 q
  have f8 := fact558 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 4 0) : False := by
  have f0 := fact564 h; have f1 := fact565 h; have f2 := fact557 n; have f3 := fact566 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 1) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact567 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact568 n; have f6 := fact566 q; have f7 := fact569 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 2) : False := by
  have f0 := fact570 h; have f1 := fact552 h; have f2 := fact553 h; have f3 := fact567 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact564 h; have f7 := fact571 n
  have f8 := fact572 q; have f9 := fact573 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 3) : False := by
  have f0 := fact574 h; have f1 := fact552 h; have f2 := fact553 h; have f3 := fact567 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact564 h; have f7 := fact575 n
  have f8 := fact566 q; have f9 := fact576 q; have f10 := fact577 q; have f11 := fact569 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 0) : False := by
  have f0 := fact574 h; have f1 := fact552 h; have f2 := fact567 h; have f3 := fact554 h
  have f4 := fact556 h; have f5 := fact578 n; have f6 := fact579 q; have f7 := fact580 q
  have f8 := fact581 q; have f9 := fact582 q; have f10 := fact583 q; have f11 := fact584 q
  have f12 := fact559 p; have f13 := fact585 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 1) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact567 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact568 n; have f6 := fact583 q; have f7 := fact584 q
  have f8 := fact569 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 2) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact567 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact556 h; have f6 := fact571 n; have f7 := fact579 q
  have f8 := fact569 p; have f9 := fact560 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 4 3) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact554 h; have f3 := fact555 h
  have f4 := fact575 n; have f5 := fact579 q; have f6 := fact584 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact567 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact586 q; have f6 := fact560 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact567 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact586 q; have f6 := fact560 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact567 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact586 q; have f6 := fact560 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 4 3) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact567 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact563 n; have f6 := fact586 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 0) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact567 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact556 h; have f6 := fact587 n; have f7 := fact588 q
  have f8 := fact589 q; have f9 := fact590 q; have f10 := fact591 q; have f11 := fact592 q
  have f12 := fact593 q; have f13 := fact594 q; have f14 := fact595 q; have f15 := fact569 p
  have f16 := fact560 p; have f17 := fact596 p; have f18 := fact597 p; have f19 := fact585 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_1 {r : Register} (h : Frame r (-1) true 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 1) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact567 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact556 h; have f6 := fact598 n; have f7 := fact569 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 2) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact567 h; have f3 := fact599 h
  have f4 := fact554 h; have f5 := fact555 h; have f6 := fact556 h; have f7 := fact600 n
  have f8 := fact588 q; have f9 := fact601 q; have f10 := fact585 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 3) : False := by
  have f0 := fact552 h; have f1 := fact553 h; have f2 := fact567 h; have f3 := fact554 h
  have f4 := fact555 h; have f5 := fact556 h; have f6 := fact602 n; have f7 := fact588 q
  have f8 := fact603 q; have f9 := fact569 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r true 2) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r true 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m12_0_0 h q p n
    · exact cell_m12_0_1 h q p
    · exact cell_m12_0_2 h q p
    · exact cell_m12_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m12_1_0 h q n
    · exact cell_m12_1_1 h q p n
    · exact cell_m12_1_2 h q p n
    · exact cell_m12_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m12_2_0 h q p n
    · exact cell_m12_2_1 h q p n
    · exact cell_m12_2_2 h q p n
    · exact cell_m12_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m12_3_0 h q p
    · exact cell_m12_3_1 h q p
    · exact cell_m12_3_2 h q p
    · exact cell_m12_3_3 h q n

private theorem std_m12 {r : Register} (h : Frame r (-1) true 2)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r true 2) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 5).contains r true 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 6).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m12_4_0 h q p n
  · exact cell_m12_4_1 h p n
  · exact cell_m12_4_2 h q p n
  · exact cell_m12_4_3 h q p n

/-- **The elongated L entry of sign `-` against the translated slot** at a `1` exit, in register
coordinates. -/
theorem arith : Arith true false := by
  intro r prev par sec h sign m lat
  rcases sign with rfl|rfl <;> cases par <;> fin_cases sec
  · exact ⟨fun i hc h5 => case_p00 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p00 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p01 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p01 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p02 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p02 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p10 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p10 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p11 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p11 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p12 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p12 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m00 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m00 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m01 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m01 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m02 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m02 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m10 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m10 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m11 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m11 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m12 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m12 ⟨h,m,lat⟩ hc h5⟩

end FLatticePaper.Tiles.LAltTestsOneMinus
